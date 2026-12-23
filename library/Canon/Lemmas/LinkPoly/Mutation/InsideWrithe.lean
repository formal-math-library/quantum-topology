/-
The sum of the signs inside a disc with stacked strands that join neighbouring points.
-/
import Canon.Lemmas.LinkPoly.Mutation.Straight
import Canon.Lemmas.LinkPoly.Mutation.Turn
import Canon.Lemmas.LinkPoly.KauffmanDescent
import Canon.Lemmas.Diagram.MoveWrithe
import Mathlib.Tactic.Linarith

/-!
# The writhe inside a disc

When the strands in a disc are stacked and their two arcs join neighbouring points, the sum of
the signs of the crossings inside does not depend on the directions of the strands in the disc.
For closed curves this is the writhe of a stacked diagram; for an arc it is the flow criterion of
planarity, along the arc and back along the circle.

## Main statements

* `Diagram.PD.CutDisc.sum_sign_of_flip_eq_zero`: a family of strands that lies over the others
  meets them with signs that add up to zero.
* `Diagram.PD.CutDisc.insideWrithe_eq`: the sum of the signs inside is the same for all choices
  of directions inside.
-/

namespace Diagram

namespace PD

variable {D : PD}

/-- The local writhe of a crossing for given directions at its darts. -/
def signOf (D : PD) (χ : D.Dart → Bool) (c : D.Crossing) : ℤ :=
  if (χ (c, 0) == χ (c, 1)) != D.isOver (c, 1) then 1 else -1

/-- The local writhe for the directions of an orientation. -/
theorem signOf_out (o : D.Orientation) (c : D.Crossing) : D.signOf o.out c = D.sign o c := by
  rw [D.sign_eq_ite o c 0, zero_add]
  rfl

/-- Reversed directions on one of the two strands change the local writhe. -/
theorem signOf_flip (χ f : D.Dart → Bool) (c : D.Crossing) :
    D.signOf (fun d => χ d != f d) c =
      if f (c, 0) = f (c, 1) then D.signOf χ c else -D.signOf χ c := by
  have key : ∀ a b p q v : Bool, (if ((a != p) == (b != q)) != v then (1 : ℤ) else -1) =
      if p = q then (if (a == b) != v then (1 : ℤ) else -1)
      else -(if (a == b) != v then (1 : ℤ) else -1) := by decide
  exact key _ _ _ _ _

namespace CutDisc

variable (Δ : CutDisc D)

/-- The sum of the local writhes inside, for given directions at the darts. -/
def insideWrithe (χ : D.Dart → Bool) : ℤ :=
  ∑ c, if Δ.inside c = true then D.signOf χ c else 0

variable {Δ} {m : ZMod 4 → ZMod 4} {k₁ k₂ : ZMod 4} {h : D.Dart → ℕ} {zone : D.Dart → Fin 4}

/-- Changing all directions inside keeps the writhe inside, and so does changing those of one
family that meets the rest with signs of sum zero. -/
theorem insideWrithe_flip {χ f : D.Dart → Bool} (hf : ∑ c, (if Δ.inside c = true then
      if f (c, 0) = f (c, 1) then 0 else D.signOf χ c else 0) = 0) :
    Δ.insideWrithe (fun d => χ d != f d) = Δ.insideWrithe χ := by
  rw [← sub_eq_zero, insideWrithe, insideWrithe, ← Finset.sum_sub_distrib]
  have key : ∀ c, ((if Δ.inside c = true then D.signOf (fun d => χ d != f d) c else 0) -
      if Δ.inside c = true then D.signOf χ c else 0) =
      -2 * if Δ.inside c = true then
        (if f (c, 0) = f (c, 1) then 0 else D.signOf χ c) else 0 := by
    intro c
    rw [signOf_flip]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun c _ => key c, ← Finset.mul_sum, hf, mul_zero]

/-- **A family of strands over the others.**  Let a family of the strands inside contain with
one end of an arc the other end, let the arcs join neighbouring points, and let the family pass
over the other strands.  Then the signs of its crossings with them add up to zero. -/
theorem sum_sign_of_flip_eq_zero (hD : D.IsPlanar) (hseg : Δ.HasSegments) (o : D.Orientation)
    (hmate : ∀ k, o.out (Δ.innerEnd (m k)) = !o.out (Δ.innerEnd k))
    (hj : ∀ k j, Δ.joinedSetoid (Δ.innerEnd k) (Δ.innerEnd j) ↔ j = k ∨ j = m k)
    (hadj : ∀ k, m k = k + 1 ∨ m k + 1 = k) (S : D.Dart → Bool)
    (hopp : ∀ d, S (D.opp d) = S d)
    (hedge : ∀ d, Δ.inside d.1 = true → Δ.inside (D.edge d).1 = true → S (D.edge d) = S d)
    (hends : ∀ k, S (Δ.innerEnd (m k)) = S (Δ.innerEnd k))
    (hover : ∀ c i, Δ.inside c = true → S (c, i) = true → S (c, i + 1) = false →
      D.isOver (c, i) = true) :
    ∑ c, (if Δ.inside c = true then
      if S (c, 0) = S (c, 1) then 0 else D.signOf o.out c else 0) = 0 := by
  classical
  have hmm := CutDisc.mate_spec hmate hj
  let z : D.Dart → ℤ := fun d => if o.out d = true then 1 else -1
  have hz : ∀ d, z (D.edge d) = -z d := fun d => by
    simp only [z, o.out_edge]
    cases o.out d <;> simp
  have hzo : ∀ d, z (D.opp d) = -z d := fun d => by
    simp only [z, o.out_opp]
    cases o.out d <;> simp
  have hsum : ∀ c, ∑ i : ZMod 4, z (c, i) = 0 := fun c => by
    have e0 : z (c, 2) = -z (c, 0) := hzo (c, 0)
    have e1 : z (c, 3) = -z (c, 1) := hzo (c, 1)
    rw [show ∑ i : ZMod 4, z (c, i) = z (c, 0) + z (c, 1) + z (c, 2) + z (c, 3) from
      Fin.sum_univ_four fun i : ZMod 4 => z (c, i), e0, e1]
    ring
  obtain ⟨g, hg1, hg2⟩ := hD.exists_flow_potential z hz hsum
  have hrot : ∀ d, g (D.rot d) = g d - z d := fun d => by
    have e := hg1 (D.edge d)
    rw [D.edge_edge] at e
    rw [e, hg2 d]
    ring
  -- the value of the potential on the left of the strand
  let L : D.Dart → ℚ := fun d => g d + (1 - z d) / 2
  have hL : ∀ d, L (D.edge d) = L d := fun d => by
    simp only [L, hz]
    have := hg2 d
    push_cast
    linarith
  have hface : ∀ j, m j = j + 1 → L (Δ.innerEnd (m j)) = L (Δ.innerEnd j) := by
    intro j e
    have hp : D.pieceSetoid (Δ.innerEnd j).1 (Δ.innerEnd (j + 1)).1 :=
      Δ.pieceSetoid_of_joined ((hj j _).2 (Or.inr e.symm))
    obtain ⟨n, hn⟩ := ((hseg j).resolve_right fun h => h hp).exists_nat_pow_eq
    have hgg : g (Δ.outerEnd j) = g (Δ.innerEnd (j + 1)) := by
      rw [← hn]
      clear hn
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        exact (hg1 _).symm
    have hzz : z (Δ.innerEnd (j + 1)) = z (Δ.outerEnd j) := by
      rw [← e, ← Δ.edge_innerEnd j, hz]
      simp only [z, hmate]
      cases o.out (Δ.innerEnd j) <;> simp
    rw [e, ← hL (Δ.innerEnd j), Δ.edge_innerEnd]
    simp only [L, hgg, hzz]
  have hLm : ∀ k, L (Δ.innerEnd (m k)) = L (Δ.innerEnd k) := fun k => by
    rcases hadj k with e | e
    · exact hface k e
    · have h1 := hface (m k) (by rw [(hmm k).1, e])
      rw [(hmm k).1] at h1
      exact h1.symm
  let s : Finset D.Dart := Finset.univ.filter fun d => Δ.inside d.1 = true ∧ S d = true
  have h0 : ∑ d ∈ s, (z d : ℚ) * L d = 0 := by
    let σ : D.Dart → D.Dart := fun d =>
      if hd : ∃ k, d = Δ.innerEnd k then Δ.innerEnd (m hd.choose) else D.edge d
    have hσk : ∀ k, σ (Δ.innerEnd k) = Δ.innerEnd (m k) := fun k => by
      have hd : ∃ j, Δ.innerEnd k = Δ.innerEnd j := ⟨k, rfl⟩
      simp only [σ, dif_pos hd, ← Δ.innerEnd_injective hd.choose_spec]
    have hσe : ∀ d, (¬ ∃ k, d = Δ.innerEnd k) → σ d = D.edge d := fun d hd => dif_neg hd
    have hin : ∀ d, Δ.inside d.1 = true → (¬ ∃ k, d = Δ.innerEnd k) →
        Δ.inside (D.edge d).1 = true := fun d hd hne => by
      by_contra hc
      obtain ⟨k, rfl | rfl⟩ := Δ.edge_crossing d (by rw [hd]; exact hc)
      · exact hne ⟨k, rfl⟩
      · exact Bool.false_ne_true ((Δ.inside_outerEnd k).symm.trans hd)
    refine Finset.sum_involution (fun d _ => σ d) (fun d hd => ?_) (fun d hd _ => ?_)
      (fun d hd => ?_) fun d hd => ?_
    all_goals simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    all_goals by_cases hk : ∃ k, d = Δ.innerEnd k
    · obtain ⟨k, rfl⟩ := hk
      rw [hσk, hLm, show z (Δ.innerEnd (m k)) = -z (Δ.innerEnd k) by
        simp only [z, hmate]; cases o.out (Δ.innerEnd k) <;> simp]
      push_cast
      ring
    · rw [hσe d hk, hL, hz]
      push_cast
      ring
    · obtain ⟨k, rfl⟩ := hk
      rw [hσk]
      exact fun e => (hmm k).2 (Δ.innerEnd_injective e)
    · rw [hσe d hk]
      exact D.edge_ne d
    · obtain ⟨k, rfl⟩ := hk
      rw [hσk]
      exact ⟨Δ.inside_innerEnd _, (hends k).trans hd.2⟩
    · rw [hσe d hk]
      exact ⟨hin d hd.1 hk, (hedge d hd.1 (hin d hd.1 hk)).trans hd.2⟩
    · obtain ⟨k, rfl⟩ := hk
      rw [hσk, hσk, (hmm k).1]
    · rw [hσe d hk, hσe, D.edge_edge]
      rintro ⟨k, hk'⟩
      have e : d = Δ.outerEnd k := by rw [← Δ.edge_innerEnd, ← hk', D.edge_edge]
      exact Bool.false_ne_true ((Δ.inside_outerEnd k).symm.trans (e ▸ hd.1))
  have hc : ∀ c, Δ.inside c = true →
      ∑ i : ZMod 4, (if S (c, i) = true then (z (c, i) : ℚ) * L (c, i) else 0) =
        if S (c, 0) = S (c, 1) then 0 else (D.signOf o.out c : ℚ) := by
    intro c hi
    have e1 : g (c, 1) = g (c, 0) - z (c, 0) := hrot (c, 0)
    have e2 : g (c, 2) = g (c, 1) - z (c, 1) := hrot (c, 1)
    have e3 : g (c, 3) = g (c, 2) - z (c, 2) := hrot (c, 2)
    have s2 : S (c, 2) = S (c, 0) := hopp (c, 0)
    have s3 : S (c, 3) = S (c, 1) := hopp (c, 1)
    have p2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
    have p3 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
    have hv : D.isOver (c, 1) = !D.isOver (c, 0) := D.isOver_rot c 0
    have hv2 : D.isOver (c, 2) = !D.isOver (c, 1) := D.isOver_rot c 1
    have q0 : S (c, 0) = true → S (c, 1) = false → D.isOver (c, 0) = true := hover c 0 hi
    have q1 : S (c, 1) = true → S (c, 0) = false → D.isOver (c, 1) = true := fun a b =>
      hover c 1 hi a (s2.trans b)
    rw [show ∑ i : ZMod 4, (if S (c, i) = true then (z (c, i) : ℚ) * L (c, i) else 0) =
      (if S (c, 0) = true then (z (c, 0) : ℚ) * L (c, 0) else 0) +
      (if S (c, 1) = true then (z (c, 1) : ℚ) * L (c, 1) else 0) +
      (if S (c, 2) = true then (z (c, 2) : ℚ) * L (c, 2) else 0) +
      (if S (c, 3) = true then (z (c, 3) : ℚ) * L (c, 3) else 0) from
      Fin.sum_univ_four fun i : ZMod 4 =>
        if S (c, i) = true then (z (c, i) : ℚ) * L (c, i) else 0]
    simp only [L, e3, e2, e1, z, p2, p3, s2, s3, signOf]
    cases hA : S (c, 0) <;> cases hB : S (c, 1)
    · simp
    · rw [q1 hB hA]
      cases o.out (c, 0) <;> cases o.out (c, 1) <;> simp <;> ring
    · rw [hv, q0 hA hB]
      cases o.out (c, 0) <;> cases o.out (c, 1) <;> simp <;> ring
    · cases o.out (c, 0) <;> cases o.out (c, 1) <;> simp <;> ring
  rw [Finset.sum_filter, Fintype.sum_prod_type] at h0
  have : ((∑ c, (if Δ.inside c = true then
      if S (c, 0) = S (c, 1) then 0 else D.signOf o.out c else 0) : ℤ) : ℚ) = 0 := by
    rw [← h0, Int.cast_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hi : Δ.inside c = true
    · simp only [hi, if_true, true_and]
      rw [hc c hi]
      split_ifs <;> simp
    · simp [hi]
  exact_mod_cast this

/-- A stacking has one writhe inside for all orientations that agree outside. -/
theorem insideWrithe_eq_of_out_eq (hD : D.IsPlanar) (hL : Δ.IsLayout m k₁ k₂ h zone)
    (hm : ∀ k, m (m k) = k ∧ m k ≠ k) (h21 : k₂ ≠ k₁) (h2m : k₂ ≠ m k₁)
    (hstd : ∀ c, Δ.inside c = true →
      D.oddOver c = LinkPoly.KauffmanDescent.target D h c) (o o₁ : D.Orientation)
    (hout : ∀ d, Δ.inside d.1 = false → o₁.out d = o.out d) :
    Δ.insideWrithe o₁.out = Δ.insideWrithe o.out := by
  classical
  obtain ⟨H, hH, hHt⟩ := hL.exists_completion hD hm h21 h2m
  let S := Finset.univ.filter fun c => D.oddOver c ≠ LinkPoly.KauffmanDescent.target D H c
  have hS : ∀ c, Δ.inside c = true → c ∉ S := fun c hc hm' =>
    (Finset.mem_filter.1 hm').2 ((hstd c hc).trans (hHt c hc).symm)
  have hs : ∀ c, (D.crossingChanges S).oddOver c = LinkPoly.KauffmanDescent.target D H c := by
    intro c
    rw [oddOver_crossingChanges]
    by_cases hm' : c ∈ S
    · rw [if_pos hm']
      have hb := (Finset.mem_filter.1 hm').2
      revert hb
      cases D.oddOver c <;> cases LinkPoly.KauffmanDescent.target D H c <;> simp
    · rw [if_neg hm']
      by_contra hb
      exact hm' (Finset.mem_filter.2 ⟨Finset.mem_univ c, hb⟩)
  have key : ∀ p : D.Orientation, (D.crossingChanges S).writhe (p.crossingChanges S) =
      LinkPoly.KauffmanDescent.selfWrithe (D.crossingChanges S) := fun p =>
    LinkPoly.KauffmanDescent.writhe_eq_selfWrithe_of_standard
      ((D.crossingChanges_isPlanar_iff S).2 hD) (h := H)
      ⟨hH.opp, hH.injective, hH.unimodal, hH.separated⟩ hs _
  have e := (key o₁).trans (key o).symm
  rw [writhe, writhe, ← sub_eq_zero, ← Finset.sum_sub_distrib] at e
  rw [← sub_eq_zero, insideWrithe, insideWrithe, ← Finset.sum_sub_distrib, ← e]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : Δ.inside c = true
  · rw [if_pos hc, if_pos hc, signOf_out, signOf_out]
    erw [D.sign_crossingChanges, D.sign_crossingChanges]
    rw [if_neg (hS c hc), if_neg (hS c hc)]
  · rw [if_neg hc, if_neg hc]
    erw [D.sign_crossingChanges, D.sign_crossingChanges]
    rw [← signOf_out, ← signOf_out]
    have hc' : Δ.inside c = false := eq_false_of_ne_true hc
    have e : D.signOf o₁.out c = D.signOf o.out c := by
      unfold signOf
      rw [hout (c, 0) hc', hout (c, 1) hc']
    rw [e]
    simp

/-- **The writhe inside does not depend on the directions inside**, when stacked arcs join
neighbouring points. -/
theorem insideWrithe_eq (hD : D.IsPlanar) (hseg : Δ.HasSegments) (o : D.Orientation)
    (hmate : ∀ k, o.out (Δ.innerEnd (m k)) = !o.out (Δ.innerEnd k))
    (hj : ∀ k j, Δ.joinedSetoid (Δ.innerEnd k) (Δ.innerEnd j) ↔ j = k ∨ j = m k)
    (hadj : ∀ k, m k = k + 1 ∨ m k + 1 = k) (hL : Δ.IsLayout m k₁ k₂ h zone)
    (h21 : k₂ ≠ k₁) (h2m : k₂ ≠ m k₁)
    (hstd : ∀ c, Δ.inside c = true → D.oddOver c = LinkPoly.KauffmanDescent.target D h c)
    {χ : D.Dart → Bool} (hopp : ∀ d, Δ.inside d.1 = true → χ (D.opp d) = !χ d)
    (hedge : ∀ d, Δ.inside d.1 = true → Δ.inside (D.edge d).1 = true → χ (D.edge d) = !χ d) :
    Δ.insideWrithe χ = Δ.insideWrithe o.out := by
  classical
  have hm := CutDisc.mate_spec hmate hj
  let f : D.Dart → Bool := fun d => Δ.inside d.1 && (χ d != o.out d)
  have hfj : ∀ {x y}, Δ.joinedSetoid x y → f x = f y := by
    intro x y hxy
    have hle : Δ.joinedSetoid ≤ Setoid.ker f := by
      refine Setoid.eqvGen_le ?_
      rintro u v (rfl | rfl)
      · show f u = f (Δ.cutEdge u)
        rw [cutEdge]
        split_ifs with hh
        · cases hu : Δ.inside u.1
          · simp [f, hu, hh]
          · rw [hu] at hh
            simp only [f, hu, hh, hedge u hu hh, o.out_edge]
            cases χ u <;> cases o.out u <;> rfl
        · rfl
      · show f u = f (D.opp u)
        cases hu : Δ.inside u.1
        · simp [f, hu, show (D.opp u).1 = u.1 from rfl]
        · simp only [f, hu, show (D.opp u).1 = u.1 from rfl, hopp u hu, o.out_opp]
          cases χ u <;> cases o.out u <;> rfl
    exact hle hxy
  let γ := f (Δ.innerEnd k₂)
  let α := f (Δ.innerEnd k₁) != γ
  let S : D.Dart → Bool := fun d => decide (zone d ≤ 1)
  -- the directions adjusted at the closed curves
  let u : D.Dart → Bool := fun d =>
    Δ.inside d.1 && ((f d != γ) != (α && S d))
  have huj : ∀ k, u (Δ.innerEnd k) = false := by
    intro k
    have h1 : ∀ j, f (Δ.innerEnd (m j)) = f (Δ.innerEnd j) := fun j =>
      (hfj ((hj j (m j)).2 (Or.inr rfl))).symm
    have four : k = k₁ ∨ k = m k₁ ∨ k = k₂ ∨ k = m k₂ := by
      obtain ⟨q, hq⟩ := CutDisc.exists_pairing m hm
      have key : ∀ (q : Fin 3) (a b k : ZMod 4), b ≠ a → b ≠ pairing q a →
          k = a ∨ k = pairing q a ∨ k = b ∨ k = pairing q b := by decide
      rw [hq, hq]
      exact key q k₁ k₂ k h21 (by rw [← hq]; exact h2m)
    have hz := hL.zone_innerEnd
    have n3 : ¬ (k₂ = k₁ ∨ k₂ = m k₁) := not_or.2 ⟨h21, h2m⟩
    have n4 : ¬ (m k₂ = k₁ ∨ m k₂ = m k₁) := not_or.2 ⟨fun e => h2m (by rw [← e, (hm k₂).1]),
      fun e => h21 (by rw [← (hm k₂).1, e, (hm k₁).1])⟩
    rcases four with rfl | rfl | rfl | rfl <;>
      simp +decide [u, α, γ, S, Δ.inside_innerEnd, hz, h1, n3, n4] <;>
      exact (by decide : ∀ x y : Bool, x = (y != (x != y))) _ _
  have hSe : ∀ d, Δ.inside d.1 = true → Δ.inside (D.edge d).1 = true →
      S (D.edge d) = S d := fun d h1 h2 => by simp only [S, hL.zone_edge d h1 h2]
  let o₁ : D.Orientation :=
    { out := fun d => o.out d != u d
      out_opp := fun d => by
        have e1 : f (D.opp d) = f d := hfj (Δ.joined_opp d)
        have e2 : S (D.opp d) = S d := by simp only [S, (hL.opp d).2]
        simp only [u, o.out_opp, e1, e2, show (D.opp d).1 = d.1 from rfl]
        cases o.out d <;> simp
      loopDir := o.loopDir
      out_edge := fun d => by
        rw [o.out_edge]
        have e : u (D.edge d) = u d := by
          by_cases hh : Δ.inside (D.edge d).1 = Δ.inside d.1
          · cases hu : Δ.inside d.1
            · simp [u, hu, hh]
            · rw [hu] at hh
              have e1 : f (D.edge d) = f d :=
                (hfj (Relation.EqvGen.rel _ _ (Or.inl (if_pos (hh.trans hu.symm)).symm))).symm
              simp only [u, hu, hh, e1, hSe d hu hh]
          · obtain ⟨k, rfl | rfl⟩ := Δ.edge_crossing d hh
            · rw [Δ.edge_innerEnd, huj]
              simp [u, Δ.inside_outerEnd]
            · rw [Δ.edge_outerEnd, huj]
              simp [u, Δ.inside_outerEnd]
        rw [e]
        cases o.out d <;> cases u d <;> rfl }
  have h1 : Δ.insideWrithe o₁.out = Δ.insideWrithe o.out :=
    insideWrithe_eq_of_out_eq hD hL hm h21 h2m hstd o o₁ fun d hd => by simp [o₁, u, hd]
  have h2 : Δ.insideWrithe χ =
      Δ.insideWrithe fun d => (o₁.out d != (α && S d)) != γ := by
    refine Finset.sum_congr rfl fun c _ => if_ctx_congr Iff.rfl (fun hc => ?_) fun _ => rfl
    have e : ∀ i, χ (c, i) = ((o₁.out (c, i) != (α && S (c, i))) != γ) := fun i => by
      simp only [o₁, u, f, hc]
      cases χ (c, i) <;> cases o.out (c, i) <;> cases α && S (c, i) <;> cases γ <;> rfl
    unfold signOf
    rw [e 0, e 1]
  rw [h2, insideWrithe_flip (by simp)]
  cases hα : α
  · simpa using h1
  · simp only [Bool.true_and]
    rw [insideWrithe_flip, h1]
    refine sum_sign_of_flip_eq_zero hD hseg o₁ (fun k => ?_) hj hadj S
      (fun d => by simp only [S, (hL.opp d).2]) hSe (fun k => ?_) fun c i hc hs hs' => ?_
    · show (o.out _ != u _) = !(o.out _ != u _)
      rw [huj, huj, hmate]
      cases o.out (Δ.innerEnd k) <;> rfl
    · simp only [S, hL.zone_innerEnd]
      have : (m k = k₁ ∨ m k = m k₁) ↔ (k = k₁ ∨ k = m k₁) := by
        constructor <;> rintro (e | e)
        · exact Or.inr (by rw [← e, (hm k).1])
        · exact Or.inl (by rw [← (hm k).1, e, (hm k₁).1])
        · exact Or.inr (by rw [e])
        · exact Or.inl (by rw [e, (hm k₁).1])
      simp only [this]
    · have hlt : h (c, i) < h (c, i + 1) := hL.lt_of_zone_lt _ _ hc hc (by
        simp only [S, decide_eq_true_eq, decide_eq_false_iff_not, not_le] at hs hs'
        omega)
      have hne : h (c, 0) ≠ h (c, 1) := fun e => by
        rcases hL.injective (c, 0) (c, 1) hc hc e with g | g
        · exact (show (1 : ZMod 4) ≠ 0 by decide) (congrArg Prod.snd g)
        · exact (show (1 : ZMod 4) ≠ 0 + 2 by decide) (congrArg Prod.snd g)
      have hopp' : ∀ d, h (D.opp d) = h d := fun d => (hL.opp d).1
      have hall := (oddOver_eq_target_iff hopp' hne).1 (hstd c hc)
      by_contra hno
      have hb : D.isOver (c, i + 1) = true := by
        rw [D.isOver_rot c i, eq_false_of_ne_true hno]
        rfl
      have := hall (i + 1) hb
      rw [show i + 1 + 1 = i + 2 by rw [add_assoc]; rfl] at this
      have e : h (c, i + 2) = h (c, i) := (hL.opp (c, i)).1
      omega

end CutDisc

end PD

end Diagram
