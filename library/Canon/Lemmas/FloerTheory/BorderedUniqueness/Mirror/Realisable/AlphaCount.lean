/-
The count of a code forced by the connected complement of its α-curves.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realisable.ArcFunctions

/-!
# The count from the α-curves

Turn at the end of each α-arc as a circle next to the α-curves does: straight on at a crossing and
to the next end at the extra point.  There are two such circles along each α-circle and one along
the loops.  The functions on them and the functions constant on faces have orthogonal differences
across the β-arcs, and both are determined by their values at the base point once the differences
vanish, so the faces and the α-circles number at most as the crossings allow.

## Main results

* `FloerTheory.BorderedUniqueness.faces_card_add_le`: the inequality.
-/

noncomputable section

open Finset Function Module BorderedFloer HeegaardFloer BorderedFloer.CodeGluing
  FloerAnalysis.CodeDarts

namespace FloerTheory.BorderedUniqueness

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}

/-- A composite of two involutions without fixed points takes no point to the image of it by the
first one. -/
theorem iterate_ne_of_involutive {D : Type*} {e t : D → D} (he : Involutive e) (ht : Involutive t)
    (he' : ∀ x, e x ≠ x) (ht' : ∀ x, t x ≠ x) : ∀ (n : ℕ) (x : D), (t ∘ e)^[n] x ≠ e x
  | 0, x => fun h => he' x h.symm
  | 1, x => fun h => ht' (e x) h
  | n + 2, x => fun h => iterate_ne_of_involutive he ht he' ht' n (t (e x)) <| by
      have hcancel : ∀ y, (t ∘ e) (e ((t ∘ e) y)) = e y := fun y => by
        simp [he (t (e y)), ht (e y)]
      have hinj : Injective (t ∘ e) := ht.injective.comp he.injective
      refine hinj ?_
      rw [← iterate_succ_apply' (t ∘ e) n, ← comp_apply (f := t) (g := e) (x := x),
        ← iterate_succ_apply (t ∘ e), h, hcancel]

/-- Turning at the end of the arc of an end along the α-curves. -/
def alphaTurn (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (x : Fin m × ZMod 4) :
    Fin m × ZMod 4 :=
  if (edge x).1 = p₀ then ((edge x).1, (edge x).2 - 1) else ((edge x).1, (edge x).2 + 2)

/-- The functions which are constant along the circles next to the α-curves, read on all ends. -/
def alphaNodes (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4) :
    Submodule ℚ (Fin m × ZMod 4 → ℚ) where
  carrier := {w | (∀ x, IsAlphaEnd p₀ x → w (alphaTurn p₀ edge x) = w x) ∧
    ∀ d, ¬IsAlphaEnd p₀ d → w d = w (d.1, d.2 - 1)}
  add_mem' ha hb := ⟨fun x hx => by simp [ha.1 x hx, hb.1 x hx],
    fun d hd => by simp [ha.2 d hd, hb.2 d hd]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  smul_mem' c _ ha := ⟨fun x hx => by simp [ha.1 x hx], fun d hd => by simp [ha.2 d hd]⟩

/-- Next to an end which is not on an α-curve the ends are on α-curves. -/
theorem isAlphaEnd_of_not {d : Fin m × ZMod 4} (hd : ¬IsAlphaEnd p₀ d) :
    IsAlphaEnd p₀ (d.1, d.2 - 1) ∧ IsAlphaEnd p₀ (d.1, d.2 + 1) := by
  simp only [IsAlphaEnd, not_or] at hd ⊢
  obtain ⟨-, h0, h2⟩ := hd
  constructor <;> right <;> revert h0 h2 <;> generalize d.2 = j <;> revert j <;> decide

/-- Off the extra point the ends next to one on an α-curve are not. -/
theorem not_isAlphaEnd_of_mem {d : Fin m × ZMod 4} (hp : d.1 ≠ p₀) (hd : IsAlphaEnd p₀ d) :
    ¬IsAlphaEnd p₀ (d.1, d.2 - 1) ∧ ¬IsAlphaEnd p₀ (d.1, d.2 + 1) := by
  simp only [IsAlphaEnd, hp, false_or] at hd ⊢
  revert hd
  generalize d.2 = j
  revert j
  decide

/-- The end opposite to one is of the same kind. -/
theorem isAlphaEnd_add_two {d : Fin m × ZMod 4} :
    IsAlphaEnd p₀ (d.1, d.2 + 2) ↔ IsAlphaEnd p₀ d := by
  have key : ∀ j : ZMod 4, (j + 2 = 0 ∨ j + 2 = 2) ↔ (j = 0 ∨ j = 2) := by decide
  simp only [IsAlphaEnd, key]

variable (hee : ∀ d, edge (edge d) = d)
  (hA : ∀ d, IsAlphaEnd p₀ d → IsAlphaEnd p₀ (edge d))

include hee in
/-- Turning is injective. -/
theorem alphaTurn_injective : Injective (alphaTurn p₀ edge) := by
  intro x y hxy
  refine (Involutive.injective hee) ?_
  unfold alphaTurn at hxy
  split_ifs at hxy with h1 h2 h2 <;> simp only [Prod.mk.injEq] at hxy
  · exact Prod.ext hxy.1 (sub_left_injective hxy.2)
  · exact absurd (hxy.1 ▸ h1) h2
  · exact absurd (hxy.1.symm ▸ h2) h1
  · exact Prod.ext hxy.1 (add_right_cancel hxy.2)

include hee hA in
/-- Turning keeps the α-ends. -/
theorem isAlphaEnd_alphaTurn {x : Fin m × ZMod 4} :
    IsAlphaEnd p₀ (alphaTurn p₀ edge x) ↔ IsAlphaEnd p₀ x := by
  have he : IsAlphaEnd p₀ (edge x) ↔ IsAlphaEnd p₀ x := ⟨fun h => hee x ▸ hA _ h, hA x⟩
  rw [alphaTurn, ← he]
  split_ifs with hp
  · exact iff_of_true (Or.inl hp) (Or.inl hp)
  · exact isAlphaEnd_add_two

include hee hA in
/-- The differences of a face function across the β-arcs are orthogonal to the functions on the
circles next to the α-curves. -/
theorem sum_arcDiff_mul_alphaNodes {v w : Fin m × ZMod 4 → ℚ} (hv : v ∈ faceFunctions edge)
    (hw : w ∈ alphaNodes p₀ edge) :
    ∑ d, arcDiff edge {d | ¬IsAlphaEnd p₀ d} v d * w d = 0 := by
  classical
  let sh : Fin m × ZMod 4 ≃ Fin m × ZMod 4 :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)
  set f : Fin m × ZMod 4 → ℚ := fun x =>
    if x.1 ≠ p₀ ∧ IsAlphaEnd p₀ x then (v (x.1, x.2 + 1) - v x) * w x else 0 with hf
  set h : Fin m × ZMod 4 → ℚ := fun x => if IsAlphaEnd p₀ x then w x * v x else 0 with hh
  have hkey : ∀ x, f (alphaTurn p₀ edge x) = h x - h (alphaTurn p₀ edge x) := by
    intro x
    by_cases hx : IsAlphaEnd p₀ x
    · have ht := (isAlphaEnd_alphaTurn hee hA).2 hx
      simp only [hf, hh, hx, ht, if_true, and_true]
      have hwx := hw.1 x hx
      have hvx : v x = v ((edge x).1, (edge x).2 - 1) := (hv x).symm
      by_cases hp : (edge x).1 = p₀
      · have e : alphaTurn p₀ edge x = ((edge x).1, (edge x).2 - 1) := if_pos hp
        rw [e] at hwx ⊢
        rw [if_neg (not_not.2 hp), hwx, hvx, sub_self]
      · have e : alphaTurn p₀ edge x = ((edge x).1, (edge x).2 + 2) := if_neg hp
        rw [e] at hwx ⊢
        rw [if_pos hp, hwx, hvx,
          show (edge x).2 + 2 + 1 = (edge x).2 - 1 from
            (show ∀ j : ZMod 4, j + 2 + 1 = j - 1 by decide) _]
        ring
    · have ht := fun h => hx ((isAlphaEnd_alphaTurn hee hA).1 h)
      simp only [hf, hh, if_neg hx, if_neg ht, if_neg fun h : _ ∧ _ => ht h.2, sub_zero]
  have hbij := Finite.injective_iff_bijective.1 (alphaTurn_injective (p₀ := p₀) hee)
  have hshift : ∀ x, arcDiff edge {d | ¬IsAlphaEnd p₀ d} v (sh x) * w (sh x) = f x := by
    intro x
    show arcDiff edge _ v (x.1, x.2 + 1) * w (x.1, x.2 + 1) = f x
    by_cases hp : x.1 = p₀
    · rw [arcDiff_of_notMem v (not_not_intro (Or.inl hp)), zero_mul, hf]
      simp [hp]
    by_cases hx : IsAlphaEnd p₀ x
    · have hb := (not_isAlphaEnd_of_mem hp hx).2
      rw [arcDiff_of_mem v (show _ ∈ {d | ¬IsAlphaEnd p₀ d} from hb), hw.2 _ hb, hf]
      simp only [hp, ne_eq, not_false_eq_true, hx, and_self, if_true]
      have e : faceNext edge (edge (x.1, x.2 + 1)) = x := by
        simp [faceNext, hee]
      rw [← hv (edge (x.1, x.2 + 1)), e, show ((x.1, x.2 + 1 - 1) : Fin m × ZMod 4) = x by simp]
    · rw [arcDiff_of_notMem v (not_not_intro (isAlphaEnd_of_not hx).2), zero_mul, hf]
      simp [hx]
  rw [← sh.sum_comp, Finset.sum_congr rfl fun x _ => hshift x, ← hbij.sum_comp f,
    Finset.sum_congr rfl fun x _ => hkey x, Finset.sum_sub_distrib, hbij.sum_comp h, sub_self]

include hee hA in
open Classical in
/-- There are two independent functions for each α-circle and one for the loops. -/
theorem card_le_finrank_alphaNodes (hne : ∀ d, edge d ≠ d) {low : Fin m → Fin g ⊕ Fin 2}
    (hL : ∀ d, IsAlphaEnd p₀ d → alphaLabel p₀ low (edge d) = alphaLabel p₀ low d)
    (hex : ∀ i, ∃ p, p ≠ p₀ ∧ low p = Sum.inl i) :
    2 * g + 1 ≤ finrank ℚ (alphaNodes p₀ edge) := by
  choose r hr hlow using hex
  have hlabel : ∀ x i, IsAlphaEnd p₀ x →
      (alphaLabel p₀ low (alphaTurn p₀ edge x) = Sum.inl i ↔
        alphaLabel p₀ low x = Sum.inl i) := by
    intro x i hx
    rw [← hL x hx, alphaTurn]
    split_ifs with hp <;> simp [alphaLabel, hp]
  let σ : Equiv.Perm (Fin m × ZMod 4) := Equiv.ofBijective _
    (Finite.injective_iff_bijective.1 (alphaTurn_injective (p₀ := p₀) hee))
  have hr0 : ∀ i, IsAlphaEnd p₀ (r i, 0) := fun i => Or.inr (Or.inl rfl)
  have hrl : ∀ i, alphaLabel p₀ low (r i, 0) = Sum.inl i := fun i => by
    simp [alphaLabel, hr, hlow]
  have hside : ∀ i, ¬σ.SameCycle (r i, 0) (edge (r i, 0)) := by
    intro i h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hn
    refine iterate_ne_of_involutive (e := edge) (t := fun x => (x.1, x.2 + 2)) hee
      (fun x => Prod.ext rfl ((show ∀ j : ZMod 4, j + 2 + 2 = j by decide) x.2)) hne
      (fun x h => (show ∀ j : ZMod 4, j + 2 ≠ j by decide) x.2 (congrArg Prod.snd h)) n (r i, 0) ?_
    refine Eq.trans ?_ hn
    have key : ∀ n, ((fun x : Fin m × ZMod 4 => (x.1, x.2 + 2)) ∘ edge)^[n] (r i, 0) =
        (σ)^[n] (r i, 0) ∧ IsAlphaEnd p₀ ((σ)^[n] (r i, 0)) ∧
          alphaLabel p₀ low ((σ)^[n] (r i, 0)) = Sum.inl i := by
      intro n
      induction n with
      | zero => exact ⟨rfl, hr0 i, hrl i⟩
      | succ n ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        rw [iterate_succ_apply', iterate_succ_apply', h1]
        refine ⟨?_, (isAlphaEnd_alphaTurn hee hA).2 h2, (hlabel _ _ h2).2 h3⟩
        rw [← hL _ h2] at h3
        have hp : (edge (σ^[n] (r i, 0))).1 ≠ p₀ := fun e => by simp [alphaLabel, e] at h3
        exact (if_neg hp).symm
    exact (key n).1
  -- the circle of an end
  let cls : Fin m × ZMod 4 → Option (Fin g × Bool) := fun x =>
    match alphaLabel p₀ low x with
    | Sum.inl i => some (i, decide (σ.SameCycle (r i, 0) x))
    | Sum.inr _ => none
  have hcls : ∀ x, IsAlphaEnd p₀ x → cls (alphaTurn p₀ edge x) = cls x := by
    intro x hx
    rcases hx' : alphaLabel p₀ low x with i | s
    · simp only [cls, hx', (hlabel x i hx).2 hx']
      exact congrArg some (Prod.ext rfl (decide_eq_decide.2 Equiv.Perm.sameCycle_apply_right))
    · rcases ht : alphaLabel p₀ low (alphaTurn p₀ edge x) with i | s'
      · exact absurd ((hlabel x i hx).1 ht) (by simp [hx'])
      · simp [cls, hx', ht]
  let node : Fin m × ZMod 4 → Fin m × ZMod 4 := fun d =>
    if IsAlphaEnd p₀ d then d else (d.1, d.2 - 1)
  let L : (Option (Fin g × Bool) → ℚ) →ₗ[ℚ] alphaNodes p₀ edge :=
    { toFun := fun c => ⟨fun d => c (cls (node d)), fun x hx => by
        simp [node, hx, (isAlphaEnd_alphaTurn hee hA).2 hx, hcls x hx], fun d hd => by
        simp [node, hd, (isAlphaEnd_of_not hd).1]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL' : Injective L := fun c c' h => funext fun o => by
    have hd := fun d => congrFun (congrArg Subtype.val h) d
    match o with
    | none => simpa [L, node, cls, IsAlphaEnd, alphaLabel] using hd (p₀, 0)
    | some (i, true) =>
      simpa [L, node, cls, hr0 i, hrl i, Equiv.Perm.SameCycle.refl] using hd (r i, 0)
    | some (i, false) =>
      simpa [L, node, cls, hA _ (hr0 i), hL _ (hr0 i), hrl i, hside i] using hd (edge (r i, 0))
  simpa [Nat.mul_comm] using LinearMap.finrank_le_finrank_of_injective hL'

include hee hA in
/-- Without differences across the β-arcs a function on the circles next to the α-curves is one on
the faces. -/
theorem alphaNodes_inf_ker_le :
    alphaNodes p₀ edge ⊓ LinearMap.ker (arcDiff edge {d | ¬IsAlphaEnd p₀ d}) ≤
      faceFunctions edge ⊓ LinearMap.ker (arcDiff edge {d | ¬IsAlphaEnd p₀ d}) := by
  rintro w ⟨hw, hk⟩
  refine ⟨fun d => ?_, hk⟩
  show w ((edge d).1, (edge d).2 - 1) = w d
  by_cases hd : IsAlphaEnd p₀ d
  · rw [← hw.1 d hd]
    by_cases hp : (edge d).1 = p₀
    · rw [alphaTurn, if_pos hp]
    · rw [alphaTurn, if_neg hp, hw.2 _ (not_isAlphaEnd_of_mem hp (hA d hd)).1,
        show (edge d).2 - 1 - 1 = (edge d).2 + 2 from
          (show ∀ j : ZMod 4, j - 1 - 1 = j + 2 by decide) _]
  · rw [← hw.2 _ fun h => hd (hee d ▸ hA _ h)]
    have h := congrFun (LinearMap.mem_ker.1 hk) d
    rw [arcDiff_of_mem w (show d ∈ {d | ¬IsAlphaEnd p₀ d} from hd), Pi.zero_apply,
      sub_eq_zero] at h
    exact h.symm

include hee hA in
/-- **The connected complement of the α-curves bounds the faces.** -/
theorem faces_card_add_le (hne : ∀ d, edge d ≠ d) {low : Fin m → Fin g ⊕ Fin 2}
    {P : Finset (Fin m × ZMod 4)}
    (hL : ∀ d, IsAlphaEnd p₀ d → alphaLabel p₀ low (edge d) = alphaLabel p₀ low d)
    (hP : ∀ d, faceNext edge d ∈ P ↔ d ∈ P)
    (hex : ∀ i, ∃ p, p ≠ p₀ ∧ low p = Sum.inl i)
    (hcompl : ∀ R : Fin m × ZMod 4 → Prop, (∀ d ∈ P, R d) →
      (∀ d, R (faceNext edge d) ↔ R d) → (∀ d, ¬IsAlphaEnd p₀ d → (R (edge d) ↔ R d)) →
        ∀ d, R d) :
    (faces edge P).card + 2 * g + 2 ≤ m + (P.image (faceOf edge)).card := by
  classical
  set Q : Set (Fin m × ZMod 4) := {d | ¬IsAlphaEnd p₀ d}
  have hQ : ∀ d ∈ Q, edge d ∈ Q := fun d hd h => hd (hee d ▸ hA _ h)
  set V := (faceFunctions edge).map (arcDiff edge Q)
  set W := (alphaNodes p₀ edge).map (arcDiff edge Q)
  -- a function without differences is fixed at the base point
  have hdet : ∀ v ∈ faceFunctions edge ⊓ LinearMap.ker (arcDiff edge Q),
      (∀ d ∈ P, v d = 0) → v = 0 := fun v hv h0 =>
    funext <| hcompl (fun d => v d = 0) h0 (fun d => by rw [hv.1 d]) fun d hd => by
      have h := congrFun (LinearMap.mem_ker.1 hv.2) d
      rw [arcDiff_of_mem v (show d ∈ Q from hd), Pi.zero_apply, sub_eq_zero] at h
      rw [h]
  have hnodes := alphaNodes_inf_ker_le hee hA (p₀ := p₀)
  have hkA := finrank_le_card_image hee (S := P) inf_le_left hdet
  have hkB := (Submodule.finrank_mono hnodes).trans hkA
  have horth : ∀ a ∈ V, ∀ b ∈ W, ∑ d, a d * b d = 0 := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [sum_mul_arcDiff hee (arcDiff_mem hee hQ v), sum_arcDiff_mul_alphaNodes hee hA hv hw,
      mul_zero]
  have hle : V ⊔ W ≤ arcFunctions edge Q :=
    sup_le (Submodule.map_le_iff_le_comap.2 fun v _ => arcDiff_mem hee hQ v)
      (Submodule.map_le_iff_le_comap.2 fun v _ => arcDiff_mem hee hQ v)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq V W
  rw [eq_zero_of_orthogonal horth, finrank_bot] at hdim
  have hsum := Submodule.finrank_mono hle
  have hcount := card_filter_not_isAlphaEnd p₀
  have hhalf := two_mul_finrank_arcFunctions hee hQ hne
  have hall := card_image_faceOf_univ hee hP
  have h1 := card_le_finrank_faceFunctions (edge := edge) hee
  have h2 := card_le_finrank_alphaNodes hee hA hne hL hex
  have h3 := finrank_map_arcDiff_add (edge := edge) (Q := Q) (faceFunctions edge)
  have h4 := finrank_map_arcDiff_add (edge := edge) (Q := Q) (alphaNodes p₀ edge)
  have hm : 0 < m := p₀.pos
  simp only [V, W] at hdim hsum
  simp only [Q] at hhalf h3 h4 hdim hsum hkA hkB
  omega

end FloerTheory.BorderedUniqueness

end
