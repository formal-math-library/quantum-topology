/-
Directions of the curves of bordered codes and of glued codes.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.PeripheralCircles
import Canon.Lemmas.FloerAnalysis.BDC.CodeOrientation
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Directions of the curves of a code

The curves of any code can be directed.  For a bordered code the directions of the two loops at the
extra point can be prescribed, and with the right choice the directions of two pieces fit together
in the glued code.

## Main definitions

* `FurtherProofs.GraphManifold.pointSign`: the directions of the loops at the extra point.
* `FurtherProofs.GraphManifold.gluedSign`: the directions of the pieces, in the glued code.

## Main results

* `FurtherProofs.GraphManifold.exists_isEndOrientation`: the curves of a code can be directed.
* `FurtherProofs.GraphManifold.exists_loopOrientation`: the loops with prescribed directions.
* `FurtherProofs.GraphManifold.isEndOrientation_gluedSign`: the directions of the glued code.
-/

noncomputable section

namespace FurtherProofs.GraphManifold

open Function HeegaardFloer BorderedFloer BorderedFloer.CodeGluing FloerAnalysis FloerAnalysis.BDC
  FloerTheory.BorderedUniqueness FloerTheory.BorderedUniqueness.CodeSquare

section closed

variable {m : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}

/-- **The curves of a code can be directed.** -/
theorem exists_isEndOrientation (he : ∀ d, edge (edge d) = d) (hne : ∀ d, edge d ≠ d) :
    ∃ s, IsEndOrientation edge s := by
  classical
  let ρ : Fin m × ZMod 4 → Fin m × ZMod 4 := fun d => (d.1, d.2 + 2)
  have hρ : ∀ d, ρ (ρ d) = d := fun d =>
    Prod.ext rfl ((by decide : ∀ j : ZMod 4, j + 2 + 2 = j) d.2)
  have hρne : ∀ d, ρ d ≠ d := fun d h =>
    (by decide : ∀ j : ZMod 4, j + 2 ≠ j) d.2 (congrArg Prod.snd h)
  let S : Equiv.Perm (Fin m × ZMod 4) :=
    ⟨fun d => ρ (edge d), fun d => edge (ρ d),
      fun d => (congrArg edge (hρ _)).trans (he d), fun d => (congrArg ρ (he _)).trans (hρ d)⟩
  have hS : ∀ d, S d = ρ (edge d) := fun d => rfl
  -- a curve does not come back in the other direction
  have hnot : ∀ (n : ℕ) d, (S ^ n) d ≠ ρ d := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d h
      match n, ih, h with
      | 0, _, h => exact hρne d h.symm
      | 1, _, h =>
        rw [pow_one, hS] at h
        exact hne d (by rw [← hρ (edge d), h, hρ])
      | n + 2, ih, h =>
        refine ih n (by omega) (S d) ?_
        rw [pow_succ', Equiv.Perm.mul_apply, hS] at h
        have h' : edge ((S ^ (n + 1)) d) = d := by rw [← hρ (edge _), h, hρ]
        rw [hS d, hρ, ← hS, ← Equiv.Perm.mul_apply, ← pow_succ, ← he ((S ^ (n + 1)) d), h']
  let μ : Fin m × ZMod 4 → Fin (Fintype.card (Finset (Fin m × ZMod 4))) := fun d =>
    Fintype.equivFin _ (Finset.univ.filter (S.SameCycle d))
  have hμ : ∀ {d d'}, S.SameCycle d d' → μ d = μ d' := fun {d d'} h =>
    congrArg (Fintype.equivFin _) (Finset.filter_congr fun x _ => ⟨h.symm.trans, h.trans⟩)
  have hμne : ∀ d, μ d ≠ μ (ρ d) := fun d h => by
    have h' := (Fintype.equivFin _).injective h
    have : ρ d ∈ Finset.univ.filter (S.SameCycle d) := by
      rw [h']
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl _ _⟩
    obtain ⟨n, -, hn⟩ := (Finset.mem_filter.1 this).2.exists_pow_eq'
    exact hnot n d hn
  have hflip : ∀ a b : Fin (Fintype.card (Finset (Fin m × ZMod 4))), a ≠ b →
      (if b < a then (1 : ℤˣ) else -1) = -if a < b then 1 else -1 := fun a b hab => by
    rcases lt_or_gt_of_ne hab with h | h
    · rw [if_neg h.not_gt, if_pos h]
    · rw [if_pos h, if_neg h.not_gt, neg_neg]
  refine ⟨fun d => if μ d < μ (ρ d) then 1 else -1, fun d => ?_, fun p j => ?_⟩
  · have h₁ : μ (edge d) = μ (ρ d) := hμ ⟨1, by rw [zpow_one, hS, he]⟩
    have h₂ : μ (ρ (edge d)) = μ d := (hμ ⟨1, by rw [zpow_one, hS]⟩).symm
    rw [h₁, h₂]
    exact hflip _ _ (hμne d)
  · show (if μ (ρ (p, j)) < μ (ρ (ρ (p, j))) then (1 : ℤˣ) else -1) = _
    rw [hρ]
    exact hflip _ _ (hμne (p, j))

end closed

/-- The directions of the loops at the extra point. -/
def pointSign (j : ZMod 4) : ℤˣ :=
  if j = 0 ∨ j = 3 then 1 else -1

/-- A loop that arrives at the extra point leaves it along the opposite end. -/
theorem pointSign_add_two : ∀ j, pointSign (j + 2) = -pointSign j := by decide

/-- The directions fit together where two pieces are glued. -/
theorem pointSign_one_sub : ∀ j, pointSign (1 - j) = -pointSign j := by decide

/-- **The curves of a bordered code can be directed** with these directions at the extra point. -/
theorem exists_loopOrientation {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {low : Fin m → Fin g ⊕ Fin 2} {P : Finset (Fin m × ZMod 4)} (h : IsLoopCode p₀ edge low P) :
    ∃ u, IsEndOrientation edge u ∧ ∀ j, u (p₀, j) = pointSign j := by
  classical
  obtain ⟨s, hs⟩ := exists_isEndOrientation h.edge_edge h.edge_ne
  let κ : Fin m × ZMod 4 → ℤˣ := fun d => if IsAlphaEnd p₀ d then Sum.elim (fun _ => 1)
    (fun k => s (p₀, (k.val : ZMod 4)) * pointSign k.val) (alphaLabel p₀ low d) else 1
  have hα : ∀ d, IsAlphaEnd p₀ (edge d) ↔ IsAlphaEnd p₀ d := fun d =>
    ⟨fun q => h.edge_edge d ▸ h.isAlphaEnd_edge _ q, h.isAlphaEnd_edge d⟩
  have h₁ : ∀ d, κ (edge d) = κ d := fun d => by
    by_cases hd : IsAlphaEnd p₀ d
    · simp only [κ, hα, hd, if_true, h.alphaLabel_edge d hd]
    · simp only [κ, hα, hd, if_false]
  have key : ∀ j : ZMod 4, (j + 2 = 0 ∨ j + 2 = 2) ↔ (j = 0 ∨ j = 2) := by decide
  have h₂ : ∀ p j, κ (p, j + 2) = κ (p, j) := fun p j => by
    simp only [κ, IsAlphaEnd, alphaLabel, key]
  refine ⟨fun d => κ d * s d, ⟨fun d => by rw [h₁, hs.neg_edge, mul_neg],
    fun p j => by rw [h₂, hs.neg_opposite, mul_neg]⟩, fun j => ?_⟩
  have hsq : ∀ a b : ℤˣ, a * b * a = b := fun a b => by
    rw [mul_right_comm, Int.units_mul_self, one_mul]
  have h0 : κ (p₀, 0) * s (p₀, 0) = pointSign 0 := by
    simp [κ, IsAlphaEnd, alphaLabel, hsq]
  have h1 : κ (p₀, 1) * s (p₀, 1) = pointSign 1 := by
    simp [κ, IsAlphaEnd, alphaLabel, hsq, show ((1 : ZMod 4) = 0) = False by decide,
      show ((1 : ZMod 4) = 2) = False by decide]
  rcases (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 0 + 2 ∨ j = 1 + 2) j with
    rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · show κ (p₀, 0 + 2) * s (p₀, 0 + 2) = _
    rw [h₂, hs.neg_opposite, mul_neg, h0, pointSign_add_two]
  · show κ (p₀, 1 + 2) * s (p₀, 1 + 2) = _
    rw [h₂, hs.neg_opposite, mul_neg, h1, pointSign_add_two]

/-- A loop that comes back to the extra point at once has no crossing. -/
theorem low_ne_alphaLabel {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
    (h : IsCircleCode p₀ edge low up P) (j : ZMod 4) (q : Fin m) (hq : q ≠ p₀)
    (hj : (edge (p₀, j)).1 = p₀) : low q ≠ alphaLabel p₀ low (p₀, j) := fun hl => by
  obtain ⟨i, hi⟩ : ∃ i, edge (p₀, j) = (p₀, i) := ⟨_, Prod.ext hj rfl⟩
  have hfix : IsFixedPt (fun x => ((edge x).1, (edge x).2 + 2)) (p₀, j) := by
    show ((edge (p₀, j)).1, (edge (p₀, j)).2 + 2) = (p₀, j)
    rw [hi, edge_point h.toIsLoopCode hi]
    exact Prod.ext rfl ((by decide : ∀ i : ZMod 4, i + 2 + 2 = i) _)
  obtain ⟨N, hN⟩ := h.exists_straight (p₀, j) (q, 0) (iff_of_true (Or.inl rfl)
    (Or.inr (Or.inl rfl))) (fun _ => by rw [← hl]; exact if_neg hq) fun h => absurd (Or.inl rfl) h
  rw [(hfix.iterate N).eq] at hN
  exact hq hN.symm

section glued

variable {m₁ m₂ n g₁ g₂ G : ℕ} {p₁ : Fin m₁} {edge₁ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4}
  {low₁ : Fin m₁ → Fin g₁ ⊕ Fin 2} {up₁ : Fin m₁ → Fin (g₁ + 1)}
  {P₁ : Finset (Fin m₁ × ZMod 4)} {p₂ : Fin m₂} {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4}
  {low₂ : Fin m₂ → Fin g₂ ⊕ Fin 2} {up₂ : Fin m₂ → Fin (g₂ + 1)}
  {P₂ : Finset (Fin m₂ × ZMod 4)} {e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n}
  {a : (Fin g₁ ⊕ Fin g₂) ⊕ Fin 2 ≃ Fin G} {b : Fin (g₁ + 1) ⊕ Fin (g₂ + 1) ≃ Fin G}
  {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {circ : Fin n × Bool → Fin G}
  {P : Finset (Fin n × ZMod 4)} {u₁ : Fin m₁ × ZMod 4 → ℤˣ} {u₂ : Fin m₂ × ZMod 4 → ℤˣ}

/-- The directions of the curves of two pieces, in the glued code. -/
def gluedSign (e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n) (u₁ : Fin m₁ × ZMod 4 → ℤˣ)
    (u₂ : Fin m₂ × ZMod 4 → ℤˣ) (d : Fin n × ZMod 4) : ℤˣ :=
  Sum.elim (fun p => u₁ (p.1, d.2)) (fun q => u₂ (q.1, d.2)) (e.symm d.1)

/-- The directions fit together along the arcs that leave the first piece or stay in it. -/
theorem gluedSign_edge (H : IsGluedCode p₁ edge₁ low₁ up₁ P₁ p₂ edge₂ low₂ up₂ P₂ e a b edge circ P)
    (hc : CodeDarts.IsDartCode edge circ) (h₁ : IsLoopCode p₁ edge₁ low₁ P₁)
    (hl₂ : ∀ j q, q ≠ p₂ → (edge₂ (p₂, j)).1 = p₂ → low₂ q ≠ alphaLabel p₂ low₂ (p₂, j))
    (hu₁ : IsEndOrientation edge₁ u₁)
    (hu₂ : IsEndOrientation edge₂ u₂) (hp₁ : ∀ j, u₁ (p₁, j) = pointSign j)
    (hp₂ : ∀ j, u₂ (p₂, j) = pointSign j) (p : {p // p ≠ p₁}) (k : ZMod 4) :
    gluedSign e u₁ u₂ (edge (e (Sum.inl p), k)) = -u₁ (p.1, k) := by
  obtain ⟨r, j, hr⟩ : ∃ r j, edge₁ (p.1, k) = (r, j) := ⟨_, _, rfl⟩
  have hback : edge₁ (r, j) = (p.1, k) := by rw [← hr, h₁.edge_edge]
  by_cases hrp : r = p₁
  swap
  · rw [H.edge_left p ⟨r, hrp⟩ k j hr, ← hu₁.neg_edge, hr]
    simp [gluedSign]
  subst hrp
  have hpk : u₁ (p.1, k) = -pointSign j := by rw [← hback, hu₁.neg_edge, hp₁]
  rw [hpk, neg_neg]
  obtain ⟨q, i, hq⟩ : ∃ q i, edge₂ (p₂, 1 - j) = (q, i) := ⟨_, _, rfl⟩
  by_cases hqp : q = p₂
  swap
  · rw [H.edge_left_right p ⟨q, hqp⟩ k i j hr hq]
    have : u₂ (q, i) = pointSign j := by
      rw [← hq, hu₂.neg_edge, hp₂, pointSign_one_sub, neg_neg]
    simpa [gluedSign] using this
  -- the loop has no crossing in the second piece and comes back
  subst hqp
  have hα : IsAlphaEnd r (p.1, k) := by
    have := h₁.isAlphaEnd_edge (r, j) (Or.inl rfl)
    rwa [hback] at this
  have hk := (isAlphaEnd_iff p.2 k).1 hα
  have hlow : low₁ p.1 = Sum.inr (if j = 0 ∨ j = 2 then 0 else 1) := by
    have := h₁.alphaLabel_edge _ hα
    rw [hr] at this
    simpa [alphaLabel, p.2] using this.symm
  obtain ⟨z, i', hz⟩ : ∃ z i', edge (e (Sum.inl p), k) = (e z, i') :=
    ⟨e.symm (edge (e (Sum.inl p), k)).1, _, by rw [Equiv.apply_symm_apply]⟩
  have hcol := hc.colour_edge (e (Sum.inl p), k)
  have hcirc := hc.circ_edge (e (Sum.inl p), k)
  have hk' : CodeDarts.endColour (e (Sum.inl p), k) = false := hk
  rw [hz, hk'] at hcol hcirc
  rw [hz]
  rcases z with p' | q'
  · -- it arrives at the other end of the loop
    rw [H.circ_left, H.circ_left, EmbeddingLike.apply_eq_iff_eq, hlow] at hcirc
    have hα' : IsAlphaEnd r (p'.1, i') := (isAlphaEnd_iff p'.2 i').2 hcol
    obtain ⟨x, l, hx⟩ : ∃ x l, edge₁ (p'.1, i') = (x, l) := ⟨_, _, rfl⟩
    have hxb : edge₁ (x, l) = (p'.1, i') := by rw [← hx, h₁.edge_edge]
    have hback' : edge (e (Sum.inl p'), i') = (e (Sum.inl p), k) := by rw [← hz, hc.edge_edge]
    have hxr : x = r := by
      by_contra hne
      rw [H.edge_left p' ⟨x, hne⟩ i' l hx] at hback'
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq] at hback'
      obtain ⟨h3, h4⟩ := hback'
      rw [← h3, ← h4, hxb, Prod.mk.injEq] at hr
      exact p'.2 hr.1
    subst hxr
    have hl : l = j + 2 := by
      have hlab := h₁.alphaLabel_edge _ hα'
      rw [hx] at hlab
      have hlow' : low₁ p'.1 = Sum.inr (if j = 0 ∨ j = 2 then 0 else 1) := by
        rcases h : low₁ p'.1 with y | y <;> rw [h] at hcirc
        · simp at hcirc
        · simpa using hcirc
      simp only [alphaLabel, if_true, p'.2, if_false, hlow', Sum.inr.injEq] at hlab
      refine (by decide : ∀ j l : ZMod 4, ((if l = 0 ∨ l = 2 then 0 else 1 : Fin 2) =
        if j = 0 ∨ j = 2 then 0 else 1) → l ≠ j → l = j + 2) j l hlab fun h => ?_
      rw [h, hback, Prod.mk.injEq] at hxb
      exact hc.edge_ne (e (Sum.inl p), k) (by
        rw [hz, show p' = p from Subtype.ext hxb.1.symm, hxb.2])
    have : u₁ (p'.1, i') = pointSign j := by
      rw [← hxb, hu₁.neg_edge, hp₁, hl, pointSign_add_two, neg_neg]
    simpa [gluedSign] using this
  · -- no crossing of the second piece lies on it
    exfalso
    rw [H.circ_left, H.circ_right, EmbeddingLike.apply_eq_iff_eq, hlow] at hcirc
    have hlow' : low₂ q'.1 = Sum.inr (Fin.rev (if j = 0 ∨ j = 2 then 0 else 1)) := by
      rcases h : low₂ q'.1 with y | y <;> rw [h] at hcirc
      · simp at hcirc
      · simp only [Sum.map_inr, id_eq, Sum.inr.injEq] at hcirc
        rw [← hcirc, Fin.rev_rev]
    refine hl₂ (1 - j) q'.1 q'.2 (congrArg Prod.fst hq) ?_
    simp only [alphaLabel, if_true, hlow']
    exact congrArg Sum.inr ((by decide : ∀ j : ZMod 4,
      Fin.rev (if j = 0 ∨ j = 2 then 0 else 1 : Fin 2) =
        if 1 - j = 0 ∨ 1 - j = 2 then 0 else 1) j)

/-- **The directions of the pieces direct the glued code.** -/
theorem isEndOrientation_gluedSign
    (H : IsGluedCode p₁ edge₁ low₁ up₁ P₁ p₂ edge₂ low₂ up₂ P₂ e a b edge circ P)
    (hc : CodeDarts.IsDartCode edge circ) (h₁ : IsLoopCode p₁ edge₁ low₁ P₁)
    (hl₁ : ∀ j q, q ≠ p₁ → (edge₁ (p₁, j)).1 = p₁ → low₁ q ≠ alphaLabel p₁ low₁ (p₁, j))
    (h₂ : IsLoopCode p₂ edge₂ low₂ P₂)
    (hl₂ : ∀ j q, q ≠ p₂ → (edge₂ (p₂, j)).1 = p₂ → low₂ q ≠ alphaLabel p₂ low₂ (p₂, j))
    (hu₁ : IsEndOrientation edge₁ u₁) (hu₂ : IsEndOrientation edge₂ u₂)
    (hp₁ : ∀ j, u₁ (p₁, j) = pointSign j) (hp₂ : ∀ j, u₂ (p₂, j) = pointSign j) :
    IsEndOrientation edge (gluedSign e u₁ u₂) where
  neg_edge := by
    rintro ⟨x, k⟩
    obtain ⟨p | q, rfl⟩ := e.surjective x
    · rw [gluedSign_edge H hc h₁ hl₂ hu₁ hu₂ hp₁ hp₂]
      simp [gluedSign]
    · have := gluedSign_edge H.symm hc h₂ hl₁ hu₂ hu₁ hp₂ hp₁ q k
      simp only [gluedSign, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.sumComm_apply,
        Sum.swap_inl, Equiv.symm_apply_apply, Sum.elim_inr] at this ⊢
      rw [← this]
      rcases e.symm (edge (e (Sum.inr q), k)).1 with z | z <;> rfl
  neg_opposite x k := by
    obtain ⟨p | q, rfl⟩ := e.surjective x
    · simpa [gluedSign] using hu₁.neg_opposite p.1 k
    · simpa [gluedSign] using hu₂.neg_opposite q.1 k

end glued

end FurtherProofs.GraphManifold
