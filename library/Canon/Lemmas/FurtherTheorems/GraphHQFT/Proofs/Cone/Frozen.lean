/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.NestedSum

/-!
# Functionals that depend on the labels and states at some points

A functional in the sum of a system may depend on the labels and states at some points.  It is then
a sum over their values.

## Main results

* `FurtherTheorems.GraphHQFT.systemSumWith_eq_of_isRimFunctional`: two systems with the same sums for
  given values have the same sums.
-/

open Function Set StateSum DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT
  FieldTheoryResults.RimSystem
open scoped Classical

universe w'

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {W : Type} {k : Type*} [Field k] {J I₀ : Type*}

/-- **A function of the labels and states at some points** is a sum over their values. -/
theorem assignSum_frozenAt_mul {E F : Finset W} {Λ : Finset J} {N : Finset I₀} {χ : W → J}
    {s : W → I₀} (hχ : ∀ p ∈ E, χ p ∈ Λ) (hs : ∀ p ∈ F, s p ∈ N) (b : W → J) (b' : W → I₀)
    {Φ : (W → J) → (W → I₀) → k}
    (hΦ : ∀ ⦃κ τ⦄, EqOn κ χ ↑E → EqOn τ s ↑F → Φ κ τ = Φ χ s) :
    (assignSum (fun _ => Λ) E b fun κ => assignSum (fun _ => N) F b' fun τ =>
      frozenAt E F κ τ χ s * Φ κ τ) = Φ χ s := by
  obtain ⟨χ₀, hχ₀, hb⟩ : ∃ χ₀ : W → J, EqOn χ₀ χ ↑E ∧ ∀ x ∉ E, χ₀ x = b x :=
    ⟨fun x => if x ∈ E then χ x else b x, fun x hx => if_pos hx, fun x hx => if_neg hx⟩
  obtain ⟨s₀, hs₀, hb'⟩ : ∃ s₀ : W → I₀, EqOn s₀ s ↑F ∧ ∀ x ∉ F, s₀ x = b' x :=
    ⟨fun x => if x ∈ F then s x else b' x, fun x hx => if_pos hx, fun x hx => if_neg hx⟩
  rw [← hΦ hχ₀ hs₀, ← assignSum_ite_eq_single (col := fun _ => Λ) (fun κ => Φ κ s₀)
    (fun x hx => (hχ₀ hx).symm ▸ hχ x hx) hb]
  refine assignSum_congr fun κ _ _ => ?_
  rw [← assignSum_ite_eq_single (col := fun _ => N)
    (fun τ => if ∀ x ∈ E, κ x = χ₀ x then Φ κ τ else 0) (fun x hx => (hs₀ hx).symm ▸ hs x hx) hb']
  refine assignSum_congr fun τ _ _ => ?_
  rw [frozenAt, ite_mul, one_mul, zero_mul, ← ite_and]
  refine if_congr (and_comm.trans (and_congr (forall₂_congr fun x hx => ?_)
    (forall₂_congr fun x hx => ?_))) rfl rfl
  · rw [hs₀ hx, eq_comm]
  · rw [hχ₀ hx, eq_comm]

variable [TopologicalSpace W] {B B' : Set W} {G : Type w'} [Group G] {ρ σ : PathDegree W G}
  {T : TetraSystem W B} {U : TetraSystem W B'} (gp gn : TetWeights k J I₀) (col : G → Finset J)
  (st : J → J → J → Finset I₀) (d : J → k) (c : k)

variable (ρ T) in
/-- **The labels and states in the sum of a system** are finitely many. -/
theorem exists_bounds : ∃ (Λ : Finset J) (N : Finset I₀), ∀ (χ : W → J) (s : W → I₀),
    (∀ p ∈ T.edgeCentres, χ p ∈ col (colourDeg ρ T p)) →
      (∀ p ∈ T.faceCentres, s p ∈ stateSet T st χ p) →
        (∀ p ∈ T.edgeCentres, χ p ∈ Λ) ∧ ∀ p ∈ T.faceCentres, s p ∈ N := by
  let Λ := T.edgeCentres.biUnion fun p => col (colourDeg ρ T p)
  refine ⟨Λ, (Λ ×ˢ Λ ×ˢ Λ).biUnion fun p => st p.1 p.2.1 p.2.2, fun χ s hχ hs => ?_⟩
  have hΛ : ∀ p ∈ T.edgeCentres, χ p ∈ Λ := fun p hp => Finset.mem_biUnion.2 ⟨p, hp, hχ p hp⟩
  refine ⟨hΛ, fun p hp => ?_⟩
  have h := hs p hp
  obtain ⟨t, j, rfl⟩ := T.mem_faceCentres.1 hp
  rw [stateSet_faceCentre] at h
  have hE : ∀ a b : Fin 3, a < b → χ (T.edgeCentre t (j.succAbove a) (j.succAbove b)) ∈ Λ :=
    fun a b hab => hΛ _ (T.mem_edgeCentres.2 ⟨t, _, _, Fin.strictMono_succAbove j hab, rfl⟩)
  exact Finset.mem_biUnion.2 ⟨(_, _, _), Finset.mk_mem_product (hE 1 2 (by decide))
    (Finset.mk_mem_product (hE 0 2 (by decide)) (hE 0 1 (by decide))), h⟩

variable [Nonempty J] [Nonempty I₀] {E F : Finset W} {Y : Type*} {y : (W → J) → (W → I₀) → Y}
  (hy : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑E → EqOn s s' ↑F → y χ s = y χ' s')

include hy in
/-- A functional that depends on the labels and states at some points, as a sum over their values.
-/
theorem systemSumWith_eq_assignSum (hE : E ⊆ T.edgeCentres) (hF : F ⊆ T.faceCentres) {Λ : Finset J}
    {N : Finset I₀} (hΛ : ∀ (χ : W → J) (s : W → I₀),
      (∀ p ∈ T.edgeCentres, χ p ∈ col (colourDeg ρ T p)) →
        (∀ p ∈ T.faceCentres, s p ∈ stateSet T st χ p) →
          (∀ p ∈ T.edgeCentres, χ p ∈ Λ) ∧ ∀ p ∈ T.faceCentres, s p ∈ N) (b : W → J) (b' : W → I₀)
    (A : Y → (W → J) → (W → I₀) → k) :
    systemSumWith ρ T gp gn col st d c (fun χ s => A (y χ s) χ s) =
      assignSum (fun _ => Λ) E b fun κ => assignSum (fun _ => N) F b' fun τ =>
        systemSumWith ρ T gp gn col st d c fun χ s => frozenAt E F κ τ χ s * A (y κ τ) χ s := by
  refine (systemSumWith_congr _ _ _ _ _ _ _ _ fun χ s hχ hs => (assignSum_frozenAt_mul
    (fun p hp => (hΛ χ s hχ hs).1 p (hE hp)) (fun p hp => (hΛ χ s hχ hs).2 p (hF hp)) b b'
    (Φ := fun κ τ => A (y κ τ) χ s) fun κ τ hκ hτ => by rw [hy hκ hτ]).symm).trans ?_
  rw [systemSumWith_assignSum]
  exact assignSum_congr fun κ _ _ => systemSumWith_assignSum ..

include hy in
/-- **Two systems with the same sums** for products with functionals of the labels and states on a
set have the same sums for functionals that depend on labels and states there. -/
theorem systemSumWith_eq_of_isRimFunctional {V : Set W} (hE : E ⊆ T.edgeCentres ∩ U.edgeCentres)
    (hF : F ⊆ T.faceCentres ∩ U.faceCentres) (hEV : ↑E ⊆ V) (hFV : ↑F ⊆ V)
    {A A' : Y → (W → J) → (W → I₀) → k}
    (h : ∀ y (Φ : (W → J) → (W → I₀) → k), IsRimFunctional V Φ →
      systemSumWith ρ T gp gn col st d c (fun χ s => Φ χ s * A y χ s) =
        systemSumWith σ U gp gn col st d c fun χ s => Φ χ s * A' y χ s) :
    systemSumWith ρ T gp gn col st d c (fun χ s => A (y χ s) χ s) =
      systemSumWith σ U gp gn col st d c fun χ s => A' (y χ s) χ s := by
  obtain ⟨Λ, N, hΛ⟩ := exists_bounds ρ T col st
  obtain ⟨Λ', N', hΛ'⟩ := exists_bounds σ U col st
  rw [systemSumWith_eq_assignSum gp gn col st d c hy (fun p hp => (Finset.mem_inter.1 (hE hp)).1)
      (fun p hp => (Finset.mem_inter.1 (hF hp)).1) (Λ := Λ ∪ Λ') (N := N ∪ N')
      (fun χ s hχ hs => (hΛ χ s hχ hs).imp (fun h p hp => Finset.mem_union_left _ (h p hp))
        fun h p hp => Finset.mem_union_left _ (h p hp)) (fun _ => Classical.arbitrary J)
      (fun _ => Classical.arbitrary I₀) A,
    systemSumWith_eq_assignSum gp gn col st d c hy (fun p hp => (Finset.mem_inter.1 (hE hp)).2)
      (fun p hp => (Finset.mem_inter.1 (hF hp)).2) (Λ := Λ ∪ Λ') (N := N ∪ N')
      (fun χ s hχ hs => (hΛ' χ s hχ hs).imp (fun h p hp => Finset.mem_union_right _ (h p hp))
        fun h p hp => Finset.mem_union_right _ (h p hp)) (fun _ => Classical.arbitrary J)
      (fun _ => Classical.arbitrary I₀) A']
  exact assignSum_congr fun κ _ _ => assignSum_congr fun τ _ _ => h _ _
    fun χ χ' s s' hχ hs => if_congr (and_congr (forall₂_congr fun x hx => by rw [hχ (hEV hx)])
      (forall₂_congr fun x hx => by rw [hs (hFV hx)])) rfl rfl

end FurtherTheorems.GraphHQFT

end
