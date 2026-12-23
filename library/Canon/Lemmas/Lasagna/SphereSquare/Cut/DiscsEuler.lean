/-
The Euler characteristic of the discs of an end datum.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Cut.Crosses
import Canon.Lemmas.SingularHomology.EulerCover

/-!
# The discs of an end datum

The closed discs about the centres are disjoint, so each of them adds one to the Euler
characteristic of their union.

## Main results

* `Lasagna.SphereSquare.EndData.eulerCharacteristic_discs`: it is the number of discs.
-/

open scoped Manifold ContDiff
open Metric Set Function AlgebraicTopology

noncomputable section

namespace Lasagna.SphereSquare.EndData

variable {k₁ k₂ : ℕ} (D : EndData k₁ k₂)

/-- **The discs have Euler characteristic their number.** -/
theorem eulerCharacteristic_discs {r : ℝ} (hr0 : 0 < r) (hr : r < D.radius⁻¹) :
    eulerCharacteristic (⋃ j, D.discChart j '' closedBall 0 r) = ((k₁ + k₂ : ℕ) : ℤ) := by
  set X := ⋃ j, D.discChart j '' closedBall 0 r
  set P : Fin k₁ ⊕ Fin k₂ → Set X := fun j => Subtype.val ⁻¹' (D.discChart j '' closedBall 0 r)
  have hlt : ∀ {ξ : ℂ}, ξ ∈ closedBall (0 : ℂ) r → ‖ξ‖ < D.radius⁻¹ := fun hξ =>
    (mem_closedBall_zero_iff.1 hξ).trans_lt hr
  have hd : ∀ i j x, x ∈ P i → x ∈ P j → i = j := fun i j x ⟨ξ, hξ, h1⟩ ⟨η, hη, h2⟩ =>
    (D.discChart_inj (hlt hξ) (hlt hη) (h1.trans h2.symm)).1
  have hcov : ⋃ j, P j = univ := eq_univ_of_forall fun x => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 x.2
    exact mem_iUnion.2 ⟨j, hj⟩
  have hclosed : ∀ j, IsClosed (P j) := fun j =>
    ((isCompact_closedBall _ _).image (D.contMDiff_discChart j).continuous).isClosed.preimage
      continuous_subtype_val
  have hopen : ∀ j, IsOpen (P j) := fun j => by
    have hc : (P j)ᶜ = ⋃ i : {i // i ≠ j}, P i := by
      ext x
      simp only [mem_compl_iff, mem_iUnion]
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.ge (mem_univ x))
        exact ⟨⟨i, fun e => hx (e ▸ hi)⟩, hi⟩
      · rintro ⟨⟨i, hij⟩, hi⟩ hj
        exact hij (hd i j x hi hj)
    rw [← isClosed_compl_iff, hc]
    exact isClosed_iUnion_of_finite fun i => hclosed i
  have hball : ContractibleSpace (closedBall (0 : ℂ) r) :=
    (convex_closedBall (0 : ℂ) r).contractibleSpace ⟨0, mem_closedBall_self hr0.le⟩
  have : ∀ j, ContractibleSpace (P j) := fun j => by
    let f : closedBall (0 : ℂ) r → P j := fun ξ =>
      ⟨⟨D.discChart j ξ, mem_iUnion.2 ⟨j, ξ, ξ.2, rfl⟩⟩, ξ, ξ.2, rfl⟩
    have hbij : Bijective f := by
      refine ⟨fun ξ η h => Subtype.ext (D.discChart_inj (hlt ξ.2) (hlt η.2)
        (congrArg (Subtype.val ∘ Subtype.val) h)).2, ?_⟩
      rintro ⟨x, ξ, hξ, he⟩
      exact ⟨⟨ξ, hξ⟩, Subtype.ext (Subtype.ext he)⟩
    have hc : Continuous f :=
      (((D.contMDiff_discChart j).continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
    exact (hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)).symm.contractibleSpace
  rw [eulerCharacteristic_eq_of_contractible_cover P P P hopen hopen hopen hd hd hd
    (by rw [hcov, union_self]) (inter_self _)]
  simp

end Lasagna.SphereSquare.EndData

end
