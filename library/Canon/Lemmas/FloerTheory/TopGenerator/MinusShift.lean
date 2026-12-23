/-
The complex on the levels `i ≤ 0` is that of the flavour `-` moved up by one level.
-/
import Canon.FloerAnalysis.Naturality.TopGenerator

/-!
# `CF^{≤0}` and `CF^-`

Multiplication by `U` moves the levels `i ≤ 0` to the levels `i < 0` and respects the differential.

## Main definitions

* `FloerTheory.TopGenerator.minusShift`: the move `[y, i] ↦ [y, i - 1]` on chains.

## Main results

* `FloerTheory.TopGenerator.minusShift_nonPositiveDifferential`.
* `FloerTheory.TopGenerator.mem_range_nonPositiveDifferential_iff`.
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.TopGenerator

/-- The levels `i ≤ 0` matched with the levels of the flavour `-` by `i ↦ i - 1`. -/
def levelShift (G : Type*) : G × ↥(Iic (0 : ℤ)) ≃ G × ↥Flavour.minus.levels :=
  (Equiv.refl G).prodCongr
    ((Equiv.subRight (1 : ℤ)).subtypeEquiv fun i => by
      change i ≤ 0 ↔ i - 1 < 0
      omega)

/-- The move `[y, i] ↦ [y, i - 1]` of chains. -/
def minusShift (G : Type*) :
    (G × ↥(Iic (0 : ℤ)) →₀ ZMod 2) ≃ₗ[ZMod 2] (G × ↥Flavour.minus.levels →₀ ZMod 2) :=
  Finsupp.domLCongr (levelShift G)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- The differential of `CF^{≤0}` is that of the flavour `-` on the moved chains. -/
theorem minusShift_nonPositiveDifferential
    (v : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ZMod 2) :
    minusShift _ (nonPositiveDifferential a b z J v) =
      levelDifferential (fun x y : ↥(torus a ∩ torus b) =>
        levelCount SymmetricProductSpace.mk a b z J (x : SymmetricProductSpace S d) y)
        Flavour.minus.levels (minusShift _ v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single p r =>
    rw [show minusShift _ (Finsupp.single p r) = Finsupp.single (levelShift _ p) r from
      Finsupp.domLCongr_single _ p r]
    simp only [nonPositiveDifferential, levelDifferential, Finsupp.linearCombination_single,
      map_smul]
    congr 1
    refine ((minusShift _).toAddEquiv.map_finsum _).trans ?_
    rw [← finsum_comp_equiv (levelShift ↥(torus a ∩ torus b))]
    refine finsum_congr fun q => ?_
    refine (Finsupp.domLCongr_single (R := ZMod 2) (levelShift _) q _).trans ?_
    simp [levelShift]

/-- A chain of `CF^{≤0}` is a boundary exactly when its move is one in `CF^-`: so `Θ` gives a
non-zero class of the flavour `-`. -/
theorem mem_range_nonPositiveDifferential_iff
    (v : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ZMod 2) :
    v ∈ LinearMap.range (nonPositiveDifferential a b z J) ↔
      minusShift _ v ∈ LinearMap.range (levelDifferential (fun x y : ↥(torus a ∩ torus b) =>
        levelCount SymmetricProductSpace.mk a b z J (x : SymmetricProductSpace S d) y)
        Flavour.minus.levels) := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, (minusShift_nonPositiveDifferential w).symm⟩
  · rintro ⟨u, hu⟩
    refine ⟨(minusShift _).symm u, (minusShift _).injective ?_⟩
    rwa [minusShift_nonPositiveDifferential, LinearEquiv.apply_symm_apply]

end FloerTheory.TopGenerator
