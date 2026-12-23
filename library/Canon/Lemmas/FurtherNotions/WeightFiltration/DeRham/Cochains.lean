/-
Forms, singular cochains and cochains on smooth simplices.
-/
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.Geometry.Manifold.ChainStokesTop
import Canon.Manifold.DeRhamMap

/-!
# Forms and cochains on smooth simplices

The real functions on the smooth simplices of a manifold form a cochain complex.  The smooth forms
map to it by integration and the singular cochains by restriction; both maps commute with the
differentials and with the pull-backs along smooth maps.

## Main definitions

* `FurtherNotions.WeightFiltration.smoothCoboundary I M q`: the coboundary.
* `FurtherNotions.WeightFiltration.restrictCochain I M q`: the values of a singular cochain on smooth
  simplices.
* `FurtherNotions.WeightFiltration.formDeriv I M q`: the exterior derivative of smooth forms.
* `FurtherNotions.WeightFiltration.integralCochain I M q`: the integrals of a smooth form over smooth
  simplices.
* `FurtherNotions.WeightFiltration.pullbackCochain`, `FurtherNotions.WeightFiltration.pullbackForms`: the
  pull-backs along a smooth map.
-/

open Finsupp AlgebraicTopology Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace FurtherNotions.WeightFiltration

/-- A real function on a basis that vanishes on the kernel of a map of free abelian groups factors
through this map. -/
theorem exists_linearCombination_comp_eq {S T : Type*} (d : (T →₀ ℤ) →ₗ[ℤ] (S →₀ ℤ)) (φ : T → ℝ)
    (h : ∀ z, d z = 0 → linearCombination ℤ φ z = 0) :
    ∃ ψ : S → ℝ, ∀ z, linearCombination ℤ ψ (d z) = linearCombination ℤ φ z := by
  obtain ⟨e, he⟩ := exists_linearMap_comp_eq_of_ker_le (Module.Baer.of_divisible ℝ) d
    (linearCombination ℤ φ) fun z hz => h z hz
  refine ⟨fun s => e (single s 1), fun z => ?_⟩
  have h1 : linearCombination ℤ (fun s => e (single s 1)) = e :=
    Finsupp.lhom_ext' fun s => LinearMap.ext_ring (by simp)
  rw [h1, ← he]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type u} [TopologicalSpace N] [ChartedSpace H' N]

/-- The coboundary of the real functions on smooth simplices. -/
def smoothCoboundary (q : ℕ) :
    (SmoothSimplex I M q → ℝ) →ₗ[ℝ] (SmoothSimplex I M (q + 1) → ℝ) where
  toFun φ σ := ∑ i : Fin (q + 2), ((-1) ^ (i : ℕ) : ℤ) • φ (σ.comap i.succAbove)
  map_add' φ ψ := by
    funext σ
    simp [Finset.sum_add_distrib]
  map_smul' c φ := by
    funext σ
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- The values of a singular cochain on the smooth simplices. -/
def restrictCochain (q : ℕ) : singularCochain M ℝ q →ₗ[ℝ] (SmoothSimplex I M q → ℝ) :=
  LinearMap.funLeft ℝ ℝ SmoothSimplex.toSingular

variable {I M} {q : ℕ} {f : M → N}

/-- Restriction to smooth simplices commutes with the coboundaries. -/
theorem smoothCoboundary_restrictCochain (φ : singularCochain M ℝ q) :
    smoothCoboundary I M q (restrictCochain I M q φ) =
      restrictCochain I M (q + 1) (singularCoboundary ℝ M ℝ q φ) := by
  funext σ
  show ∑ i : Fin (q + 2), ((-1) ^ (i : ℕ) : ℤ) • φ (σ.comap i.succAbove).toSingular =
    ∑ i : Fin (q + 2), ((-1) ^ (i : ℕ) : ℤ) •
      φ ((TopCat.toSSet.obj (TopCat.of M)).δ i σ.toSingular)
  simp only [σ.δ_toSingular]

/-- The pull-back of cochains on smooth simplices along a smooth map. -/
def pullbackCochain (hf : ContMDiff I J ∞ f) (q : ℕ) :
    (SmoothSimplex J N q → ℝ) →ₗ[ℝ] (SmoothSimplex I M q → ℝ) :=
  LinearMap.funLeft ℝ ℝ (SmoothSimplex.map hf)

/-- The pull-back of cochains on smooth simplices commutes with the coboundaries. -/
theorem smoothCoboundary_pullbackCochain (hf : ContMDiff I J ∞ f) (φ : SmoothSimplex J N q → ℝ) :
    smoothCoboundary I M q (pullbackCochain hf q φ) =
      pullbackCochain hf (q + 1) (smoothCoboundary J N q φ) :=
  rfl

/-- Restriction to smooth simplices commutes with pull-backs. -/
theorem restrictCochain_singularCochainMap (hf : ContMDiff I J ∞ f) (φ : singularCochain N ℝ q) :
    restrictCochain I M q (singularCochainMap ℝ ℝ q ⟨f, hf.continuous⟩ φ) =
      pullbackCochain hf q (restrictCochain J N q φ) :=
  rfl

variable (I M) [IsManifold I ∞ M] [IsManifold J ∞ N]

/-- The exterior derivative on the smooth forms of degree `q`. -/
def formDeriv (q : ℕ) : smoothForms I M q →ₗ[ℝ] smoothForms I M (q + 1) :=
  (extDerivLinear I M q).codRestrict _ fun η => η.2.extDeriv

/-- The integrals of a smooth form over the smooth simplices. -/
def integralCochain (q : ℕ) : smoothForms I M q →ₗ[ℝ] (SmoothSimplex I M q → ℝ) where
  toFun η σ := σ.integral I η.1
  map_add' η θ := funext fun σ => σ.integral_add η.2 θ.2
  map_smul' _ _ := funext fun _ => MeasureTheory.integral_const_mul _ _

variable {I M}

/-- The coboundary is dual to the boundary of smooth chains. -/
theorem linearCombination_smoothCoboundary (φ : SmoothSimplex I M q → ℝ)
    (c : SmoothSimplex I M (q + 1) →₀ ℤ) :
    linearCombination ℤ (smoothCoboundary I M q φ) c =
      linearCombination ℤ φ (chainBoundary q c) := by
  suffices h : linearCombination ℤ (smoothCoboundary I M q φ) =
      linearCombination ℤ φ ∘ₗ chainBoundary q from LinearMap.congr_fun h c
  refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, chainBoundary_single, map_sum, map_smul,
    linearCombination_single, one_smul]
  rfl

/-- The coboundary of a coboundary vanishes. -/
theorem smoothCoboundary_smoothCoboundary (φ : SmoothSimplex I M q → ℝ) :
    smoothCoboundary I M (q + 1) (smoothCoboundary I M q φ) = 0 := by
  funext σ
  have h := linearCombination_smoothCoboundary (smoothCoboundary I M q φ) (single σ 1)
  rwa [linearCombination_single, one_smul, linearCombination_smoothCoboundary,
    chainBoundary_chainBoundary, map_zero] at h

/-- The integral of a form over a chain, from its integrals over simplices. -/
theorem linearCombination_integralCochain (η : smoothForms I M q) (c : SmoothSimplex I M q →₀ ℤ) :
    linearCombination ℤ (integralCochain I M q η) c = chainIntegral I η.1 c :=
  rfl

/-- **Stokes' formula** on smooth simplices. -/
theorem smoothCoboundary_integralCochain (η : smoothForms I M q) :
    smoothCoboundary I M q (integralCochain I M q η) =
      integralCochain I M (q + 1) (formDeriv I M q η) := by
  funext σ
  have h := linearCombination_smoothCoboundary (integralCochain I M q η) (single σ 1)
  rw [linearCombination_single, one_smul, linearCombination_integralCochain,
    ← chainIntegral_extDeriv η.2, chainIntegral_single, Int.cast_one, one_mul] at h
  exact h

/-- The pull-back of smooth forms along a smooth map. -/
def pullbackForms (hf : ContMDiff I J ∞ f) (q : ℕ) :
    smoothForms J N q →ₗ[ℝ] smoothForms I M q where
  toFun η := ⟨pullback I J f η.1, η.2.pullback hf⟩
  map_add' η θ := Subtype.ext (pullback_add f η.1 θ.1)
  map_smul' c η := Subtype.ext (pullback_smul f c η.1)

/-- The pull-back of forms commutes with the exterior derivative. -/
theorem formDeriv_pullbackForms (hf : ContMDiff I J ∞ f) (η : smoothForms J N q) :
    formDeriv I M q (pullbackForms hf q η) = pullbackForms hf (q + 1) (formDeriv J N q η) :=
  Subtype.ext (extDeriv_pullback η.2 hf)

/-- Integration commutes with pull-backs. -/
theorem integralCochain_pullbackForms (hf : ContMDiff I J ∞ f) (η : smoothForms J N q) :
    integralCochain I M q (pullbackForms hf q η) =
      pullbackCochain hf q (integralCochain J N q η) :=
  funext fun σ => (σ.integral_map hf η.1).symm

end FurtherNotions.WeightFiltration
