/-
The operators that orient the connections of an admissible bundle under isomorphisms.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Sections
import Canon.Lemmas.GaugeAnalysis.WebNondegenerateClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PairOperators

/-!
# Orientation operators and isomorphisms

An isomorphism of marked bundles conjugates the operators along a path of connections to those along
the carried path.

## Main definition

* `FurtherProofs.InstantonKnot.Official.conjugateLinear`: the conjugation of paths of pairs.

## Main result

* `FurtherProofs.InstantonKnot.Official.pathOperator_conjugate_of_carries`: the operators.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection InstantonFloer.Admissible
open FarTopology.Excision.FrameHolonomy (isBundleIso_star mul_star_of_isRotation)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

/-- A deformed operator on the image of a vector under a linear map which intertwines the
operators there. -/
private theorem deformed_map {V : Type*} [AddCommGroup V] [Module ℝ V]
    {R J E E' D D' : V → V} {r q s : ℝ} (K : V →ₗ[ℝ] V)
    (hR : IsLinearMap ℝ R) (hJ : ∀ u, J (K u) = K (J u)) (hRJ : ∀ u, R (J u) = J (R u))
    (hRK : ∀ u, R (K u) = K (R u))
    (hD : ∀ u, D u = r • E u - q • J (E (J u)) + s • J u)
    (hD' : ∀ u, D' u = r • E' u - q • J (E' (J u)) + s • J u) {u : V}
    (h : R (E' (K u)) = K (R (E u))) (h' : R (E' (K (J u))) = K (R (E (J u)))) {a a' z : V}
    (ha : R a' = K (R a)) (hz : z = K u) : R (a' + D' z) = K (R (a + D u)) := by
  simp only [hR.map_add, hR.map_sub, hR.map_smul, hRJ, hJ, hD, hD', hRK, hz, h, h', ha, map_add,
    map_sub, map_smul]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {g : BifoldMetric A} {P Q : BifoldBundle A} {τ : FrameZeroForm A}

/-- Conjugation by rotations of the frames, as a linear map of pairs. -/
def conjugatePair (τ : FrameZeroForm A) : FramePair A →ₗ[ℝ] FramePair A where
  toFun u := (fun i x => τ i x * u.1 i x * star (τ i x), fun i x μ => τ i x * u.2 i x μ *
    star (τ i x))
  map_add' u v := by
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
    simp [mul_add, add_mul]
  map_smul' c u := by
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
    simp [mul_smul_end3, smul_mul_end3]

/-- Conjugation by rotations of the frames, as a linear map of paths of pairs. -/
def conjugateLinear (τ : FrameZeroForm A) : FramePairPath A →ₗ[ℝ] FramePairPath A :=
  (conjugatePair τ).compLeft ℝ

/-- Conjugation by the adjoint rotations undoes conjugation. -/
theorem conjugate_star_conjugate (hτ : ∀ i, ∀ x ∈ A.domain i, IsRotation (τ i x))
    {u : FramePairPath A} (hu : u ∈ weightedSections P) :
    conjugate (fun i x => star (τ i x)) (conjugate τ u) = u ∧
      conjugate τ (conjugate (fun i x => star (τ i x)) u) = u := by
  have key (i x) (a : End3) (ha : x ∉ A.domain i → a = 0) :
      star (τ i x) * (τ i x * a * star (τ i x)) * star (star (τ i x)) = a ∧
        τ i x * (star (τ i x) * a * star (star (τ i x))) * star (τ i x) = a := by
    by_cases hx : x ∈ A.domain i
    · have h1 := (hτ i x hx).1
      have h2 := mul_star_of_isRotation (hτ i x hx)
      simp only [star_star, mul_assoc, h1, h2, mul_one, ← mul_assoc (star (τ i x)) (τ i x),
        ← mul_assoc (τ i x) (star (τ i x)), one_mul, and_self]
    · simp [ha hx]
  constructor <;>
  refine funext fun t => Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · exact (key i x _ fun hx => (hu.1 t).1.2.1 i x hx).1
  · exact (key i x _ fun hx => congrFun ((hu.1 t).2.2.1 i x hx) μ).1
  · exact (key i x _ fun hx => (hu.1 t).1.2.1 i x hx).2
  · exact (key i x _ fun hx => congrFun ((hu.1 t).2.2.1 i x hx) μ).2

/-- The complex structure of a field commutes with conjugation. -/
theorem pairI_conjugatePair (ξ : UnitField g) (u : FramePair A) :
    ξ.pairI (conjugatePair τ u) = conjugatePair τ (ξ.pairI u) := by
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · simp only [UnitField.pairI, conjugatePair, LinearMap.coe_mk, AddHom.coe_mk,
      TwistedOrientation.sum_smul_conj, mul_neg_end3, neg_mul_end3]
  · simp only [UnitField.pairI, conjugatePair, LinearMap.coe_mk, AddHom.coe_mk, starTwo, mul_add,
      add_mul, mul_sub, sub_mul, mul_smul_end3, smul_mul_end3, Finset.mul_sum, Finset.sum_mul]

/-- The restriction to the charts commutes with conjugation. -/
theorem restrictPair_conjugatePair (u : FramePair A) :
    restrictPair (conjugatePair τ u) = conjugatePair τ (restrictPair u) := by
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;>
  by_cases hx : x ∈ A.domain i <;> simp [restrictPair, conjugatePair, hx]

/-- The derivative in time of a conjugated section. -/
theorem restrictPair_timeDeriv_conjugate {u : FramePairPath A} (hu : u ∈ weightedSections P)
    (t : ℝ) : restrictPair (timeDeriv (conjugate τ u) t) =
      conjugatePair τ (restrictPair (timeDeriv u t)) := by
  rw [← restrictPair_conjugatePair]
  exact restrictPair_congr fun i x hx =>
    ⟨(((differentiableAt_time (A.isOpen_domain i) (hu.2.1 i).1 hx t).hasDerivAt.const_mul
        _).mul_const _).deriv, funext fun μ => (((differentiableAt_time (A.isOpen_domain i)
          ((hu.2.1 i).2 μ) hx t).hasDerivAt.const_mul _).mul_const _).deriv⟩

variable [IsManifold I ∞ M] [T2Space M] {w : Set M} (π : Perturbation A univ w)
  {L : SpinLift P (univ \ (∅ ∪ w))} {L' : SpinLift Q (univ \ (∅ ∪ w))}

/-- **The operators along a path of connections** are conjugated to those along a carried path. -/
theorem pathOperator_conjugate_of_carries (hA : A.IsOriented) (ξ : UnitField g)
    (hτ : P.IsBundleIso Q τ) (hL : L.IsCompatible L' (univ \ (∅ ∪ w)) τ) {B B' : ℝ → FrameOneForm A}
    (hB : ∀ t, P.IsConnection (B t)) (hB' : ∀ t, Q.IsConnection (B' t))
    (hc : ∀ t, Carries τ (B t) (B' t)) (s : ℝ → ℝ) {u : FramePairPath A}
    (hu : u ∈ weightedSections P) :
    pathOperator ξ π L' B' s (conjugate τ u) = conjugate τ (pathOperator ξ π L B s u) := by
  funext t
  have key {u : FramePair A} (hu : u ∈ pairForms P) :
      restrictPair (extendedHessian g π L' (B' t) (conjugatePair τ u)) =
        conjugatePair τ (restrictPair (extendedHessian g π L (B t) u)) := by
    rw [← restrictPair_conjugatePair]
    exact restrictPair_congr fun i x hx =>
      have h := extendedHessian_conj g π hτ (hc t) (hB t) (hB' t) hL hu.1 hu.2 hx
      ⟨h.1, funext h.2⟩
  exact deformed_map (conjugatePair τ) isLinearMap_restrictPair (pairI_conjugatePair ξ)
    (restrictPair_pairI ξ) restrictPair_conjugatePair (fun _ => rfl) (fun _ => rfl)
    (key (hu.1 t)) (key (pairI_mem_pairForms hA ξ (hu.1 t))) (restrictPair_timeDeriv_conjugate hu t)
    rfl

end FurtherProofs.InstantonKnot.Official
