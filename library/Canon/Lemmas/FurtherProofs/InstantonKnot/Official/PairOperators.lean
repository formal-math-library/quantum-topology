/-
The operators that orient the connections of an admissible bundle are linear.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.ComplexStructure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.EndOperator

/-!
# Operators on paths of pairs

The operators along a path of connections that orient the connections of an admissible bundle are
linear on the sections on which they act.

## Main result

* `FurtherProofs.InstantonKnot.Official.pathOperator_add_smul`.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

section Vectors

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The contraction of a field with a combination of forms. -/
private theorem contraction_add_smul (v : Fin 3 → ℝ) (b b' : Fin 3 → V) (c : ℝ) :
    -∑ μ, v μ • (b μ + c • b' μ) = -∑ μ, v μ • b μ + c • -∑ μ, v μ • b' μ := by
  simp only [Fin.sum_univ_three]
  module

/-- The product of a form with a combination of pairs. -/
private theorem product_add_smul (r : ℝ) (f G : Fin 3 → ℝ) (μ : Fin 3) (a a' : V)
    (b b' : Fin 3 → V) (c : ℝ) :
    f μ • (a + c • a') + r • ∑ d, G d • (f (d + 1) • (b (d + 2) + c • b' (d + 2)) -
        f (d + 2) • (b (d + 1) + c • b' (d + 1))) =
      (f μ • a + r • ∑ d, G d • (f (d + 1) • b (d + 2) - f (d + 2) • b (d + 1))) +
        c • (f μ • a' + r • ∑ d, G d • (f (d + 1) • b' (d + 2) - f (d + 2) • b' (d + 1))) := by
  simp only [Fin.sum_univ_three]
  module

/-- A deformed operator on a combination of two vectors on which the operator is linear. -/
private theorem deformed_add_smul {R J E D : V → V} {r q s : ℝ} (hR : IsLinearMap ℝ R)
    (hJ : ∀ u v (c : ℝ), J (u + c • v) = J u + c • J v) (hRJ : ∀ u, R (J u) = J (R u))
    (hD : ∀ u, D u = r • E u - q • J (E (J u)) + s • J u) {u v : V} {c : ℝ}
    (h : R (E (u + c • v)) = R (E u) + c • R (E v))
    (h' : R (E (J u + c • J v)) = R (E (J u)) + c • R (E (J v))) {a a' w z : V}
    (ha : R w = R a + c • R a') (hz : z = u + c • v) :
    R (w + D z) = R (a + D u) + c • R (a' + D v) := by
  simp only [hR.map_add, hR.map_sub, hR.map_smul, hRJ, hJ, hD, hz, h, h', ha]
  module

/-- A smooth function of a time and a point is differentiable in the time. -/
theorem differentiableAt_time {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set E} (hD : IsOpen D) {f : ℝ × E → F}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ D)) {x : E} (hx : x ∈ D) (t : ℝ) :
    DifferentiableAt ℝ (fun s => f (s, x)) t :=
  ((hf.contDiffAt ((isOpen_univ.prod hD).mem_nhds ⟨mem_univ t, hx⟩)).differentiableAt
    (by simp)).comp t (differentiableAt_id.prodMk (differentiableAt_const x))

/-- The derivative of a combination of two functions. -/
private theorem deriv_add_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f h : ℝ → F}
    {t : ℝ} (hf : DifferentiableAt ℝ f t) (hh : DifferentiableAt ℝ h t) (c : ℝ) :
    deriv (fun s => f s + c • h s) t = deriv f t + c • deriv h t :=
  (hf.hasDerivAt.add (hh.hasDerivAt.const_smul c)).deriv

end Vectors

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {g : BifoldMetric A} {P : BifoldBundle A}

/-- Pairs which agree on the charts have one restriction. -/
theorem restrictPair_congr {u v : FramePair A}
    (h : ∀ i, ∀ x ∈ A.domain i, u.1 i x = v.1 i x ∧ u.2 i x = v.2 i x) :
    restrictPair u = restrictPair v := by
  refine Prod.ext (funext fun i => funext fun x => ?_) (funext fun i => funext fun x => ?_) <;>
  by_cases hx : x ∈ A.domain i
  · exact (if_pos hx).trans ((h i x hx).1.trans (if_pos hx).symm)
  · exact (if_neg hx).trans (if_neg hx).symm
  · exact funext fun μ => (if_pos hx).trans ((congrFun (h i x hx).2 μ).trans (if_pos hx).symm)
  · exact funext fun μ => (if_neg hx).trans (if_neg hx).symm

/-- The complex structure of a field is linear. -/
theorem pairI_add_smul (ξ : UnitField g) (u v : FramePair A) (c : ℝ) :
    ξ.pairI (u + c • v) = ξ.pairI u + c • ξ.pairI v :=
  Prod.ext (funext fun _ => funext fun _ => contraction_add_smul _ _ _ c)
    (funext fun i => funext fun x => funext fun μ =>
      product_add_smul _ (ξ.flat i x) (g.gram i x μ) μ _ _ (u.2 i x) (v.2 i x) c)

/-- The derivative in time of a combination of two sections. -/
theorem restrictPair_timeDeriv_add_smul {u v : FramePairPath A} (hu : u ∈ weightedSections P)
    (hv : v ∈ weightedSections P) (c t : ℝ) : restrictPair (timeDeriv (u + c • v) t) =
      restrictPair (timeDeriv u t) + c • restrictPair (timeDeriv v t) := by
  rw [← isLinearMap_restrictPair.map_smul, ← isLinearMap_restrictPair.map_add]
  exact restrictPair_congr fun i x hx =>
    ⟨deriv_add_smul (differentiableAt_time (A.isOpen_domain i) (hu.2.1 i).1 hx t)
        (differentiableAt_time (A.isOpen_domain i) (hv.2.1 i).1 hx t) c,
      funext fun μ =>
        deriv_add_smul (differentiableAt_time (A.isOpen_domain i) ((hu.2.1 i).2 μ) hx t)
          (differentiableAt_time (A.isOpen_domain i) ((hv.2.1 i).2 μ) hx t) c⟩

variable [IsManifold I ∞ M] [T2Space M] {w : Set M} (π : Perturbation A univ w)
  (L : SpinLift P (univ \ (S ∪ w)))

/-- **The operators along connections are linear** on the sections on which they act. -/
theorem pathOperator_add_smul (hA : A.IsOriented) (ξ : UnitField g) {B : ℝ → FrameOneForm A}
    (hB : ∀ t, P.IsConnection (B t)) (s : ℝ → ℝ) {u v : FramePairPath A}
    (hu : u ∈ weightedSections P) (hv : v ∈ weightedSections P) (c : ℝ) :
    pathOperator ξ π L B s (u + c • v) =
      pathOperator ξ π L B s u + c • pathOperator ξ π L B s v := by
  funext t
  have key {u v : FramePair A} (hu : u ∈ pairForms P) (hv : v ∈ pairForms P) :
      restrictPair (extendedHessian g π L (B t) (u + c • v)) =
        restrictPair (extendedHessian g π L (B t) u) +
          c • restrictPair (extendedHessian g π L (B t) v) := by
    rw [← isLinearMap_restrictPair.map_smul, ← isLinearMap_restrictPair.map_add]
    exact restrictPair_congr fun i x hx => extendedHessian_linear g π L (hB t) hu hv c hx
  exact deformed_add_smul isLinearMap_restrictPair (pairI_add_smul ξ) (restrictPair_pairI ξ)
    (fun _ => rfl) (key (hu.1 t) (hv.1 t))
    (key (pairI_mem_pairForms hA ξ (hu.1 t)) (pairI_mem_pairForms hA ξ (hv.1 t)))
    (restrictPair_timeDeriv_add_smul hu hv c t) rfl

end FurtherProofs.InstantonKnot.Official
