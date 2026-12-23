/-
Lagrangian immersions in six dimensions are the immersions on which the form vanishes.
-/
import Canon.Lemmas.Geometry.Conifold.LagrangianSubspace

/-!
# Lagrangian immersions in six-dimensional symplectic spaces

When the tangent spaces are six-dimensional subspaces on which the form is nondegenerate, an
immersion of `ℝ × ℂ` is Lagrangian exactly when it is tangent to them and the form pulls back to
zero.

## Main results

* `ConifoldTransition.isLagrangianImmersion_iff_pullback_eq_zero`: the criterion in six
  dimensions.
* `ConifoldTransition.isLagrangianImmersion_cotangentSphere_iff`,
  `ConifoldTransition.isLagrangianImmersion_resolvedConifold_iff`: the criterion in `T^*S³` and in
  the resolved conifold.
* `ConifoldTransition.IsLagrangianImmersion.fderiv_mem`: a Lagrangian immersion is tangent to the
  ambient manifold.
-/

open scoped ContDiff
open Module

noncomputable section

namespace ConifoldTransition

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {T : V → Set V}
  {η : V → V [⋀^Fin 2]→L[ℝ] ℝ} {i : ℝ × ℂ → V}

/-- A Lagrangian immersion is tangent to the ambient manifold. -/
theorem IsLagrangianImmersion.fderiv_mem (h : IsLagrangianImmersion T η i) (x u : ℝ × ℂ) :
    fderiv ℝ i x u ∈ T (i x) :=
  (((h.2 x).2 _).2 ⟨u, rfl⟩).1

/-- In six-dimensional tangent spaces with a nondegenerate form, a Lagrangian immersion is an
immersion tangent to the manifold to which the form pulls back as zero. -/
theorem isLagrangianImmersion_iff_pullback_eq_zero [FiniteDimensional ℝ V]
    (S : ℝ × ℂ → Submodule ℝ V) (hT : ∀ x, T (i x) = S x) (hdim : ∀ x, finrank ℝ (S x) = 6)
    (hnd : ∀ x, ∀ v ∈ S x, (∀ w ∈ S x, η (i x) ![v, w] = 0) → v = 0) :
    IsLagrangianImmersion T η i ↔
      ContDiff ℝ ∞ i ∧ ∀ x, Function.Injective (fderiv ℝ i x) ∧
        (∀ u, fderiv ℝ i x u ∈ T (i x)) ∧
        ∀ u v, η (i x) ![fderiv ℝ i x u, fderiv ℝ i x v] = 0 := by
  refine ⟨fun h => ⟨h.1, fun x => ⟨(h.2 x).1, h.fderiv_mem x, h.isotropic x⟩⟩, fun h =>
    ⟨h.1, fun x => ⟨(h.2 x).1, fun w => ⟨fun hw => ?_, ?_⟩⟩⟩⟩
  · have hL : ∀ u, fderiv ℝ i x u ∈ S x := fun u => by simpa [hT] using (h.2 x).2.1 u
    refine mem_range_of_isotropic (S := S x) (by rw [hdim]; norm_num) (hnd x) (h.2 x).1 hL
      (h.2 x).2.2 ?_ hw.2
    simpa [hT] using hw.1
  · rintro ⟨v, rfl⟩
    exact ⟨(h.2 x).2.1 v, fun u => (h.2 x).2.2 u v⟩

/-- A smooth map into `T^*S³` is a Lagrangian immersion when it is an immersion pulling `ω₀` back
to zero. -/
theorem isLagrangianImmersion_cotangentSphere_iff
    {i : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hc : ContDiff ℝ ∞ i)
    (hm : ∀ x, i x ∈ cotangentSphere) :
    IsLagrangianImmersion cotangentSphereTangent canonicalForm i ↔
      ∀ x, Function.Injective (fderiv ℝ i x) ∧
        ∀ u v, canonicalForm (i x) ![fderiv ℝ i x u, fderiv ℝ i x v] = 0 :=
  ⟨fun h x => ⟨(h.2 x).1, h.isotropic x⟩, fun h =>
    isLagrangianImmersion_cotangentSphere hc hm (fun x => (h x).1) fun x => (h x).2⟩

/-- A smooth map into the resolved conifold is a Lagrangian immersion for a Kähler form when it is
an immersion pulling the form back to zero. -/
theorem isLagrangianImmersion_resolvedConifold_iff
    {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : IsKahlerForm η) {i : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hc : ContDiff ℝ ∞ i)
    (hm : ∀ x, i x ∈ resolvedConifold) :
    IsLagrangianImmersion resolvedConifoldTangent η i ↔
      ∀ x, Function.Injective (fderiv ℝ i x) ∧
        ∀ u v, η (i x) ![fderiv ℝ i x u, fderiv ℝ i x v] = 0 :=
  ⟨fun h x => ⟨(h.2 x).1, h.isotropic x⟩, fun h =>
    isLagrangianImmersion_resolvedConifold hη hc hm (fun x => (h x).1) fun x => (h x).2⟩

end ConifoldTransition
