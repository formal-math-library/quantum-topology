/-
Almost complex structures on a disjoint union, and the two conditions of a product structure.
-/
import Canon.TopologicalTheories.Excision.StandardCobordism
import Canon.Lemmas.GaugeAnalysis.ExcisionDataExample.SumAtlas
import Canon.Lemmas.GaugeAnalysis.UnionAtlas
import Canon.Lemmas.Manifold.SumCollar

/-!
# Product structures on a disjoint union

Almost complex structures of four-dimensional bifolds add over a disjoint union.  Let a first piece be the union of a first piece in each part and let the neck lie in the
first part.  Then the structure of the union continues the field of the union along the lines
exactly when each part does, and it is a product near the core exactly when the first part is.

## Main definitions

* `GaugeAnalysis.ExcisionProductTop.unionComplexField`: the structure of the union.

## Main results

* `GaugeAnalysis.ExcisionProductTop.isCarriedAlong_union`, `isNearCore_union`: part by part.
-/

noncomputable section

namespace GaugeAnalysis.ExcisionProductTop

open scoped Manifold ContDiff Topology
open Set InstantonWeb InstantonWeb.FlatModel FarTopology.Excision
open FarTopology.Excision.TorusExcision.StandardCobordism.IsProductField
open GaugeAnalysis.ExcisionDataExample (sumAtlas sumMetric sumField)

variable {W W' : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [TopologicalSpace W'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W'] {S : Set W} {S' : Set W'}
  {A : BifoldAtlas 4 (𝓡 4) W S} {B : BifoldAtlas 4 (𝓡 4) W' S'} {T : Set (W ⊕ W')}
  {hl : ∀ p, Sum.inl p ∈ T ↔ p ∈ S} {hr : ∀ p, Sum.inr p ∈ T ↔ p ∈ S'}

variable (hl hr) in
/-- Almost complex structures of the parts give one of the union. -/
def unionComplexField {g : BifoldMetric A} {g' : BifoldMetric B} (J : ComplexField g)
    (J' : ComplexField g') : ComplexField (unionMetric hl hr g g') where
  toFun := Sum.elim J.toFun J'.toFun
  contDiffOn_toFun := Sum.rec J.contDiffOn_toFun J'.contDiffOn_toFun
  square := Sum.rec J.square J'.square
  orthogonal := Sum.rec J.orthogonal J'.orthogonal
  positive := Sum.rec J.positive J'.positive
  comm_lift := by
    rintro (i | i) (j | j) U ψ h r hx
    · exact J.comm_lift i j U ψ (isLift_left h) r hx
    · exact absurd (h.2.2.2.2 r hx) Sum.inr_ne_inl
    · exact absurd (h.2.2.2.2 r hx) Sum.inl_ne_inr
    · exact J'.comm_lift i j U ψ (isLift_right h) r hx

section Lines

variable {N N' : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] {body : ℝ × N → W}
  {body' : ℝ × N' → W'}

/-- The inclusion of a product in the product with a union has the identity as differential. -/
theorem mfderiv_prodMap_inl (t : ℝ) (a : N) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (Prod.map id (Sum.inl : N → N ⊕ N')) (t, a) =
      ContinuousLinearMap.id ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) := by
  rw [mfderiv_prodMap mdifferentiableAt_id ((ContMDiff.inl (n := ∞) a).mdifferentiableAt (by simp)),
    mfderiv_id, ← Function.comp_id (Sum.inl : N → N ⊕ N'), Manifold.mfderiv_inl_comp, mfderiv_id]
  exact ContinuousLinearMap.ext fun _ => rfl

/-- The inclusion of a product in the product with a union has the identity as differential. -/
theorem mfderiv_prodMap_inr (t : ℝ) (a : N') :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (Prod.map id (Sum.inr : N' → N ⊕ N')) (t, a) =
      ContinuousLinearMap.id ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) := by
  rw [mfderiv_prodMap mdifferentiableAt_id ((ContMDiff.inr (n := ∞) a).mdifferentiableAt (by simp)),
    mfderiv_id, ← Function.comp_id (Sum.inr : N' → N ⊕ N'), Manifold.mfderiv_inr_comp, mfderiv_id]
  exact ContinuousLinearMap.ext fun _ => rfl

/-- The differential of a union of two first pieces is that of its first part. -/
theorem mfderiv_sumCollar_inl {t : ℝ} {a : N}
    (h : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ body (t, a))
    (v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (Manifold.sumCollar body body') (t, Sum.inl a) v =
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) body (t, a) v := by
  have hc := mfderiv_comp (t, a)
    ((Manifold.isLocalDiffeomorphAt_sumCollar_inl (g := body') h).mdifferentiableAt (by simp))
    ((contMDiff_id.prodMap (ContMDiff.inl (M' := N'))).contMDiffAt.mdifferentiableAt
      (n := ∞) (x := (t, a)) (by simp))
  rw [Manifold.sumCollar_comp_prodMap_id_inl, Manifold.mfderiv_inl_comp, mfderiv_prodMap_inl] at hc
  exact (DFunLike.congr_fun hc v).symm

/-- The differential of a union of two first pieces is that of its second part. -/
theorem mfderiv_sumCollar_inr {t : ℝ} {a : N'}
    (h : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ body' (t, a))
    (v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (Manifold.sumCollar body body') (t, Sum.inr a) v =
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) body' (t, a) v := by
  have hc := mfderiv_comp (t, a)
    ((Manifold.isLocalDiffeomorphAt_sumCollar_inr (f := body) h).mdifferentiableAt (by simp))
    ((contMDiff_id.prodMap (ContMDiff.inr (M := N))).contMDiffAt.mdifferentiableAt
      (n := ∞) (x := (t, a)) (by simp))
  rw [Manifold.sumCollar_comp_prodMap_id_inr, Manifold.mfderiv_inr_comp, mfderiv_prodMap_inr] at hc
  exact (DFunLike.congr_fun hc v).symm

variable {g : BifoldMetric A} {g' : BifoldMetric B} {A₃ : BifoldAtlas 3 (𝓡 3) N (∅ : Set N)}
  {B₃ : BifoldAtlas 3 (𝓡 3) N' (∅ : Set N')} {g₃ : BifoldMetric A₃} {g₃' : BifoldMetric B₃}

/-- **The structure of a union continues the field of the union along the lines exactly when each
part does.** -/
theorem isCarriedAlong_union {R : Set (N ⊕ N')} {R₀ : Set N} (hR : ∀ a, Sum.inl a ∈ R ↔ a ∈ R₀)
    (hR' : ∀ a, Sum.inr a ∉ R)
    (hb : ∀ t, ∀ a ∉ R₀, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ body (t, a))
    (hb' : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ body') (J : ComplexField g)
    (J' : ComplexField g') (ξ : OrbifoldField g₃) (η : OrbifoldField g₃') :
    IsCarriedAlong (Manifold.sumCollar body body') R (unionComplexField hl hr J J')
        (sumField ξ η) ↔
      IsCarriedAlong body R₀ J ξ ∧ IsCarriedAlong body' ∅ J' η := by
  constructor
  · refine fun H => ⟨fun i z hz j x hx t hT _ e v hv => ?_, fun i z hz j x hx t _ _ e v hv => ?_⟩
    · have h := H (Sum.inl i) z hz (Sum.inl j) x hx t (fun h => hT ((hR _).1 h)) (notMem_empty _)
        (congrArg Sum.inl e) v
      simp only [unionAtlas, unionComplexField, Sum.elim_inl, Function.comp_apply,
        Manifold.mfderiv_inl_comp] at h
      erw [mfderiv_sumCollar_inl (hb t _ hT), mfderiv_sumCollar_inl (hb t _ hT)] at h
      exact h hv
    · have h := H (Sum.inr i) z hz (Sum.inr j) x hx t (hR' _) (notMem_empty _)
        (congrArg Sum.inr e) v
      simp only [unionAtlas, unionComplexField, Sum.elim_inr, Function.comp_apply,
        Manifold.mfderiv_inr_comp] at h
      erw [mfderiv_sumCollar_inr (hb' _), mfderiv_sumCollar_inr (hb' _)] at h
      exact h hv
  · rintro ⟨H, H'⟩ (i | i) z hz (j | j) x hx t hT - e v hv
    · have hT' : A₃.chart j x ∉ R₀ := fun h => hT ((hR _).2 h)
      have h := H i z hz j x hx t hT' (notMem_empty _) (Sum.inl_injective e) v
      simp only [unionAtlas, unionComplexField, Sum.elim_inl, Function.comp_apply,
        Manifold.mfderiv_inl_comp] at hv ⊢
      erw [mfderiv_sumCollar_inl (hb t _ hT')] at hv ⊢
      exact h hv
    · exact absurd e Sum.inl_ne_inr
    · exact absurd e Sum.inr_ne_inl
    · have h := H' i z hz j x hx t (notMem_empty _) (notMem_empty _) (Sum.inr_injective e) v
      simp only [unionAtlas, unionComplexField, Sum.elim_inr, Function.comp_apply,
        Manifold.mfderiv_inr_comp] at hv ⊢
      erw [mfderiv_sumCollar_inr (hb' _)] at hv ⊢
      exact h hv

end Lines

/-- **For a neck in the first part the structure of a union is a product near the core exactly
when its first part is.** -/
theorem isNearCore_union {g : BifoldMetric A} {g' : BifoldMetric B}
    (neck : (Circle × Circle) × ℂ → W) (J : ComplexField g) (J' : ComplexField g') :
    IsNearCore (Sum.inl ∘ neck) (unionComplexField hl hr J J') ↔ IsNearCore neck J := by
  constructor
  · rintro ⟨ε, hε, t, k, hk, H⟩
    refine ⟨ε, hε, t, k, hk, fun i z hz θ u hu e v => ?_⟩
    have h := H (Sum.inl i) z hz θ u hu (congrArg Sum.inl e) v
    simp only [unionAtlas, unionComplexField, Sum.elim_inl, Manifold.mfderiv_inl_comp] at h
    exact h
  · rintro ⟨ε, hε, t, k, hk, H⟩
    refine ⟨ε, hε, t, k, hk, ?_⟩
    rintro (i | i) z hz θ u hu e v
    · simp only [unionAtlas, unionComplexField, Sum.elim_inl, Manifold.mfderiv_inl_comp]
      exact H i z hz θ u hu (Sum.inl_injective e) v
    · exact absurd e Sum.inr_ne_inl

end GaugeAnalysis.ExcisionProductTop

end
