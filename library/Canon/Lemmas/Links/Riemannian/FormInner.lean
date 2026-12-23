/-
The pointwise inner product of differential forms on a Riemannian manifold.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.HodgeStarOrthonormal
import Canon.Lemmas.Riemannian.OrthonormalFields
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-!
# Contractions of two forms over orthonormal bases

* `Published.Links.sum_inner_comp_eq`: the sum of the products of the values of two alternating
  forms on the tuples of an orthonormal basis does not depend on the basis.
* `Published.Links.continuousAt_form_apply`: a smooth form on continuous vector fields is a
  continuous function.
* `Published.Links.continuous_sum_inner_comp`: on a Riemannian manifold this sum is, for two smooth
  forms, a continuous function.
-/

open Bundle Module Set
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace Published.Links

section Basis

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}

/-- The contraction of two forms, split into the real and the imaginary part of the first. -/
theorem sum_inner_comp_eq_sub {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ W)
    (α β : W [⋀^Fin k]→L[ℝ] 𝕜) :
    ∑ f : Fin k → ι, ⟪α (e ∘ f), β (e ∘ f)⟫_𝕜 =
      ∑ f : Fin k → ι, RCLike.re (α (e ∘ f)) • β (e ∘ f) -
        RCLike.I * ∑ f : Fin k → ι, RCLike.im (α (e ∘ f)) • β (e ∘ f) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [RCLike.inner_apply, RCLike.conj_eq_re_sub_im, RCLike.real_smul_eq_coe_mul,
    RCLike.real_smul_eq_coe_mul]
  ring

/-- The contraction of two forms over an orthonormal basis does not depend on the basis. -/
theorem sum_inner_comp_eq {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : OrthonormalBasis ι ℝ W)
    (e' : OrthonormalBasis ι' ℝ W) (α β : W [⋀^Fin k]→L[ℝ] 𝕜) :
    ∑ f : Fin k → ι, ⟪α (e ∘ f), β (e ∘ f)⟫_𝕜 =
      ∑ f : Fin k → ι', ⟪α (e' ∘ f), β (e' ∘ f)⟫_𝕜 := by
  rw [sum_inner_comp_eq_sub e, sum_inner_comp_eq_sub e']
  congr 1
  · exact e.sum_smul_comp_eq e' ((RCLike.reCLM.toLinearMap).compMultilinearMap
      α.toAlternatingMap.toMultilinearMap) β.toAlternatingMap.toMultilinearMap
  · exact congrArg _ (e.sum_smul_comp_eq e' ((RCLike.imCLM.toLinearMap).compMultilinearMap
      α.toAlternatingMap.toMultilinearMap) β.toAlternatingMap.toMultilinearMap)

end Basis

section Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- A smooth form on vector fields continuous at a point is continuous there. -/
theorem continuousAt_form_apply {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (hη : Manifold.IsSmoothForm I η) {X : Fin k → (y : M) → TangentSpace I y} {x : M}
    (hX : ∀ i, ContinuousAt (fun y => (⟨y, X i y⟩ : TangentBundle I M)) x) :
    ContinuousAt (fun y => η y fun i => X i y) x := by
  have hF : ContinuousAt (fun y => Manifold.formInChartB I x η (extChartAt I x y)) x :=
    ((hη x).continuousOn.continuousAt ((isOpen_extChartAt_target x).mem_nhds
      (mem_extChartAt_target x))).comp (continuousAt_extChartAt x)
  have hc : ∀ i, ContinuousAt (fun y => tangentCoordChange I y x y (X i y)) x := fun i =>
    ((FiberBundle.continuousAt_totalSpace E (fun y => (⟨y, X i y⟩ : TangentBundle I M))).1
      (hX i)).2
  refine (hF.eval (continuousAt_pi.2 hc)).congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
  have key : ∀ w : E, tangentCoordChange I x y y (tangentCoordChange I y x y w) = w := fun w => by
    rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy⟩, mem_extChartAt_source y⟩,
      tangentCoordChange_self (mem_extChartAt_source y)]
  rw [Manifold.formInChart_apply, (extChartAt I x).left_inv hy]
  exact congrArg (η y) (funext fun i => key (X i y))

end Fields

section Metric

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The contraction of two smooth forms over orthonormal bases of the tangent spaces, any choice
at each point, is a continuous function. -/
theorem continuous_sum_inner_comp {α β : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] 𝕜}
    (hα : Manifold.IsSmoothForm (𝓡 n) α) (hβ : Manifold.IsSmoothForm (𝓡 n) β)
    {ι : M → Type*} [∀ x, Fintype (ι x)] (b : ∀ x, ι x → TangentSpace (𝓡 n) x)
    (hb : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x, ∃ e : OrthonormalBasis (ι x) ℝ (TangentSpace (𝓡 n) x), ⇑e = b x) :
    Continuous fun x => ∑ f : Fin k → ι x, ⟪α x (b x ∘ f), β x (b x ∘ f)⟫_𝕜 := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨O, e, hO, hx, hs, he⟩ := Riemannian.exists_orthonormal_fields g x
  have hX : ∀ a, ContinuousAt (fun y => (⟨y, e a y⟩ : TangentBundle (𝓡 n) M)) x := fun a =>
    (hs a).continuousOn.continuousAt (hO.mem_nhds hx)
  have hc : ContinuousAt (fun y => ∑ f : Fin k → Fin n,
      ⟪α y fun i => e (f i) y, β y fun i => e (f i) y⟫_𝕜) x :=
    tendsto_finsetSum _ fun f _ => (continuousAt_form_apply hα fun i => hX (f i)).inner
      (continuousAt_form_apply hβ fun i => hX (f i))
  refine hc.congr ?_
  filter_upwards [hO.mem_nhds hx] with y hy
  have hfin : FiniteDimensional ℝ (TangentSpace (𝓡 n) y) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have hn : finrank ℝ (TangentSpace (𝓡 n) y) = n := finrank_euclideanSpace_fin
  have h : Orthonormal ℝ fun a => e a y := orthonormal_iff_ite.2 (he y hy)
  obtain ⟨c, hc⟩ := hb y
  have := sum_inner_comp_eq c (OrthonormalBasis.mk h
    (le_of_eq (h.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hn])).symm))
    (α y) (β y)
  rw [hc, OrthonormalBasis.coe_mk] at this
  exact this.symm

end Metric

end Published.Links
