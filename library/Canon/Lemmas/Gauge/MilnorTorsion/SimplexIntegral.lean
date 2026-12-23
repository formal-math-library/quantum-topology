/-
Integrals of forms over the simplices of a triangulation of class `C¹`.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Sections
import Canon.Lemmas.Manifold.DeRhamPeriods.Triangulation

/-!
# Integrals over the simplices of a triangulation

The integral of a form over a simplex of a triangulation of class `C¹`, taken in the order of its
vertices, depends only on the form at the points of the open simplex.  For forms which are smooth
near the closed simplex it is linear and Stokes' formula holds.

## Main definitions and results

* `Manifold.DeRhamPeriods.simplexIntegral I s η`: the integral.
* `Manifold.DeRhamPeriods.simplexIntegral_extDeriv`: Stokes' formula.
* `Manifold.DeRhamPeriods.simplexIntegral_sum_smul`: linearity.
-/

open Set MeasureTheory AbstractSimplicialComplex Gauge.IsReidemeisterTorsion
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Manifold.DeRhamPeriods

open LocalCohomology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {T : TriangulationB M} {q : ℕ}

variable (I) in
/-- The integral of a form over a simplex of a triangulation, in the order of its vertices, with
derivatives within the affine simplex. -/
def simplexIntegral (s : T.Simplex q) (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) : ℝ :=
  ∫ x in affineSimplex q, η (readAffine s.toSingular x) fun j =>
    mfderivWithin 𝓘(ℝ, Fin q → ℝ) I (readAffine s.toSingular) (affineSimplex q) x
      (Pi.single j (1 : ℝ))

omit [ChartedSpace H M] in
/-- A point of a closed simplex lies in the open star of a vertex only if the simplex has this
vertex. -/
theorem notMem_openStar_of_mem_range (s : T.Simplex q) {x : M} (hx : x ∈ range s.toSingular)
    {v : Fin T.numVertices} (hv : v ∉ s.1) : x ∉ openStarB T {v} := by
  obtain ⟨t, rfl⟩ := hx
  rintro ⟨y, hy, hxy⟩
  refine hy v (Finset.mem_singleton_self v) ?_
  rw [T.toHomeomorph.injective hxy]
  exact (map_mem_closedFace _ (Finset.orderEmbOfFin_mem _ _) t).2 v hv

omit [ChartedSpace H M] in
/-- The points of the open affine simplex go to the open simplex, which lies in the open star. -/
theorem readAffine_mem_openStar (s : T.Simplex q) {x : Fin q → ℝ} (hx : x ∈ openAffineSimplex q) :
    readAffine s.toSingular x ∈ openStarB T s.1 := by
  rw [readAffine_of_mem _ (openAffineSimplex_subset q hx)]
  refine ⟨_, fun v hv => ?_, rfl⟩
  obtain ⟨i, rfl⟩ : v ∈ range s.vertex := by
    rw [TriangulationB.Simplex.vertex, Finset.range_orderEmbOfFin]
    exact hv
  change (stdSimplex.map s.vertex _ : Fin T.numVertices → ℝ) (s.vertex i) ≠ 0
  have h : (Finset.univ.filter fun j => s.vertex j = s.vertex i) = {i} := by
    ext j
    simp [s.vertex.injective.eq_iff]
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, h, Finset.sum_singleton]
  exact (hx i).ne'

omit [ChartedSpace H M] in
theorem readAffine_mem_range (s : T.Simplex q) (x : Fin q → ℝ) :
    readAffine s.toSingular x ∈ range s.toSingular := by
  unfold readAffine
  split_ifs <;> exact mem_range_self _

/-- The integral depends only on the form at the points of the open simplex. -/
theorem simplexIntegral_congr (s : T.Simplex q)
    {η η' : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (h : ∀ x ∈ range s.toSingular, x ∈ openStarB T s.1 → η x = η' x) :
    simplexIntegral I s η = simplexIntegral I s η' := by
  unfold simplexIntegral
  rw [setIntegral_congr_set (openAffineSimplex_ae_eq q),
    setIntegral_congr_set (openAffineSimplex_ae_eq q)]
  refine setIntegral_congr_fun (isOpen_openAffineSimplex q).measurableSet fun x hx => ?_
  simp only [h _ (readAffine_mem_range s x) (readAffine_mem_openStar s hx)]

omit [ChartedSpace H M] in
/-- The faces of a closed simplex lie in it. -/
theorem range_toSingular_face_subset (s : T.Simplex (q + 1)) (i : Fin (q + 2)) :
    range (s.face i).toSingular ⊆ range s.toSingular := by
  rw [← toSingular_comp_face, ContinuousMap.coe_comp]
  exact range_comp_subset_range _ _

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

/-- **Stokes' formula** on a simplex of a triangulation of class `C¹`, for a form which is smooth
near the closed simplex. -/
theorem simplexIntegral_extDeriv (hT : T.IsOfClass I 1) (s : T.Simplex (q + 1)) {U : Set M}
    (hU : IsOpen U) (hs : range s.toSingular ⊆ U) {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : ∀ x ∈ U, ContDiffWithinAt ℝ ∞ (formInChartB I x η) (range I) (extChartAt I x x)) :
    simplexIntegral I s (extDeriv I η) =
      ∑ i : Fin (q + 2), (-1 : ℝ) ^ (i : ℕ) * simplexIntegral I (s.face i) η := by
  obtain ⟨θ, hθ, h⟩ := exists_isSmoothForm_eventuallyEq (P := fun _ _ => ⊤) hU
    (isCompact_range s.toSingular.continuous) hs fun x hx => ⟨hη x hx, Submodule.mem_top⟩
  rw [simplexIntegral_congr s fun x hx _ => (extDeriv_congr_of_eventuallyEq (h x hx)).symm]
  refine (integral_extDeriv_eq_sum_face hT hθ s (fun x hx => readAffine_of_mem _ hx)
    fun t x hx => readAffine_of_mem _ hx).trans (Finset.sum_congr rfl fun i _ => ?_)
  congr 1
  exact simplexIntegral_congr (s.face i) fun x hx _ =>
    (h x (range_toSingular_face_subset s i hx)).self_of_nhds

/-- The integrand of a form which is smooth near the closed simplex is integrable. -/
theorem integrableOn_integrand (hT : T.IsOfClass I 1) (s : T.Simplex q) {U : Set M}
    (hU : IsOpen U) (hs : range s.toSingular ⊆ U)
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : ∀ x ∈ U, ContDiffWithinAt ℝ ∞ (formInChartB I x η) (range I) (extChartAt I x x)) :
    IntegrableOn (fun x => η (readAffine s.toSingular x) fun j =>
      mfderivWithin 𝓘(ℝ, Fin q → ℝ) I (readAffine s.toSingular) (affineSimplex q) x
        (Pi.single j (1 : ℝ))) (affineSimplex q) := by
  obtain ⟨θ, hθ, hθη⟩ := exists_isSmoothForm_eventuallyEq (P := fun _ _ => ⊤) hU
    (isCompact_range s.toSingular.continuous) hs fun x hx => ⟨hη x hx, Submodule.mem_top⟩
  obtain ⟨F, G, hG, rfl⟩ := hθ.exists_eq_pullback_valueForm
  obtain ⟨g, hg, hgσ⟩ := isClassWithinSimplex_toSingular hT s
  have hf : ContMDiffOn 𝓘(ℝ, Fin q → ℝ) I 1 (readAffine s.toSingular) (affineSimplex q) :=
    (hg.comp ((AffineSimplex.contDiff_cons q).of_le (by simp)).contMDiff.contMDiffOn fun x hx =>
      (affineSimplex.toStdSimplex ⟨x, hx⟩).2).congr fun x hx =>
        (readAffine_of_mem _ hx).trans (hgσ (affineSimplex.toStdSimplex ⟨x, hx⟩)).symm
  set h := G ∘ readAffine s.toSingular with hh
  have hc : ContDiffOn ℝ 1 h (affineSimplex q) :=
    ((hG.of_le (by simp)).comp_contMDiffOn hf).contDiffOn
  have hu : UniqueDiffOn ℝ (affineSimplex q) := fun x hx =>
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.1 (AffineSimplex.uniqueMDiffWithinAt hx)
  have hcont : ContinuousOn (fun x => valueForm (h x) fun j => fderivWithin ℝ h (affineSimplex q) x
      (Pi.single j (1 : ℝ))) (affineSimplex q) :=
    continuous_eval.comp_continuousOn ((contDiff_valueForm.continuous.comp_continuousOn
      hc.continuousOn).prodMk (continuousOn_pi.2 fun j =>
        (hc.continuousOn_fderivWithin hu le_rfl).clm_apply continuousOn_const))
  refine (hcont.integrableOn_compact (AffineSimplex.isCompact q)).congr_fun (fun x hx => ?_)
    (AffineSimplex.isClosed q).measurableSet
  beta_reduce
  rw [← (hθη _ (readAffine_mem_range s x)).self_of_nhds]
  refine congrArg (valueForm (h x)) (funext fun j => ?_)
  have e := mfderiv_comp_mfderivWithin x (hG.mdifferentiable (by simp) (readAffine s.toSingular x))
    (hf.mdifferentiableOn one_ne_zero x hx) (AffineSimplex.uniqueMDiffWithinAt hx)
  rw [← hh, mfderivWithin_eq_fderivWithin] at e
  exact congrArg (fun L : (Fin q → ℝ) →L[ℝ] _ => L (Pi.single j 1)) e

/-- The integral of a sum of forms which are smooth near the closed simplex. -/
theorem simplexIntegral_add (hT : T.IsOfClass I 1) (s : T.Simplex q) {U : Set M}
    (hU : IsOpen U) (hs : range s.toSingular ⊆ U)
    {η η' : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : ∀ x ∈ U, ContDiffWithinAt ℝ ∞ (formInChartB I x η) (range I) (extChartAt I x x))
    (hη' : ∀ x ∈ U, ContDiffWithinAt ℝ ∞ (formInChartB I x η') (range I) (extChartAt I x x)) :
    simplexIntegral I s (η + η') = simplexIntegral I s η + simplexIntegral I s η' :=
  integral_add (integrableOn_integrand hT s hU hs hη) (integrableOn_integrand hT s hU hs hη')

/-- The integral of a linear combination of forms which are smooth near the closed simplex. -/
theorem simplexIntegral_sum_smul (hT : T.IsOfClass I 1) (s : T.Simplex q) {U : Set M}
    (hU : IsOpen U) (hs : range s.toSingular ⊆ U) {ι : Type*} (t : Finset ι) (c : ι → ℝ)
    {η : ι → (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : ∀ i ∈ t, ∀ x ∈ U, ContDiffWithinAt ℝ ∞ (formInChartB I x (η i)) (range I)
      (extChartAt I x x)) :
    simplexIntegral I s (∑ i ∈ t, c i • η i) = ∑ i ∈ t, c i * simplexIntegral I s (η i) := by
  unfold simplexIntegral
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun i hi => (integrableOn_integrand hT s hU hs (hη i hi)).const_mul _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [Finset.sum_apply, ContinuousAlternatingMap.sum_apply]

end Manifold.DeRhamPeriods
