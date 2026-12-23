/-
The volume of a space of regular solutions exists.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.InnerCoordinates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.SliceSpaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.KernelBasis
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.KernelFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Linearization
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TranslateOrbits

/-!
# The volume of a space of regular solutions

Where the linearised equation is onto, the solutions near a given one are, up to gauge equivalence,
its sums with the zeros of the equation with gauge fixing.  These zeros have parametrisations, and
in an orthonormal basis of the tangent space the coordinates of nearby solutions are inner products
in `L²`.  So the space of solutions up to gauge equivalence has a volume.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.exists_isOrbitChart_coordinates`: parametrisations of
  the solutions up to gauge equivalence.
* `FurtherProofs.InstantonKnot.Perturbation.isVolume_volume`: the volume exists.
-/

open scoped Manifold ContDiff NNReal ENNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Function Module Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace IsPart

variable {X F X₁ F₁ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] {i : X₁ →L[ℝ] X} {q : F₁ →L[ℝ] F} {L₁ : X₁ →L[ℝ] F₁} {L : X →L[ℝ] F}
  (h : IsPart i q L₁ L)
include h

theorem surjective (hL : Surjective L) : Surjective L₁ := fun y =>
  let ⟨_, hx⟩ := hL (q y)
  (h.exists_apply_eq hx).imp fun _ => And.right

/-- The kernel has the same dimension. -/
theorem finrank_ker_eq (hF : L.IsFredholm) (hL : Surjective L) {k : ℕ}
    (hk : L.toLinearMap.index = k) :
    FiniteDimensional ℝ L₁.ker ∧ finrank ℝ L₁.ker = k := by
  let e : L₁.ker ≃ₗ[ℝ] L.ker := .ofBijective
    (i.toLinearMap.restrict fun x hx =>
      (h.apply_eq x).symm.trans ((congrArg q hx).trans (map_zero q)))
    ⟨fun x y hxy => Subtype.ext (h.injective (congrArg Subtype.val hxy)), fun ⟨x, hx⟩ => by
      obtain ⟨x₁, h1, h2⟩ := h.exists_apply_eq_zero hx
      exact ⟨⟨x₁, h2⟩, Subtype.ext h1⟩⟩
  have := hF.finite_ker
  rw [LinearMap.index_of_surjective (f := L.toLinearMap) hL] at hk
  exact ⟨e.symm.finiteDimensional, e.finrank_eq.trans (by exact_mod_cast hk)⟩

end IsPart

namespace Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {A : M → FormSpace}

/-- The value of the variation `i` in the basis of the tangent space. -/
def frameValue (P : Perturbation F) (k : ℕ) (A : M → FormSpace) (i : Fin k) :
    Lp (ImaginaryForm 4) 2 T.volume :=
  F.imaginaryForms.jetValue (F.imaginaryForms.smoothJet (P.problem.frameAt ((), A) k i).2)

omit [T2Space M] in
/-- The product of a direction with a square integrable form. -/
theorem product_eq_inner (y : Unit × F.imaginaryForms.smoothSections) {w : M → FormSpace}
    {D : Lp (ImaginaryForm 4) 2 T.volume} (hD : (fun x => toForm (D x)) =ᵐ[T.volume] w) :
    P.problem.product () (Problem.direction y) ((), w) =
      ⟪F.imaginaryForms.jetValue (F.imaginaryForms.smoothJet y.2), D⟫ := by
  have h1 (a : M → FormSpace) : (1 : T.Stretch).components a = a := funext fun x =>
    PiLp.ext fun i => by
      have h : (1 : T.Stretch).toFun x = 1 := rfl
      simp [MetricFrame.Stretch.components_apply, h, Matrix.one_apply]
  have h2 : (T.stretch 1).volume = T.volume := by
    have h : (fun x => ENNReal.ofReal ((1 : T.Stretch).toFun x).det⁻¹) = 1 := funext fun x => by
      rw [show (1 : T.Stretch).toFun x = 1 from rfl]
      simp
    rw [MetricFrame.Stretch.volume_stretch, h, withDensity_one]
  have h3 : P.problem.product () (Problem.direction y) ((), w) =
      ⟪toEuclidean (0 : Unit), toEuclidean ()⟫ +
        ∫ x, ⟪(1 : T.Stretch).components (fun x => toForm (y.2.1 x)) x,
          (1 : T.Stretch).components w x⟫ ∂(T.stretch 1).volume := rfl
  rw [h3, map_zero, inner_zero_left, zero_add, h1, h1, h2, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(MetricBundle.isJet_smoothJet y.2).fst_ae_eq, hD] with x h4 h5
  rw [← h5, toForm.inner_map_map]
  exact congrArg (⟪·, _⟫) h4.symm

/-- The regular connections at which the equation has the index `k`. -/
def IsRegularPoint (P : Perturbation F) (k : ℕ) (A : M → FormSpace) : Prop :=
  ∃ L, P.problem.IsLinearization ((), A) L ∧ L.IsFredholm ∧ L.toLinearMap.index = k ∧ Surjective L

variable {k : ℕ} (h : P.IsRegularPoint k A)
include h

/-- Regular connections, in terms of the linearised equation. -/
theorem IsRegularPoint.isFredholm_sliceDeriv (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C) :
    (P.sliceDeriv hA hb hC 0).IsFredholm ∧ Surjective (P.sliceDeriv hA hb hC 0) ∧
      finrank ℝ (P.sliceDeriv hA hb hC 0).ker = k := by
  obtain ⟨L, hL, hF, hi, hs⟩ := h
  let e := ContinuousLinearEquiv.uniqueProd ℝ F.imaginaryForms.jets Unit
  let f := ContinuousLinearEquiv.prodUnique ℝ (Lp (ImaginaryForm 4) 2 T.volume) Unit
  have h1 : P.sliceDeriv hA hb hC 0 =
      f.toContinuousLinearMap ∘L L ∘L e.symm.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun J =>
      (congrArg Prod.fst (linearization_apply hL hA hb hC ((), J))).symm
  obtain ⟨h2, h3⟩ := FloerAnalysis.isFredholm_equiv_comp hF e.symm f
  have h4 : Surjective (f.toContinuousLinearMap ∘L L ∘L e.symm.toContinuousLinearMap) :=
    f.surjective.comp (hs.comp e.symm.surjective)
  rw [h1]
  have h5 := (LinearMap.index_of_surjective h4).symm.trans (h3.trans hi)
  exact ⟨h2, h4, by exact_mod_cast h5⟩

variable (hA : F.theory.IsField A) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
include hA hC

theorem IsRegularPoint.isFrameAt : P.problem.IsFrameAt ((), A) (P.problem.frameAt ((), A) k) :=
  let ⟨_, hL, hF, hi, hs⟩ := h
  isFrameAt_frameAt hA hC hL hF hs hi

/-- The basis is orthonormal in `L²`. -/
theorem IsRegularPoint.orthonormal : Orthonormal ℝ (P.frameValue k A) :=
  orthonormal_iff_ite.2 fun i j =>
    (product_direction P _ _).symm.trans ((h.isFrameAt hA hC).product_eq i j)

/-- It spans the values of the solutions of the linearised problem. -/
theorem IsRegularPoint.span_frameValue : Submodule.span ℝ (range (P.frameValue k A)) =
    (P.problem.linearization ((), A)).toLinearMap.ker.map
      (F.imaginaryForms.jetValue.toLinearMap ∘ₗ .snd ℝ Unit F.imaginaryForms.jets) := by
  have h0 := h.isFrameAt hA hC
  obtain ⟨L, hL, -⟩ := h
  have h1 := congrArg (Submodule.map (F.imaginaryForms.jetValue.toLinearMap ∘ₗ
    F.imaginaryForms.smoothJet ∘ₗ .snd ℝ Unit _)) h0.span_eq
  rw [Submodule.map_span, ← range_comp] at h1
  refine h1.trans (Submodule.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(y.1, F.imaginaryForms.smoothJet y.2), hy, rfl⟩
  · rintro ⟨⟨l, J⟩, hJ, rfl⟩
    have hJ' : P.problem.linearization ((), A) (l, J) = 0 := hJ
    rw [hL.linearization_eq] at hJ'
    obtain ⟨w, rfl⟩ := exists_smoothJet_eq hA.1 hA.2 hC
      (congrArg Prod.fst ((linearization_apply hL hA.1 hA.2 hC (l, J)).symm.trans hJ'))
    exact ⟨(l, w), hJ, rfl⟩

end Perturbation

namespace Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F}
  {K : Set (Unit × (M → FormSpace))} [P.problem.IsInvariant K] {k : ℕ}

omit [P.problem.IsInvariant K] [SigmaCompactSpace M] [BoundarylessManifold I M] [T2Space M] in
/-- The difference of two solutions at a finite distance. -/
theorem exists_ae_eq_sub {z w : P.problem.SolutionSpace K} (h : edist z w ≠ ⊤) :
    ∃ D : Lp (ImaginaryForm 4) 2 T.volume,
      (fun x => toForm (D x)) =ᵐ[T.volume] w.field - z.field := by
  have h1 := (le_max_right _ _).trans_lt ((Problem.SolutionSpace.edist_eq z w).ge.trans_lt h.lt_top)
  have hz := z.isSolution.isField.1
  have hw := w.isSolution.isField.1
  have h2 : MemLp (fun x => z.field x - w.field x) 2 T.volume :=
    ⟨(hz.1.sub hw.1).stronglyMeasurable.aestronglyMeasurable, (le_max_left _ _).trans_lt h1⟩
  have h3 : MemLp (fun x => imaginaryPart (w.field x - z.field x)) 2 T.volume := by
    refine (imaginaryPart.comp_memLp' h2).neg.ae_eq (ae_of_all _ fun x => ?_)
    show -imaginaryPart (z.field x - w.field x) = _
    rw [← map_neg, neg_sub]
  refine ⟨h3.toLp, ?_⟩
  filter_upwards [h3.coeFn_toLp] with x hx
  rw [hx]
  exact toForm_imaginaryPart fun i => by
    rw [PiLp.sub_apply, Quaternion.re_sub, hw.2, hz.2, sub_zero]

omit [P.problem.IsInvariant K] [T2Space M] in
/-- The coordinates of solutions at a finite distance. -/
theorem coordinates_eq {z w : P.problem.SolutionSpace K} (h : edist z w ≠ ⊤) :
    Problem.coordinates k z w = WithLp.toLp 2 fun i =>
      ⟪P.frameValue k z.field i, F.theory.difference z.field w.field⟫ := by
  obtain ⟨D, hD⟩ := exists_ae_eq_sub h
  have h1 (i : Fin k) : P.problem.product () (Problem.direction
      (P.problem.frameAt ((), z.field) k i)) ((), w.field - z.field) =
        ⟪P.frameValue k z.field i, D⟫ := product_eq_inner _ hD
  have h2 : Problem.coordinates k z w = WithLp.toLp 2 fun i => P.problem.product ()
      (Problem.direction (P.problem.frameAt ((), z.field) k i)) ((), w.field - z.field) := rfl
  rw [h2, show F.theory.difference z.field w.field = D from Theory.difference_eq hD]
  simp only [h1]

variable (hreg : ∀ z : P.problem.SolutionSpace K, P.IsRegularPoint k z.field) {C : ℝ≥0}
  (hC : F.imaginaryForms.IsEmbedded C)
include hreg hC

/-- **Gauge transformations** rotate the coordinates. -/
theorem exists_coordinates_smul_eq (g : F.boundedGaugeGroup) (y : P.problem.SolutionSpace K) :
    ∃ R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k), ∀ᶠ y' in 𝓝 y,
      Problem.coordinates k (g • y) (g • y') = R (Problem.coordinates k y y') := by
  have hy := y.isSolution.isField
  have hgy := (g • y).isSolution.isField
  have h0 := (hreg y).orthonormal hy hC
  have h1 : Orthonormal ℝ fun i => QuaternionBundle.conjugateLp g.1 (P.frameValue k y.field i) :=
    h0.comp_linearIsometry (QuaternionBundle.conjugateLp g.1).toLinearIsometry
  obtain ⟨L, hL, -⟩ := hreg y
  have hgL := hL.gaugeTransform ((P.family Unit).isGaugeInvariant_problem
    (F.theory.isCondition_of_contDiff (contDiff_const (c := ())))) hy g
  have h2 (J : F.imaginaryForms.jets) : F.imaginaryForms.jetValue
      (QuaternionBundle.conjugateJets g J) =
        QuaternionBundle.conjugateLp g.1 (F.imaginaryForms.jetValue J) := by
    refine MetricBundle.jets_induction (P := fun J => F.imaginaryForms.jetValue
      (QuaternionBundle.conjugateJets g J) = QuaternionBundle.conjugateLp g.1
        (F.imaginaryForms.jetValue J)) (isClosed_eq ?_ ?_) (fun J w _ hJ => Lp.ext ?_) J
    · exact F.imaginaryForms.jetValue.continuous.comp (QuaternionBundle.conjugateJets g).continuous
    · exact (QuaternionBundle.conjugateLp g.1).continuous.comp F.imaginaryForms.jetValue.continuous
    · filter_upwards [(QuaternionBundle.isJet_conjugateJets g hJ).fst_ae_eq, hJ.fst_ae_eq,
        QuaternionBundle.coeFn_conjugateLp g.1 (F.imaginaryForms.jetValue J)] with x h2 h3 h4
      exact h2.trans ((congrArg _ h3.symm).trans h4.symm)
  have h3 : Submodule.span ℝ (range (P.frameValue k (g • y).field)) =
      Submodule.span ℝ (range fun i =>
        QuaternionBundle.conjugateLp g.1 (P.frameValue k y.field i)) := by
    have h4 := congrArg (Submodule.map (QuaternionBundle.conjugateLp g.1).toLinearMap)
      ((hreg y).span_frameValue hy hC)
    rw [Submodule.map_span, ← range_comp] at h4
    rw [(hreg (g • y)).span_frameValue hgy hC]
    refine Eq.trans ?_ h4.symm
    rw [hL.linearization_eq]
    have h5 : P.problem.linearization ((), (g • y).field) = _ := hgL.linearization_eq
    rw [h5]
    let c := Problem.conjugateVariation Unit g
    refine Submodule.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨_, ⟨c.symm v, ?_, rfl⟩, ?_⟩
      · exact (Problem.conjugateValue Unit g.1).map_eq_zero_iff.1 hv
      · exact (h2 _).symm.trans (congrArg (fun v : Unit × F.imaginaryForms.jets =>
          F.imaginaryForms.jetValue v.2) (c.apply_symm_apply v))
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨c v, ?_, h2 v.2⟩
      show Problem.conjugateValue Unit g.1 (L (c.symm (c v))) = 0
      rw [c.symm_apply_apply]
      exact (congrArg _ hv).trans (map_zero _)
  obtain ⟨R, hR⟩ := exists_isometry_inner_eq ((hreg (g • y)).orthonormal hgy hC) h1 h3
  refine ⟨R, ?_⟩
  filter_upwards [Metric.eball_mem_nhds y ENNReal.zero_lt_top] with y' hy'
  have h4 : edist y y' ≠ ⊤ := by
    rw [edist_comm]
    exact hy'.ne
  rw [coordinates_eq h4, coordinates_eq (by rwa [edist_smul_left]), hR]
  congr 2
  funext i
  rw [Problem.SolutionSpace.field_smul, Problem.SolutionSpace.field_smul,
    QuaternionBundle.difference_gaugeTransform, LinearIsometryEquiv.inner_map_map]

variable {W : SliceSpaces F.theory Unit F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
  (hW : ∀ a b, ⟪W.embedding () a, W.embedding () b⟫ = ⟪a, b⟫)
  (hS : P.problem.HasSlices W K F.boundedGaugeGroup
    fun z : P.problem.SolutionSpace K => (z.parameter, z.field))
include hW hS

/-- **To first order** the coordinates are constant on orbits. -/
theorem eventually_norm_coordinates_le (z : P.problem.SolutionSpace K) {c : ℝ≥0} (hc : 0 < c) :
    ∀ᶠ p in 𝓝 (z, z), (∃ g : F.boundedGaugeGroup, g • p.1 = p.2) →
      ENNReal.ofReal ‖Problem.coordinates k z p.1 - Problem.coordinates k z p.2‖ ≤
        c * (edist p.1 z + edist p.2 z) := by
  obtain ⟨Ψ, U, h⟩ := hS.exists_isSlice z
  have h1 (i : Fin k) := h.eventually_inner_le
    ((P.problem.frameAt ((), z.field) k i).1,
      F.imaginaryForms.smoothJet (P.problem.frameAt ((), z.field) k i).2) ?_ (c / (k + 1))
        (by positivity)
  · have h2 : ∀ᶠ y in 𝓝 z, edist y z < ⊤ := Metric.eball_mem_nhds z ENNReal.zero_lt_top
    filter_upwards [eventually_all.2 h1, h2.prod_nhds h2] with p h1 h2 hp
    rw [coordinates_eq (by rw [edist_comm]; exact h2.1.ne),
      coordinates_eq (by rw [edist_comm]; exact h2.2.ne)]
    have h3 (x : EuclideanSpace ℝ (Fin k)) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr x]
      exact norm_sum_le_of_le _ fun i _ => by simp [norm_smul]
    refine (ENNReal.ofReal_le_ofReal (h3 _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
    refine (Finset.sum_le_card_nsmul _ _ ((c / (k + 1) : ℝ≥0) * (edist p.1 z + edist p.2 z))
      fun i _ => ?_).trans ?_
    · refine le_of_eq_of_le ?_ (h1 i hp)
      rw [hW, inner_sub_right]
      rfl
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      refine mul_le_mul_left ?_ _
      rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ENNReal.coe_le_coe, mul_div_left_comm]
      exact mul_le_of_le_one_right' (div_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one)
        (by positivity))
  · exact ((hreg z).isFrameAt z.isSolution.isField hC).span_eq.le
      (Submodule.subset_span (mem_range_self i))

omit hW hS hreg [P.problem.IsInvariant K] in
/-- The linearised equation depends continuously on the solution. -/
theorem continuous_sliceDeriv : Continuous fun z : P.problem.SolutionSpace K =>
    P.sliceDeriv z.isSolution.isField.1 z.isSolution.isField.2 hC 0 := by
  suffices h : LipschitzWith (P.linearBound C + 1) fun z : P.problem.SolutionSpace K =>
    P.sliceDeriv z.isSolution.isField.1 z.isSolution.isField.2 hC 0 from h.continuous
  intro y y'
  by_cases h : edist y y' = ⊤
  · rw [h, ENNReal.mul_top (by simp)]
    exact le_top
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ≥0, edist y y' = δ := ⟨_, (ENNReal.coe_toNNReal h).symm⟩
  have h1 : eLpNorm (fun x => y.field x - y'.field x) 4 T.volume ≤ δ := by
    rw [← hδ]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans
      (Problem.SolutionSpace.edist_eq y y').ge
  have h2 := norm_sliceDeriv_sub_le_of_near (P := P) y'.isSolution.isField.1 y.isSolution.isField.1
    y'.isSolution.isField.2 y.isSolution.isField.2 hC h1
  rw [hδ, edist_nndist, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nndist,
    dist_eq_norm]
  refine h2.trans ?_
  rw [NNReal.coe_mul, NNReal.coe_add]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) δ.2

omit hW hS [P.problem.IsInvariant K] in
/-- **Orthonormal bases of the tangent spaces** which depend continuously on the solution. -/
theorem exists_continuousOn_frameValue (z : P.problem.SolutionSpace K) : ∃ N ∈ 𝓝 z,
    ∃ e : P.problem.SolutionSpace K → Fin k → Lp (ImaginaryForm 4) 2 T.volume,
      ContinuousOn e N ∧ ∀ y ∈ N, Orthonormal ℝ (e y) ∧
        Submodule.span ℝ (range (e y)) = Submodule.span ℝ (range (P.frameValue k y.field)) := by
  let J := F.imaginaryForms.jetValue
  have hJ : Injective J := F.imaginaryForms.injective_jetValue
  let D (y : P.problem.SolutionSpace K) :=
    P.sliceDeriv y.isSolution.isField.1 y.isSolution.isField.2 hC 0
  have hD (y : P.problem.SolutionSpace K) : Surjective (D y) ∧ FiniteDimensional ℝ (D y).ker ∧
      finrank ℝ (D y).ker = k ∧
        (D y).ker.map J.toLinearMap = Submodule.span ℝ (range (P.frameValue k y.field)) := by
    have hy := y.isSolution.isField
    have h1 := (hreg y).span_frameValue hy hC
    obtain ⟨L, hL, hF, hi, hs⟩ := hreg y
    have h2 (v : Unit × F.imaginaryForms.jets) : L v = (D y v.2, ()) :=
      linearization_apply hL hy.1 hy.2 hC v
    have h3 (v : F.imaginaryForms.jets) : D y v = 0 ↔ L ((), v) = 0 :=
      ⟨fun h => (h2 ((), v)).trans (Prod.ext h rfl),
        fun h => congrArg Prod.fst ((h2 ((), v)).symm.trans h)⟩
    have hF' := hF.finite_ker
    let e : L.ker ≃ₗ[ℝ] (D y).ker :=
      { toFun v := ⟨v.1.2, (h3 _).2 v.2⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        invFun v := ⟨((), v.1), (h3 _).1 v.2⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    rw [LinearMap.index_of_surjective (f := L.toLinearMap) hs] at hi
    refine ⟨fun f => (hs (f, ())).imp' Prod.snd fun v hv =>
        congrArg Prod.fst ((h2 v).symm.trans hv),
      e.finiteDimensional, e.finrank_eq.symm.trans (by exact_mod_cast hi), ?_⟩
    rw [h1, hL.linearization_eq]
    refine Submodule.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨((), v), (h3 v).1 hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.2, (h3 v.2).2 hv, rfl⟩
  have := (hD z).2.1
  obtain ⟨N, hN, e, he, heN⟩ := exists_continuousOn_orthonormal_ker (z₀ := z) (L := D)
    (g := fun _ => (innerSL ℝ).bilinearComp J J) (k := k) (continuous_sliceDeriv hC)
    continuous_const (fun _ v w => real_inner_comm (J w) (J v))
    (fun _ v _ hv => real_inner_self_pos.2 ((map_ne_zero_iff J hJ).2 hv)) (hD z).1 (hD z).2.2.1
  refine ⟨N, hN, fun y i => J (e y i), ?_, fun y hy => ⟨?_, ?_⟩⟩
  · exact continuousOn_pi.2 fun i => J.continuous.comp_continuousOn (continuousOn_pi.1 he i)
  · exact orthonormal_iff_ite.2 (heN y hy).2
  · rw [← (hD y).2.2.2, ← (heN y hy).1, Submodule.map_span, ← range_comp]
    rfl

omit hW hS [P.problem.IsInvariant K] in
/-- The coordinates for any orthonormal basis of the tangent space, up to a rotation. -/
theorem exists_coordinates_eq {y : P.problem.SolutionSpace K}
    {u : Fin k → Lp (ImaginaryForm 4) 2 T.volume} (hu : Orthonormal ℝ u)
    (h : Submodule.span ℝ (range u) = Submodule.span ℝ (range (P.frameValue k y.field))) :
    ∃ R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k),
      ∀ y' : P.problem.SolutionSpace K, edist y y' ≠ ⊤ → Problem.coordinates k y y' =
        R (innerCoordinates u (F.theory.difference y.field y'.field)) := by
  obtain ⟨R, hR⟩ :=
    exists_isometry_inner_eq ((hreg y).orthonormal y.isSolution.isField hC) hu h.symm
  exact ⟨R, fun y' hy => (coordinates_eq hy).trans ((hR _).trans
    (congrArg R (innerCoordinates_apply u _).symm))⟩

omit hW hS in
/-- **Coordinates of the solutions in a slice** are linear up to a rotation. -/
theorem exists_coordinates_of_isSlice {z : P.problem.SolutionSpace K}
    {Ψ : Unit × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Unit}
    {U : Set (Unit × F.imaginaryForms.jets)} (h : P.problem.IsSlice W F.boundedGaugeGroup
      (fun z : P.problem.SolutionSpace K => (z.parameter, z.field)) z Ψ U)
    {t : Unit × F.imaginaryForms.jets → P.problem.SolutionSpace K → Prop} (ht0 : t 0 z)
    (ht : ∀ x y y', t x y → t x y' → y = y') (ht' : t = fun x y =>
      F.theory.IsTranslate (z.parameter, z.field) (x.1, W.variation x.2) (y.parameter, y.field)) :
    ∃ N ∈ 𝓝 (0 : Unit × F.imaginaryForms.jets),
      ∃ q : Unit × F.imaginaryForms.jets → Unit × F.imaginaryForms.jets →L[ℝ]
        EuclideanSpace ℝ (Fin k), ContinuousOn q (N ∩ {x | Ψ x = 0}) ∧
        (∀ v, fderiv ℝ Ψ 0 v = 0 → q 0 v = 0 → v = 0) ∧
        ∀ x ∈ N, Ψ x = 0 → ∀ y, t x y → ∃ R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] _,
          ∀ x' ∈ N, ∀ y', t x' y' → Problem.coordinates k y y' = R (q x (x' - x)) := by
  obtain ⟨N, hN, e, he, heN⟩ := exists_continuousOn_frameValue hreg hC z
  subst ht'
  refine exists_coordinates_of_isTranslateChart h.toIsTranslateChart ht0 ht
    (J := F.imaginaryForms.jetValue ∘L W.variation ∘L .snd ℝ Unit F.imaginaryForms.jets)
    (D := fun y y' => F.theory.difference y.field y'.field)
    (fun x y hxy => h.isPart.injective (Prod.ext rfl (F.imaginaryForms.injective_jetValue hxy)))
    (fun x x' y y' hy hy' => (Theory.IsTranslate.difference_eq hy hy').trans
      (congrArg F.theory.bundle.jetValue (map_sub W.variation x'.2 x.2).symm)) hN he
    (fun y hy => exists_coordinates_eq hreg hC (heN y hy).1 (heN y hy).2) fun v hv => ?_
  rw [(heN z (mem_of_mem_nhds hN)).2, (hreg z).span_frameValue z.isSolution.isField hC]
  exact ⟨(ContinuousLinearMap.id ℝ Unit).prodMap W.variation v,
    (h.isPart.apply_eq v).symm.trans ((congrArg _ hv).trans (map_zero _)), rfl⟩

omit hW in
/-- **Parametrisations of the solutions** up to gauge equivalence. -/
theorem exists_isOrbitChart_coordinates (z : P.problem.SolutionSpace K) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin k)))
      (γ : EuclideanSpace ℝ (Fin k) → P.problem.SolutionSpace K),
      IsOrbitChart F.boundedGaugeGroup edist (Problem.coordinates k) V γ ∧ ∃ s ∈ V, γ s = z := by
  choose Ψ U h using hS.exists_isSlice
  let t (z : P.problem.SolutionSpace K) (x : Unit × F.imaginaryForms.jets)
    (y : P.problem.SolutionSpace K) : Prop :=
      F.theory.IsTranslate (z.parameter, z.field) (x.1, W.variation x.2) (y.parameter, y.field)
  have ht0 (z : P.problem.SolutionSpace K) : t z 0 z := by
    have h0 := Theory.isTranslate_zero (𝒯 := F.theory) (z.parameter, z.field)
    show F.theory.IsTranslate _ (0, W.variation 0) _
    rwa [map_zero]
  have ht (z x y y') (h : t z x y) (h' : t z x y') : y = y' := by
    have h0 := Theory.IsTranslate.eq h h'
    exact Problem.SolutionSpace.ext (congrArg Prod.fst h0) (congrArg Prod.snd h0)
  have hlin (z : P.problem.SolutionSpace K) :
      (P.problem.linearization (z.parameter, z.field)).IsFredholm ∧
        (P.problem.linearization (z.parameter, z.field)).toLinearMap.index = k ∧
          Surjective (P.problem.linearization (z.parameter, z.field)) := by
    obtain ⟨L, hL, hF, hi, hs⟩ := hreg z
    have h1 : P.problem.linearization (z.parameter, z.field) = L := hL.linearization_eq
    rw [h1]
    exact ⟨hF, hi, hs⟩
  refine exists_isOrbitChart (t := t) (Ψ := Ψ) (U := U) (fun z => (h z).toIsTranslateChart)
    (fun z => ?_) (fun z x y y' h h' => ⟨1, (one_smul _ y).trans ?_⟩) (fun z => ?_) (fun z => ?_)
    (fun z => ?_) z
  · exact ht0 z
  · exact ht z x y y' h h'
  · exact (h z).isPart.surjective (hlin z).2.2
  · exact (h z).isPart.finrank_ker_eq (hlin z).1 (hlin z).2.2 (hlin z).2.1
  · exact exists_coordinates_of_isSlice hreg hC (h z) (ht0 z) (ht z) rfl

/-- **The volume exists.** -/
theorem isVolume_volume
    [LindelofSpace (OrbitSpace F.boundedGaugeGroup (P.problem.SolutionSpace K))] :
    SFinite (P.problem.volume K k) ∧ Problem.IsVolume k (P.problem.volume K k) := by
  have h : ∃ μ : Measure (OrbitSpace F.boundedGaugeGroup (P.problem.SolutionSpace K)),
      SFinite μ ∧ Problem.IsVolume k μ :=
    exists_measure_orbitSpace (σ := edist) (fun g y y' => edist_smul_left g y y')
      (exists_coordinates_smul_eq hreg hC)
      (fun z c hc => eventually_norm_coordinates_le hreg hC hW hS z hc)
      fun z => exists_isOrbitChart_coordinates hreg hC hS z
  rw [Problem.volume, dif_pos h]
  exact h.choose_spec

end Perturbation

end FurtherProofs.InstantonKnot
