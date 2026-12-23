/-
Orthonormal bases of the tangent spaces of families of equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.FamilySlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FrameChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PositiveFamily
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Frames of the tangent spaces of families

In a family of metrics and perturbations the tangent space at a solution has the inner product of
the metric of this solution.  It is that of a fixed space with an inner product, in which the pairs
of a parameter and a one-form are embedded by a map which depends on the metric.

## Main definitions

* `FurtherProofs.InstantonKnot.Family.pairMap P l`: the embedding.
* `FurtherProofs.InstantonKnot.Family.frameVector P k z`: an orthonormal basis of the tangent
  space at `z` in this space.
* `FurtherProofs.InstantonKnot.Family.IsRegularPair P k z`: the linearised equation at `z` is
  onto.

## Main results

* `FurtherProofs.InstantonKnot.Family.IsRegularPair.orthonormal`,
  `FurtherProofs.InstantonKnot.Family.IsRegularPair.span_frameVector`: orthonormal bases exist.
* `FurtherProofs.InstantonKnot.Family.coordinates_eq`: the coordinates are inner products.
* `FurtherProofs.InstantonKnot.Family.exists_coordinates_smul_eq`: gauge transformations rotate
  the coordinates.
-/

open scoped Manifold ContDiff NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Function Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

omit [NormedSpace ℝ Λ] in
/-- The difference of two solutions at a finite distance. -/
theorem Problem.SolutionSpace.difference_ae_eq {Φ : Type*} [Zero Φ] {P : Problem F.theory Λ Φ}
    {K : Set (Λ × (M → FormSpace))} {z w : P.SolutionSpace K} (h : edist z w ≠ ⊤) :
    (fun x => toForm (F.theory.difference z.field w.field x)) =ᵐ[T.volume] w.field - z.field := by
  have hz := z.isSolution.isField.1
  have hw := w.isSolution.isField.1
  have h1 : MemLp (w.field - z.field) 2 T.volume := by
    refine ⟨(hw.1.sub hz.1).stronglyMeasurable.aestronglyMeasurable, ?_⟩
    rw [edist_comm, edist_eq] at h
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans_lt h.lt_top
  have h2 := imaginaryPart.comp_memLp' h1
  have h3 : (fun x => toForm (h2.toLp _ x)) =ᵐ[T.volume] w.field - z.field := by
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
    exact toForm_imaginaryPart ((hw.sub hz).2 x)
  rwa [F.theory.difference_eq h3]

namespace Family

variable (F Λ) in
/-- The values of the variations of class `L²_1`. -/
def valueMap : Λ × F.imaginaryForms.jets →L[ℝ] Λ × Lp (ImaginaryForm 4) 2 T.volume :=
  (ContinuousLinearMap.id ℝ Λ).prodMap F.imaginaryForms.jetValue

variable (F Λ) in
/-- Smooth variations as variations of class `L²_1`. -/
def jetMap : Λ × F.imaginaryForms.smoothSections →ₗ[ℝ] Λ × F.imaginaryForms.jets :=
  LinearMap.id.prodMap F.imaginaryForms.smoothJet

variable (T Λ) in
/-- Pairs of a parameter and a square integrable one-form, with an inner product. -/
abbrev PairSpace : Type _ :=
  WithLp 2 (EuclideanSpace ℝ (Fin (finrank ℝ Λ)) × Lp (ImaginaryForm 4) 2 T.volume)

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [FiniteDimensional ℝ Λ] (P : Family F Λ)

/-- The embedding of the pairs of a parameter and a square integrable one-form for which their
product for the metric with the parameter `l` is the inner product. -/
def pairMap (l : Λ) : Λ × Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] PairSpace T Λ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
    (toEuclidean : Λ ≃L[ℝ] _).toContinuousLinearMap.prodMap (P.spaces.embedding l)

theorem inner_pairMap (l : Λ) (x y : Λ × Lp (ImaginaryForm 4) 2 T.volume) :
    ⟪P.pairMap l x, P.pairMap l y⟫ = P.product l x y := rfl

theorem continuous_pairMap : Continuous P.pairMap := by
  exact continuous_const.clm_comp (continuous_const.prod_mapL ℝ P.spaces.continuous_embedding)

theorem injective_pairMap (l : Λ) : Injective (P.pairMap l) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.injective.comp
    ((toEuclidean : Λ ≃L[ℝ] _).injective.prodMap (P.spaces.injective_embedding l))

/-- The vectors of the orthonormal basis of the tangent space at `z` in the space of pairs. -/
def frameVector (k : ℕ) (z : Λ × (M → FormSpace)) (i : Fin k) : PairSpace T Λ :=
  P.pairMap z.1 (valueMap F Λ (jetMap F Λ ((P.problem fun _ _ => ()).frameAt z k i)))

/-- **The product of a tangent vector and of another variation**, for the metric with the parameter
`l`. -/
private theorem product_direction (l : Λ) (y : Λ × F.imaginaryForms.smoothSections) {m : Λ}
    {a : M → FormSpace} {D : Lp (ImaginaryForm 4) 2 T.volume}
    (hD : (fun x => toForm (D x)) =ᵐ[T.volume] a) :
    (P.problem fun _ _ => ()).product l (Problem.direction y) (m, a) =
      ⟪P.pairMap l (valueMap F Λ (jetMap F Λ y)), P.pairMap l (m, D)⟫ := by
  have hv : (T.stretch (P.metric l)).volume ≪ T.volume := by
    rw [MetricFrame.Stretch.volume_stretch]
    exact withDensity_absolutelyContinuous _ _
  refine congrArg (⟪toEuclidean y.1, toEuclidean m⟫ + ·)
    (Eq.trans (integral_congr_ae ?_) (F.inner_embedding _ _ _ l _ _).symm)
  filter_upwards [hv.ae_le (MetricBundle.isJet_smoothJet y.2).fst_ae_eq, hv.ae_le hD] with x h1 h2
  have h1 : toForm (F.imaginaryForms.jetValue (F.imaginaryForms.smoothJet y.2) x) =
      (Problem.direction y).2 x := congrArg toForm h1
  rw [← toForm.inner_map_map, MetricFrame.Stretch.toForm_formMap,
    MetricFrame.Stretch.toForm_formMap, ← MetricFrame.Stretch.componentMap_apply,
    ← MetricFrame.Stretch.componentMap_apply, ← h1, ← h2]
  rfl

/-- **Coordinates of solutions** at a finite distance. -/
theorem coordinates_eq {K : Set (Λ × (M → FormSpace))}
    {z w : (P.problem fun _ _ => ()).SolutionSpace K} (h : edist z w ≠ ⊤) (k : ℕ) :
    Problem.coordinates k z w = innerCoordinates (P.frameVector k (z.parameter, z.field))
      (P.pairMap z.parameter
        (w.parameter - z.parameter, F.theory.difference z.field w.field)) := by
  rw [innerCoordinates_apply]
  exact congrArg (WithLp.toLp 2) (funext fun i =>
    P.product_direction _ _ (Problem.SolutionSpace.difference_ae_eq h))

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [FiniteDimensional ℝ Λ] in
/-- The linearised equation with gauge fixing at the pair `z`. -/
def linearEquation (z : Λ × (M → FormSpace)) :
    Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit :=
  (P.problem fun _ _ => ()).linearization z

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [FiniteDimensional ℝ Λ] in
/-- The linearised equation at the pair `z` is onto, and its kernel has `k` dimensions. -/
structure IsRegularPair (k : ℕ) (z : Λ × (M → FormSpace)) : Prop where
  surjective : Surjective (P.linearEquation z)
  finiteDimensional : FiniteDimensional ℝ (P.linearEquation z).ker
  finrank_eq : finrank ℝ (P.linearEquation z).ker = k

variable {P} [T2Space M] {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C) {k : ℕ}
include hC

/-- The linearised equation at a solution. -/
theorem isLinearization_of_isSolution {z : Λ × (M → FormSpace)}
    (hz : (P.problem fun _ _ => ()).IsSolution z) :
    (P.problem fun _ _ => ()).IsLinearization z (P.linearEquation z) :=
  isLinearization_linearization (F.theory.isCondition_of_contDiff (contDiff_const (c := ()))) hC hz

variable {z : Λ × (M → FormSpace)} (hz : (P.problem fun _ _ => ()).IsSolution z)
include hz

/-- The tangent vectors are the elements of the kernel of the linearised problem. -/
private theorem map_tangentSpace : ((P.problem fun _ _ => ()).tangentSpace z).map (jetMap F Λ) =
    (P.linearEquation z).toLinearMap.ker := by
  have h1 : (P.problem fun _ _ => ()).tangentSpace z =
      (P.linearEquation z).toLinearMap.ker.comap (jetMap F Λ) :=
    LinearMap.ker_comp _ _
  rw [h1, Submodule.map_comap_eq, inf_eq_right]
  rintro ⟨l, J⟩ h
  obtain ⟨w, hw⟩ := P.exists_isJet_of_apply_eq_zero hz.isField hC
    (isLinearization_of_isSolution hC hz) (congrArg Prod.fst (LinearMap.mem_ker.1 h))
  exact ⟨(l, ⟨w, J, hw⟩), Prod.ext rfl (Subtype.ext
    ((MetricBundle.isJet_smoothJet ⟨w, J, hw⟩).eq hw))⟩

/-- **An orthonormal basis of the tangent space** at a regular solution. -/
private theorem IsRegularPair.isFrameAt (h : P.IsRegularPair k z) :
    (P.problem fun _ _ => ()).IsFrameAt z ((P.problem fun _ _ => ()).frameAt z k) := by
  suffices h : ∃ b : Fin k → Λ × F.imaginaryForms.smoothSections,
      (P.problem fun _ _ => ()).IsFrameAt z b by
    rw [Problem.frameAt, dif_pos h]
    exact h.choose_spec
  have h0 : Injective F.imaginaryForms.smoothJet := fun w v h =>
    Subtype.ext ((MetricBundle.isJet_smoothJet w).section_eq (h ▸ MetricBundle.isJet_smoothJet v))
  have h1 : Injective (jetMap F Λ) := injective_id.prodMap h0
  have := h.finiteDimensional
  let V : Submodule ℝ (Λ × F.imaginaryForms.smoothSections) :=
    (P.problem fun _ _ => ()).tangentSpace z
  let e : V ≃ₗ[ℝ] (P.linearEquation z).toLinearMap.ker :=
    (V.equivMapOfInjective _ h1).trans (.ofEq _ _ (map_tangentSpace hC hz))
  have hV' : FiniteDimensional ℝ V := e.symm.finiteDimensional
  let φ : V →ₗ[ℝ] PairSpace T Λ :=
    (P.pairMap z.1 ∘L valueMap F Λ).toLinearMap ∘ₗ jetMap F Λ ∘ₗ V.subtype
  have hφ : Injective φ := ((P.injective_pairMap z.1).comp (injective_id.prodMap
    F.imaginaryForms.injective_jetValue)).comp (h1.comp V.injective_subtype)
  let ψ := LinearEquiv.ofInjective φ hφ
  have hk' : finrank ℝ φ.range = k := by rw [← ψ.finrank_eq, e.finrank_eq, ← h.finrank_eq]
  let b := (stdOrthonormalBasis ℝ φ.range).reindex (finCongr hk')
  refine ⟨fun i => (ψ.symm (b i)).1, ?_, fun i j => ?_⟩
  · have h1 := congrArg (fun U => (U.map ψ.symm.toLinearMap).map V.subtype) b.toBasis.span_eq
    simp only [Submodule.map_span, ← range_comp, Submodule.map_top, LinearEquiv.range,
      Submodule.range_subtype, b.coe_toBasis] at h1
    exact h1
  · have h1 (i : Fin k) : φ (ψ.symm (b i)) = b i := congrArg Subtype.val (ψ.apply_symm_apply (b i))
    refine (P.product_direction z.1 _ (D := F.imaginaryForms.jetValue (F.imaginaryForms.smoothJet
      (ψ.symm (b j)).1.2)) ?_).trans ?_
    · filter_upwards [(MetricBundle.isJet_smoothJet (ψ.symm (b j)).1.2).fst_ae_eq] with x hx
      exact congrArg toForm hx
    · refine (congrArg₂ (⟪·, ·⟫) (h1 i) (h1 j)).trans ?_
      exact orthonormal_iff_ite.1 b.orthonormal i j

/-- The basis is orthonormal. -/
theorem IsRegularPair.orthonormal (h : P.IsRegularPair k z) : Orthonormal ℝ (P.frameVector k z) :=
  orthonormal_iff_ite.2 fun i j => (P.product_direction z.1 _ (by
    filter_upwards [(MetricBundle.isJet_smoothJet
      ((P.problem fun _ _ => ()).frameAt z k j).2).fst_ae_eq] with x hx
    exact congrArg toForm hx)).symm.trans ((h.isFrameAt hC hz).product_eq i j)

/-- The basis spans the kernel of the linearised equation. -/
theorem IsRegularPair.span_jetMap (h : P.IsRegularPair k z) :
    Submodule.span ℝ (range fun i => jetMap F Λ ((P.problem fun _ _ => ()).frameAt z k i)) =
      (P.linearEquation z).toLinearMap.ker := by
  rw [← map_tangentSpace hC hz, ← (h.isFrameAt hC hz).span_eq, Submodule.map_span, ← range_comp]
  rfl

/-- The vectors of the basis span the values of the kernel. -/
theorem IsRegularPair.span_frameVector (h : P.IsRegularPair k z) :
    Submodule.span ℝ (range (P.frameVector k z)) =
      (P.linearEquation z).toLinearMap.ker.map
        (P.pairMap z.1 ∘L valueMap F Λ).toLinearMap := by
  rw [← h.span_jetMap hC hz, Submodule.map_span, ← range_comp]
  rfl

omit [T2Space M] hC hz in
private theorem inner_pairMap_conjugateLp (l : Λ) (g : F.gaugeGroup)
    (x y : Λ × Lp (ImaginaryForm 4) 2 T.volume) :
    ⟪P.pairMap l (x.1, QuaternionBundle.conjugateLp g x.2),
      P.pairMap l (y.1, QuaternionBundle.conjugateLp g y.2)⟫ = ⟪P.pairMap l x, P.pairMap l y⟫ :=
  congrArg (⟪toEuclidean x.1, toEuclidean y.1⟫ + ·) (by
    refine (congrArg₂ (⟪·, ·⟫) (F.embedding_conjugateLp _ _ _ l g x.2)
      (F.embedding_conjugateLp _ _ _ l g y.2)).trans ?_
    exact LinearIsometryEquiv.inner_map_map _ _ _)

omit hz in
/-- **Gauge transformations** rotate the coordinates. -/
theorem exists_coordinates_smul_eq {K : Set (Λ × (M → FormSpace))}
    [(P.problem fun _ _ => ()).IsInvariant K]
    (hreg : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K,
      P.IsRegularPair k (z.parameter, z.field))
    (g : F.boundedGaugeGroup) (y : (P.problem fun _ _ => ()).SolutionSpace K) :
    ∃ R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k), ∀ᶠ y' in 𝓝 y,
      Problem.coordinates k (g • y) (g • y') = R (Problem.coordinates k y y') := by
  let c := Problem.conjugateVariation Λ g
  let a : Λ × Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Λ × Lp (ImaginaryForm 4) 2 T.volume :=
    (ContinuousLinearMap.id ℝ Λ).prodMap
      (QuaternionBundle.conjugateLp g.1).toContinuousLinearEquiv.toContinuousLinearMap
  have hca (v : Λ × F.imaginaryForms.jets) : valueMap F Λ (c v) = a (valueMap F Λ v) :=
    Prod.ext rfl (Perturbation.jetValue_conjugateJets g v.2)
  let b (i : Fin k) := valueMap F Λ (jetMap F Λ
    ((P.problem fun _ _ => ()).frameAt (y.parameter, y.field) k i))
  have h1 : Orthonormal ℝ fun i => P.pairMap y.parameter (a (b i)) :=
    orthonormal_iff_ite.2 fun i j => (inner_pairMap_conjugateLp _ g.1 (b i) (b j)).trans
      (orthonormal_iff_ite.1 ((hreg y).orthonormal hC y.isSolution) i j)
  have hgL := (isLinearization_of_isSolution hC y.isSolution).gaugeTransform
    (P.isGaugeInvariant_problem (F.theory.isCondition_of_contDiff (contDiff_const (c := ()))))
      y.isSolution.isField g
  have h2 : P.linearEquation ((g • y).parameter, (g • y).field) = _ := hgL.linearization_eq
  have h3 : Submodule.span ℝ (range (P.frameVector k ((g • y).parameter, (g • y).field))) =
      Submodule.span ℝ (range fun i => P.pairMap y.parameter (a (b i))) := by
    have h4 := congrArg (Submodule.map (P.pairMap y.parameter ∘L a ∘L valueMap F Λ).toLinearMap)
      ((hreg y).span_jetMap hC y.isSolution)
    rw [Submodule.map_span, ← range_comp] at h4
    refine ((hreg (g • y)).span_frameVector hC (g • y).isSolution).trans (Eq.trans ?_ h4.symm)
    rw [h2]
    refine Submodule.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨c.symm v, (Problem.conjugateValue Unit g.1).map_eq_zero_iff.1 hv, ?_⟩
      exact congrArg (P.pairMap y.parameter) ((hca _).symm.trans
        (congrArg (valueMap F Λ) (c.apply_symm_apply v)))
    · rintro ⟨v, hv, rfl⟩
      refine ⟨c v, ?_, congrArg (P.pairMap y.parameter) (hca v)⟩
      show Problem.conjugateValue Unit g.1 (P.linearEquation _ (c.symm (c v))) = 0
      rw [c.symm_apply_apply]
      exact (congrArg _ hv).trans (map_zero _)
  obtain ⟨R, hR⟩ :=
    exists_isometry_inner_eq ((hreg (g • y)).orthonormal hC (g • y).isSolution) h1 h3
  refine ⟨R, ?_⟩
  filter_upwards [Metric.eball_mem_nhds y ENNReal.zero_lt_top] with y' hy'
  have h4 : edist y y' ≠ ⊤ := by
    rw [edist_comm]
    exact hy'.ne
  rw [P.coordinates_eq h4, P.coordinates_eq (by rwa [edist_smul_left]), innerCoordinates_apply,
    innerCoordinates_apply, Problem.SolutionSpace.field_smul, Problem.SolutionSpace.field_smul,
    QuaternionBundle.difference_gaugeTransform]
  refine (hR _).trans (congrArg (fun f => R (WithLp.toLp 2 f)) (funext fun i => ?_))
  exact inner_pairMap_conjugateLp _ g.1 (b i) (_, _)

end Family

end FurtherProofs.InstantonKnot
