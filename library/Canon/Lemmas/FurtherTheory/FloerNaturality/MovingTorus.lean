/-
A path of complex structures on the standard diagram of genus one of the three-sphere.
-/
import Canon.FloerAnalysis.Naturality.SmallPerturbation
import Canon.Lemmas.FloerTheory.MovingStructure.TorusDiagram
import Canon.Lemmas.FloerAnalysis.ConjugateTorus
import Canon.Lemmas.FloerAnalysis.Naturality.StabilisedVertex
import Canon.Lemmas.FloerAnalysis.Naturality.TorusNeck

/-!
# A moving complex structure on the torus

The twists of the torus of two angles fix the two circles of the standard diagram of genus one of
the three-sphere, its basepoint and its open set.  The inclusion after the twist with parameter `t`
gives a record of the same embedded diagram with another complex structure.  With the flat metric
multiplied by the area of the twist all the records have one area form, and for each the path at
the complex structure has only the constant disc.  So regular choices join the records.

## Main results

* `FurtherTheory.MovingTorus.contMDiff_tangentMap_family`: the derivatives of a smooth family.
* `FurtherTheory.MovingTorus.record`: the records.
* `FurtherTheory.MovingTorus.areJoinedByRegularChoices_record`: they are joined.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter HeegaardFloer FloerAnalysis FloerTheory.TorusTwist

noncomputable section

namespace FurtherTheory.MovingTorus

open StabilisationExample (baseSphere cliffordBase)

section Families

variable {P E H E' H' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- The derivatives of the members of a smooth family of maps depend smoothly on the parameter
and the vector together. -/
theorem contMDiff_tangentMap_family {θ : P → M → N}
    (hθ : ContMDiff (𝓘(ℝ, P).prod I) I' ∞ fun q : P × M => θ q.1 q.2) :
    ContMDiff (𝓘(ℝ, P).prod I.tangent) I'.tangent ∞
      fun q : P × TangentBundle I M => tangentMap I I' (θ q.1) q.2 := by
  have h0 : ContMDiff (𝓘(ℝ, P).prod I.tangent) (𝓘(ℝ, P).prod I).tangent ∞
      fun q : P × TangentBundle I M => (equivTangentBundleProd 𝓘(ℝ, P) P I M).symm
        ((⟨q.1, 0⟩ : TangentBundle 𝓘(ℝ, P) P), q.2) :=
    contMDiff_equivTangentBundleProd_symm.comp
      (((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, P) (M := P))).comp
        contMDiff_fst).prodMk contMDiff_snd)
  refine ((hθ.contMDiff_tangentMap (m := ∞) (by simp)).comp h0).congr fun q => ?_
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv I I' (θ q.1) q.2.proj q.2.2 =
    mfderiv (𝓘(ℝ, P).prod I) I' (fun q : P × M => θ q.1 q.2) (q.1, q.2.proj) (0, q.2.2)
  refine Eq.symm ((mfderiv_prod_eq_add_apply (hθ.mdifferentiableAt (by simp))).trans ?_)
  exact (congrArg (· + _) (map_zero _)).trans (zero_add _)

end Families

/-- A diffeomorphism undoes the derivative of its inverse. -/
theorem mfderiv_mfderiv_symm {E E' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace E' N] (Φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E')⟯ N) (x : M) (w : E') :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') Φ x (show E from mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) Φ.symm (Φ x) w) = w := by
  have h := mfderiv_comp (Φ x) (Φ.mdifferentiable (by simp) (Φ.symm (Φ x)))
    (Φ.symm.mdifferentiable (by simp) (Φ x))
  rw [show ⇑Φ ∘ ⇑Φ.symm = id from funext Φ.apply_symm_apply, mfderiv_id,
    Φ.symm_apply_apply] at h
  exact (DFunLike.congr_fun h w).symm

section Family

variable {P E E' Z Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace Z]
  [ChartedSpace E Z] [IsManifold 𝓘(ℝ, E) ∞ Z] [TopologicalSpace Y] [ChartedSpace E' Y]
  [IsManifold 𝓘(ℝ, E') ∞ Y]

/-- Smooth fields read through a smooth family of diffeomorphisms depend smoothly on the
parameter. -/
theorem dependsSmoothly_of_family {ψ : P → Z ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E')⟯ Y}
    (hψ : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') ∞ fun q : P × Z => ψ q.1 q.2)
    (hψ' : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, E')) 𝓘(ℝ, E) ∞ fun q : P × Y => (ψ q.1).symm q.2)
    {N : P → ∀ y : Y, TangentSpace 𝓘(ℝ, E') y →L[ℝ] TangentSpace 𝓘(ℝ, E') y}
    (hN : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, E').tangent) 𝓘(ℝ, E').tangent ∞
      fun q : P × TangentBundle 𝓘(ℝ, E') Y =>
        (⟨q.2.1, N q.1 q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E') Y))
    (T : Set P) (A : Set Z) :
    DependsSmoothly (E := E) (E' := fun _ => E') (Y := fun _ => Y) (fun p => ψ p) N T A := by
  refine ⟨fun p z => (show E' →L[ℝ] E from mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) (ψ p).symm (ψ p z)).comp
    ((show E' →L[ℝ] E' from N p (ψ p z)).comp
      (show E →L[ℝ] E' from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (ψ p) z)),
    fun p _ z _ v => mfderiv_mfderiv_symm (ψ p) z _, ?_⟩
  have h := (contMDiff_tangentMap_family (θ := fun p => ⇑(ψ p).symm) hψ').comp
    (contMDiff_fst.prodMk (hN.comp (contMDiff_fst.prodMk
      (contMDiff_tangentMap_family (θ := fun p => ⇑(ψ p)) hψ))))
  refine (h.congr fun q => ?_).contMDiffOn
  exact Bundle.TotalSpace.ext ((ψ q.1).symm_apply_apply q.2.1).symm (heq_of_eq rfl)

end Family

/-! ### Metrics on the torus -/

/-- The fibre coordinate of the tangent bundle of the torus is smooth. -/
theorem contMDiff_vector :
    ContMDiff 𝓘(ℝ, ℂ).tangent 𝓘(ℝ, ℂ) ∞
      fun z : TangentBundle 𝓘(ℝ, ℂ) AngleTorus => (show ℂ from z.2) := by
  intro z₀
  have h := ((Bundle.contMDiffAt_totalSpace
    (IB := 𝓘(ℝ, ℂ)) (n := (∞ : ℕ∞ω))).1
      (contMDiffAt_id : ContMDiffAt 𝓘(ℝ, ℂ).tangent 𝓘(ℝ, ℂ).tangent ∞ id z₀)).2
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [((chartAt ℂ z₀.proj).open_source.preimage
    (FiberBundle.continuous_proj ℂ _)).mem_nhds (mem_chart_source ℂ z₀.proj)] with z hz
  exact (trivializationAt_apply hz z.2).symm

/-- The vector fields of the torus with constant coordinate are smooth. -/
theorem contMDiff_constantField (w : ℂ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      fun p : AngleTorus => (⟨p, w⟩ : TangentBundle 𝓘(ℝ, ℂ) AngleTorus) := by
  intro p₀
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, (contMDiffAt_const (c := w)).congr_of_eventuallyEq ?_⟩
  filter_upwards [(chartAt ℂ p₀).open_source.mem_nhds (mem_chart_source ℂ p₀)] with p hp
  exact trivializationAt_apply hp w

/-- The area of a twist is a smooth function. -/
theorem contMDiff_twistDet (a : ℝ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (twistDet a) := by
  have h : ∀ w : ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun p => (show ℂ from twistDeriv a p w) :=
    fun w => contMDiff_vector.comp
      (((contMDiff_twist_apply a).contMDiff_tangentMap (m := ∞) (by simp)).comp
        (contMDiff_constantField w))
  have hg : ContDiff ℝ ∞ fun z : ℂ × ℂ => (starRingEnd ℂ z.1 * z.2).im :=
    Complex.imCLM.contDiff.comp
      ((Complex.conjCLE.contDiff.comp contDiff_fst).mul contDiff_snd)
  exact hg.contMDiff.comp ((h 1).prodMk_space (h Complex.I))

set_option backward.isDefEq.respectTransparency false in
/-- The flat metric at a point, as a form on the plane. -/
def flatInner (p : AngleTorus) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := AngleTorus.flatMetric.inner p

set_option backward.isDefEq.respectTransparency false in
/-- The flat metric in coordinates. -/
theorem flatInner_apply (p : AngleTorus) (v w : ℂ) :
    flatInner p v w = v.re * w.re + v.im * w.im := by
  have h : Inner.inner ℝ v w = v.re * w.re + v.im * w.im := by
    rw [Complex.inner]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have h' : (starRingEnd ℂ v * w).re = v.re * w.re + v.im * w.im := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  first
    | exact h
    | rfl
    | exact h'
    | (simp [flatInner, AngleTorus.flatMetric, Complex.inner] <;> ring)

/-- The flat metric is the same form at all points. -/
theorem flatInner_eq (p q : AngleTorus) : flatInner p = flatInner q :=
  ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
    (flatInner_apply p v w).trans (flatInner_apply q v w).symm

set_option backward.isDefEq.respectTransparency false in
/-- The flat metric times a positive smooth function. -/
def scaledMetric (c : AngleTorus → ℝ) (hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ c) (h0 : ∀ p, 0 < c p) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) p where
  inner p := c p • flatInner p
  symm p v w := congrArg (c p * ·) (AngleTorus.flatMetric.symm p v w)
  pos p v hv := mul_pos (h0 p) (AngleTorus.flatMetric.pos p v hv)
  isVonNBounded p := by
    change Bornology.IsVonNBounded ℝ {v : ℂ | c p * flatInner p v v < 1}
    refine (NormedSpace.isVonNBounded_ball ℝ ℂ (1 + (c p)⁻¹)).subset fun v hv => ?_
    rw [Set.mem_ofPred_eq, flatInner_apply] at hv
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖v‖ ^ 2 = v.re * v.re + v.im * v.im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    by_contra! h2
    have h3 := inv_pos.2 (h0 p)
    have h4 : c p * (c p)⁻¹ = 1 := mul_inv_cancel₀ (h0 p).ne'
    rw [← h1] at hv
    nlinarith [h0 p, mul_le_mul_of_nonneg_left h2 (h0 p).le,
      mul_nonneg (mul_nonneg (h0 p).le (norm_nonneg v)) (sub_nonneg.2 h2)]
  contMDiff := by
    intro x
    rw [Bundle.contMDiffAt_section]
    refine ((hc x).smul (contMDiffAt_const (c := flatInner x))).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
    rw [flatInner_eq x y]
    ext v w
    have h : (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x).symmL ℝ y =
        ContinuousLinearMap.id ℝ ℂ := by
      rw [TangentBundle.symmL_trivializationAt_eq_core hy]
      exact AngleTorus.coordChange_eq_id hy (mem_chart_source ℂ y)
    simp only [TangentSpace] at h
    have hy' : y ∈ (chartAt ℂ x).source ∩ (Bundle.Trivial.trivialization AngleTorus ℝ).baseSet :=
      ⟨hy, Set.mem_univ _⟩
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, h, TangentSpace,
      Bundle.Trivialization.linearMapAt_apply]
    exact congrArg (fun L : ℂ →L[ℝ] ℝ => L w) (if_pos hy')

/-- The form `(v, w) ↦ g(i v, w)` of a scaled metric is the scaled area form. -/
theorem scaledMetric_mul_I {c : AngleTorus → ℝ} (hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ c)
    (h0 : ∀ p, 0 < c p) (p : AngleTorus) (v w : ℂ) :
    (scaledMetric c hc h0).inner p (Complex.I * v) w = c p * (starRingEnd ℂ v * w).im := by
  refine congrArg (c p * ·) ((flatInner_apply p _ _).trans ?_)
  simp
  ring

/-! ### The records -/

/-- The twists fix the circles and the basepoint of the standard diagram. -/
theorem isTwist (a : ℝ) : FloerTheory.MovingStructure.IsTwist cliffordBase (twistDiffeo a) :=
  ⟨isSurfaceComplexStructure_twist cliffordBase.isDiagram.complexStructure a,
    fun _ => funext fun _ => twist_eq_self_of_snd a rfl,
    fun _ => funext fun _ => twist_eq_self_of_fst a rfl,
    twist_eq_self_of_nonneg a (by simp [cliffordBase, AngleTorus.mk])⟩

/-- The record of the standard diagram of genus one whose inclusion is that after a twist, with
the metric of the area form of the embedded surface. -/
abbrev record (a : ℝ) : AnalyticDiagram baseSphere.orientation :=
  { FloerTheory.MovingStructure.twistedDiagram cliffordBase (twistDiffeo a) (isTwist a) with
    metric := scaledMetric (twistDet a) (contMDiff_twistDet a) (twist_det_pos a)
    exists_isNearlySymmetric := by
      obtain ⟨-, ⟨h₁, h₂, h₃, h₄, h₅, h₆, -⟩, -⟩ := cliffordBase.exists_isNearlySymmetric
      refine ⟨complexStructure cliffordBase.SymProduct, ⟨h₁, h₂, h₃, h₄, h₅, h₆, ?_⟩,
        ComplexStructurePath.isNearlySymmetricPathFor_smul_I h₄ _⟩
      exact fun p v w => congrArg (twistDet a p * ·) (AngleTorus.flatMetric_mul_I p v w) }

/-- The path that stays at the complex structure of a record. -/
abbrev recordPath (a : ℝ) : (record a).StructurePath := complexStructurePath (record a).SymProduct

/-- The area of a twist cancels that of its inverse. -/
theorem twistDet_mul_neg (a : ℝ) (p : AngleTorus) :
    twistDet a (twist (-a) p) * twistDet (-a) p = 1 := by
  have h : ∀ w : ℂ, twistDeriv a (twist (-a) p) (twistDeriv (-a) p w) = w := fun w => by
    have hc := mfderiv_comp p ((contMDiff_twist_apply a).mdifferentiable (by simp) (twist (-a) p))
      ((contMDiff_twist_apply (-a)).mdifferentiable (by simp) p)
    rw [show twist a ∘ twist (-a) = id from funext (twistDiffeo a).apply_symm_apply,
      mfderiv_id] at hc
    exact (DFunLike.congr_fun hc w).symm
  have h' := im_conj_mul_map (twistDeriv a (twist (-a) p)) (twistDeriv (-a) p 1)
    (twistDeriv (-a) p Complex.I)
  rw [h, h] at h'
  simpa [twistDet] using h'.symm

/-- The trivial twist has area one. -/
theorem twistDet_zero (p : AngleTorus) : twistDet 0 p = 1 := by
  have h := twistDet_mul_neg 0 p
  rw [neg_zero, twist_zero] at h
  nlinarith [twist_det_pos 0 p, show twistDet 0 p * twistDet 0 p = 1 from h]

/-- The area forms of the records agree on the embedded surface. -/
theorem twistDet_mul_im (a : ℝ) (p : AngleTorus) (v w : ℂ) :
    twistDet a (twist (-a) p) *
        (starRingEnd ℂ (twistDeriv (-a) p v) * twistDeriv (-a) p w).im =
      twistDet 0 p * (starRingEnd ℂ v * w).im := by
  rw [im_conj_mul_map, twistDet_zero, one_mul, ← mul_assoc]
  exact (congrArg (· * _) (twistDet_mul_neg a p)).trans (one_mul _)

/-- The records agree up to their complex structure. -/
theorem agreeUpToStructure_record (a : ℝ) :
    AgreeUpToStructure (X := baseSphere) (record 0) (record a) (twistDiffeo a).symm.toHomeomorph
      (symTwist a) := by
  have hz : twist 0 = id := twist_zero
  have hl : ∀ b : ℝ, (fun i => range ((cliffordBase.inclusion ∘ twist b) ∘ cliffordBase.lower i)) =
      fun i => range (cliffordBase.inclusion ∘ cliffordBase.lower i) := fun b =>
    funext fun i => congrArg (fun c => range (cliffordBase.inclusion ∘ c)) ((isTwist b).lower i)
  have hu : ∀ b : ℝ, (fun i => range ((cliffordBase.inclusion ∘ twist b) ∘ cliffordBase.upper i)) =
      fun i => range (cliffordBase.inclusion ∘ cliffordBase.upper i) := fun b =>
    funext fun i => congrArg (fun c => range (cliffordBase.inclusion ∘ c)) ((isTwist b).upper i)
  refine ⟨⟨rfl, image_id _, image_id _, funext fun p => ?_, ?_, ?_, ?_⟩, carries_symTwist a, ?_, ?_,
    fun p v w => ?_⟩
  · exact congrArg cliffordBase.inclusion
      (((twistDiffeo a).apply_symm_apply p).trans (congrFun hz p).symm)
  · exact congrArg range ((funext fun i => image_id _).trans ((hl 0).trans (hl a).symm))
  · exact congrArg range ((funext fun i => image_id _).trans ((hu 0).trans (hu a).symm))
  · exact (isTwist (-a)).basepoint
  · exact image_singleton.trans (congrArg singleton (isTwist (-a)).basepoint)
  · have hV : ∀ x ∈ cliffordBase.nearDiagonal, 0 ≤ ((pointDiffeo x).1 : ℂ).re := by
      rintro _ ⟨q, hq, rfl⟩
      rw [pointDiffeo_mk]
      exact (one_half_pos.trans hq.1).le
    have hx : ∀ x ∈ cliffordBase.nearDiagonal, ∀ b, symTwist b x = x := fun x hx b =>
      pointDiffeo.injective ((pointDiffeo_symTwist b x).trans (twist_eq_self_of_nonneg _ (hV x hx)))
    refine Set.ext fun x => ⟨fun h => ?_, fun h => ?_⟩
    · exact (symTwist a).injective (hx _ h a) ▸ h
    · exact (congrArg (· ∈ cliffordBase.nearDiagonal) (hx x h a)).mpr h
  · refine (scaledMetric_mul_I (contMDiff_twistDet a) (twist_det_pos a) _ _ _).trans
      (Eq.trans ?_ (scaledMetric_mul_I (contMDiff_twistDet 0) (twist_det_pos 0) _ _ _).symm)
    exact twistDet_mul_im a p v w

/-- The path at the complex structure has regular discs of low index on every record. -/
theorem hasRegularLowDiscs_record (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier)
    (a : ℝ) :
    HasRegularLowDiscs (range ∘ (record a).lower)
      (range ∘ (record a).upper) (Subtype.val '' (record a).spinGenerators s) (recordPath a) := by
  rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ φ - - -
  exact StabilisedVertex.isTransverse ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ φ

/-- **The complex structure moves through regular choices.** -/
theorem areJoinedByRegularChoices_record (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier)
    (a : ℝ) : AreJoinedByRegularChoices (X := baseSphere) s (record 0) (recordPath 0) (record a)
      (recordPath a) := by
  have hr : ∀ b c : ℝ, b = c →
      (⟨record b, recordPath b⟩ : (C : AnalyticDiagram baseSphere.orientation) × C.StructurePath) =
        ⟨record c, recordPath c⟩ := fun b c h => by rw [h]
  refine ⟨ConjugateTorus.isAdmissibleFor_of_marked (record 0) rfl _ s,
    fun t => record (t * a), fun t => recordPath (t * a),
    fun t => (twistDiffeo (t * a)).symm.toHomeomorph, fun t => symTwist (t * a),
    hr _ _ (zero_mul a), hr _ _ (one_mul a),
    fun t _ => ⟨agreeUpToStructure_record (t * a), ?_, hasRegularLowDiscs_record s (t * a)⟩,
    fun t _ => ⟨(twistDiffeo (t * a)).symm.isLocalDiffeomorph,
      fun x => (symTwist (t * a)).isLocalDiffeomorph x.1⟩, ?_, ?_⟩
  · obtain ⟨-, ⟨-, -, -, h, -⟩, -⟩ := cliffordBase.exists_isNearlySymmetric
    exact ComplexStructurePath.isNearlySymmetricPathFor_smul_I h _
  · have hm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × AngleTorus => q.1 * a :=
      (contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst
    exact dependsSmoothly_of_family (ψ := fun t : ℝ => (twistDiffeo (t * a)).symm)
      (contMDiff_twist.comp (hm.neg.prodMk contMDiff_snd))
      (contMDiff_twist.comp (hm.prodMk contMDiff_snd))
      (ComplexStructurePath.contMDiff_tangent_smul_I.comp contMDiff_snd) _ _
  · have hm : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, ℝ) ∞
        fun q : (ℝ × ℝ) × SymmetricProductSpace AngleTorus 1 => q.1.1 * a :=
      (contDiff_fst.mul contDiff_const).contMDiff.comp contMDiff_fst
    have hp : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, ℂ) ∞
        fun q : (ℝ × ℝ) × SymmetricProductSpace AngleTorus 1 => pointDiffeo q.2 :=
      pointDiffeo.contMDiff.comp contMDiff_snd
    exact (dependsSmoothly_of_family (ψ := fun t : ℝ × ℝ => symTwist (t.1 * a))
      (pointDiffeo.symm.contMDiff.comp (contMDiff_twist.comp (hm.neg.prodMk hp)))
      (pointDiffeo.symm.contMDiff.comp (contMDiff_twist.comp (hm.prodMk hp)))
      (ComplexStructurePath.contMDiff_tangent_smul_I.comp contMDiff_snd) _ _)

end FurtherTheory.MovingTorus
