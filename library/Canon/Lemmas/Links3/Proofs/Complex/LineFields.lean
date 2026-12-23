import Canon.Lemmas.Links3.Proofs.Manifold.GluedAtlas
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.LineField
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Published3.Complex.HermitianLineBundle

/-!
# The Hermitian line bundle of a line field

In the proof of the Hodge-Riemann relations a Hermitian line bundle on a compact complex manifold is
a line field: a vector in every chart, such that the vectors of two charts differ by a holomorphic
factor.  It is a Hermitian holomorphic line bundle on the manifold glued from the charts, with the
vectors as local frames.

## Main definitions and results

* `Published3.Links.LineFields.frame`: the vector of a chart at a point of the manifold.
* `Published3.Links.LineFields.bundle`: the Hermitian holomorphic line bundle of a line field.
* `Published3.Links.LineFields.isIsometric_bundle`: it is isometric to every bundle with local
  frames that have the same lengths and differ by the same factors.
* `Published3.Links.LineFields.exists_lineField`: every Hermitian line bundle with a local frame
  over every chart arises in this way.
-/

open HodgeRiemann Set Topology Filter
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Published3.Links

namespace GluedAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {σ : ι}

/-- The glued space is a complex analytic manifold. -/
instance : IsManifold 𝓘(ℂ, Fin d → ℂ) ω (Space X) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩
  have h : ContDiffOn ℂ ω (X.trans σ τ) (X.dom σ τ) :=
    StableMappingClass.Moduli.contDiffOn_omega_of_differentiableOn (X.isOpen_dom σ τ)
      ((X.holomorphic σ τ).differentiableOn (by simp))
  exact (h.congr fun z hz => chart_param_of_mem hz).mono
    (inter_subset_left.trans chart_symm_trans_source.subset)

/-- The inverse of a chart is holomorphic. -/
theorem contMDiff_param_complex : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω (param X σ) :=
  contMDiffOn_univ.1 <| contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (chart_mem_atlas (X := X) (σ := σ)))

/-- A chart is holomorphic. -/
theorem contMDiffOn_chart_complex : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω (chart X σ)
    (range (param X σ)) :=
  (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
    (chart_mem_atlas (X := X) (σ := σ)))).mono (image_univ (f := param X σ)).superset

end GluedAtlas

namespace LineFields

open GluedAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] (L : X.LineField F) {σ τ : ι} {x : Space X}

/-- The vector that a line field has in the chart `σ` at a point of this chart. -/
def frame (σ : ι) (x : Space X) : F := L.vec σ (chart X σ x)

/-- The vectors of a line field are not zero. -/
theorem frame_ne_zero (σ : ι) (x : Space X) : frame L σ x ≠ 0 := L.ne_zero σ _

/-- The quotient of the vectors in two charts at the same point. -/
def ratio (σ τ : ι) (x : Space X) : ℂ :=
  ⟪frame L τ x, frame L σ x⟫_ℂ / ⟪frame L τ x, frame L τ x⟫_ℂ

variable {L} in
/-- The quotient of two vectors is the factor by which they differ. -/
theorem ratio_eq {a : ℂ} (h : frame L σ x = a • frame L τ x) : ratio L σ τ x = a := by
  rw [ratio, h, inner_smul_right,
    mul_div_cancel_right₀ _ (inner_self_ne_zero.2 (frame_ne_zero L τ x))]

/-- Near a point of two charts the vectors in the charts differ by a holomorphic factor. -/
theorem exists_frame_eq {z : Fin d → ℂ} (h : param X τ z ∈ range (param X σ)) :
    ∃ a : (Fin d → ℂ) → ℂ, ContDiffAt ℂ 2 a z ∧
      ∀ᶠ y in 𝓝 z, frame L σ (param X τ y) = a y • frame L τ (param X τ y) := by
  obtain ⟨w, hw⟩ := h
  have hz := (param_eq_param.1 hw.symm).1
  obtain ⟨a, ha, he⟩ := L.exists_factor τ σ z hz
  refine ⟨a, ha, ?_⟩
  filter_upwards [he, (X.isOpen_dom τ σ).mem_nhds hz] with y hy hy'
  rw [frame, frame, chart_param, chart_param_of_mem hy']
  exact hy

/-- At every point of two charts the vectors in the charts differ by their quotient. -/
theorem frame_eq (hx : x ∈ range (param X σ) ∩ range (param X τ)) :
    frame L σ x = ratio L σ τ x • frame L τ x := by
  obtain ⟨hσ, z, rfl⟩ := hx
  obtain ⟨a, -, ha⟩ := exists_frame_eq L hσ
  rw [ratio_eq ha.self_of_nhds, ha.self_of_nhds]

/-- The quotient of the vectors in two charts is holomorphic. -/
theorem contMDiffOn_ratio (σ τ : ι) : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (ratio L σ τ)
    (range (param X σ) ∩ range (param X τ)) := by
  refine StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn
    (isOpenEmbedding_param.isOpen_range.inter isOpenEmbedding_param.isOpen_range) ?_
  rintro _ ⟨hσ, z, rfl⟩
  obtain ⟨a, ha, he⟩ := exists_frame_eq L hσ
  have h : ratio L σ τ =ᶠ[𝓝 (param X τ z)] a ∘ chart X τ := by
    rw [EventuallyEq, ← isOpenEmbedding_param.map_nhds_eq, eventually_map]
    filter_upwards [he] with y hy
    rw [ratio_eq hy, Function.comp_apply, chart_param]
  refine (h.mdifferentiableAt_iff.2 ?_).mdifferentiableWithinAt
  refine MDifferentiableAt.comp _ ?_ ((contMDiffOn_chart_complex.contMDiffAt
    (isOpenEmbedding_param.isOpen_range.mem_nhds ⟨z, rfl⟩)).mdifferentiableAt (by simp))
  rw [chart_param]
  exact ha.contMDiffAt.mdifferentiableAt two_ne_zero

/-- The Hermitian holomorphic line bundle that a line field gives on the glued space.  Its local
frames are the vectors in the charts, and its metric is the norm of these vectors. -/
def bundle : HermitianLineBundle (Fin d → ℂ) (Space X) :=
  .ofTransition (fun σ => range (param X σ)) (fun _ => isOpenEmbedding_param.isOpen_range) index
    (fun _ => ⟨_, chart_symm_index⟩) (ratio L) (contMDiffOn_ratio L)
    (fun σ x _ => ratio_eq (one_smul ℂ (frame L σ x)).symm)
    (fun σ τ υ x hx => (ratio_eq (by
      rw [mul_smul, ← frame_eq L ⟨hx.1.2, hx.2⟩, ← frame_eq L hx.1])).symm)
    (fun σ x => ‖frame L σ x‖ ^ 2)
    (fun σ x _ => pow_pos (norm_pos_iff.2 (frame_ne_zero L σ x)) 2)
    (fun σ => ((L.contDiff_vec σ).norm_sq ℂ).contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
        (chart_mem_atlas (X := X) (σ := σ)))).mono (image_univ (f := param X σ)).superset))
    (fun σ τ x hx => by rw [← mul_pow, ← norm_smul, ← frame_eq L hx])

variable {L} in
/-- The bundle of a line field is isometric to a bundle `L'` if to every chart belongs a local frame
of `L'` on this chart, and these frames have the lengths of the vectors in the charts and differ by
the same factors. -/
theorem isIsometric_bundle {L' : HermitianLineBundle (Fin d → ℂ) (Space X)} (e : ι → L'.Index)
    (hU : ∀ σ, range (param X σ) ⊆ L'.core.baseSet (e σ))
    (hg : ∀ σ τ, ∀ x ∈ range (param X σ) ∩ range (param X τ),
      frame L σ x = L'.transition (e σ) (e τ) x • frame L τ x)
    (hh : ∀ σ, ∀ x ∈ range (param X σ), ‖frame L σ x‖ ^ 2 = L'.normSq (e σ) x) :
    (bundle L).IsIsometric L' :=
  ⟨fun σ => L'.transition (e σ),
    fun σ i => (L'.contMDiffOn_transition (e σ) i).mono (inter_subset_inter_left _ (hU σ)),
    fun σ τ i j x hx => by
      have h : (bundle L).transition σ τ x = L'.transition (e σ) (e τ) x :=
        (mul_one (ratio L σ τ x)).trans (ratio_eq (hg σ τ x hx.1.1))
      rw [h, L'.transition_mul (hU σ hx.1.1.1) hx.1.2 hx.2,
        L'.transition_mul (hU σ hx.1.1.1) (hU τ hx.1.1.2) hx.2],
    fun σ i x hx => (hh σ x hx.1).trans (L'.normSq_eq (e σ) i x ⟨hU σ hx.1, hx.2⟩)⟩

section Converse

variable (L' : HermitianLineBundle (Fin d → ℂ) (Space X)) (e : ι → L'.Index)

/-- The square root of the sum of the squares of the bump functions in the chart `σ`. -/
def weight (X : ChartAtlas ι d) (σ : ι) (z : Fin d → ℂ) : ℝ := √(∑ υ, X.bump υ σ z ^ 2)

/-- The sum of the squares of the bump functions is positive. -/
theorem sum_sq_bump_pos (σ : ι) (z : Fin d → ℂ) : 0 < ∑ υ, X.bump υ σ z ^ 2 := by
  refine (Finset.sum_nonneg fun υ _ => sq_nonneg _).lt_of_ne fun h => one_ne_zero (α := ℝ) ?_
  rw [← X.sum_bump σ z]
  exact Finset.sum_eq_zero fun υ hυ => pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun υ _ => sq_nonneg _).1 h.symm υ hυ)

/-- The vector of the line of a bundle in the chart `σ`: its coordinates are those of the local
frame over this chart in the frames over all charts, cut off by the bump functions. -/
def lineVec (σ : ι) (z : Fin d → ℂ) : EuclideanSpace ℂ ι := WithLp.toLp 2 fun υ =>
  ((X.bump υ σ z / weight X σ z * √(L'.normSq (e υ) (param X σ z)) : ℝ) : ℂ) *
    L'.transition (e σ) (e υ) (param X σ z)

variable {L' e} (hU : ∀ σ, range (param X σ) ⊆ L'.core.baseSet (e σ))
include hU

/-- A point at which a bump function is not zero lies in the domain of the local frame. -/
theorem mem_baseSet_of_bump_ne_zero {σ υ : ι} {z : Fin d → ℂ} (h : X.bump υ σ z ≠ 0) :
    param X σ z ∈ L'.core.baseSet (e υ) :=
  hU υ ⟨_, param_trans (X.tsupport_bump υ σ (subset_tsupport _ h))⟩

/-- The length of the vector is that of the local frame. -/
theorem norm_sq_lineVec (σ : ι) (z : Fin d → ℂ) :
    ‖lineVec L' e σ z‖ ^ 2 = L'.normSq (e σ) (param X σ z) := by
  have hs := sum_sq_bump_pos (X := X) σ z
  rw [EuclideanSpace.norm_sq_eq]
  have h : ∀ υ, ‖lineVec L' e σ z υ‖ ^ 2 =
      X.bump υ σ z ^ 2 / (∑ υ, X.bump υ σ z ^ 2) * L'.normSq (e σ) (param X σ z) := fun υ => by
    by_cases h0 : X.bump υ σ z = 0
    · simp [lineVec, h0]
    · have hυ := mem_baseSet_of_bump_ne_zero hU h0
      rw [L'.normSq_eq (e σ) (e υ) _ ⟨hU σ ⟨z, rfl⟩, hυ⟩]
      change ‖((X.bump υ σ z / weight X σ z * √(L'.normSq (e υ) (param X σ z)) : ℝ) : ℂ) *
        L'.transition (e σ) (e υ) (param X σ z)‖ ^ 2 = _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, div_pow, weight,
        Real.sq_sqrt hs.le, Real.sq_sqrt (L'.normSq_pos _ _ hυ).le, HermitianLineBundle.transition]
      ring
  rw [Finset.sum_congr rfl fun υ _ => h υ, ← Finset.sum_mul, ← Finset.sum_div, div_self hs.ne',
    one_mul]

/-- The vector is smooth. -/
theorem contDiff_lineVec (σ : ι) : ContDiff ℝ ∞ (lineVec L' e σ) := by
  refine (contDiff_piLp 2).2 fun υ => contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport (X.bump υ σ)
  · have hz' := X.tsupport_bump υ σ hz
    have hmem : ∀ᶠ y in 𝓝 z, param X σ y ∈ L'.core.baseSet (e υ) := by
      filter_upwards [(X.isOpen_dom σ υ).mem_nhds hz'] with y hy
      exact hU υ ⟨_, param_trans hy⟩
    have hx : param X σ z ∈ L'.core.baseSet (e υ) := hmem.self_of_nhds
    have h1 : ContDiffAt ℝ ∞ (fun y => L'.normSq (e υ) (param X σ y)) z :=
      (((L'.contMDiffOn_normSq (e υ)).contMDiffAt ((L'.core.isOpen_baseSet _).mem_nhds hx)).comp z
        contMDiff_param.contMDiffAt).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun y => L'.transition (e σ) (e υ) (param X σ y)) z :=
      ((((L'.contMDiffOn_transition (e σ) (e υ)).contMDiffAt
        (((L'.core.isOpen_baseSet _).inter (L'.core.isOpen_baseSet _)).mem_nhds
          ⟨hU σ ⟨z, rfl⟩, hx⟩)).comp z
            contMDiff_param_complex.contMDiffAt).contDiffAt.restrict_scalars ℝ).of_le le_top
    have h3 : ContDiffAt ℝ ∞ (weight X σ) z := ContDiffAt.sqrt
      (ContDiff.sum fun κ _ => (X.bump_smooth κ σ).pow 2).contDiffAt (sum_sq_bump_pos σ z).ne'
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z (((X.bump_smooth υ σ).contDiffAt.div h3
      (Real.sqrt_pos.2 (sum_sq_bump_pos σ z)).ne').mul
        (h1.sqrt (L'.normSq_pos _ _ hx).ne'))).mul h2
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
    simp [lineVec, hy]

/-- The vectors in two charts differ by the transition function. -/
theorem lineVec_trans {σ τ : ι} {z : Fin d → ℂ} (hz : z ∈ X.dom σ τ) :
    lineVec L' e τ (X.trans σ τ z) =
      L'.transition (e τ) (e σ) (param X σ z) • lineVec L' e σ z := by
  have hb : ∀ υ, X.bump υ τ (X.trans σ τ z) = X.bump υ σ z := fun υ => X.bump_trans υ σ τ z hz
  have hw : weight X τ (X.trans σ τ z) = weight X σ z := by simp only [weight, hb]
  ext υ
  change ((X.bump υ τ (X.trans σ τ z) / weight X τ (X.trans σ τ z) *
      √(L'.normSq (e υ) (param X τ (X.trans σ τ z))) : ℝ) : ℂ) *
        L'.transition (e τ) (e υ) (param X τ (X.trans σ τ z)) =
      L'.transition (e τ) (e σ) (param X σ z) *
        (((X.bump υ σ z / weight X σ z * √(L'.normSq (e υ) (param X σ z)) : ℝ) : ℂ) *
          L'.transition (e σ) (e υ) (param X σ z))
  rw [hb, hw, param_trans hz]
  by_cases h0 : X.bump υ σ z = 0
  · simp [h0]
  · rw [← L'.transition_mul (hU τ ⟨_, param_trans hz⟩) (hU σ ⟨z, rfl⟩)
      (mem_baseSet_of_bump_ne_zero hU h0)]
    ring

/-- **Every Hermitian holomorphic line bundle with a local frame over every chart** is, up to
isometry, the bundle of a line field. -/
theorem exists_lineField : ∃ L : X.LineField (EuclideanSpace ℂ ι), (bundle L).IsIsometric L' := by
  refine ⟨⟨lineVec L' e, contDiff_lineVec hU, fun σ z h => ?_, fun σ τ z hz =>
    ⟨fun y => L'.transition (e τ) (e σ) (param X σ y), ?_, ?_⟩⟩, isIsometric_bundle e hU ?_ ?_⟩
  · have h1 := norm_sq_lineVec hU σ z
    rw [h, norm_zero, zero_pow two_ne_zero] at h1
    exact (L'.normSq_pos _ _ (hU σ ⟨z, rfl⟩)).ne h1
  · exact (((L'.contMDiffOn_transition (e τ) (e σ)).contMDiffAt
      (((L'.core.isOpen_baseSet _).inter (L'.core.isOpen_baseSet _)).mem_nhds
        ⟨hU τ ⟨_, param_trans hz⟩, hU σ ⟨z, rfl⟩⟩)).comp z
          contMDiff_param_complex.contMDiffAt).contDiffAt.of_le le_top
  · filter_upwards [(X.isOpen_dom σ τ).mem_nhds hz] with y hy
    exact lineVec_trans hU hy
  · rintro σ τ _ ⟨⟨z, rfl⟩, hτ⟩
    have hz : z ∈ X.dom σ τ := by
      obtain ⟨w, hw⟩ := hτ
      exact (param_eq_param.1 hw.symm).1
    change lineVec L' e σ (chart X σ (param X σ z)) =
      L'.transition (e σ) (e τ) (param X σ z) • lineVec L' e τ (chart X τ (param X σ z))
    rw [chart_param, chart_param_of_mem hz, lineVec_trans hU hz, smul_smul,
      L'.transition_mul (hU σ ⟨z, rfl⟩) (hU τ hτ) (hU σ ⟨z, rfl⟩),
      L'.transition_self (hU σ ⟨z, rfl⟩), one_smul]
  · rintro σ _ ⟨z, rfl⟩
    change ‖lineVec L' e σ (chart X σ (param X σ z))‖ ^ 2 = _
    rw [chart_param, norm_sq_lineVec hU]

end Converse

end LineFields

end Published3.Links
