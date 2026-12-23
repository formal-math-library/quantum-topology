/-
Operators on the half plane with marked points whose index is not negative become onto after a
change of the term of order zero.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.OpenTests
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Operator
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Regularity
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Representative
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.SurjectiveChange
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.TestFunctionals

/-!
# Operators that become onto

A solution of a Cauchy-Riemann system that is not zero is not zero at an inner point, so that terms
of order zero with small support there carry it into any direction.  A functional that annihilates
the range and these images vanishes by unique continuation.  So an operator whose index is not
negative becomes onto after a change of its term of order zero in a compact part of the open half
plane.

## Main results

* `ScaledHalfPlane.eq_zero_of_annihilates`: functionals that vanish.
* `ScaledHalfPlane.exists_surjective_operator`: the change.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
open KnotContact (upperHalf)
open FloerAnalysis

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {X : Finset ℂ} {C M : ℝ} {w : ℂ → ℝ} {F : ℝ → Submodule ℝ (Fin d → ℂ)}
  {B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}

/-- Multiplication by the scale is bounded on the maps with support in a compact part of the open
half plane. -/
theorem exists_eLpNorm_scale_smul_le (hX : IsMarking X) (hw : IsWeight X C w) {K : Set ℂ}
    (hK : IsCompact K) (hKi : K ⊆ {z | 0 < z.im}) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ g : ℂ → Fin d → ℂ, Continuous g → tsupport g ⊆ K →
      MemLp (fun z => scale X z • g z) 4 (area X w) ∧
        (eLpNorm (fun z => scale X z • g z) 4 (area X w)).toReal ≤
          c * (eLpNorm g 4 volume).toReal := by
  have hKX := subset_diff_of_pos hX hKi
  have hs : ContinuousOn (scale X) K := (continuousOn_scale hX).mono hKX
  obtain ⟨c, hc⟩ : ∃ c, ∀ z ∈ K, ‖w z * (√(scale X z))⁻¹ * scale X z‖ ≤ c :=
    hK.exists_bound_of_continuousOn ((((hw.contDiffOn.continuousOn.mono hKX).mul
      (hs.sqrt.inv₀ fun z hz => (Real.sqrt_pos.2 (scale_pos hX.1 (hKX hz).2)).ne')).mul hs))
  refine ⟨|c|, abs_nonneg c, fun g hg hgK => ?_⟩
  have hgc : HasCompactSupport g := hK.of_isClosed_subset (isClosed_tsupport g) hgK
  have hle : eLpNorm (fun z => scale X z • g z) 4 (area X w) ≤
      ENNReal.ofReal |c| * eLpNorm g 4 volume := by
    rw [eLpNorm_area hX hw]
    refine (eLpNorm_restrict_le _ _ _ _).trans
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun z => ?_) 4)
    by_cases hz : z ∈ tsupport g
    · rw [smul_smul, norm_smul]
      exact mul_le_mul_of_nonneg_right ((hc z (hgK hz)).trans (le_abs_self c)) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hfin : ENNReal.ofReal |c| * eLpNorm g 4 volume < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hg.memLp_of_hasCompactSupport hgc).2
  refine ⟨⟨(aestronglyMeasurable_of_continuousOn ((continuousOn_scale hX).smul
    hg.continuousOn)).mono_ac (area_absolutelyContinuous X w), hle.trans_lt hfin⟩, ?_⟩
  rw [← ENNReal.toReal_ofReal (abs_nonneg c), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hfin.ne hle

/-- A map that is continuous off the marked points and vanishes outside a compact part of the open
half plane lies in `L⁴`. -/
theorem memLp_area_of_support {E : Type*} [NormedAddCommGroup E] (hX : IsMarking X)
    (hw : IsWeight X C w) {g : ℂ → E} (hg : ContinuousOn g (upperHalf \ X)) {K : Set ℂ}
    (hK : IsCompact K) (hKi : K ⊆ {z | 0 < z.im}) (h0 : ∀ z ∉ K, g z = 0) :
    MemLp g 4 (area X w) := by
  obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn (hg.mono (subset_diff_of_pos hX hKi))
  have := isFiniteMeasure_restrict.2 (area_lt_top hw hK (subset_diff_of_pos hX hKi)).ne
  have h := MemLp.of_bound (p := 4) (μ := (area X w).restrict K)
    ((aestronglyMeasurable_of_continuousOn hg).mono_ac (area_absolutelyContinuous X w)).restrict c
    (ae_restrict_of_forall_mem hK.measurableSet hc)
  rwa [← memLp_indicator_iff_restrict hK.measurableSet,
    indicator_eq_self.2 (Function.support_subset_iff'.2 h0)] at h

/-- An element of the kernel that is not zero has a smooth representative inside the half plane that
is not zero. -/
theorem exists_ne_zero_of_operator_eq_zero (hX : IsMarking X) (hw : IsWeight X C w)
    (hB : ContDiffOn ℝ ∞ B (upperHalf \ X)) (hBb : GLUA.IsBoundedField (area X w) (symbol X B))
    {k : sections X w F} (hk : operator X w F B k = 0) (hk0 : k ≠ 0) :
    ∃ v : ℂ → Fin d → ℂ, (∀ z : ℂ, 0 < z.im → ContDiffAt ℝ ∞ v z) ∧
      (fun z => (k.1 z).1) =ᵐ[area X w] v ∧ ∃ z : ℂ, 0 < z.im ∧ v z ≠ 0 := by
  obtain ⟨_, _, h⟩ := exists_representative d X.card C
  obtain ⟨v, hv, -, hkv, -⟩ := h X w hX le_rfl hw F k
  have hvs (z : ℂ) (hz : 0 < z.im) : ContDiffAt ℝ ∞ v z :=
    (contDiffAt_of_equation hX hw hB hBb (f := 0) contDiffOn_const (by
      rw [hk]
      filter_upwards [Lp.coeFn_zero (Fin d → ℂ) 4 (area X w)] with z hz
      rw [hz, Pi.zero_apply, smul_zero]) hv hkv hz).1
  refine ⟨v, hvs, hkv, ?_⟩
  by_contra! h0
  refine hk0 (Subtype.ext (Lp.eq_zero_iff_ae_eq_zero.2 ?_))
  filter_upwards [ae_eq_jet hX hw hkv hvs, ae_pos_area X w] with z hz hz'
  have h1 : v =ᶠ[𝓝[upperHalf] z] fun _ => 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz')] with y hy using h0 y hy
  rw [hz, jet, h1.fderivWithin_eq (h0 z hz'), h0 z hz']
  simp

/-- The smooth maps with compact support in the open half plane are sections. -/
theorem exists_operator_eq (hX : IsMarking X) (hw : IsWeight X C w)
    (hBb : GLUA.IsBoundedField (area X w) (symbol X B)) {ξ : ℂ → Fin d → ℂ} (hξ : ContDiff ℝ ∞ ξ)
    (hc : HasCompactSupport ξ) (hs : tsupport ξ ⊆ {z | 0 < z.im}) :
    ∃ η : sections X w F, operator X w F B η =ᵐ[area X w] fun z =>
      scale X z • (fderiv ℝ ξ z 1 + Complex.I • fderiv ℝ ξ z Complex.I + B z (ξ z)) := by
  have h0 (z : ℂ) (hz : z ∉ tsupport ξ) : jet X ξ z = 0 := by
    have h1 : ξ =ᶠ[𝓝[upperHalf] z] fun _ => 0 :=
      (notMem_tsupport_iff_eventuallyEq.1 hz).filter_mono nhdsWithin_le_nhds
    have h2 : ξ z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp [jet, h1.fderivWithin_eq h2, h2]
  obtain ⟨η, hη⟩ := exists_section (F := F) hX hξ.contDiffOn (fun s _ => by
    rw [image_eq_zero_of_notMem_tsupport fun h => (hs h).ne' (Complex.ofReal_im s)]
    exact zero_mem _) (memLp_area_of_support hX hw (continuousOn_jet hX hξ.contDiffOn) hc hs h0)
  refine ⟨η, ?_⟩
  filter_upwards [coeFn_operator hBb η, hη, ae_mem_area X w] with z h1 h2 hz
  rw [h1, h2, jet, (hξ.differentiable (by simp) z).fderivWithin (uniqueDiffOn_upperHalf z hz.1),
    smul_add, smul_add, add_comm, smul_comm _ Complex.I]
  rfl

/-- A functional that annihilates the range of an operator, and the images of an element of its
kernel under the terms of order zero with compact support in the open half plane, vanishes. -/
theorem eq_zero_of_annihilates (hX : IsMarking X) (hw : IsWeight X C w)
    (hB : ContDiffOn ℝ ∞ B (upperHalf \ X)) (hBb : GLUA.IsBoundedField (area X w) (symbol X B))
    {k : sections X w F} (hk : operator X w F B k = 0) (hk0 : k ≠ 0)
    {Λ : Lp (Fin d → ℂ) 4 (area X w) →L[ℝ] ℝ} (hΛ : ∀ ξ, Λ (operator X w F B ξ) = 0)
    (hb : ∀ b : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ, ContDiff ℝ ∞ b → HasCompactSupport b →
      tsupport b ⊆ {z | 0 < z.im} → ∀ g : Lp (Fin d → ℂ) 4 (area X w),
        g =ᵐ[area X w] (fun z => scale X z • b z (k.1 z).1) → Λ g = 0) : Λ = 0 := by
  obtain ⟨v, hv, hkv, z₀, hz₀, hvz₀⟩ := exists_ne_zero_of_operator_eq_zero hX hw hB hBb hk hk0
  have hpos : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  refine eq_zero_of_openTests hX hw fun f hf hfc hfs hfm => ?_
  -- a bounded convex open set
  have hKc : IsCompact (insert z₀ (tsupport f)) := hfc.isCompact.insert z₀
  obtain ⟨δ, hδ, hKδ⟩ := hKc.exists_forall_le' Complex.continuous_im.continuousOn
    (insert_subset hz₀ hfs)
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_ball 0
  set Ω : Set ℂ := {z | δ / 2 < z.im} ∩ Metric.ball 0 R with hΩ
  set K : Set ℂ := {z | δ / 2 ≤ z.im} ∩ Metric.closedBall 0 R
  have hΩo : IsOpen Ω := (isOpen_lt continuous_const Complex.continuous_im).inter Metric.isOpen_ball
  have hΩK : Ω ⊆ K := inter_subset_inter (fun z (hz : δ / 2 < z.im) => hz.le)
    Metric.ball_subset_closedBall
  have hK : IsCompact K := (isCompact_closedBall 0 R).inter_left
    (isClosed_le continuous_const Complex.continuous_im)
  have hKi : K ⊆ {z | 0 < z.im} := fun z hz => (half_pos hδ).trans_le hz.1
  have hΩX := subset_diff_of_pos hX (hΩK.trans hKi)
  have hsub : insert z₀ (tsupport f) ⊆ Ω := fun z hz =>
    ⟨(half_lt_self hδ).trans_le (hKδ z hz), hR hz⟩
  obtain ⟨c, hc, hcg⟩ := exists_eLpNorm_scale_smul_le (d := d) hX hw hK hKi
  have hmem (g : continuousTests (Fin d → ℂ) Ω) :
      MemLp (fun z => scale X z • g.1 z) 4 (area X w) := (hcg g.1 g.2.1 (g.2.2.2.trans hΩK)).1
  let l : continuousTests (Fin d → ℂ) Ω →ₗ[ℝ] ℝ :=
    { toFun := fun g => Λ ((hmem g).toLp _)
      map_add' := fun g g' => by
        rw [← map_add, ← MemLp.toLp_add]
        congr 2
        exact funext fun z => smul_add _ _ _
      map_smul' := fun a g => by
        rw [RingHom.id_apply, ← map_smul, ← MemLp.toLp_const_smul]
        congr 2
        exact funext fun z => smul_comm (scale X z) a (g.1 z) }
  have hl (g : continuousTests (Fin d → ℂ) Ω) :
      |l g| ≤ ‖Λ‖ * c * (eLpNorm (g : ℂ → Fin d → ℂ) (4 : ℝ≥0) volume).toReal := by
    refine (Λ.le_opNorm _).trans ?_
    rw [Lp.norm_toLp, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcg g.1 g.2.1 (g.2.2.2.trans hΩK)).2 (norm_nonneg Λ)
  have hl0 : l = 0 := by
    refine eq_zero_of_annihilates_terms hΩo ((convex_halfSpace_im_gt _).inter
      (convex_ball _ _)).isPreconnected (hB.continuousOn.mono hΩX) (p := 4) (by norm_num)
      (by positivity) hl (fun ξ hξ hξc hξs g hg => ?_)
      (fun z hz => (hv z (hKi (hΩK hz))).continuousAt.continuousWithinAt) (hsub (mem_insert _ _))
      hvz₀ fun b hbs hbc hbΩ g hg => hb b hbs hbc (hbΩ.trans (hΩK.trans hKi)) _ ?_
    · obtain ⟨η, hη⟩ := exists_operator_eq (F := F) hX hw hBb hξ hξc (hξs.trans (hΩK.trans hKi))
      rw [← hΛ η]
      refine congrArg Λ (Lp.ext ?_)
      filter_upwards [(hmem g).coeFn_toLp, hη] with z h1 h2
      rw [h1, h2, hg]
    · filter_upwards [(hmem g).coeFn_toLp, hkv] with y h1 h2
      rw [h1, hg, h2]
  have hfΩ : tsupport (fun z => (scale X z)⁻¹ • f z) ⊆ Ω :=
    (tsupport_smul_subset_right _ _).trans ((subset_insert _ _).trans hsub)
  let g : continuousTests (Fin d → ℂ) Ω := ⟨fun z => (scale X z)⁻¹ • f z,
    continuous_of_tsupport fun z hz => ((contDiffAt_scale hX.1 (hΩX (hfΩ hz)).2).continuousAt.inv₀
      (scale_pos hX.1 (hΩX (hfΩ hz)).2).ne').smul hf.continuousAt,
    hfc.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _), hfΩ⟩
  have hg : l g = 0 := by rw [hl0, LinearMap.zero_apply]
  rw [← hg]
  refine congrArg Λ (Lp.ext ?_)
  filter_upwards [hfm.coeFn_toLp, (hmem g).coeFn_toLp, ae_mem_area X w] with z h1 h2 hz
  rw [h1, h2, smul_inv_smul₀ (scale_pos hX.1 hz.2).ne']

/-- The operators given by a smooth term of order zero with compact support in the open half
plane. -/
def terms (X : Finset ℂ) (w : ℂ → ℝ) (F : ℝ → Submodule ℝ (Fin d → ℂ)) :
    Submodule ℝ (sections X w F →L[ℝ] Lp (Fin d → ℂ) 4 (area X w)) where
  carrier := {P | ∃ b : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ, ContDiff ℝ ∞ b ∧
    (∃ K, IsCompact K ∧ K ⊆ {z | 0 < z.im} ∧ ∀ z ∉ K, b z = 0) ∧
    ∀ ξ, P ξ =ᵐ[area X w] fun z => scale X z • b z (ξ.1 z).1}
  add_mem' := by
    rintro P P' ⟨b, hb, ⟨K, hK, hKi, h0⟩, hP⟩ ⟨b', hb', ⟨K', hK', hKi', h0'⟩, hP'⟩
    refine ⟨b + b', hb.add hb', ⟨K ∪ K', hK.union hK', union_subset hKi hKi', fun z hz => ?_⟩,
      fun ξ => ?_⟩
    · rw [mem_union, not_or] at hz
      rw [Pi.add_apply, h0 z hz.1, h0' z hz.2, add_zero]
    · filter_upwards [Lp.coeFn_add (P ξ) (P' ξ), hP ξ, hP' ξ] with z h1 h2 h3
      rw [add_apply, h1, Pi.add_apply, h2, h3, ← smul_add]
      rfl
  zero_mem' := ⟨0, contDiff_const, ⟨∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩, fun ξ => by
    filter_upwards [Lp.coeFn_zero (Fin d → ℂ) 4 (area X w)] with z hz
    rw [zero_apply, hz]
    exact (smul_zero _).symm⟩
  smul_mem' := by
    rintro c P ⟨b, hb, ⟨K, hK, hKi, h0⟩, hP⟩
    refine ⟨c • b, hb.const_smul c, ⟨K, hK, hKi, fun z hz => ?_⟩, fun ξ => ?_⟩
    · rw [Pi.smul_apply, h0 z hz]
      exact ContinuousLinearMap.ext fun _ => smul_zero c
    · filter_upwards [Lp.coeFn_smul c (P ξ), hP ξ] with z h1 h2
      rw [smul_apply, h1, Pi.smul_apply, h2, smul_comm]
      rfl

/-- A change with compact support in the open half plane keeps a term of order zero bounded. -/
theorem exists_scale_mul_norm_add_le (hX : IsMarking X)
    {b : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} (hM : ∀ z ∈ upperHalf \ X, scale X z * ‖B z‖ ≤ M)
    (hb : Continuous b) {K : Set ℂ} (hK : IsCompact K) (hKi : K ⊆ {z | 0 < z.im})
    (h0 : ∀ z ∉ K, b z = 0) : ∃ M', ∀ z ∈ upperHalf \ X, scale X z * ‖(B + b) z‖ ≤ M' := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ z ∈ K, ‖scale X z • b z‖ ≤ c := hK.exists_bound_of_continuousOn
    (((continuousOn_scale hX).mono (subset_diff_of_pos hX hKi)).smul hb.continuousOn)
  refine ⟨M + |c|, fun z hz => ?_⟩
  have h1 := scale_pos hX.1 hz.2
  have h2 : scale X z * ‖b z‖ ≤ |c| := by
    by_cases hzK : z ∈ K
    · rw [← Real.norm_of_nonneg h1.le, ← norm_smul]
      exact (hc z hzK).trans (le_abs_self c)
    · rw [h0 z hzK, norm_zero, mul_zero]
      exact abs_nonneg c
  calc _ ≤ scale X z * (‖B z‖ + ‖b z‖) := by gcongr; exact norm_add_le _ _
    _ ≤ _ := by rw [mul_add]; exact add_le_add (hM z hz) h2

/-- Terms of order zero with compact support in the open half plane change an operator by a bounded
one. -/
theorem coeFn_operator_add (hX : IsMarking X) (hB : ContinuousOn B (upperHalf \ X))
    (hM : ∀ z ∈ upperHalf \ X, scale X z * ‖B z‖ ≤ M) {b : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
    (hb : Continuous b) {K : Set ℂ} (hK : IsCompact K) (hKi : K ⊆ {z | 0 < z.im})
    (h0 : ∀ z ∉ K, b z = 0) (ξ : sections X w F) :
    operator X w F (B + b) ξ =ᵐ[area X w] fun z =>
      operator X w F B ξ z + scale X z • b z (ξ.1 z).1 := by
  obtain ⟨M', hM'⟩ := exists_scale_mul_norm_add_le hX hM hb hK hKi h0
  have hBb : GLUA.IsBoundedField (area X w) (symbol X (B + b)) :=
    isBoundedField_symbol hX (hB.add hb.continuousOn) hM'
  filter_upwards [coeFn_operator hBb ξ, coeFn_operator (isBoundedField_symbol hX hB hM) ξ]
    with z h1 h2
  simp only [h1, h2, symbol, ContinuousLinearMap.coprod_apply, Pi.add_apply, smul_apply, add_apply,
    smul_add]
  exact add_right_comm _ _ _

/-- An operator changed by one of these terms. -/
theorem operator_add (hX : IsMarking X) (hB : ContinuousOn B (upperHalf \ X))
    (hM : ∀ z ∈ upperHalf \ X, scale X z * ‖B z‖ ≤ M) {b : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
    (hb : Continuous b) {K : Set ℂ} (hK : IsCompact K) (hKi : K ⊆ {z | 0 < z.im})
    (h0 : ∀ z ∉ K, b z = 0) {P : sections X w F →L[ℝ] Lp (Fin d → ℂ) 4 (area X w)}
    (hP : ∀ ξ, P ξ =ᵐ[area X w] fun z => scale X z • b z (ξ.1 z).1) :
    operator X w F B + P = operator X w F (B + b) := by
  ext1 ξ
  refine Lp.ext ?_
  filter_upwards [coeFn_operator_add hX hB hM hb hK hKi h0 ξ, hP ξ,
    Lp.coeFn_add (operator X w F B ξ) (P ξ)] with z h1 h2 h3
  rw [h1, add_apply, h3, Pi.add_apply, h2]

/-- A functional that annihilates the range and an element of the kernel that is not zero are paired
by some term of order zero. -/
theorem exists_mem_terms_ne_zero (hX : IsMarking X) (hw : IsWeight X C w)
    (hB : ContDiffOn ℝ ∞ B (upperHalf \ X)) (hM : ∀ z ∈ upperHalf \ X, scale X z * ‖B z‖ ≤ M)
    {k : sections X w F} (hk : operator X w F B k = 0) (hk0 : k ≠ 0)
    {Λ : Lp (Fin d → ℂ) 4 (area X w) →L[ℝ] ℝ} (hΛ0 : Λ ≠ 0)
    (hΛ : ∀ ξ, Λ (operator X w F B ξ) = 0) : ∃ P ∈ terms X w F, Λ (P k) ≠ 0 := by
  by_contra! h
  refine hΛ0 (eq_zero_of_annihilates hX hw hB (isBoundedField_symbol hX hB.continuousOn hM) hk hk0
    hΛ fun b hb hbc hbi g hg => ?_)
  have hb0 (z : ℂ) (hz : z ∉ tsupport b) : b z = 0 := image_eq_zero_of_notMem_tsupport hz
  have h1 (ξ : sections X w F) : (operator X w F (B + b) - operator X w F B) ξ =ᵐ[area X w]
      fun z => scale X z • b z (ξ.1 z).1 := by
    filter_upwards [Lp.coeFn_sub (operator X w F (B + b) ξ) (operator X w F B ξ),
      coeFn_operator_add hX hB.continuousOn hM hb.continuous hbc.isCompact hbi hb0 ξ]
      with z h1 h2
    rw [sub_apply, h1, Pi.sub_apply, h2, add_sub_cancel_left]
  rw [← h _ ⟨b, hb, ⟨_, hbc.isCompact, hbi, hb0⟩, h1⟩]
  exact congrArg Λ (Lp.ext (hg.trans (h1 k).symm))

/-- **An operator whose index is not negative becomes onto** after a change of its term of order
zero in a compact part of the open half plane. -/
theorem exists_surjective_operator (hX : IsMarking X) (hw : IsWeight X C w)
    (hB : ContDiffOn ℝ ∞ B (upperHalf \ X))
    (hM : ∀ z ∈ upperHalf \ X, scale X z * ‖B z‖ ≤ M) (hF : (operator X w F B).IsFredholm)
    (hi : 0 ≤ (operator X w F B).toLinearMap.index) :
    ∃ (B' : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (K : Set ℂ), IsCompact K ∧ K ⊆ {z | 0 < z.im} ∧
      (∀ z ∉ K, B' z = B z) ∧ ContDiffOn ℝ ∞ B' (upperHalf \ X) ∧
      Function.Surjective (operator X w F B') := by
  have : CompleteSpace (sections X w F) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨P, ⟨b, hb, ⟨K, hK, hKi, hK0⟩, hP⟩, hs⟩ := exists_surjective_add hF hi (terms X w F)
    fun k hk hk0 Λ hΛ0 hΛ => exists_mem_terms_ne_zero hX hw hB hM hk hk0 hΛ0 hΛ
  refine ⟨B + b, K, hK, hKi, fun z hz => ?_, hB.add hb.contDiffOn, ?_⟩
  · rw [Pi.add_apply, hK0 z hz, add_zero]
  · rwa [← operator_add hX hB.continuousOn hM hb.continuous hK hKi hK0 hP]

end ScaledHalfPlane

end
