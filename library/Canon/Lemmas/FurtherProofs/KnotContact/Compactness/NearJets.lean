/-
Near curves for the members of a family of targets have near derivatives.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylinderWindow
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.UniformLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Piece

/-!
# Near curves have near derivatives

If two curves on a half disc are near each other in the cylindrical metric, and the gradient of one
of them is bounded at the scale of the radius, then their derivatives at the centre are near each
other at this scale.  For in coordinates in which the radius is one, sequences of such curves have
subsequences with one common limit, to which they converge with all derivatives.

## Main results

* `KnotContact.Compactness.jetDist_rescale`: the distance of derivatives in affine coordinates.
* `KnotContact.Compactness.IsFamily.exists_jetDist_le`: near curves have near derivatives.
-/

open Filter Metric Set Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.Compactness

open Gluing (jetDist)

/-- Covectors that come near to convergent ones converge. -/
theorem tendsto_of_tendsto_relDist {α : Type*} {l : Filter α} {x y : α → Phase} {x₀ : Phase}
    (hx₀ : x₀.2 ≠ 0) (hx : Tendsto x l (𝓝 x₀))
    (h : Tendsto (fun n => relDist (y n) (x n)) l (𝓝 0)) : Tendsto y l (𝓝 x₀) := by
  have h₁ : Tendsto (fun n => y n - x n) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using h.mul (hx.snd_nhds.norm.const_add 1))
    filter_upwards [hx.snd_nhds.eventually_ne hx₀] with n hn
    have h₂ := norm_snd_sub_le hn (y n)
    have h₃ := relDist_nonneg (y n) (x n)
    have h₄ : ‖(y n).1 - (x n).1‖ ≤ relDist (y n) (x n) := le_add_of_nonneg_right (by positivity)
    refine max_le (?_ : ‖(y n).1 - (x n).1‖ ≤ _) (?_ : ‖(y n).2 - (x n).2‖ ≤ _) <;>
      nlinarith [norm_nonneg (x n).2]
  simpa using h₁.add hx

/-- The distance of two maps in affine coordinates, when the covectors are scaled. -/
theorem jetDist_rescale {u u' : ℂ → Phase} {D D' : Set ℂ}
    (hu : ContDiffOn ℝ ∞ u (D ∩ upperHalf)) (hu' : ContDiffOn ℝ ∞ u' (D ∩ upperHalf))
    (hD : IsOpen D) (hD' : IsOpen D') {b : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hm : MapsTo (fun ζ => b + r * ζ) (D' ∩ upperHalf) (D ∩ upperHalf)) {ζ : ℂ}
    (hζ : ζ ∈ D' ∩ upperHalf) :
    jetDist 1 (fun ζ => scaleFibre s (u (b + r * ζ))) (fun ζ => scaleFibre s (u' (b + r * ζ))) ζ =
      jetDist r u u' (b + r * ζ) := by
  have h₁ {v : ℂ → Phase} (hv : ContDiffOn ℝ ∞ v (D ∩ upperHalf)) :
      fderivWithin ℝ (fun ζ => scaleFibre s (v (b + r * ζ))) upperHalf ζ =
        (fibreScaling s).comp (r • fderivWithin ℝ v upperHalf (b + r * ζ)) := by
    refine (fderivWithin_scaleFibre hs (uniqueDiffWithinAt_upper hζ.2)).trans
      (congrArg _ (ContinuousLinearMap.ext fun x => ?_))
    refine (fderivWithin_comp_apply hv hD (fun z hz => uniqueDiffWithinAt_upper hz) hD'
      (h := fun ζ => b + r * ζ) (by fun_prop) hm hζ x).trans ?_
    have h₂ : deriv (fun ζ => b + r * ζ) ζ = r := by simp
    rw [h₂]
    exact (congrArg _ Complex.real_smul.symm).trans (map_smul _ r x)
  simp only [jetDist, relDist_scaleFibre hs, h₁ hu, h₁ hu']
  generalize fderivWithin ℝ u upperHalf (b + r * ζ) = A
  generalize fderivWithin ℝ u' upperHalf (b + r * ζ) = A'
  have h₂ : (ContinuousLinearMap.fst ℝ Space Space).comp
      ((fibreScaling s).comp (r • A') - (fibreScaling s).comp (r • A)) =
        r • (ContinuousLinearMap.fst ℝ Space Space).comp (A' - A) := by
    ext v : 1
    simp [fibreScaling, smul_sub]
  have h₃ : (ContinuousLinearMap.snd ℝ Space Space).comp
      ((fibreScaling s).comp (r • A') - (fibreScaling s).comp (r • A)) =
        s • r • (ContinuousLinearMap.snd ℝ Space Space).comp (A' - A) := by
    ext v : 1
    simp [fibreScaling, smul_sub, smul_comm s]
  have h₄ : ‖(scaleFibre s (u (b + r * ζ))).2‖ = s * ‖(u (b + r * ζ)).2‖ := by
    rw [scaleFibre, norm_smul, Real.norm_of_nonneg hs.le]
  rw [h₂, h₃, h₄, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hr.le,
    Real.norm_of_nonneg hs.le, mul_inv]
  field_simp

/-- Two curves on a half disc in coordinates in which its radius is one. -/
theorem IsFamily.exists_unit_disc {𝒯 : Set Target} {L : Set Phase} (h : IsFamily 𝒯)
    (hL : IsLagrangianCone L) {R C δ : ℝ} {T T' : Target} (hT : T ∈ 𝒯) (hT' : T' ∈ 𝒯)
    {u u' : ℂ → Phase} {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ upperHalf)
    (hu : IsBoundedCurve T L R upperHalf (ball z r) u)
    (hu' : IsBoundedCurve T' L R upperHalf (ball z r) u')
    (hG : ∀ y ∈ ball z r ∩ upperHalf, r * gradientSize upperHalf u y ≤ C ∧
      relDist (u' y) (u y) ≤ δ) :
    ∃ (η : ℝ) (T₁ T₁' : Target) (v v' : ℂ → Phase), η ∈ Icc (0 : ℝ) 1 ∧ T₁ ∈ 𝒯 ∧ T₁' ∈ 𝒯 ∧
      IsCurve T₁.acs L upperHalf (ball (η * Complex.I) 1) v ∧
      IsCurve T₁'.acs L upperHalf (ball (η * Complex.I) 1) v' ∧ v (η * Complex.I) ∈ box |R| ∧
      (∀ y ∈ ball (η * Complex.I) 1 ∩ upperHalf, gradientSize upperHalf v y ≤ C ∧
        relDist (v' y) (v y) ≤ δ) ∧ jetDist 1 v v' (η * Complex.I) = jetDist r u u' z := by
  set η := min (z.im / r) 1
  set b : ℂ := z - r * (η * Complex.I) with hb
  have hb' : b + r * (η * Complex.I) = z := sub_add_cancel _ _
  have hη : 0 ≤ η := le_min (div_nonneg hz hr.le) zero_le_one
  have hball : ∀ y ∈ ball (η * Complex.I) 1,
      b + r * y ∈ ball z r ∧ (b + r * y ∈ upperHalf ↔ y ∈ upperHalf) := fun y hy => by
    rw [mem_ball, dist_eq_norm] at hy ⊢
    constructor
    · rw [← hb', add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      exact mul_lt_of_lt_one_right hr hy
    · have h₁ : (b + r * y).im = z.im - r * η + r * y.im := by simp [hb]
      have h₂ : 0 ≤ z.im - r * η :=
        sub_nonneg.2 ((le_div_iff₀' hr).1 (min_le_left (z.im / r) 1))
      change 0 ≤ (b + r * y).im ↔ 0 ≤ y.im
      rw [h₁]
      refine ⟨fun h₃ => ?_, fun h₃ => add_nonneg h₂ (mul_nonneg hr.le h₃)⟩
      obtain h₄ | h₄ := min_choice (z.im / r) 1
      · rw [show η = z.im / r from h₄, mul_div_cancel₀ _ hr.ne', sub_self, zero_add] at h₃
        exact nonneg_of_mul_nonneg_right h₃ hr
      · have h₅ : |y.im - η| < 1 := by simpa using (Complex.abs_im_le_norm _).trans_lt hy
        rw [show η = 1 from h₄] at h₅
        linarith [(abs_lt.1 h₅).1]
  have hz' : (η * Complex.I : ℂ) ∈ ball (η * Complex.I) 1 ∩ upperHalf :=
    ⟨mem_ball_self one_pos, by simpa [upperHalf] using hη⟩
  have hu₀ : 0 < ‖(u z).2‖ := norm_pos_iff.2 (hu.mapsTo ⟨mem_ball_self hr, hz⟩)
  set s := ‖(u z).2‖⁻¹ with hs
  have hs' : 0 < s := inv_pos.2 hu₀
  have h₁ := hu.rescale hL (h.apply_apply T hT) uniqueDiffOn_upperHalf hr hs' isOpen_ball hball
  have h₂ := hu'.rescale hL (h.apply_apply T' hT') uniqueDiffOn_upperHalf hr hs' isOpen_ball hball
  have hm : MapsTo (fun ζ => b + r * ζ) (ball (η * Complex.I) 1 ∩ upperHalf)
      (ball z r ∩ upperHalf) := fun y hy => ⟨(hball y hy.1).1, (hball y hy.1).2.2 hy.2⟩
  refine ⟨η, _, _, _, _, ⟨hη, min_le_right _ _⟩, h.scale_mem T hT _ (inv_pos.2 hs'),
    h.scale_mem T' hT' _ (inv_pos.2 hs'), h₁.1.toIsCurve, h₂.1.toIsCurve, ?_, fun y hy => ?_, ?_⟩
  · have h₃ := h₁.1.norm_le _ hz'
    have h₄ : ‖(scaleFibre s (u (b + r * (η * Complex.I)))).2‖ = 1 := by
      rw [hb', scaleFibre, norm_smul, Real.norm_of_nonneg hs'.le, inv_mul_cancel₀ hu₀.ne']
    refine ⟨h₃.trans (le_abs_self R), ?_, ?_⟩
    · rw [h₄, Real.exp_le_one_iff]
      exact neg_nonpos.2 (abs_nonneg R)
    · rw [h₄]
      exact Real.one_le_exp (abs_nonneg R)
  · rw [h₁.2 y hy, relDist_scaleFibre hs']
    exact hG _ (hm hy)
  · rw [jetDist_rescale hu.contDiffOn hu'.contDiffOn isOpen_ball isOpen_ball hr hs' hm hz', hb']

/-- **Near curves have near derivatives.**  A curve that is near one with a bounded gradient on a
half disc is near it with its derivative at the centre, at the scale of the radius. -/
theorem IsFamily.exists_jetDist_le {𝒯 : Set Target} {L : Set Phase} (h : IsFamily 𝒯)
    (hL : IsLagrangianCone L) (R C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, ∀ (u u' : ℂ → Phase) (r : ℝ), 0 < r → ∀ z ∈ upperHalf,
      IsBoundedCurve T L R upperHalf (ball z r) u → IsBoundedCurve T' L R upperHalf (ball z r) u' →
        (∀ y ∈ ball z r ∩ upperHalf, r * gradientSize upperHalf u y ≤ C ∧
          relDist (u' y) (u y) ≤ δ) → jetDist r u u' z ≤ ε := by
  by_contra! hcon
  choose S hS S' hS' y y' r hr z hz hy hy' hG hlt using fun n : ℕ =>
    hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose η T T' u u' hη hT hT' hu hu' hbox hG' heq using fun n =>
    h.exists_unit_disc hL (hS n) (hS' n) (hr n) (hz n) (hy n) (hy' n) (hG n)
  obtain ⟨η₀, hη₀, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq hη
  set ζ : ℕ → ℂ := fun n => η n * Complex.I
  set ζ₀ : ℂ := η₀ * Complex.I
  have hζ : Tendsto (fun n => ζ (ψ n)) atTop (𝓝 ζ₀) :=
    ((Complex.continuous_ofReal.tendsto _).comp hlim).mul_const _
  have hmem {η : ℝ} (hη : 0 ≤ η) : (η * Complex.I : ℂ) ∈ upperHalf := by simpa [upperHalf] using hη
  -- balls about the limit lie in the balls about the points
  have hnear (x : ℂ) (hx : x ∈ ball ζ₀ 1) :
      ∃ t > 0, ∀ᶠ n in atTop, ball x t ⊆ ball (ζ (ψ n)) 1 := by
    rw [mem_ball] at hx
    refine ⟨(1 - dist x ζ₀) / 2, by linarith, ?_⟩
    filter_upwards [hζ.eventually (ball_mem_nhds ζ₀ (by linarith : 0 < (1 - dist x ζ₀) / 2))]
      with n hn
    exact ball_subset_ball' (by linarith [dist_triangle_right x (ζ (ψ n)) ζ₀, mem_ball.1 hn])
  have hζ₀ : ζ₀ ∈ ball ζ₀ 1 ∩ upperHalf := ⟨mem_ball_self one_pos, hmem hη₀.1⟩
  obtain ⟨T₀, -, w, φ, hφ, hw, -, hsm⟩ := h.exists_subseq_isCurve hL (Or.inr rfl)
    (D := ball ζ₀ 1) isOpen_ball ((convex_ball _ _).inter
      (isClosed_convex_uniqueDiffOn (Or.inr rfl)).2.1).isPreconnected (T := fun n => T (ψ n))
    (fun n => hT _) (u := fun n => u (ψ n)) (fun x hx => by
      obtain ⟨t, ht, h₁⟩ := hnear x hx.1
      exact ⟨t, ht, C, h₁.mono fun n hn => ⟨(hu _).mono isOpen_ball hn, fun y hy =>
        (hG' _ _ ⟨hn hy.1, hy.2⟩).1⟩⟩) hζ₀ (isCompact_box (|R| + |C|)) (box_subset_punctured _) (by
      filter_upwards [hζ.eventually (ball_mem_nhds ζ₀ one_pos)] with n hn
      replace hn := mem_ball_comm.1 hn
      refine box_mono (add_le_add_right ?_ _) (mem_box_of_gradientSize_le (hu _).contDiffOn
        isOpen_ball (hu _).mapsTo ((convex_ball (ζ (ψ n)) 1).inter
          (isClosed_convex_uniqueDiffOn (Or.inr rfl)).2.1) Subset.rfl (fun y hy => (hG' _ y hy).1)
        ⟨mem_ball_self one_pos, hmem (hη _).1⟩ ⟨hn, hζ₀.2⟩ (hbox _))
      rw [← dist_eq_norm]
      exact (mul_le_mul_of_nonneg_right (le_abs_self C) dist_nonneg).trans
        (mul_le_of_le_one_right (abs_nonneg C) (mem_ball.1 hn).le))
  have hχ : Tendsto (fun n => ψ (φ n)) atTop atTop := hψ.tendsto_atTop.comp hφ.tendsto_atTop
  -- the values of both sequences converge
  have h₁ {x : ℂ} (hx : x ∈ ball ζ₀ 1 ∩ upperHalf) : Tendsto (fun p : ℕ × ℂ =>
      relDist (u' (ψ (φ p.1)) p.2) (u (ψ (φ p.1)) p.2)) (atTop ×ˢ 𝓝[ball ζ₀ 1 ∩ upperHalf] x)
        (𝓝 0) := by
    obtain ⟨t, ht, h₁⟩ := hnear x hx.1
    refine squeeze_zero' (Eventually.of_forall fun p => relDist_nonneg _ _) ?_
      ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hχ).comp tendsto_fst)
    filter_upwards [tendsto_fst.eventually (hφ.tendsto_atTop.eventually h₁),
      tendsto_snd.eventually (inter_mem_nhdsWithin _ (ball_mem_nhds x ht))] with p h₂ h₃
    exact (hG' _ _ ⟨h₂ h₃.2, h₃.1.2⟩).2
  have hsm' := h.tendstoSmoothlyOn hL (Or.inr rfl) isOpen_ball (T := fun n => T' (ψ (φ n)))
    (fun n => hT' _) (u := fun n => u' (ψ (φ n))) (fun x hx => by
      obtain ⟨t, ht, h₁⟩ := hnear x hx.1
      exact ⟨t, ht, (hφ.tendsto_atTop.eventually h₁).mono fun n hn =>
        (hu' _).mono isOpen_ball hn⟩) hw.contDiffOn.continuousOn hw.mapsTo
    (tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun x hx => by
      have h₂ := tendsto_of_tendsto_relDist (hw.mapsTo hx)
        (hsm.tendsto_prod hw.contDiffOn isOpen_ball uniqueDiffOn_upperHalf hx).1 (h₁ hx)
      exact (((hw.contDiffOn.continuousOn x hx).tendsto.comp tendsto_snd).prodMk_nhds h₂).mono_right
        (nhds_le_uniformity _))
  -- the derivatives at the points
  have h₂ : Tendsto (fun n => (n, ζ (ψ (φ n)))) atTop (atTop ×ˢ 𝓝[ball ζ₀ 1 ∩ upperHalf] ζ₀) :=
    tendsto_id.prodMk (tendsto_nhdsWithin_iff.2 ⟨hζ.comp hφ.tendsto_atTop,
      ((hζ.comp hφ.tendsto_atTop).eventually (ball_mem_nhds ζ₀ one_pos)).mono fun n hn =>
        ⟨hn, hmem (hη _).1⟩⟩)
  obtain ⟨h₃, h₄⟩ := hsm.tendsto_prod hw.contDiffOn isOpen_ball uniqueDiffOn_upperHalf hζ₀
  have h₅ := (hsm'.tendsto_prod hw.contDiffOn isOpen_ball uniqueDiffOn_upperHalf hζ₀).2
  have h₆ := (h₅.comp h₂).sub (h₄.comp h₂)
  rw [sub_self] at h₆
  have h₇ (p : Phase →L[ℝ] Space) := (((continuous_const.clm_comp continuous_id).norm.tendsto
    (0 : ℂ →L[ℝ] Phase)).comp h₆ : Tendsto (fun n => ‖p.comp _‖) _ _)
  have h₈ := ((h₁ hζ₀).comp h₂).add (((h₇ (.fst ℝ Space Space)).add
    (((h₃.comp h₂).snd_nhds.norm.inv₀ (norm_ne_zero_iff.2 (hw.mapsTo hζ₀))).mul
      (h₇ (.snd ℝ Space Space)))).const_mul 1)
  simp only [ContinuousLinearMap.comp_zero, norm_zero, mul_zero, add_zero, id] at h₈
  obtain ⟨n, hn⟩ := (h₈.eventually_lt_const hε).exists
  exact (hlt _).not_gt ((heq _).symm.trans_lt hn)

end KnotContact.Compactness
