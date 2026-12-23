/-
The capped standard handle and the star-shaped hypersurface which it lies on.
-/
import Canon.Lemmas.Lasagna.Twist.Handle.CappedProfile
import Canon.Lemmas.Manifold.RadialFunction

/-!
# The capped standard handle

The capped handle is the standard handle with the tube of its neck replaced by the two discs.
Under the inversion it is the part of a torus with capped inner wall.  The hypersurface of
revolution about the axis `y₂` with the same profile is star-shaped about the origin and meets the
hyperplane `y₃ = 0` in that surface.

## Main definitions and results

* `Lasagna.StandardHandle.cappedSet`: the capped handle.
* `Lasagna.StandardHandle.cappedSphere`: the hypersurface.
* `Lasagna.StandardHandle.exists_cappedRadius`: its radial function.
* `Lasagna.StandardHandle.mem_cappedSet_iff`: the capped handle is its slice, inverted.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace Lasagna.StandardHandle

open FoamCat.FlatSpotTorus (bump)

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The standard handle with the tube of its neck replaced by the two discs. -/
def cappedSet : Set E4 :=
  (carrier \ (invert ∘ neckMap) '' ball 0 1) ∪ (invert ∘ neckMap) '' TubeNeck.discsSet

/-- The square of the distance from the axis `y₂`. -/
def axisSq (y : E4) : ℝ := y 0 ^ 2 + y 1 ^ 2 + y 3 ^ 2

theorem axisSq_eq_radial {y : E4} (h : y 3 = 0) : axisSq y = radial y := by
  simp [axisSq, radial, h]

theorem axisSq_smul (s : ℝ) (y : E4) : axisSq (s • y) = s ^ 2 * axisSq y := by
  simp [axisSq]
  ring

theorem contDiff_axisSq : ContDiff ℝ ∞ axisSq :=
  (((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)).add ((contDiff_coord 3).pow 2)

theorem norm_sq_eq_axisSq (y : E4) : ‖y‖ ^ 2 = axisSq y + y 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, axisSq]
  ring

/-- The hypersurface of revolution of the capped torus. -/
def cappedSphere : Set E4 :=
  {y | |y 2| ≤ 1 ∧ (axisSq y = 4 + halfWidth (y 2) ∨ |y 2| = 1 ∧ |axisSq y - 4| ≤ 1 ∨
    capHeight ≤ |y 2| ∧ axisSq y = innerRadial |y 2|)}

theorem zero_notMem_cappedSphere : (0 : E4) ∉ cappedSphere := by
  rintro ⟨-, h | ⟨h, -⟩ | ⟨h, -⟩⟩
  · have := one_le_halfWidth (z := (0 : ℝ)) (by simp)
    simp [axisSq] at h
    linarith
  · simp at h
  · simp at h
    linarith [capHeight_pos]

theorem isCompact_cappedSphere : IsCompact cappedSphere := by
  have hz : Continuous fun y : E4 => |y 2| := (contDiff_coord 2).continuous.abs
  have hρ : Continuous axisSq := contDiff_axisSq.continuous
  have h1 : IsClosed {y : E4 | |y 2| ≤ 1 ∧ axisSq y = 4 + halfWidth |y 2|} := by
    have hc : ContinuousOn (fun y : E4 => axisSq y - (4 + halfWidth |y 2|))
        {y : E4 | |y 2| ≤ 1} :=
      hρ.continuousOn.sub (continuousOn_const.add (continuousOn_halfWidth.comp hz.continuousOn
        fun y hy => ⟨by linarith [abs_nonneg (y 2)], hy⟩))
    convert hc.preimage_isClosed_of_isClosed (isClosed_le hz continuous_const)
      (isClosed_singleton (x := (0 : ℝ))) using 1
    ext y
    simp [sub_eq_zero]
  have h3 : IsClosed {y : E4 | |y 2| ∈ Icc capHeight 1 ∧ axisSq y = innerRadial |y 2|} := by
    have hc : ContinuousOn (fun y : E4 => axisSq y - innerRadial |y 2|)
        {y : E4 | |y 2| ∈ Icc capHeight 1} :=
      hρ.continuousOn.sub (continuousOn_innerRadial.comp hz.continuousOn fun y hy => hy)
    convert hc.preimage_isClosed_of_isClosed (isClosed_Icc.preimage hz)
      (isClosed_singleton (x := (0 : ℝ))) using 1
    ext y
    simp [sub_eq_zero]
  have hcl : IsClosed cappedSphere := by
    convert h1.union (((isClosed_eq hz continuous_const).inter
      (isClosed_le (hρ.sub continuous_const).abs continuous_const)).union h3) using 1
    ext y
    simp only [cappedSphere, mem_ofPred_eq, mem_union, mem_inter_iff, mem_Icc, halfWidth_abs]
    constructor
    · rintro ⟨h, h' | h' | h'⟩
      exacts [Or.inl ⟨h, h'⟩, Or.inr (Or.inl h'), Or.inr (Or.inr ⟨⟨h'.1, h⟩, h'.2⟩)]
    · rintro (⟨h, h'⟩ | h' | ⟨⟨h, h'⟩, h''⟩)
      exacts [⟨h, Or.inl h'⟩, ⟨h'.1.le, Or.inr (Or.inl h')⟩, ⟨h', Or.inr (Or.inr ⟨h, h''⟩)⟩]
  refine Metric.isCompact_of_isClosed_isBounded hcl
    (isBounded_iff_forall_norm_le.2 ⟨3, fun y hy => ?_⟩)
  obtain ⟨h, h'⟩ := hy
  have hb : axisSq y ≤ 6 := by
    rcases h' with h' | ⟨-, h'⟩ | ⟨h0, h'⟩
    · linarith [halfWidth_le h]
    · linarith [(abs_le.1 h').2]
    · linarith [(innerRadial_mem h0 h).2]
  have h2 : y 2 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 h
  nlinarith [norm_sq_eq_axisSq y, norm_nonneg y]

/-- **Every ray from the origin meets the hypersurface once.** -/
theorem existsUnique_ray_cappedSphere {y : E4} (hy : y ≠ 0) :
    ∃! s : ℝ, 0 < s ∧ s • y ∈ cappedSphere := by
  have hmem : ∀ s : ℝ, 0 < s → (s • y ∈ cappedSphere ↔ s * |y 2| ≤ 1 ∧
      (s ^ 2 * axisSq y = 4 + halfWidth (s * |y 2|) ∨
        s * |y 2| = 1 ∧ |s ^ 2 * axisSq y - 4| ≤ 1 ∨
        capHeight ≤ s * |y 2| ∧ s ^ 2 * axisSq y = innerRadial (s * |y 2|))) := fun s hs => by
    have e : |(s • y) 2| = s * |y 2| := by simp [abs_mul, abs_of_pos hs]
    simp only [cappedSphere, mem_ofPred_eq, axisSq_smul, ← halfWidth_abs ((s • y) 2), e]
  rcases eq_or_ne (y 2) 0 with h2 | h2
  · have hρ : 0 < axisSq y := by
      have := norm_sq_eq_axisSq y
      rw [h2] at this
      nlinarith [norm_pos_iff.2 hy]
    have hw : 0 < 4 + halfWidth 0 := by linarith [one_le_halfWidth (z := (0 : ℝ)) (by simp)]
    refine ⟨√((4 + halfWidth 0) / axisSq y), ⟨Real.sqrt_pos.2 (by positivity), ?_⟩, ?_⟩
    · rw [hmem _ (Real.sqrt_pos.2 (by positivity))]
      simp only [h2, abs_zero, mul_zero, zero_le_one, true_and]
      refine Or.inl ?_
      rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hρ.ne']
    · rintro s ⟨hs, h⟩
      rw [hmem s hs, h2] at h
      simp [capHeight_pos.not_ge] at h
      rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) hs.le, ← h]
      field_simp
  -- the quotient is constant along the ray
  have hz : 0 < |y 2| := abs_pos.2 h2
  set κ := axisSq y / |y 2| ^ 2 with hκ
  have hκ0 : 0 ≤ κ := div_nonneg (by simp only [axisSq]; positivity) (by positivity)
  have hρ : ∀ s : ℝ, s ^ 2 * axisSq y = κ * (s * |y 2|) ^ 2 := fun s => by
    rw [hκ]
    field_simp
  obtain ⟨a, ⟨ha0, ha1⟩, ha⟩ : ∃ a ∈ Ioc (0 : ℝ) 1, κ * a ^ 2 = 4 + halfWidth a ∨
      a = 1 ∧ |κ * a ^ 2 - 4| ≤ 1 ∨ capHeight ≤ a ∧ κ * a ^ 2 = innerRadial a := by
    rcases le_or_gt κ 3 with h3 | h3
    · obtain ⟨a, ha, he⟩ := exists_innerRatio_eq ⟨hκ0, h3⟩
      exact ⟨a, ⟨capHeight_pos.trans_le ha.1, ha.2⟩, Or.inr (Or.inr ⟨ha.1, he.symm⟩)⟩
    rcases le_or_gt κ 5 with h5 | h5
    · exact ⟨1, ⟨one_pos, le_rfl⟩, Or.inr (Or.inl ⟨rfl, by
        rw [abs_le]; constructor <;> linarith⟩)⟩
    · obtain ⟨a, ha, he⟩ := exists_outerRatio_eq h5.le
      exact ⟨a, ha, Or.inl he.symm⟩
  refine ⟨a / |y 2|, ⟨div_pos ha0 hz, ?_⟩, ?_⟩
  · rw [hmem _ (div_pos ha0 hz), hρ, div_mul_cancel₀ _ hz.ne']
    exact ⟨ha1, ha⟩
  rintro s ⟨hs, h⟩
  rw [hmem s hs, hρ] at h
  rw [eq_div_iff hz.ne']
  have hb0 : 0 < s * |y 2| := mul_pos hs hz
  generalize s * |y 2| = b at h hb0 ⊢
  have key : ∀ b : ℝ, 0 < b → b ≤ 1 → (κ * b ^ 2 = 4 + halfWidth b ∨
      b = 1 ∧ |κ * b ^ 2 - 4| ≤ 1 ∨ capHeight ≤ b ∧ κ * b ^ 2 = innerRadial b) →
      (5 ≤ κ ∧ (4 + halfWidth b) / b ^ 2 = κ) ∨ (b = 1 ∧ κ ∈ Icc (3 : ℝ) 5) ∨
        (capHeight ≤ b ∧ κ ≤ 3 ∧ innerRadial b / b ^ 2 = κ) := by
    intro b hb0 hb1 h
    have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb0.ne'
    rcases h with h | ⟨rfl, h⟩ | ⟨hc, h⟩
    · refine Or.inl ⟨?_, by rw [← h, mul_div_cancel_right₀ _ hb2]⟩
      have hle := one_le_halfWidth (z := b) (by rw [abs_of_pos hb0]; exact hb1)
      have hbb : b ^ 2 ≤ 1 := pow_le_one₀ hb0.le hb1
      nlinarith
    · rw [one_pow, mul_one, abs_le] at h
      exact Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩)
    · refine Or.inr (Or.inr ⟨hc, ?_, by rw [← h, mul_div_cancel_right₀ _ hb2]⟩)
      have := strictMonoOn_innerRatio.monotoneOn ⟨hc, hb1⟩ ⟨capHeight_lt_one.le, le_rfl⟩ hb1
      rw [innerRatio_one] at this
      rwa [← h, mul_div_cancel_right₀ _ hb2] at this
  obtain ⟨hb1, h⟩ := h
  have hout : ∀ {u v : ℝ}, u ∈ Ioc (0 : ℝ) 1 → v ∈ Ioc (0 : ℝ) 1 →
      (4 + halfWidth u) / u ^ 2 = (4 + halfWidth v) / v ^ 2 → u = v := fun hu hv e =>
    strictAntiOn_outerRatio.injOn hu hv e
  have hone : (4 + halfWidth 1) / 1 ^ 2 = 5 := by
    rw [halfWidth_of_abs_eq_one abs_one]
    norm_num
  have hI : ∀ {u v : ℝ}, u ∈ Icc capHeight 1 → v ∈ Icc capHeight 1 →
      innerRadial u / u ^ 2 = innerRadial v / v ^ 2 → u = v := fun hu hv e =>
    strictMonoOn_innerRatio.injOn hu hv e
  rcases key b hb0 hb1 h with ⟨hb5, hb⟩ | ⟨rfl, hb3, hb5⟩ | ⟨hbc, hb3, hb⟩ <;>
    rcases key a ha0 ha1 ha with ⟨ha5, ha'⟩ | ⟨rfl, ha3, ha5⟩ | ⟨hac, ha3, ha'⟩
  · exact hout ⟨hb0, hb1⟩ ⟨ha0, ha1⟩ (hb.trans ha'.symm)
  · exact hout ⟨hb0, hb1⟩ ⟨one_pos, le_rfl⟩ (by rw [hb, hone]; linarith)
  · linarith
  · exact (hout ⟨ha0, ha1⟩ ⟨one_pos, le_rfl⟩ (by rw [ha', hone]; linarith)).symm
  · rfl
  · exact (hI ⟨hac, ha1⟩ ⟨capHeight_lt_one.le, le_rfl⟩
      (by rw [ha', innerRatio_one]; linarith)).symm
  · linarith
  · exact hI ⟨hbc, hb1⟩ ⟨capHeight_lt_one.le, le_rfl⟩ (by rw [hb, innerRatio_one]; linarith)
  · exact hI ⟨hbc, hb1⟩ ⟨hac, ha1⟩ (hb.trans ha'.symm)

/-- The derivative along the ray. -/
theorem hasDerivAt_along_ray {Φ : E4 → ℝ} {x : E4} (hΦ : ContDiffAt ℝ ∞ Φ x) :
    HasDerivAt (fun s : ℝ => Φ (s • x)) (fderiv ℝ Φ x x) 1 := by
  refine HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => s • x) 1
    (by simpa using (hΦ.differentiableAt (by simp)).hasFDerivAt) ?_
  simpa using (hasDerivAt_id (1 : ℝ)).smul_const x

/-- The hypersurface lies near each of its points in the zero set of a transverse function. -/
theorem exists_localEquation {x : E4} (hx : x ∈ cappedSphere) :
    ∃ Φ : E4 → ℝ, ContDiffAt ℝ ∞ Φ x ∧ (∀ᶠ z in 𝓝 x, z ∈ cappedSphere → Φ z = 0) ∧
      fderiv ℝ Φ x x ≠ 0 := by
  have hρ := contDiff_axisSq
  have hz : Continuous fun y : E4 => |y 2| := (contDiff_coord 2).continuous.abs
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 : ℝ) 1 := by simpa using hasDerivAt_pow 2 (1 : ℝ)
  obtain ⟨h1, h⟩ := hx
  by_cases hA : |x 2| = 1 ∨ axisSq x = 4 + halfWidth (x 2)
  · -- the equation of the torus
    let Φ : E4 → ℝ := fun y => bump ((axisSq y - 4) ^ 2) + y 2 ^ 2 - 1
    have hΦ : ContDiff ℝ ∞ Φ := ((FoamCat.FlatSpotTorus.contDiff_bump.comp
      ((hρ.sub contDiff_const).pow 2)).add ((contDiff_coord 2).pow 2)).sub contDiff_const
    have hin : neckHeight < |x 2| ∨ 7 / 2 < axisSq x := by
      rcases hA with e | e
      · exact Or.inl (e.symm ▸ neckHeight_lt_one)
      · exact Or.inr (by linarith [one_le_halfWidth h1])
    refine ⟨Φ, hΦ.contDiffAt, ?_, ?_⟩
    · filter_upwards [((isOpen_lt continuous_const hz).union
        (isOpen_lt continuous_const hρ.continuous)).mem_nhds hin] with y hy hy'
      obtain ⟨hy1, hy'⟩ := hy'
      refine sub_eq_zero.2 (bump_add_sq_eq_one_iff.2 ⟨hy1, ?_⟩)
      rcases hy' with e | e | ⟨hc, e⟩
      · exact Or.inl (by
          rw [e, add_sub_cancel_left, abs_of_nonneg (zero_le_one.trans (one_le_halfWidth hy1))])
      · exact Or.inr e
      · have hn : neckHeight < |y 2| := hy.resolve_right fun h7 => by
          have h7' : 7 / 2 < axisSq y := h7
          linarith [(innerRadial_mem hc hy1).2]
        refine Or.inl ?_
        rw [e, innerRadial_of_le hn.le, innerSq, halfWidth_abs, sub_sub_cancel_left, abs_neg,
          abs_of_nonneg (zero_le_one.trans (one_le_halfWidth hy1))]
    · set u := axisSq x - 4 with hu
      have hb := ((FoamCat.FlatSpotTorus.contDiff_bump.differentiable (by simp)) (u ^ 2)).hasDerivAt
      have hd : HasDerivAt (fun s : ℝ => Φ (s • x))
          (deriv bump (u ^ 2) * (2 * u * (2 * axisSq x)) + 2 * x 2 ^ 2) 1 := by
        have h' : HasDerivAt (fun s : ℝ => bump ((s ^ 2 * axisSq x - 4) ^ 2) + s ^ 2 * x 2 ^ 2 - 1)
            (deriv bump (u ^ 2) * (2 * u * (2 * axisSq x)) + 2 * x 2 ^ 2) 1 := by
          have hin' : HasDerivAt (fun s : ℝ => (s ^ 2 * axisSq x - 4) ^ 2)
              (2 * u * (2 * axisSq x)) 1 := by
            refine (((hsq.mul_const (axisSq x)).sub_const 4).pow 2).congr_deriv ?_
            simp [u]
          exact ((hb.comp_of_eq (1 : ℝ) hin' (by simp [u])).add
            (hsq.mul_const (x 2 ^ 2))).sub_const 1
        refine h'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        simp [Φ, axisSq_smul, mul_pow]
      rw [(hasDerivAt_along_ray hΦ.contDiffAt).unique hd]
      have hD : 0 ≤ deriv bump (u ^ 2) := FoamCat.FlatSpotTorus.monotone_bump.deriv_nonneg
      have hρ0 : 0 ≤ axisSq x := by simp only [axisSq]; positivity
      rcases h1.lt_or_eq with hlt | he
      · obtain ⟨hu1, hux⟩ : 1 < u ∧ 5 ≤ axisSq x := by
          have := hA.resolve_left hlt.ne
          constructor <;> linarith [one_lt_halfWidth hlt]
        obtain ⟨d, hd0, hd'⟩ := FoamCat.FlatSpotTorus.exists_hasDerivAt_bump
          (show 1 < u ^ 2 by nlinarith)
        rw [hd'.deriv]
        have : 0 < u := by linarith
        positivity
      · have hu1 : u ^ 2 ≤ 1 := by
          rw [sq_le_one_iff_abs_le_one]
          rcases h with e | ⟨-, e⟩ | ⟨hc, e⟩
          · rw [hu, e, add_sub_cancel_left, halfWidth_of_abs_eq_one he, abs_one]
          · exact e
          · rw [hu, e, he, innerRadial_of_le neckHeight_lt_one.le, innerSq,
              halfWidth_of_abs_eq_one abs_one]
            norm_num
        have h0 : deriv bump (u ^ 2) = 0 := IsLocalMin.deriv_eq_zero (Eventually.of_forall
          fun t => by
            rw [FoamCat.FlatSpotTorus.bump_of_le hu1]
            exact FoamCat.FlatSpotTorus.bump_nonneg t)
        rw [h0, zero_mul, zero_add, ← sq_abs, he]
        norm_num
  -- the equation of the capped inner wall
  obtain ⟨hne, hout⟩ := not_or.1 hA
  obtain ⟨hc, hI⟩ : capHeight ≤ |x 2| ∧ axisSq x = innerRadial |x 2| :=
    (h.resolve_left hout).resolve_left fun e => hne e.1
  have hlt : |x 2| < 1 := h1.lt_of_ne hne
  have hx0 : x 2 ≠ 0 := abs_pos.1 (capHeight_pos.trans_le hc)
  let Φ : E4 → ℝ := fun y => axisSq y - innerRadial |y 2|
  have hΦ : ContDiffAt ℝ ∞ Φ x := hρ.contDiffAt.sub
    ((contDiffAt_innerRadial hc hlt).comp (f := fun y : E4 => |y 2|) x
      ((contDiffAt_abs hx0).comp (f := fun y : E4 => y 2) x (contDiff_coord 2).contDiffAt))
  refine ⟨Φ, hΦ, ?_, ?_⟩
  · filter_upwards [((isOpen_lt hz continuous_const).inter
      (isOpen_lt hρ.continuous continuous_const)).mem_nhds
      (show |x 2| < 1 ∧ axisSq x < 4 from ⟨hlt, by linarith [(innerRadial_mem hc h1).2]⟩)]
      with y hy hy'
    obtain ⟨hy1, e | e | e⟩ := hy'
    · have h4 : axisSq y < 4 := hy.2
      linarith [one_le_halfWidth hy1]
    · exact absurd e.1 hy.1.ne
    · exact sub_eq_zero.2 e.2
  obtain ⟨d, hd, hlt'⟩ := exists_hasDerivAt_innerRadial hc hlt
  have hd' : HasDerivAt (fun s : ℝ => Φ (s • x)) (2 * axisSq x - d * |x 2|) 1 := by
    have h' : HasDerivAt (fun s : ℝ => s ^ 2 * axisSq x - innerRadial (s * |x 2|))
        (2 * axisSq x - d * |x 2|) 1 := by
      refine (hsq.mul_const _).sub ?_
      have hl : HasDerivAt (fun s : ℝ => s * |x 2|) |x 2| 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).mul_const |x 2|
      exact hd.comp_of_eq (1 : ℝ) hl (by simp)
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds one_pos] with s hs
    simp [Φ, axisSq_smul, abs_mul, abs_of_pos hs]
  rw [(hasDerivAt_along_ray hΦ).unique hd', hI]
  exact (by linarith : 2 * innerRadial |x 2| - d * |x 2| < 0).ne

/-- **The radial function of the hypersurface.** -/
theorem exists_cappedRadius :
    ∃ τ : E4 → ℝ, (∀ y : E4, y ≠ 0 → ContDiffAt ℝ ∞ τ y) ∧
      (∀ (y : E4) (c : ℝ), 0 < c → τ (c • y) = τ y) ∧
      (∀ y : E4, y ≠ 0 → 0 < τ y ∧ (τ y / ‖y‖) • y ∈ cappedSphere) ∧
      ∀ x ∈ cappedSphere, τ x = ‖x‖ := by
  obtain ⟨τ, h1, h2, h3, h4, -⟩ := Manifold.exists_radialFunction isCompact_cappedSphere
    zero_notMem_cappedSphere (fun y hy => existsUnique_ray_cappedSphere hy)
    fun x hx => exists_localEquation hx
  exact ⟨τ, h1, h2, h3, h4⟩

/-! ### The slice -/

/-- The flat part of the hypersurface surrounds the spot. -/
theorem mem_cappedSphere_of_flat {y : E4} (h2 : y 2 = 1)
    (h : (y 0 - 2) ^ 2 + y 1 ^ 2 + y 3 ^ 2 ≤ 1 / 25) : y ∈ cappedSphere := by
  refine ⟨by simp [h2], Or.inr (Or.inl ⟨by simp [h2], ?_⟩)⟩
  have : |y 0 - 2| ≤ 1 / 5 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  obtain ⟨a, b⟩ := abs_le.1 this
  simp only [axisSq, abs_le]
  constructor <;> nlinarith

/-- Near the rim the slice is the plane `y₂ = 1`. -/
theorem mem_cappedSphere_iff_of_near {y : E4} (h3 : y 3 = 0) (h : ‖y - spot‖ ≤ 1 / 5) :
    y ∈ cappedSphere ↔ y 2 = 1 := by
  have h' : ‖y - spot‖ ^ 2 ≤ 1 / 25 := by nlinarith [norm_nonneg (y - spot)]
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, spot, h3] at h'
  refine ⟨fun hy => ?_, fun h2 => mem_cappedSphere_of_flat h2 (by rw [h3]; nlinarith)⟩
  obtain ⟨h1, hy⟩ := hy
  have hmem : y ∈ torusSet := mem_torusSet_iff.2 ⟨h3, h1, by
    rw [← axisSq_eq_radial h3]
    rcases hy with e | e | ⟨hc, e⟩
    · exact Or.inl (by
        rw [e, add_sub_cancel_left, abs_of_nonneg (zero_le_one.trans (one_le_halfWidth h1))])
    · exact Or.inr e
    · exfalso
      have := (innerRadial_mem hc h1).2
      simp only [axisSq, h3] at e
      have h9 : 9 / 5 ≤ y 0 := by
        have := (abs_le.1 (abs_le_of_sq_le_sq (show (y 0 - 2) ^ 2 ≤ (1 / 5) ^ 2 by
          nlinarith [sq_nonneg (y 1), sq_nonneg (y 2 - 1)]) (by norm_num))).1
        linarith
      nlinarith [sq_nonneg (y 1)]⟩
  exact ((mem_torusSet_iff_of_near h).1 hmem).2

/-- The inversion of a point far from the spot is in the capped handle exactly when the point is
in the slice of the hypersurface. -/
theorem invert_mem_cappedSet_iff {y : E4} (hy : 1 / 10 ≤ ‖y - spot‖) :
    invert y ∈ cappedSet ↔ y 3 = 0 ∧ y ∈ cappedSphere := by
  have hne := ne_spot_of_far hy
  have hinj : ∀ x : E4, ‖x‖ ≤ 1 → invert (neckMap x) = invert y → neckMap x = y := fun x hx e => by
    have := congrArg uninvert e
    rwa [uninvert_invert (ne_spot_of_far (lt_norm_neckMap_sub_spot hx).le),
      uninvert_invert hne] at this
  have hcar : invert y ∈ carrier ↔ y ∈ torusSet := by
    rw [mem_carrier_iff, uninvert_invert hne]
    refine ⟨fun h => h.2.2, fun h => ⟨invert_ne_zero hne, ?_, h⟩⟩
    rw [norm_invert]
    exact inv_le_one_of_one_le₀ (by linarith)
  constructor
  · rintro (⟨hc, hb⟩ | ⟨x, hx, e⟩)
    · obtain ⟨h3, h1, hy'⟩ := mem_torusSet_iff.1 (hcar.1 hc)
      refine ⟨h3, h1, ?_⟩
      rw [axisSq_eq_radial h3]
      rcases hy' with e | e
      swap
      · exact Or.inr (Or.inl e)
      rcases le_total 0 (radial y - 4) with hs | hs
      · exact Or.inl (by rw [abs_of_nonneg hs] at e; linarith)
      rw [abs_of_nonpos hs] at e
      rcases le_or_gt neckHeight |y 2| with hn | hn
      · exact Or.inr (Or.inr ⟨capHeight_lt_neckHeight.le.trans hn, by
          rw [innerRadial_of_le hn, innerSq, halfWidth_abs]; linarith⟩)
      exfalso
      obtain ⟨x₀, hx₀, hxz⟩ : y 2 ∈ height '' Ioo (-(4 / 5)) (4 / 5) := by
        refine intermediate_value_Ioo (by norm_num) contDiff_height.continuous.continuousOn ?_
        rw [height_neg]
        exact abs_lt.1 hn
      have hI : innerSq (height x₀) = radial y := by rw [hxz, innerSq]; linarith
      have hI0 := (innerSq_bounds (abs_height_lt_one x₀).le).1
      have hr := Real.sqrt_pos.2 (show 0 < innerSq (height x₀) by linarith)
      set x : E4 := !₂[x₀, 3 / (5 * √(innerSq (height x₀))) * y 0,
        3 / (5 * √(innerSq (height x₀))) * y 1, 0]
      have hxy : x 1 ^ 2 + x 2 ^ 2 = 9 / 25 := by
        have hx : x 1 ^ 2 + x 2 ^ 2 =
            (3 / (5 * √(innerSq (height x₀)))) ^ 2 * radial y := by
          simp [x, radial]
          ring
        rw [hx, div_pow, mul_pow, Real.sq_sqrt (by linarith), hI]
        field_simp [show radial y ≠ 0 by linarith]
        norm_num
      have hxn : ‖x‖ < 1 := by
        have e' : ‖x‖ ^ 2 = x₀ ^ 2 + (x 1 ^ 2 + x 2 ^ 2) := by
          simp [x, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          ring
        have : x₀ ^ 2 < (4 / 5) ^ 2 := sq_lt_sq' hx₀.1 hx₀.2
        rw [hxy] at e'
        nlinarith [norm_nonneg x]
      refine hb ⟨x, mem_ball_zero_iff.2 hxn, congrArg invert ?_⟩
      have hsq : squash (x 1) (x 2) = 5 / 3 := by
        rw [squash, hxy, show (1 + 119 / 9 * (9 / 25) : ℝ) = (12 / 5) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
        norm_num
      ext i
      fin_cases i
      · show √(innerSq (height (x 0))) * squash (x 1) (x 2) * x 1 = y 0
        rw [hsq]
        simp [x]
        field_simp
      · show √(innerSq (height (x 0))) * squash (x 1) (x 2) * x 2 = y 1
        rw [hsq]
        simp [x]
        field_simp
      · simpa [neckMap, x] using hxz
      · simp [neckMap, x, h3]
    · obtain ⟨⟨b, hb⟩, hb0⟩ := hx
      have hxb := TubeNeck.side_pos_of_mem hb
      obtain rfl : neckMap x = y := hinj x ((TubeNeck.norm_le_one_iff_side hb).1.2 hb0) e
      obtain ⟨h3, hp⟩ := TubeNeck.mem_sideBarrel_iff.1 hb
      simp [TubeNeck.axis_apply] at h3 hp
      obtain ⟨er, e2, e3⟩ := neckMap_apply x
      have ha : |x 0| = TubeNeck.sideSign b * x 0 := by
        rcases TubeNeck.sideSign_cases b with hs | hs <;> rw [hs] at hxb ⊢
        · rw [one_mul] at hxb ⊢; exact abs_of_nonneg (by linarith)
        · rw [neg_one_mul] at hxb ⊢; exact abs_of_nonpos (by linarith)
      have hh : |height (x 0)| = height |x 0| := by
        rcases abs_cases (x 0) with ⟨e', h0⟩ | ⟨e', h0⟩ <;> rw [e']
        · exact abs_of_nonneg ((le_of_eq (by simp [height])).trans (strictMono_height.monotone h0))
        · rw [height_neg]
          exact abs_of_nonpos ((strictMono_height.monotone h0.le).trans (le_of_eq (by simp [height])))
      refine ⟨by rw [e3]; exact h3, by rw [e2]; exact (abs_height_lt_one _).le,
        Or.inr (Or.inr ⟨?_, ?_⟩)⟩
      · rw [e2, hh]
        exact strictMono_height.monotone (by linarith [hxb.1])
      · rw [axisSq_eq_radial (by rw [e3]; exact h3), er, e2, hh, innerRadial, capFactor_height hb0,
          squash_sq, hp, squashedSq, show innerSq (height |x 0|) = innerSq (height (x 0)) by
            rw [← hh, innerSq, innerSq, halfWidth_abs]]
        congr 1
        have : TubeNeck.profile 0 (x 0 - TubeNeck.sideSign b * (4 / 5)) =
            TubeNeck.profile 0 (|x 0| - 4 / 5) := by
          rw [ha]
          rcases TubeNeck.sideSign_cases b with hs | hs <;> rw [hs]
          · simp
          · rw [← TubeNeck.profile_neg]
            congr 1
            ring
        simp [this]
  · rintro ⟨h3, h1, hy'⟩
    rw [axisSq_eq_radial h3] at hy'
    by_cases hd : capHeight ≤ |y 2| ∧ |y 2| ≤ neckHeight ∧ radial y = innerRadial |y 2|
    · obtain ⟨hc, hn, hr⟩ := hd
      obtain ⟨t, ht, htz⟩ : |y 2| ∈ height '' Icc (3 / 10) (4 / 5) :=
        intermediate_value_Icc (by norm_num) contDiff_height.continuous.continuousOn ⟨hc, hn⟩
      set x₀ : ℝ := if 0 ≤ y 2 then t else -t
      have hx0 : height x₀ = y 2 ∧ |x₀| = t := by
        simp only [x₀]
        split_ifs with hs
        · exact ⟨by rw [htz, abs_of_nonneg hs], abs_of_nonneg (by linarith [ht.1])⟩
        · exact ⟨by rw [height_neg, htz, abs_of_neg (not_le.1 hs), neg_neg],
            by rw [abs_neg]; exact abs_of_nonneg (by linarith [ht.1])⟩
      set P := TubeNeck.profile 0 (t - 4 / 5) with hP
      have hP0 : 0 ≤ P := by
        rw [hP, ← discProfile_eq ht.2]
        exact (discProfile_mem ht.1).1
      have hrI : radial y = innerSq (y 2) * squashedSq P := by
        rw [hr, ← htz, innerRadial, capFactor_height ht.2, htz, innerSq, innerSq, halfWidth_abs]
      have hI0 := (innerSq_bounds h1).1
      have hr0 := Real.sqrt_pos.2 (show 0 < innerSq (y 2) by linarith)
      set c := √(1 + 119 / 9 * P) / (4 * √(innerSq (y 2))) with hc'
      set x : E4 := !₂[x₀, c * y 0, c * y 1, 0]
      have hxy : x 1 ^ 2 + x 2 ^ 2 = P := by
        have : x 1 ^ 2 + x 2 ^ 2 = c ^ 2 * radial y := by
          simp [x, radial]
          ring
        rw [this, hrI, hc', div_pow, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by linarith), squashedSq]
        field_simp
        ring
      refine Or.inr ⟨x, ⟨⟨decide (0 ≤ y 2), TubeNeck.mem_sideBarrel_iff.2 ⟨?_, ?_⟩⟩, ?_⟩,
        congrArg invert ?_⟩
      · simp [x, TubeNeck.axis_apply]
      · have hside : TubeNeck.profile 0 (x₀ - TubeNeck.sideSign (decide (0 ≤ y 2)) * (4 / 5)) = P := by
          simp only [x₀]
          split_ifs with hs
          · simp [TubeNeck.sideSign, hs, hP]
          · rw [hP, ← TubeNeck.profile_neg]
            simp [TubeNeck.sideSign, hs]
            congr 1
            ring
        simpa [x, TubeNeck.axis_apply, hside] using hxy
      · simpa [x] using le_of_eq_of_le hx0.2 ht.2
      · have hsq : squash (x 1) (x 2) = 4 / √(1 + 119 / 9 * P) := by rw [squash, hxy]
        have hs0 := Real.sqrt_pos.2 (show 0 < 1 + 119 / 9 * P by positivity)
        ext i
        fin_cases i
        · show √(innerSq (height (x 0))) * squash (x 1) (x 2) * x 1 = y 0
          rw [hsq]
          simp [x, hx0.1, hc']
          field_simp
        · show √(innerSq (height (x 0))) * squash (x 1) (x 2) * x 2 = y 1
          rw [hsq]
          simp [x, hx0.1, hc']
          field_simp
        · simpa [neckMap, x] using hx0.1
        · simp [neckMap, x, h3]
    -- the rest of the torus
    have hy'' : |radial y - 4| = halfWidth (y 2) ∨ |y 2| = 1 ∧ |radial y - 4| ≤ 1 := by
      rcases hy' with e | e | ⟨hc, e⟩
      · exact Or.inl (by
          rw [e, add_sub_cancel_left, abs_of_nonneg (zero_le_one.trans (one_le_halfWidth h1))])
      · exact Or.inr e
      · have hn : neckHeight ≤ |y 2| := le_of_not_ge fun hn => hd ⟨hc, hn, e⟩
        refine Or.inl ?_
        rw [e, innerRadial_of_le hn, innerSq, halfWidth_abs, sub_sub_cancel_left, abs_neg,
          abs_of_nonneg (zero_le_one.trans (one_le_halfWidth h1))]
    have hyT : y ∈ torusSet := mem_torusSet_iff.2 ⟨h3, h1, hy''⟩
    refine Or.inl ⟨hcar.2 hyT, ?_⟩
    rintro ⟨x, hx, e⟩
    have hxn := (mem_ball_zero_iff.1 hx).le
    obtain rfl : neckMap x = y := hinj x hxn e
    have hxt := (neckMap_mem_torusSet_iff hxn).1 hyT
    have hlt : |x 0| < 4 / 5 := hxt.2.lt_of_ne fun e' =>
      (mem_ball_zero_iff.1 hx).ne ((TubeNeck.norm_le_one_iff_barrel hxt.1).2.2 e')
    obtain ⟨er, e2, -⟩ := neckMap_apply x
    have hh : |height (x 0)| < neckHeight := abs_lt.2
      ⟨by rw [neckHeight, ← height_neg]; exact strictMono_height (abs_lt.1 hlt).1,
        strictMono_height (abs_lt.1 hlt).2⟩
    have hle := radial_neckMap_le (x := x)
      ((coord_sq_le_norm_sq x).trans (pow_le_one₀ (norm_nonneg x) hxn))
    rw [e2] at hd hy'
    rcases hy' with e' | ⟨e', -⟩ | ⟨hc, e'⟩
    · linarith [one_le_halfWidth (abs_height_lt_one (x 0)).le]
    · linarith [neckHeight_lt_one]
    · exact hd ⟨hc, hh.le, e'⟩

theorem norm_le_one_of_mem_cappedSet {z : E4} (hz : z ∈ cappedSet) : z ≠ 0 ∧ ‖z‖ ≤ 1 := by
  rcases hz with ⟨hz, -⟩ | ⟨x, hx, rfl⟩
  · exact ⟨(mem_carrier_iff.1 hz).1, (mem_carrier_iff.1 hz).2.1⟩
  · obtain ⟨⟨b, hb⟩, h0⟩ := hx
    have h := lt_norm_neckMap_sub_spot ((TubeNeck.norm_le_one_iff_side hb).1.2 h0)
    refine ⟨invert_ne_zero (ne_spot_of_far h.le), ?_⟩
    rw [Function.comp_apply, norm_invert]
    exact inv_le_one_of_one_le₀ (by linarith)

/-- **The capped handle is the inverted slice of the hypersurface.** -/
theorem mem_cappedSet_iff {z : E4} :
    z ∈ cappedSet ↔ z ≠ 0 ∧ ‖z‖ ≤ 1 ∧ uninvert z 3 = 0 ∧ uninvert z ∈ cappedSphere := by
  have hfar : z ≠ 0 → ‖z‖ ≤ 1 → 1 / 10 ≤ ‖uninvert z - spot‖ := fun h0 h1 => by
    rw [norm_uninvert_sub, one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  refine ⟨fun h => ?_, fun ⟨h0, h1, h⟩ => ?_⟩
  · obtain ⟨h0, h1⟩ := norm_le_one_of_mem_cappedSet h
    refine ⟨h0, h1, (invert_mem_cappedSet_iff (hfar h0 h1)).1 ?_⟩
    rwa [invert_uninvert h0]
  · have := (invert_mem_cappedSet_iff (hfar h0 h1)).2 h
    rwa [invert_uninvert h0] at this

end Lasagna.StandardHandle

end
