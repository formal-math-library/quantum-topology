/-
A surface with a rim, extended beyond the rim round a hole.
-/
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.LevelProfiles
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RimChart
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# A hole in the surface beyond a rim

The surface `0 ≤ ρ` grows to a larger one, which goes round the centre of a chart at the rim.  The
function of the new surface is a quotient whose denominator vanishes in this centre only.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.holeDist z`: the squared distance of a point of the plane from the
  centre `(3, 0)`.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsRimChart.exists_distance`: the distance as a function on the
  surface.
* `FurtherTheorems.GraphLikeBasis.IsRimChart.exists_holeFunctions`: denominator and numerator.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

open FieldTheoryResults.Orbifold.Rigidity (saturate contDiff_saturate saturate_of_le_one saturate_of_two_le
  deriv_saturate_pos)

/-- The squared distance of a point of the plane from the centre `(3, 0)` of the hole. -/
def holeDist (z : ℝ × ℝ) : ℝ := (z.1 - 3) ^ 2 + z.2 ^ 2

/-- The squared distance is smooth. -/
theorem contDiff_holeDist : ContDiff ℝ ∞ holeDist := by
  unfold holeDist
  fun_prop

/-- The disc of radius `2` round the centre of the hole is compact. -/
theorem isCompact_holeDist_le : IsCompact {z | holeDist z ≤ 4} := by
  refine (isCompact_closedBall ((3, 0) : ℝ × ℝ) 2).of_isClosed_subset
    (isClosed_le contDiff_holeDist.continuous continuous_const) fun z hz => ?_
  have hz' : (z.1 - 3) ^ 2 + z.2 ^ 2 ≤ 4 := hz
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg z.2]) (by norm_num),
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (z.1 - 3)]) (by norm_num)⟩

/-- The disc of the hole lies between the lines `y = -1` and `y = 1`. -/
theorem mem_Icc_of_holeDist_le {z : ℝ × ℝ} (h : holeDist z ≤ 1) : z.2 ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by
    have h1 : (z.1 - 3) ^ 2 + z.2 ^ 2 ≤ 1 := h
    nlinarith [sq_nonneg (z.1 - 3)]))

/-- The points above the line `y = 3/2` lie outside the hole. -/
theorem le_holeDist_of_le (x : ℝ) {y : ℝ} (hy : 3 / 2 ≤ y) : 21 / 20 ≤ holeDist (x, y) := by
  show 21 / 20 ≤ (x - 3) ^ 2 + y ^ 2
  nlinarith [sq_nonneg (x - 3)]

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {ρ : F → ℝ} {X : ℝ × ℝ → F}

/-- **The distance from the hole.** -/
theorem IsRimChart.exists_distance (hX : IsRimChart ρ X) :
    ∃ v : F → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ v ∧ (∀ z, holeDist z ≤ 2 → v (X z) = holeDist z) ∧
      (∀ x, v x ≤ 2 → ∃ z, X z = x ∧ holeDist z ≤ 2) ∧ ∀ x, 0 ≤ ρ x → v x = 4 := by
  set f : ℝ × ℝ → ℝ := fun z => 2 * saturate (holeDist z / 2) - 4 with hf
  have hfs : ContDiff ℝ ∞ f :=
    (contDiff_const.mul (contDiff_saturate.comp (contDiff_holeDist.div_const 2))).sub contDiff_const
  have hf0 : ∀ z, 4 ≤ holeDist z → f z = 0 := fun z hz => by
    show 2 * saturate (holeDist z / 2) - 4 = 0
    rw [saturate_of_two_le (by linarith)]
    norm_num
  have hv : ∀ z, extend X f 0 (X z) + 4 = 2 * saturate (holeDist z / 2) := fun z => by
    rw [hX.injective.extend_apply]
    simp [hf]
  refine ⟨fun x => extend X f 0 x + 4, (Manifold.contMDiff_extend_zero hX.isLocalDiffeomorph
    hX.injective hfs.contMDiff isCompact_holeDist_le fun z hz => hf0 z (not_le.1 hz).le).add
    contMDiff_const, fun z hz => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · show extend X f 0 (X z) + 4 = _
    rw [hv, saturate_of_le_one (by linarith)]
    ring
  · by_cases h : ∃ z, X z = x
    · obtain ⟨z, rfl⟩ := h
      refine ⟨z, rfl, ?_⟩
      have h1 : 2 * saturate (holeDist z / 2) ≤ 2 := (hv z).symm.trans_le hx
      have h2 := saturate_le_one_iff.1 (show saturate (holeDist z / 2) ≤ 1 by linarith)
      linarith
    · have h1 : extend X f 0 x + 4 ≤ 2 := hx
      rw [extend_apply' _ _ _ h] at h1
      norm_num at h1
  · show extend X f 0 x + 4 = 4
    by_cases h : ∃ z, X z = x
    · obtain ⟨z, rfl⟩ := h
      have h1 : 4 ≤ z.2 := hX.nonneg_iff.1 hx
      rw [hX.injective.extend_apply, hf0 z, zero_add]
      show 4 ≤ (z.1 - 3) ^ 2 + z.2 ^ 2
      nlinarith [sq_nonneg (z.1 - 3)]
    · rw [extend_apply' _ _ _ h]
      simp

omit [T2Space F] in
/-- A function which changes along a curve is not critical on it. -/
theorem mfderiv_ne_zero_of_hasDerivAt_comp {g : F → ℝ} {γ : ℝ → F} {t d : ℝ}
    (hg : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) g (γ t)) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ t)
    (h : HasDerivAt (g ∘ γ) d t) (hd : d ≠ 0) : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) g (γ t) ≠ 0 := by
  intro h0
  have h1 := hg.hasMFDerivAt.comp t hγ.hasMFDerivAt
  rw [h0, ContinuousLinearMap.zero_comp] at h1
  have h2 : HasFDerivAt (g ∘ γ) (0 : ℝ →L[ℝ] ℝ) t := hasMFDerivAt_iff_hasFDerivAt.1 h1
  exact hd (h.unique h2.hasDerivAt)

omit [T2Space F] in
/-- The function `t² v x - f x` has the regular value zero if the quotient of `f` and `v` has it. -/
theorem mfderiv_sq_mul_sub_ne_zero {v f : F → ℝ} (hv : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ v)
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) {q : F × ℝ} (hv0 : 0 < v q.1)
    (hreg : f q.1 ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x => f x / v x) q.1 ≠ 0)
    (hq : q.2 ^ 2 * v q.1 - f q.1 = 0) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : F × ℝ => q.2 ^ 2 * v q.1 - f q.1) q ≠ 0 := by
  obtain ⟨x, t⟩ := q
  have hs : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun q : F × ℝ => q.2 ^ 2 * v q.1 - f q.1 :=
    ((contMDiff_snd.pow 2).mul (hv.comp contMDiff_fst)).sub (hf.comp contMDiff_fst)
  intro h
  have h0 : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (fun q : F × ℝ => q.2 ^ 2 * v q.1 - f q.1) (x, t) 0 :=
    h ▸ ((hs (x, t)).mdifferentiableAt (by simp)).hasMFDerivAt
  rcases eq_or_ne t 0 with rfl | ht
  · have h1 : f x = 0 := by simpa using hq
    have h2 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun x => (0 : ℝ) ^ 2 * v x - f x) x 0 :=
      (HasMFDerivAt.comp x h0 ((hasMFDerivAt_id x).prodMk
        (hasMFDerivAt_const (0 : ℝ) x))).congr_mfderiv (ContinuousLinearMap.zero_comp _)
    obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
        HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun x => -(v x)⁻¹) x L :=
      ⟨_, (((hv x).inv₀ hv0.ne').neg.mdifferentiableAt (by simp)).hasMFDerivAt⟩
    have h3 : (fun x => f x / v x) = (fun x => (0 : ℝ) ^ 2 * v x - f x) * fun x => -(v x)⁻¹ := by
      ext y
      simp [div_eq_mul_inv]
    refine hreg h1.le ?_
    show mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x => f x / v x) x = 0
    rw [h3, (h2.mul hL).mfderiv, h1]
    exact ContinuousLinearMap.ext fun w =>
      (by ring : ((0 : ℝ) ^ 2 * v x - 0) * L w + -(v x)⁻¹ * 0 = 0)
  · have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t ^ 2 * v x - f x) t 0 :=
      (HasMFDerivAt.comp t h0 ((hasMFDerivAt_const x t).prodMk (hasMFDerivAt_id t))).congr_mfderiv
        (ContinuousLinearMap.zero_comp _)
    have h3 : HasDerivAt (fun t : ℝ => t ^ 2 * v x - f x) (2 * t * v x) t := by
      simpa using ((hasDerivAt_pow 2 t).mul_const (v x)).sub_const (f x)
    have h4 : HasFDerivAt (fun t : ℝ => t ^ 2 * v x - f x) (0 : ℝ →L[ℝ] ℝ) t :=
      hasMFDerivAt_iff_hasFDerivAt.1 h2
    simpa [ht, hv0.ne'] using h3.unique h4.hasDerivAt

/-- **The surface with a rim, extended beyond the rim round a hole.**  The surface `0 ≤ ρ` grows to
the surface `-c ≤ ρ` without a disc in a rim chart.  It is the surface `0 ≤ f / v`, where `v`
vanishes only in the centre of the disc. -/
theorem IsRimChart.exists_holeFunctions (hX : IsRimChart ρ X)
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hρc : ∀ c, IsCompact {x | c ≤ ρ x})
    (hρ0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) {c : ℝ} (hc : 0 < c)
    (hnear : ∀ x y, -(3 / 2) ≤ y → -(c / 10) < ρ (X (x, y))) :
    ∃ v f : F → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ v ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ x, x ≠ X (3, 0) → 0 < v x) ∧ v (X (3, 0)) = 0 ∧
      (∀ x, 0 ≤ ρ x → v x = 4 ∧ f x = 4 * (ρ x + c)) ∧ (∀ s, IsCompact {x | s * v x ≤ f x}) ∧
      (∀ x, x ≠ X (3, 0) → f x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x => f x / v x) x ≠ 0) ∧
      (∀ x t, ρ x + c < t ^ 2 → f x < t ^ 2 * v x) ∧ (∀ z, holeDist z ≤ 1 → f (X z) < 0) ∧
      ∀ z t, -(3 / 2) ≤ z.2 → 21 / 20 ≤ holeDist z → t ^ 2 ≤ 9 / 10 * c →
        t ^ 2 * v (X z) < f (X z) := by
  obtain ⟨v, hv, hvX, hvx, hvρ⟩ := hX.exists_distance
  set β : ℝ → ℝ := fun s => Real.smoothTransition (42 - 40 * s) with hβ
  have hβs : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hβ0 : ∀ s, 21 / 20 ≤ s → β s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hβ1 : ∀ s, s ≤ 41 / 40 → β s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hβI : ∀ s, 0 ≤ β s ∧ β s ≤ 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set f : F → ℝ := fun x => (1 - β (v x)) * (v x * (ρ x + c)) +
    β (v x) * (c * (v x ^ 2 - 41 / 40)) with hf
  have hfs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f := by
    have hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun x => β (v x) := hβs.contMDiff.comp hv
    exact ((contMDiff_const.sub hb).mul (hv.mul (hρ.add contMDiff_const))).add
      (hb.mul (contMDiff_const.mul ((hv.pow 2).sub contMDiff_const)))
  have hf0 : ∀ x, 21 / 20 ≤ v x → f x = v x * (ρ x + c) := fun x hx => by
    show (1 - β (v x)) * _ + β (v x) * _ = _
    rw [hβ0 _ hx]
    ring
  have hf1 : ∀ x, v x ≤ 41 / 40 → f x = c * (v x ^ 2 - 41 / 40) := fun x hx => by
    show (1 - β (v x)) * _ + β (v x) * _ = _
    rw [hβ1 _ hx]
    ring
  -- near the hole
  have hX' : ∀ x, v x ≤ 21 / 20 → 0 ≤ v x ∧ 9 / 10 * c < ρ x + c := fun x hx => by
    obtain ⟨z, rfl, hz⟩ := hvx x (by linarith)
    rw [hvX z hz] at hx ⊢
    have h1 : (z.1 - 3) ^ 2 + z.2 ^ 2 ≤ 21 / 20 := hx
    have h2 : -(3 / 2) ≤ z.2 := by nlinarith [sq_nonneg (z.1 - 3)]
    have h3 := hnear z.1 z.2 h2
    exact ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), by linarith⟩
  have hfle : ∀ x, f x ≤ v x * (ρ x + c) := fun x => by
    rcases le_total (21 / 20) (v x) with h | h
    · exact (hf0 x h).le
    · obtain ⟨h0, h1⟩ := hX' x h
      have h2 : c * (v x ^ 2 - 41 / 40) ≤ v x * (ρ x + c) := by
        nlinarith [mul_le_mul_of_nonneg_left h1.le h0, mul_nonneg hc.le h0,
          mul_nonneg hc.le (mul_nonneg h0 (sub_nonneg.2 h))]
      have h3 := mul_le_mul_of_nonneg_left h2 (hβI (v x)).1
      show (1 - β (v x)) * (v x * (ρ x + c)) + β (v x) * (c * (v x ^ 2 - 41 / 40)) ≤ _
      linarith
  have hq : v (X (3, 0)) = 0 := by
    rw [hvX _ (by norm_num [holeDist])]
    norm_num [holeDist]
  have hvpos : ∀ x, x ≠ X (3, 0) → 0 < v x := fun x hx => by
    rcases le_or_gt (v x) 2 with h | h
    · obtain ⟨z, rfl, hz⟩ := hvx x h
      rw [hvX z hz]
      refine lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) fun h0 => hx ?_
      have h1 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0.symm
      exact congrArg X (Prod.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1.1))
        (pow_eq_zero_iff two_ne_zero |>.1 h1.2))
    · linarith
  have hvX' : ∀ z, 21 / 20 ≤ holeDist z → 21 / 20 ≤ v (X z) := fun z hz => by
    rcases le_or_gt (v (X z)) 2 with h | h
    · obtain ⟨z', h1, hz'⟩ := hvx _ h
      obtain rfl := hX.injective h1
      rwa [hvX _ hz']
    · linarith
  have hfh : ∀ z, holeDist z ≤ 1 → f (X z) < 0 := fun z hz => by
    rw [hf1 _ (by rw [hvX z (by linarith)]; linarith), hvX z (by linarith)]
    have h0 : 0 ≤ holeDist z := add_nonneg (sq_nonneg _) (sq_nonneg _)
    exact mul_neg_of_pos_of_neg hc (by nlinarith)
  refine ⟨v, f, hv, hfs, hvpos, hq, fun x hx => ⟨hvρ x hx, ?_⟩, fun s => ?_, fun x hx hfx => ?_,
    fun x t ht => ?_, hfh, fun z t hz hz' ht => ?_⟩
  · rw [hf0 x (by rw [hvρ x hx]; norm_num), hvρ x hx]
  · refine ((hρc (s - c)).union (isCompact_holeDist_le.image
      hX.isLocalDiffeomorph.contMDiff.continuous)).of_isClosed_subset
      (isClosed_le (continuous_const.mul hv.continuous) hfs.continuous) fun x hx => ?_
    have hx' : s * v x ≤ f x := hx
    rcases le_total (21 / 20) (v x) with h | h
    · rw [hf0 x h, mul_comm s] at hx'
      have h1 := le_of_mul_le_mul_left hx' (by linarith)
      exact Or.inl (show s - c ≤ ρ x by linarith)
    · obtain ⟨z, rfl, hz⟩ := hvx x (by linarith)
      exact Or.inr ⟨z, show holeDist z ≤ 4 by linarith, rfl⟩
  · have hgs : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => f x / v x) x :=
      (hfs x).div₀ (hv x) (hvpos x hx).ne'
    rcases lt_or_ge (21 / 20) (v x) with h | h
    · have he : (fun x => f x / v x) =ᶠ[𝓝 x] fun x => ρ x + c := by
        filter_upwards [(isOpen_lt continuous_const hv.continuous).mem_nhds h] with y hy
        have hy' : 21 / 20 < v y := hy
        rw [hf0 y hy'.le, mul_div_cancel_left₀ _ (by linarith)]
      have h1 : ρ x + c ≤ 0 := by
        rw [hf0 x h.le] at hfx
        by_contra h2
        linarith [mul_pos (show 0 < v x by linarith) (not_le.1 h2)]
      have h2 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun x => ρ x + c) x
          ((ContinuousLinearMap.id ℝ ℝ).comp (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x)) :=
        HasMFDerivAt.comp x ((hasFDerivAt_id (ρ x)).add_const c).hasMFDerivAt
          (hρ.mdifferentiable (by simp) x).hasMFDerivAt
      rw [he.mfderiv_eq, h2.mfderiv]
      exact fun h3 => hρ0 x (by linarith) (ContinuousLinearMap.ext fun w => DFunLike.congr_fun h3 w)
    · obtain ⟨h0, h1⟩ := hX' x h
      have hv0 := hvpos x hx
      have h2 : v x < 41 / 40 := by
        by_contra h2
        have h3 : 0 < v x * (ρ x + c) := mul_pos hv0 (by linarith)
        have h4 : 0 < c * (v x ^ 2 - 41 / 40) := mul_pos hc (by nlinarith)
        have h5 : f x = (1 - β (v x)) * (v x * (ρ x + c)) +
          β (v x) * (c * (v x ^ 2 - 41 / 40)) := rfl
        rcases (hβI (v x)).1.eq_or_lt with h6 | h6
        · rw [← h6] at h5
          linarith
        · nlinarith [mul_pos h6 h4, mul_nonneg (sub_nonneg.2 (hβI (v x)).2) h3.le]
      obtain ⟨z, rfl, hz⟩ := hvx x (by linarith)
      set N := holeDist z with hN
      rw [hvX z hz] at hv0 h2
      let γ : ℝ → ℝ × ℝ := fun t => (3 + t * (z.1 - 3), t * z.2)
      have hγ : ContDiff ℝ ∞ γ := by fun_prop
      have hγ1 : γ 1 = z := Prod.ext (by simp [γ]) (by simp [γ])
      have hγN : ∀ t, holeDist (γ t) = t ^ 2 * N := fun t => by
        simp only [hN, holeDist, γ]
        ring
      have hd : HasDerivAt (fun t : ℝ => c * (t ^ 2 * N - 41 / 40 / (t ^ 2 * N)))
          (c * (2 * N + 41 / 40 * 2 / N)) 1 := by
        have h3 : HasDerivAt (fun t : ℝ => t ^ 2 * N) (2 * N) 1 := by
          simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const N
        have h4 := (h3.sub ((hasDerivAt_const (1 : ℝ) (41 / 40 : ℝ)).div h3
          (by simpa using hv0.ne'))).const_mul c
        refine h4.congr_deriv ?_
        field_simp
        ring
      rw [← hγ1]
      refine mfderiv_ne_zero_of_hasDerivAt_comp (γ := X ∘ γ) (t := 1) (by
        show MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (fun x => f x / v x) (X (γ 1))
        rw [hγ1]
        exact hgs.mdifferentiableAt (by simp))
        ((hX.isLocalDiffeomorph.contMDiff.comp hγ.contMDiff _).mdifferentiableAt (by simp))
        (hd.congr_of_eventuallyEq ?_) (by positivity)
      have ht : ContinuousAt (fun t : ℝ => t ^ 2 * N) 1 := by fun_prop
      filter_upwards [ht.eventually_lt continuousAt_const (show (1 : ℝ) ^ 2 * N < 41 / 40 by simpa),
        continuousAt_const.eventually_lt ht (show 0 < (1 : ℝ) ^ 2 * N by simpa)] with t h3 h4
      have h5 : v (X (γ t)) = t ^ 2 * N := by rw [hvX _ (by rw [hγN]; linarith), hγN]
      show f (X (γ t)) / v (X (γ t)) = _
      rw [hf1 _ (by rw [h5]; exact h3.le), h5]
      field_simp
  · by_cases hx : x = X (3, 0)
    · rw [hx, hq, mul_zero]
      exact hfh (3, 0) (by norm_num [holeDist])
    · rw [mul_comm]
      exact (hfle x).trans_lt (mul_lt_mul_of_pos_left ht (hvpos x hx))
  · have h1 := hvX' z hz'
    rw [hf0 _ h1, mul_comm]
    exact mul_lt_mul_of_pos_left (by linarith [hnear z.1 z.2 hz]) (by linarith)

end FurtherTheorems.GraphLikeBasis
