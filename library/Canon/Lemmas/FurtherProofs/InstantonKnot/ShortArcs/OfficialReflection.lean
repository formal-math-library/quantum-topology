/-
Reflections of the four-manifold of a surgery triangle near the lines of the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.LatitudePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.LevelSum

/-!
# Reflections near the lines

The four-manifold of a surgery triangle, cut along a level, is joined from a cylinder and the
projective plane along a circle of latitude.  Its reflections in the two lines which do not meet the
level are complex conjugation of the plane near two coordinate lines.  If they move only points
which are close to the line, then they do not move the tube about the circle.

## Main results

* `FurtherProofs.InstantonKnot.IsLatitudeMotion.le_share`: the tube does not come near the lines.
* `FurtherProofs.InstantonKnot.Circuit.IsLevelSum.eventually_isReflection`: the reflections.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold Kirby
open Kirby.ProjectivePlane

noncomputable section

namespace FurtherProofs.InstantonKnot

open Circuit

/-! ### The tubes about the circles of latitude -/

/-- The parts of the first two coordinates of a point near a circle of latitude. -/
private theorem share_latitudeMap {t a c : ℝ} {v : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hl : 0 ≤ latitudeScale t) (ha : 0 ≤ a) (hc : 0 < c) (ha' : a = t - latitudeScale t * v.2 0)
    (hc' : c = 1 - a - latitudeScale t * (v.2 1 ^ 2 + v.2 2 ^ 2)) :
    share 0 (latitudeMap t v) = c ∧ share 1 (latitudeMap t v) = a := by
  have h0 : (√c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hc).ne'
  let x : Fin 3 → ℂ := ![(√c : ℂ), √a * Complex.exp (2 * v.1 * Complex.I),
    √(latitudeScale t) * (v.2 2 + v.2 1 * Complex.I)]
  have hx : x ≠ 0 := fun h => h0 (congrFun h 0)
  have h1 : latitudeMap t v = mk ⟨x, hx⟩ := by
    simp only [latitudeMap, latitudeTurn, latitudePoint, chartFun_chartInv,
      ContinuousLinearEquiv.symm_apply_apply]
    rw [← ha', ← hc']
    refine (mk_eq_mk_iff.2 ⟨√c, funext fun k => ?_⟩).symm
    rw [Real.sqrt_div ha, Real.sqrt_div hl]
    fin_cases k
    · simp [x, vec]
    · simp [x, vec]
      field_simp
    · simp [x, vec]
      field_simp
  have e0 : ‖x 0‖ ^ 2 = c := by simp [x, Real.sq_sqrt hc.le]
  have e1 : ‖x 1‖ ^ 2 = a := by
    have h2 : ‖Complex.exp (2 * v.1 * Complex.I)‖ = 1 := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    simp [x, h2, Real.sq_sqrt ha]
  have e2 : ‖x 2‖ ^ 2 = latitudeScale t * (v.2 1 ^ 2 + v.2 2 ^ 2) := by
    simp [x, mul_pow, Real.sq_sqrt hl, Complex.sq_norm, Complex.normSq_apply]
    ring_nf
    simp
  have h2 : ∑ j, ‖x j‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_three, e0, e1, e2, hc']
    ring
  rw [h1, share_mk hx h2, share_mk hx h2, e0, e1]
  exact ⟨rfl, rfl⟩

namespace IsLatitudeMotion

variable {ψ : ℝ → ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane} {R : ℝ} (h : IsLatitudeMotion ψ R)
include h

/-- The tubes that are moved are not thick. -/
theorem radius_le : R ≤ 1 / 4 := by
  by_contra! hR
  obtain ⟨y, hy, hy'⟩ := exists_between (lt_min hR (by norm_num : (1 / 4 : ℝ) < 1 / 2))
  obtain ⟨hyR, hy'⟩ := lt_min_iff.1 hy'
  have h0 : 0 < y := by linarith
  let v : ℝ × EuclideanSpace ℝ (Fin 3) := (0, !₂[y, 0, 0])
  have hv : ‖v.2‖ ≤ R := by
    refine le_trans (le_of_eq ?_) hyR.le
    simp [v, EuclideanSpace.norm_eq, Fin.sum_univ_three, h0.le]
  have h1 : (4 * y)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h2 : 0 < (4 * y)⁻¹ := by positivity
  have h3 : (1 - (4 * y)⁻¹) - latitudeScale (1 - (4 * y)⁻¹) * y = 0 := by
    rw [latitudeScale]
    field_simp
    ring
  have h4 := (share_latitudeMap (t := 1 - (4 * y)⁻¹) (v := v) (a := 0) (c := 1)
    (by rw [latitudeScale]; nlinarith) le_rfl one_pos h3.symm (by simp [v])).2
  have h5 := (share_latitudeMap (t := 1 / 2) (v := v) (a := 1 / 2 - y) (c := 1 / 2 + y)
    (by norm_num [latitudeScale]) (by linarith) (by linarith) (by simp [v, latitudeScale]; ring)
    (by simp [v]; ring)).2
  obtain ⟨κ, h6, -, -, r, -, h7⟩ := h.exists_eq_monomial
  rw [← h.apply_latitudeMap ⟨by linarith, by linarith⟩ hv, h6, h7, share_monomial_eq_zero_iff,
    share_monomial_eq_zero_iff] at h4
  exact absurd (h5.symm.trans h4) (by linarith)

/-- **The tube about the middle circle of latitude** does not come near two of the lines. -/
theorem le_share {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : ‖v.2‖ ≤ R) {j : Fin 3} (hj : j ≠ 2) :
    1 / 8 ≤ share j (latitudeMap (1 / 2) v) := by
  have h1 := hv.trans h.radius_le
  have h2 : v.2 0 ^ 2 + v.2 1 ^ 2 + v.2 2 ^ 2 ≤ (1 / 4) ^ 2 := by
    rw [← Fin.sum_univ_three fun i => v.2 i ^ 2, ← EuclideanSpace.real_norm_sq_eq]
    gcongr
  have h3 := abs_le.1 (abs_le_of_sq_le_sq (show v.2 0 ^ 2 ≤ (1 / 4) ^ 2 by nlinarith) (by norm_num))
  have h4 : latitudeScale (1 / 2) = 1 := by norm_num [latitudeScale]
  obtain ⟨h5, h6⟩ := share_latitudeMap (t := 1 / 2) (v := v) (zero_le_one.trans_eq h4.symm)
    (by rw [h4]; linarith [h3.2]) (by rw [h4]; nlinarith [h3.1]) rfl rfl
  fin_cases j
  · refine le_of_le_of_eq ?_ h5.symm
    rw [h4]
    nlinarith [h3.1]
  · refine le_of_le_of_eq ?_ h6.symm
    rw [h4]
    linarith [h3.2]
  · exact absurd rfl hj

end IsLatitudeMotion

/-! ### The reflections -/

theorem Circuit.conjugate_monomial {e : Equiv.Perm (Fin 3)} {r : Fin 3 → ℝ} (p : ProjectivePlane) :
    conjugate (monomial e r p) = monomial e r (conjugate p) := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := surjective_mk p
  refine (conjugate_mk _).trans (congrArg mk (Subtype.ext (funext fun j => ?_)))
  exact (map_mul (starRingEnd ℂ) _ _).trans (congrArg (· * _) (Complex.conj_ofReal _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {N : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} {D : LatitudeSum W} {j k : Fin 3}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  [IsManifold (𝓡 3) ∞ Y] {τ : Circle × ℂ → Y} {hτ : IsTube τ}
  {χ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y N.Slice ∞} {c : ℝ → Circle} {a : M → Circuit hτ}

/-- **The reflections in two lines of the plane**, if they move only points which are close to the
line. -/
theorem Circuit.IsLevelSum.eventually_isReflection (h : IsLevelSum hτ χ k c a D.sum)
    (ha : Function.Injective a) (hj : j ≠ 2) :
    ∀ᶠ b in atTop, ∀ r, Circuit.IsReflection hτ a (k + 2 - j) b r → D.IsReflection j r := by
  obtain ⟨s, hs⟩ := h.exists_apply_inner_eq
  have he : Equiv.subLeft (k + 2) (k + 2 - j) = j := by
    rw [Equiv.subLeft_apply, sub_sub_cancel]
  generalize Equiv.subLeft (k + 2) = e at hs he
  set i := k + 2 - j
  have hw : D.sum.radius 2 ≤ 4 * D.width := by
    have h1 := D.sum.radius_pos.trans (D.sum.strictMono_radius (by decide : (0 : Fin 3) < 2))
    linarith [D.radius_lt]
  have hd (p : ProjectivePlane) : 0 < ∑ l, Real.exp (s l) ^ 2 * share (e l) p :=
    sum_exp_mul_share_pos e s p
  have hB : 0 < ∑ l, Real.exp (s l) ^ 2 :=
    Finset.sum_pos (fun _ _ => by positivity) Finset.univ_nonempty
  have hA : 0 < Real.exp (s i) ^ 2 / (∑ l, Real.exp (s l) ^ 2) * (1 / 8) := by positivity
  have hi : Continuous fun p => share i (monomial e s p) :=
    (continuous_share i).comp (monomialDiffeomorph e s).continuous
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (1 / 5 /
    (Real.exp (s i) ^ 2 / (∑ l, Real.exp (s l) ^ 2) * (1 / 8)))] with b hb0 hb r hr
  have h1 {p : ProjectivePlane} (hp : b * share i (monomial e s p) ≤ 1 / 5) :
      p ∉ latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ 4 * D.width} := by
    rintro ⟨v, hv, rfl⟩
    refine hp.not_gt (((div_lt_iff₀ hA).1 hb).trans_le (mul_le_mul_of_nonneg_left ?_ hb0.le))
    have h2 := D.isLatitudeMotion.le_share hv hj
    rw [share_monomial, he, div_mul_eq_mul_div]
    gcongr
    exacts [hd _, mul_le_of_le_one_right (sq_nonneg _) (share_le_one _ _)]
  have h2 {p : ProjectivePlane} (hp : b * share i (monomial e s p) ≤ 1 / 5) :
      ∃ q : planePart, a (D.sum.inner p) = plane hτ q ∧ q = monomial e s p :=
    hs p fun ⟨v, hv, h3⟩ => h1 hp ⟨v, hv.trans hw, h3⟩
  refine ⟨⟨{p | b * share i (monomial e s p) ≤ 1 / 5},
    (isClosed_le (continuous_const.mul hi) continuous_const).isCompact,
    disjoint_left.2 fun p => h1, fun x hx => hr.apply_eq_self fun q hq => ?_⟩, ?_⟩
  · by_contra! h3
    have h4 : monomial e s ((monomialDiffeomorph e s).symm q) = q :=
      (monomialDiffeomorph e s).apply_symm_apply q
    have h5 : b * share i (monomial e s ((monomialDiffeomorph e s).symm q)) ≤ 1 / 5 := by
      rw [h4]
      exact h3.le
    obtain ⟨q', h6, h7⟩ := h2 h5
    obtain rfl : q' = q := Subtype.ext (h7.trans h4)
    exact hx ⟨_, h5, ha (h6.trans hq.symm)⟩
  · have hO : IsOpen {p | b * share i (monomial e s p) < 1 / 10} :=
      isOpen_lt (continuous_const.mul hi) continuous_const
    have hO' : {p | share j p = 0} ⊆ {p | b * share i (monomial e s p) < 1 / 10} := fun p hp => by
      rw [mem_ofPred_eq, share_monomial_eq_zero_iff.2 (he.symm ▸ hp), mul_zero]
      norm_num
    filter_upwards [hO.mem_nhdsSet.2 hO'] with p (hp : _ < _)
    obtain ⟨q, h3, h4⟩ := h2 (p := p) (by linarith)
    obtain ⟨q', h5, h6⟩ := h2 (p := conjugate p) (by
      rw [← conjugate_monomial, share_conjugate]
      linarith)
    refine ha ((hr.apply_eq h3 (h6.trans ?_)).trans h5.symm)
    rw [← conjugate_monomial, ← h4]
    exact (planeTurn_eq_conjugate (u := fun s => phase 1 (b * s))
      (phase_of_le 1 (h4 ▸ hp.le))).symm

end FurtherProofs.InstantonKnot
