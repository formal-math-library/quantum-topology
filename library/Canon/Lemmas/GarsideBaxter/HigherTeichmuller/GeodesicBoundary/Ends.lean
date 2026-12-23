/-
The points at infinity of a hyperbolic surface with geodesic boundary.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.GeodesicBoundary.Deck
import Canon.Lemmas.SurfaceSubgroups.Model.Cover

/-!
# The points at infinity of a surface with geodesic boundary

All deck transformations of a compact hyperbolic surface with geodesic boundary are hyperbolic, and
their attracting points lie in none of the removed half discs.  They lie on both sides of every
geodesic between two of them that does not bound a removed half disc.

## Main statements

* `GarsideBaxter.HigherTeichmuller.IsGeodesicUniformization.exists_one_lt_abs`
* `GarsideBaxter.HigherTeichmuller.IsGeodesicUniformization.hasSideEnd`
-/

open Filter Function Set Topology Matrix Teichmuller
open scoped MatrixGroups UpperHalfPlane

namespace GarsideBaxter.HigherTeichmuller

open Anosov

variable {Γ : Type*} [Group Γ] {ρ : Γ →* PSL(2, ℝ)} {Δ : Subgroup SL(2, ℝ)} {γ δ : Γ}
  {v w : Fin 2 → ℝ} {ι S : Type*} [TopologicalSpace S] {P : ι → SL(2, ℝ)}
  {p : withoutHalfDiscs P → S}

/-- The position of a point at infinity with respect to a half disc: positive for the points of the
half disc, zero for the two ends of its geodesic. -/
def discValue (P : SL(2, ℝ)) (v : Fin 2 → ℝ) : ℝ :=
  ((P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).mulVec v 0 *
    ((P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).mulVec v 1

/-- The positions of two points, by the matrix that relates their frame to the half disc. -/
theorem discValue_eq (P : SL(2, ℝ)) (h : crossValue v w = 1) :
    discValue P v = (P⁻¹ * ofColumns v w h) 0 0 * (P⁻¹ * ofColumns v w h) 1 0 ∧
      discValue P w = (P⁻¹ * ofColumns v w h) 0 1 * (P⁻¹ * ofColumns v w h) 1 1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [discValue, ofColumns, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two]

/-- Half planes that avoid a sequence to infinity are bounded. -/
theorem mul_nonpos_of_tendsto {g : SL(2, ℝ)} {u : ℕ → ℍ}
    (hu : Tendsto (fun n => ‖(u n : ℂ)‖) atTop atTop) (h : ∀ n, (g • u n).re ≤ 0) :
    g 0 0 * g 1 0 ≤ 0 := by
  by_contra! ha
  set b := g 0 0 * g 1 1 + g 0 1 * g 1 0
  obtain ⟨n, hn⟩ := (hu.eventually_gt_atTop
    (max 1 ((|b| + |g 0 1 * g 1 1|) / (g 0 0 * g 1 0)))).exists
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hn
  rw [div_lt_iff₀ ha] at h2
  have h3 := (re_smul_nonpos_iff g (u n)).1 (h n)
  rw [Complex.normSq_eq_norm_sq] at h3
  have h4 := mul_lt_mul_of_pos_right h2 (zero_lt_one.trans h1)
  have h5 := (neg_abs_le (b * (u n : ℂ).re)).trans' (neg_le_neg ((abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg b))))
  have h6 := le_mul_of_one_le_right (abs_nonneg (g 0 1 * g 1 1)) h1.le
  linarith [neg_abs_le (g 0 1 * g 1 1)]

namespace IsGeodesicUniformization

/-- The attracting points lie in no half disc. -/
theorem discValue_nonpos (hp : IsGeodesicUniformization P Δ p) (h : IsFreeRep ρ Δ)
    (hv : IsEnd ρ γ v) (z : withoutHalfDiscs P) (i : ι) : discValue (P i) v ≤ 0 := by
  obtain ⟨M, hMΔ, hM⟩ := h.exists_mem γ
  have hfree := h.smul_ne (fun h1 => hv.2.1 (by rw [h1, map_one])) hM
  obtain ⟨w, hw⟩ := exists_crossValue_eq_one hv.1
  obtain ⟨u, hu, hu0, hMu⟩ := exists_orbit hfree z
  have hun : ∀ n : ℕ, u n ∈ withoutHalfDiscs P := fun n => by
    induction n with
    | zero => simp [hu0]
    | succ n ih =>
      rw [Nat.cast_succ, hMu]
      exact hp.smul_mem M hMΔ _ ih
  rw [(discValue_eq (P i) hw).1]
  refine mul_nonpos_of_tendsto ((hv.tendsto_norm hM hfree hw hu hMu).comp
    tendsto_natCast_atTop_atTop) fun n => ?_
  rw [← mul_smul, mul_inv_cancel_right]
  exact mem_withoutHalfDiscs.1 (hun n) i

/-- **The injectivity radius is positive.** -/
theorem exists_forall_smul_eq [CompactSpace S] (hp : IsGeodesicUniformization P Δ p) :
    ∃ ε > 0, ∀ z ∈ withoutHalfDiscs P, ∀ M ∈ Δ, dist (M • z) z < ε → M • z = z := by
  by_contra! h
  choose z hz M hM hd hne using fun n : ℕ => h (1 / (n + 1)) Nat.one_div_pos_of_nat
  obtain ⟨w, hw⟩ := hp.exists_cluster hz
  obtain ⟨U, hU, hwU, hinj⟩ := hp.isCoveringMap.isLocalHomeomorph.isLocallyInjective w
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU w hwU
  obtain ⟨n, ⟨N, hN, h1⟩, h2⟩ := ((hw (ε / 2) (half_pos hε)).and_eventually
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos hε))).exists
  have hNz := hp.smul_mem N hN _ (hz n)
  have hNMz := hp.smul_mem N hN _ (hp.smul_mem _ (hM n) _ (hz n))
  have h3 : (⟨N • M n • z n, hNMz⟩ : withoutHalfDiscs P) = ⟨N • z n, hNz⟩ := by
    refine hinj (hb ?_) (hb (h1.trans (half_lt_self hε))) ?_
    · have h4 := dist_triangle (N • M n • z n) (N • z n) w
      rw [dist_smul] at h4
      exact h4.trans_lt (by linarith [hd n])
    · exact (hp.apply_smul hN ⟨_, hp.smul_mem _ (hM n) _ (hz n)⟩).trans
        ((hp.apply_smul (hM n) ⟨_, hz n⟩).trans (hp.apply_smul hN ⟨_, hz n⟩).symm)
  exact hne n (smul_left_cancel N (congrArg Subtype.val h3))

/-- **All deck transformations are hyperbolic.**  Displacements of a parabolic one tend to zero
towards its fixed point. -/
theorem exists_one_lt_abs [CompactSpace S] (hp : IsGeodesicUniformization P Δ p)
    (h : IsFreeRep ρ Δ) (hv : IsEnd ρ γ v) (z : withoutHalfDiscs P) {M : SL(2, ℝ)} (hMΔ : M ∈ Δ)
    (hM : (M : PSL(2, ℝ)) = ρ γ) :
    ∃ lam : ℝ, 1 < |lam| ∧ (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = lam • v := by
  obtain ⟨lam, hlam, hMv⟩ := hv.exists_mulVec hM
  refine ⟨lam, hlam.lt_of_ne fun h1 => ?_, hMv⟩
  obtain ⟨w, hw⟩ := exists_crossValue_eq_one hv.1
  set F := ofColumns v w hw
  set T := F⁻¹ * M * F
  have h10 : T 1 0 = 0 := by
    simp only [T, F]
    rw [ofColumns_conj, hMv]
    simp [crossValue]
    ring
  have h00 : T 0 0 = lam := by
    simp only [T, F]
    rw [ofColumns_conj, hMv]
    simp only [crossValue] at hw
    simp [crossValue]
    linear_combination lam * hw
  have hT : ∀ u : ℍ, M • F • u = F • T • u := fun u => by
    rw [← mul_smul, ← mul_smul]
    congr 1
    simp only [T]
    group
  set u₀ : ℍ := F⁻¹ • (z : ℍ)
  let u : ℕ → ℍ := fun n => ⟨⟨u₀.re, u₀.im + n⟩, by
    have := u₀.im_pos
    show 0 < u₀.im + n
    positivity⟩
  have huR : ∀ n, F • u n ∈ withoutHalfDiscs P := fun n => mem_withoutHalfDiscs.2 fun i => by
    have h2 := mem_withoutHalfDiscs.1 z.2 i
    rw [← smul_inv_smul F (z : ℍ), ← mul_smul, re_smul_nonpos_iff] at h2
    rw [← mul_smul, re_smul_nonpos_iff]
    have h3 := hp.discValue_nonpos h hv z i
    rw [(discValue_eq (P i) hw).1] at h3
    have h4 : Complex.normSq (u₀ : ℂ) ≤ Complex.normSq (u n : ℂ) := by
      have := u₀.im_pos
      simp only [Complex.normSq_apply]
      show u₀.re * u₀.re + u₀.im * u₀.im ≤ u₀.re * u₀.re + (u₀.im + n) * (u₀.im + n)
      gcongr <;> simp
    have h5 := mul_le_mul_of_nonpos_left h4 h3
    have h6 : (u n : ℂ).re = (u₀ : ℂ).re := rfl
    rw [h6]
    linarith
  obtain ⟨ε, hε, hinj⟩ := hp.exists_forall_smul_eq
  have hlim : Tendsto (fun n : ℕ => |T 0 0 * T 0 1| / (u₀.im + n)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).const_div_atTop _
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hε).exists
  refine h.smul_ne (fun h1 => hv.2.1 (by rw [h1, map_one])) hM (F • u n) (hinj _ (huR n) M hMΔ ?_)
  rw [hT, dist_smul]
  refine (UpperHalfPlane.dist_le_dist_coe_div_sqrt _ _).trans_lt (hn.trans_eq' ?_)
  have h2 : T 0 0 ^ 2 = 1 := by rw [h00, ← sq_abs, ← h1, one_pow]
  have h3 := smul_coe_of_lower_left_eq_zero h10 (u n)
  rw [h2, Complex.ofReal_one, one_mul] at h3
  have h4 : (T • u n).im = (u n).im := by simpa using congrArg Complex.im h3
  rw [h3, dist_self_add_left, Complex.norm_real, h4, Real.sqrt_mul_self (u n).im_pos.le]
  rfl

/-- The geodesic of a removed half disc belongs to the region. -/
theorem smul_mem_of_re_eq_zero (hp : IsGeodesicUniformization P Δ p) (i : ι) {z : ℍ}
    (hz : z.re = 0) : P i • z ∈ withoutHalfDiscs P := by
  refine mem_withoutHalfDiscs.2 fun j => ?_
  rcases eq_or_ne j i with rfl | hij
  · rw [inv_smul_smul, hz]
  · by_contra! h
    exact disjoint_left.1 (hp.disjoint hij) (subset_closure h)
      (mem_closure_halfDisc (by rw [inv_smul_smul, hz]))

/-- On the right of a geodesic that bounds no half disc, the region contains points arbitrarily far
from the geodesic. -/
theorem exists_lt_re_div_im (hp : IsGeodesicUniformization P Δ p) {F : SL(2, ℝ)}
    (hF : ∀ i, ((P i)⁻¹ * F) 0 0 * ((P i)⁻¹ * F) 1 0 ≤ 0 ∧
      ((P i)⁻¹ * F) 0 1 * ((P i)⁻¹ * F) 1 1 ≤ 0)
    (hne : ∀ i, ((P i)⁻¹ * F) 0 0 * ((P i)⁻¹ * F) 1 0 = 0 →
      ((P i)⁻¹ * F) 0 1 * ((P i)⁻¹ * F) 1 1 ≠ 0) (n : ℕ) :
    ∃ z : ℍ, F • z ∈ withoutHalfDiscs P ∧ n < z.re / z.im := by
  by_cases hall : ∀ z : ℍ, 0 < z.re → F • z ∈ withoutHalfDiscs P
  · have h1 : (0 : ℝ) < n + 1 := by positivity
    exact ⟨⟨⟨n + 1, 1⟩, one_pos⟩, hall _ h1, (lt_add_one (n : ℝ)).trans_eq (div_one _).symm⟩
  push Not at hall
  obtain ⟨z, hz, hzR⟩ := hall
  rw [mem_withoutHalfDiscs] at hzR
  push Not at hzR
  obtain ⟨i, hi⟩ := hzR
  obtain ⟨ha, hc⟩ := hF i
  have hac := hne i
  set g := (P i)⁻¹ * F
  have h1 := not_le.1 (mt (re_smul_nonpos_iff g z).2 (by rw [mul_smul]; exact hi.not_ge))
  have hb : 0 < g 0 0 * g 1 1 + g 0 1 * g 1 0 := by
    have := mul_nonpos_of_nonpos_of_nonneg ha (Complex.normSq_nonneg (z : ℂ))
    exact pos_of_mul_pos_left (b := (z : ℂ).re) (by linarith) hz.le
  have hdet := sl2_det g
  have h00 : 0 < g 0 0 * g 1 1 := by linarith
  have key : ∀ {x y t : ℝ}, 0 < x * y → x * t ≤ 0 → 0 ≤ -(y * t) := fun {x y t} hxy hxt => by
    refine neg_nonneg.2 (nonpos_of_mul_nonpos_left (b := x ^ 2) ?_
      (sq_pos_of_ne_zero (left_ne_zero_of_mul hxy.ne')))
    linarith [mul_nonpos_of_nonneg_of_nonpos hxy.le hxt]
  have hA := key h00 ha
  have hB := key (mul_comm (g 0 0) _ ▸ h00) (mul_comm (g 0 1) _ ▸ hc)
  obtain ⟨s, hs, hn⟩ : ∃ s : ℝ, 0 < s ∧ n < -(g 1 1 * g 1 0) * s + -(g 0 0 * g 0 1) / s := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    rcases hA.eq_or_lt with hA0 | hA0
    · have h2 : g 1 0 = 0 := (mul_eq_zero.1 (neg_eq_zero.1 hA0.symm)).resolve_left
        (right_ne_zero_of_mul h00.ne')
      have hB0 := hB.lt_of_ne (neg_ne_zero.2 (mul_ne_zero (left_ne_zero_of_mul h00.ne')
        (left_ne_zero_of_mul (hac (by rw [h2, mul_zero]))))).symm
      refine ⟨_, div_pos hB0 hn, ?_⟩
      rw [← hA0, zero_mul, zero_add, div_div_cancel₀ hB0.ne']
      exact lt_add_one _
    · refine ⟨_, div_pos hn hA0, ?_⟩
      rw [mul_div_cancel₀ _ hA0.ne']
      exact (lt_add_one _).trans_le (le_add_of_nonneg_right (by positivity))
  refine ⟨g⁻¹ • ⟨⟨0, s⟩, hs⟩, ?_, ?_⟩
  · rw [← mul_smul, show F * g⁻¹ = P i by simp only [g]; group]
    exact hp.smul_mem_of_re_eq_zero i rfl
  · rw [SurfaceSubgroups.re_div_im_smul]
    refine hn.trans_eq ?_
    simp [Matrix.adjugate_fin_two]
    field_simp

/-- **The attracting points on both sides of a geodesic.**  A conjugate of one of two elements
attracts to a point strictly on a given side of the geodesic between their attracting points, unless
the geodesic bounds a removed half disc. -/
theorem hasSideEnd [CompactSpace S] (hp : IsGeodesicUniformization P Δ p) (h : IsFreeRep ρ Δ)
    (hγ : IsEnd ρ γ v) (hδ : IsEnd ρ δ w) (hvw : crossValue v w ≠ 0) (z : withoutHalfDiscs P)
    (hne : ∀ i, discValue (P i) v = 0 → discValue (P i) w ≠ 0) :
    IsFreeRep.HasSideEnd ρ γ δ v w := by
  by_contra hno
  have hF := IsFreeRep.crossValue_inv_smul hvw
  obtain ⟨F, hFdef⟩ : ∃ F, F = ofColumns _ _ hF := ⟨_, rfl⟩
  have hno' : ∀ g ∈ Δ, (F⁻¹ * g * F) 0 0 * (F⁻¹ * g * F) 1 0 ≤ 0 ∧
      (F⁻¹ * g * F) 0 1 * (F⁻¹ * g * F) 1 1 ≤ 0 := fun g hg => by
    have h1 := mt (h.hasSideEnd_of_mem hγ hδ hvw hFdef hg) hno
    rwa [not_or, not_lt, not_lt] at h1
  have hsw : ∀ i, discValue (P i) ((crossValue v w)⁻¹ • w) =
      (crossValue v w)⁻¹ ^ 2 * discValue (P i) w := fun i => by
    simp only [discValue, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    ring
  choose u huR hu using hp.exists_lt_re_div_im (F := F) (fun i => by
    rw [hFdef, ← (discValue_eq (P i) hF).1, ← (discValue_eq (P i) hF).2, hsw]
    exact ⟨hp.discValue_nonpos h hγ z i,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hp.discValue_nonpos h hδ z i)⟩) fun i h0 => by
    rw [hFdef, ← (discValue_eq (P i) hF).1] at h0
    rw [hFdef, ← (discValue_eq (P i) hF).2, hsw]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hvw)) (hne i h0)
  obtain ⟨w₀, hw₀⟩ := hp.exists_cluster huR
  have h1 := hw₀ 1 one_pos
  obtain ⟨m, ⟨M, hM, hMm⟩, hm⟩ := (h1.and_eventually
    (eventually_ge_atTop ⌈Real.exp 2⌉₊)).exists
  set k := (u m).re / (u m).im
  obtain ⟨n, ⟨N, hN, hNn⟩, hn⟩ := (h1.and_eventually
    (eventually_ge_atTop ⌈Real.exp 2 * (k + Real.exp 2)⌉₊)).exists
  have hk := (Nat.ceil_le.1 hm).trans_lt (hu m)
  have hn' := (Nat.ceil_le.1 hn).trans_lt (hu n)
  set T := F⁻¹ * (M⁻¹ * N) * F
  have hd : dist (T • u n) (u m) < 2 := by
    have h2 : M • F • T • u n = N • F • u n := by
      simp only [← mul_smul]
      congr 1
      simp only [T]
      group
    rw [← dist_smul F, ← dist_smul M, h2]
    linarith [dist_triangle_right (N • F • u n) (M • F • u m) w₀]
  have hpos := (u m).im_pos
  have hTim := (T • u n).im_pos
  have hre : |(T • u n).re - (u m).re| ≤ (u m).im * (Real.exp 2 - 1) :=
    ((Complex.abs_re_le_norm (((T • u n : ℍ) : ℂ) - u m)).trans_eq (dist_eq_norm _ _).symm).trans
      ((UpperHalfPlane.dist_coe_le (T • u n) (u m)).trans (by gcongr))
  have him : (u m).im ≤ (T • u n).im * Real.exp 2 :=
    (UpperHalfPlane.im_le_im_mul_exp_dist (u m) (T • u n)).trans (by rw [dist_comm]; gcongr)
  have hkm : (u m).re = k * (u m).im := (div_mul_cancel₀ _ hpos.ne').symm
  have hk0 := (Real.exp_pos 2).trans hk
  have hMN := mul_mem (inv_mem hM) hN
  obtain ⟨h01, h10⟩ := (diagonal_or_nonpos hno' hMN).resolve_right fun h' =>
    (re_smul_nonpos (hno' _ hMN).1 (hno' _ hMN).2 h' (pos_of_mul_pos_left (b := (u n).im⁻¹)
      ((by positivity : 0 < Real.exp 2 * (k + Real.exp 2)).trans hn')
        (inv_pos.2 (u n).im_pos).le)).not_gt (by
        nlinarith [neg_abs_le ((T • u n).re - (u m).re), mul_lt_mul_of_pos_right hk hpos])
  have hdet := sl2_det T
  rw [h01, zero_mul, sub_zero] at hdet
  have hT := SurfaceSubgroups.re_div_im_smul T (u n)
  rw [h01, h10, hdet, mul_zero, zero_mul, mul_zero, zero_mul, add_zero, add_zero, zero_add,
    one_mul] at hT
  refine hn'.not_ge (hT.ge.trans ((div_le_iff₀ hTim).2 ?_))
  have h2 := mul_le_mul_of_nonneg_left him (add_pos hk0 (Real.exp_pos 2)).le
  linarith [le_abs_self ((T • u n).re - (u m).re)]

end IsGeodesicUniformization

end GarsideBaxter.HigherTeichmuller
