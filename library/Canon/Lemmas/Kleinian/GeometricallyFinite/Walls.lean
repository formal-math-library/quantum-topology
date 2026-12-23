/-
Chords of a set on which a group is geometrically finite.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Kleinian.Chords
import Canon.Lemmas.Kleinian.GeometricallyFinite.BoundedParabolic

/-!
# Chords where a group is geometrically finite

Let a discrete group be geometrically finite on a closed invariant set `Λ`, in the sense of
Beardon and Maskit.  Then every point of a chord of `Λ` is within a bounded distance of the orbit
of the base point or is moved very little by a parabolic element belonging to one of the cusps.
Indeed a sequence of exceptions, normalised so that the base point is a nearest orbit point,
tends to a point of `Λ`; a radial point cannot be approached in this way, and neither can a
bounded parabolic point from outside its horoballs.

Consequently the translates of such a wall by a larger discrete group are locally finite.

## Main results

* `Kleinian.IsGeometricallyFiniteOn.exists_dist_le_or_dist_smul_lt`: chords are near the orbit
  or thin.
* `Kleinian.exists_pos_le_dist_smul`: parabolic elements do not move bounded parts very little.
* `Kleinian.IsGeometricallyFiniteOn.exists_finite_cosets`: local finiteness of the translates.
* `Kleinian.IsBoundedParabolicPoint.exists_dist_le_of_dist_smul_eq`: horospheres at cusps of full
  rank are near the orbit.
* `Kleinian.eq_of_forall_dist_smul_lt`: a ray stays thin only towards the fixed point.
-/

open Filter Topology Matrix Complex Kleinian.Uniformisation
open scoped MatrixGroups

noncomputable section

namespace Kleinian

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- The hyperbolic cosine of the distance, cleared of denominators. -/
theorem cosh_dist_mul_two_t (p q : UpperHalfSpace) :
    Real.cosh (dist p q) * (2 * p.t * q.t) = normSq (p.z - q.z) + p.t ^ 2 + q.t ^ 2 := by
  rw [UpperHalfSpace.cosh_dist]
  have := p.t_pos
  have := q.t_pos
  field_simp
  ring

/-- Distances differing by at most one have cosines in ratio at most `e`. -/
theorem cosh_le_exp_one_mul_cosh {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ b + 1) :
    Real.cosh a ≤ Real.exp 1 * Real.cosh b := by
  have h1 : Real.cosh a ≤ Real.cosh (b + 1) := by
    rwa [Real.cosh_le_cosh, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
  refine h1.trans ?_
  rw [Real.cosh_eq, Real.cosh_eq, neg_add, Real.exp_add, Real.exp_add]
  nlinarith [Real.exp_pos (-b), Real.exp_pos b,
    Real.exp_le_exp.2 (by norm_num : (-1 : ℝ) ≤ 1)]

/-- One end of a geodesic is within the height of each of its points. -/
theorem exists_end_near (g : SL(2, ℂ)) :
    ∃ w : ℂ, ‖(g • basePoint).z - w‖ ≤ (g • basePoint).t ∧
      (moebiusAtInfinity g ((0 : ℂ) : OnePoint ℂ) = (w : OnePoint ℂ) ∨
        moebiusAtInfinity g OnePoint.infty = (w : OnePoint ℂ)) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  set N := denom g basePoint with hN_def
  have hN : 0 < N := denom_pos g basePoint
  have hNC : (N : ℂ) = g 1 1 * (starRingEnd ℂ) (g 1 1) + g 1 0 * (starRingEnd ℂ) (g 1 0) := by
    rw [Complex.mul_conj, Complex.mul_conj, hN_def, denom]
    simp [basePoint_z, basePoint_t]
  have hNC0 : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN.ne'
  have hz : (g • basePoint).z = (g 0 1 * (starRingEnd ℂ) (g 1 1) +
      g 0 0 * (starRingEnd ℂ) (g 1 0)) / N := by
    rw [smul_z, ← hN_def]
    simp [basePoint_z, basePoint_t]
  have ht : (g • basePoint).t = 1 / N := by rw [smul_t, ← hN_def, basePoint_t]
  by_cases hcd : ‖g 1 0‖ ≤ ‖g 1 1‖
  · have hd : g 1 1 ≠ 0 := fun e => by
      have hc : g 1 0 = 0 := norm_le_zero_iff.1 (hcd.trans (by simp [e]))
      simp [e, hc] at hdet
    refine ⟨g 0 1 / g 1 1, ?_, Or.inl ?_⟩
    · have e : (g • basePoint).z - g 0 1 / g 1 1 = (starRingEnd ℂ) (g 1 0) / (g 1 1 * N) := by
        rw [hz]
        field_simp
        rw [hNC]
        linear_combination (starRingEnd ℂ) (g 1 0) * hdet
      rw [e, ht, norm_div, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hN.le, div_le_div_iff₀ (by positivity) hN]
      nlinarith [norm_nonneg (g 1 0)]
    · rw [moebiusAtInfinity_zero_eq, spherePoint, if_neg hd]
  · have hc : g 1 0 ≠ 0 := fun e => hcd (by simp [e])
    refine ⟨g 0 0 / g 1 0, ?_, Or.inr ?_⟩
    · have e : (g • basePoint).z - g 0 0 / g 1 0 = -((starRingEnd ℂ) (g 1 1) / (g 1 0 * N)) := by
        rw [hz]
        field_simp
        rw [hNC]
        linear_combination -(starRingEnd ℂ) (g 1 1) * hdet
      rw [e, ht, norm_neg, norm_div, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hN.le, div_le_div_iff₀ (by positivity) hN]
      nlinarith [norm_nonneg (g 1 1), not_le.1 hcd]
    · rw [moebiusAtInfinity_infty_eq, spherePoint, if_neg hc]

/-- Points on chords which leave every bounded set have a subsequence tending to a point of the
set. -/
theorem exists_tendsto_idealNhds_of_chords {Λ : Set (OnePoint ℂ)} (hΛ : IsClosed Λ)
    {g : ℕ → SL(2, ℂ)} (h0 : ∀ n, moebiusAtInfinity (g n) ((0 : ℂ) : OnePoint ℂ) ∈ Λ)
    (hinf : ∀ n, moebiusAtInfinity (g n) OnePoint.infty ∈ Λ)
    (hfar : Tendsto (fun n => dist basePoint (g n • basePoint)) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x ∈ Λ,
      Tendsto (fun n => g (φ n) • basePoint) atTop (idealNhds x) := by
  have hc : Tendsto g atTop (cocompact SL(2, ℂ)) := by
    refine (hasBasis_cocompact).tendsto_right_iff.2 fun K hK => ?_
    have hent : ∀ i j : Fin 2, Continuous fun A : SL(2, ℂ) => normSq (A i j) := fun i j =>
      Complex.continuous_normSq.comp
        ((continuous_id.matrix_elem i j).comp continuous_subtype_val)
    obtain ⟨B, hB⟩ := hK.bddAbove_image ((((hent 0 0).add (hent 0 1)).add (hent 1 0)).add
      (hent 1 1)).continuousOn
    filter_upwards [hfar.eventually_gt_atTop B] with n hn hmem
    have h := hB ⟨g n, hmem, rfl⟩
    simp only [Pi.add_apply] at h
    rw [normSq_entries_eq] at h
    have hd := dist_nonneg (x := basePoint) (y := g n • basePoint)
    rw [Real.cosh_eq] at h
    linarith [Real.add_one_le_exp (dist basePoint (g n • basePoint)),
      Real.exp_pos (-dist basePoint (g n • basePoint))]
  obtain ⟨φ, hφ, a, b, hab, hH⟩ := exists_collapsesTo hc
  refine ⟨φ, hφ, a, ?_, hH basePoint⟩
  by_cases hb : b = ((0 : ℂ) : OnePoint ℂ)
  · exact hΛ.mem_of_tendsto (hab.tendsto_apply (x := OnePoint.infty)
      (hb ▸ OnePoint.infty_ne_coe _)) (Eventually.of_forall fun n => hinf (φ n))
  · exact hΛ.mem_of_tendsto (hab.tendsto_apply (Ne.symm hb))
      (Eventually.of_forall fun n => h0 (φ n))

/-- A chord point is the image of the base point under a matrix carrying `0` and `∞` into the
set. -/
theorem exists_smul_basePoint_of_mem_chords {Λ : Set (OnePoint ℂ)} {p : UpperHalfSpace}
    (hp : p ∈ chords Λ) : ∃ g : SL(2, ℂ), g • basePoint = p ∧
      moebiusAtInfinity g ((0 : ℂ) : OnePoint ℂ) ∈ Λ ∧ moebiusAtInfinity g OnePoint.infty ∈ Λ := by
  obtain ⟨g, t, ht, h0, h1, rfl⟩ := hp
  refine ⟨g * rescale 0 t ht, by rw [mul_smul, rescale_zero_smul_basePoint], ?_, ?_⟩
  · rw [moebiusAtInfinity_mul]
    convert h0 using 2
    rw [moebiusAtInfinity, moebiusAtInfinity, rescale_smul, mul_zero, add_zero]
  · rw [moebiusAtInfinity_mul]
    convert h1 using 2
    rw [moebiusAtInfinity, moebiusAtInfinity, toGL_smul_infty (rescale 0 t ht), if_pos]
    rfl

/-- In coordinates with the fixed point at `∞`, a parabolic element moves `(z, t)` by an amount
depending on `t` alone. -/
theorem cosh_dist_parabolic_smul {g τ : SL(2, ℂ)}
    (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (hfix : moebiusAtInfinity τ (moebiusAtInfinity g OnePoint.infty) =
      moebiusAtInfinity g OnePoint.infty) (p : UpperHalfSpace) :
    Real.cosh (dist p (τ • p)) =
      1 + normSq ((g⁻¹ * τ * g) 0 0 * (g⁻¹ * τ * g) 0 1) / (2 * (g⁻¹ • p).t ^ 2) := by
  obtain ⟨h0, h1, -⟩ := parabolic_coordinates hpar hfix
  set h := g⁻¹ * τ * g with hh
  set r := g⁻¹ • p
  have hd : dist p (τ • p) = dist r (h • r) := by
    rw [← dist_smul g⁻¹ p, hh]
    congr 1
    simp [r, mul_smul]
  have hz : (h • r).z = r.z + h 0 0 * h 0 1 := by
    rw [smul_z_of_lower_left_eq_zero h h0, h1, one_mul]
  have ht : (h • r).t = r.t := by
    rw [smul_t_of_lower_left_eq_zero h h0]
    have : normSq (h 0 0) = 1 := by
      have := congrArg normSq h1
      rw [map_pow, map_one] at this
      exact (sq_eq_one_iff.1 this).resolve_right (by linarith [normSq_nonneg (h 0 0)])
    rw [this, one_mul]
  rw [hd, UpperHalfSpace.cosh_dist, hz, ht, show r.z - (r.z + h 0 0 * h 0 1) = -(h 0 0 * h 0 1)
    by ring, normSq_neg]
  ring

/-- A parabolic element fixes no point of hyperbolic space. -/
theorem dist_parabolic_smul_pos {g τ : SL(2, ℂ)}
    (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (hfix : moebiusAtInfinity τ (moebiusAtInfinity g OnePoint.infty) =
      moebiusAtInfinity g OnePoint.infty) (p : UpperHalfSpace) :
    0 < dist p (τ • p) := by
  refine dist_nonneg.lt_of_ne fun e => ?_
  have h := cosh_dist_parabolic_smul hpar hfix p
  rw [← e, Real.cosh_zero] at h
  have hv := normSq_pos.2 (parabolic_coordinates hpar hfix).2.2
  have := (g⁻¹ • p).t_pos
  have : 0 < normSq ((g⁻¹ * τ * g) 0 0 * (g⁻¹ * τ * g) 0 1) / (2 * (g⁻¹ • p).t ^ 2) := by
    positivity
  linarith

variable {Γ : Subgroup SL(2, ℂ)} {Λ X : Set (OnePoint ℂ)}

/-- **Chords are near the orbit or thin**: if `Γ` is geometrically finite on the closed invariant
set `Λ` and `τ x` is a parabolic element at each cusp `x`, then every point of a chord of `Λ` is
within a bounded distance of the orbit or is moved less than `η` by a conjugate of some `τ x`. -/
theorem IsGeometricallyFiniteOn.exists_dist_le_or_dist_smul_lt [DiscreteTopology Γ]
    (hGF : IsGeometricallyFiniteOn Γ Λ X) (hΛ : IsClosed Λ)
    (hinv : ∀ γ ∈ Γ, ∀ x ∈ Λ, moebiusAtInfinity γ x ∈ Λ) {τ : OnePoint ℂ → SL(2, ℂ)}
    (hτ : ∀ x ∈ X, τ x ∈ Γ ∧ (τ x : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
      moebiusAtInfinity (τ x) x = x)
    {η : ℝ} (hη : 0 < η) :
    ∃ C, ∀ p ∈ chords Λ, (∃ δ ∈ Γ, dist (δ • basePoint) p ≤ C) ∨
      ∃ x ∈ X, ∃ h ∈ Γ, dist p ((h * τ x * h⁻¹) • p) < η := by
  by_contra hcon
  push Not at hcon
  choose p hp hfarp hthick using fun n : ℕ => hcon (n : ℝ)
  -- the base point is a nearest orbit point, up to one
  have hnearest : ∀ n, ∃ δ ∈ Γ, ∀ δ' ∈ Γ, dist (δ • basePoint) (p n) ≤
      dist (δ' • basePoint) (p n) + 1 := fun n => by
    have : Nonempty Γ := ⟨1⟩
    have hb : BddBelow (Set.range fun γ : Γ => dist ((γ : SL(2, ℂ)) • basePoint) (p n)) :=
      ⟨0, by rintro _ ⟨γ, rfl⟩; exact dist_nonneg⟩
    obtain ⟨δ, hδ⟩ := exists_lt_of_ciInf_lt (lt_add_one (⨅ γ : Γ,
      dist ((γ : SL(2, ℂ)) • basePoint) (p n)))
    exact ⟨δ, δ.2, fun δ' hδ' => hδ.le.trans (by linarith [ciInf_le hb ⟨δ', hδ'⟩])⟩
  choose δ hδ hmin using hnearest
  have hq : ∀ n, (δ n)⁻¹ • p n ∈ chords Λ := fun n =>
    smul_mem_chords (hp n) fun x hx => hinv _ (inv_mem (hδ n)) x hx
  choose g hg h0 hinf using fun n => exists_smul_basePoint_of_mem_chords (hq n)
  have hmin' : ∀ n, ∀ δ' ∈ Γ,
      dist basePoint (g n • basePoint) ≤ dist (δ' • basePoint) (g n • basePoint) + 1 := by
    intro n δ' hδ'
    have := hmin n _ (mul_mem (hδ n) hδ')
    rwa [mul_smul, ← dist_smul (δ n)⁻¹, inv_smul_smul, ← dist_smul (δ n)⁻¹ (δ n • δ' • basePoint),
      inv_smul_smul, ← hg n] at this
  have hfar : Tendsto (fun n => dist basePoint (g n • basePoint)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    rw [hg, ← dist_smul (δ n), smul_inv_smul]
    exact (hfarp n _ (hδ n)).le
  have hthick' : ∀ n, ∀ x ∈ X, ∀ h ∈ Γ,
      η ≤ dist (g n • basePoint) ((h * τ x * h⁻¹) • g n • basePoint) := by
    intro n x hx h hh
    have := hthick n x hx (δ n * h) (mul_mem (hδ n) hh)
    rw [hg, ← dist_smul (δ n), smul_inv_smul]
    simpa [mul_smul, mul_assoc] using this
  obtain ⟨φ, hφ, x, hxΛ, hlim⟩ := exists_tendsto_idealNhds_of_chords hΛ h0 hinf hfar
  rcases hGF.radial_or_cusp x hxΛ with hrad | ⟨x₀, hx₀, h, hh, rfl⟩
  · -- a radial point is not approached from nearest orbit points
    obtain ⟨G, hG⟩ : ∃ G : SL(2, ℂ), moebiusAtInfinity G ((0 : ℂ) : OnePoint ℂ) = x := by
      obtain ⟨G, hG⟩ := exists_moebiusAtInfinity_infty_eq x
      refine ⟨G * flipMatrix, ?_⟩
      rw [moebiusAtInfinity_mul, moebiusAtInfinity_flipMatrix.1]
      exact hG
    obtain ⟨C, hC⟩ := hrad.exists_dist_axis hG
    set b := G⁻¹ • basePoint
    set r : ℕ → UpperHalfSpace := fun n => G⁻¹ • g (φ n) • basePoint
    have hr : Tendsto (fun n => ((r n).z, (r n).t)) atTop (𝓝 ((0 : ℂ), (0 : ℝ))) := by
      rw [← tendsto_idealNhds_coe_iff]
      have := (tendsto_smul_idealNhds G⁻¹ x).comp hlim
      rwa [← moebiusAtInfinity, ← hG, moebiusAtInfinity_inv_apply] at this
    have key : ∀ q : UpperHalfSpace, (∃ δ ∈ Γ, G⁻¹ • δ • basePoint = q) →
        (normSq b.z + b.t ^ 2) * q.t ≤ Real.exp 1 * (normSq q.z + q.t ^ 2) * b.t := by
      rintro q ⟨δ', hδ', rfl⟩
      set q := G⁻¹ • δ' • basePoint
      have hlim1 : ∀ s : UpperHalfSpace, Tendsto (fun n => normSq (s.z - (r n).z) + s.t ^ 2 +
          (r n).t ^ 2) atTop (𝓝 (normSq s.z + s.t ^ 2)) := fun s => by
        have hcont : Continuous fun v : ℂ × ℝ => normSq (s.z - v.1) + s.t ^ 2 + v.2 ^ 2 := by
          fun_prop
        simpa [Function.comp_def] using (hcont.tendsto _).comp hr
      refine le_of_tendsto_of_tendsto ((hlim1 b).mul_const q.t)
        (((hlim1 q).const_mul (Real.exp 1)).mul_const b.t) (Eventually.of_forall fun n => ?_)
      have hd : dist b (r n) ≤ dist q (r n) + 1 := by
        simp only [b, q, r, dist_smul]
        exact hmin' _ δ' hδ'
      have h1 := cosh_le_exp_one_mul_cosh dist_nonneg dist_nonneg hd
      show _ * q.t ≤ Real.exp 1 * _ * b.t
      rw [← cosh_dist_mul_two_t, ← cosh_dist_mul_two_t]
      nlinarith [mul_le_mul_of_nonneg_right h1
        (mul_nonneg (mul_nonneg b.t_pos.le (r n).t_pos.le) q.t_pos.le)]
    have hbpos : 0 < normSq b.z + b.t ^ 2 :=
      add_pos_of_nonneg_of_pos (normSq_nonneg _) (pow_pos b.t_pos 2)
    have hK : 0 < Real.exp 1 * (2 * Real.cosh C) * b.t :=
      mul_pos (mul_pos (Real.exp_pos 1) (by positivity)) b.t_pos
    obtain ⟨t, ht, hsmall, δ', hδ', hd⟩ := hC _ (div_pos hbpos hK)
    have h1 := key _ ⟨δ', hδ', rfl⟩
    set q := G⁻¹ • δ' • basePoint
    have hqd : dist q (UpperHalfSpace.mk 0 t ht) ≤ C := by
      rw [← dist_smul G, smul_inv_smul]
      exact hd
    have hc := cosh_dist_mul_two_t q (UpperHalfSpace.mk 0 t ht)
    simp only [mk_z, mk_t, sub_zero] at hc
    have hcC : Real.cosh (dist q (UpperHalfSpace.mk 0 t ht)) ≤ Real.cosh C := by
      rwa [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg,
        abs_of_nonneg (dist_nonneg.trans hqd)]
    have h2 : normSq q.z + q.t ^ 2 ≤ Real.cosh C * (2 * q.t * t) := by
      nlinarith [mul_le_mul_of_nonneg_right hcC (mul_nonneg (mul_nonneg zero_le_two q.t_pos.le) ht.le)]
    rw [lt_div_iff₀ hK] at hsmall
    have h3 : (normSq b.z + b.t ^ 2) * q.t ≤ t * (Real.exp 1 * (2 * Real.cosh C) * b.t) * q.t :=
      h1.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le) b.t_pos.le) (by ring))
    exact absurd (le_of_mul_le_mul_right h3 q.t_pos) (not_le.2 hsmall)
  · -- nor is a bounded parabolic point from outside its horoballs
    obtain ⟨-, K, hK, hx₀K, hcov⟩ := hGF.isBoundedParabolicPoint x₀ hx₀
    obtain ⟨G, hG⟩ := exists_moebiusAtInfinity_infty_eq x₀
    change moebiusAtInfinity G OnePoint.infty = x₀ at hG
    obtain ⟨hτΓ, hpar, hfix⟩ := hτ x₀ hx₀
    rw [← hG] at hpar hfix hτΓ
    have hv := normSq_pos.2 (parabolic_coordinates hpar hfix).2.2
    set v := (G⁻¹ * τ (moebiusAtInfinity G OnePoint.infty) * G) 0 0 *
      (G⁻¹ * τ (moebiusAtInfinity G OnePoint.infty) * G) 0 1
    set b := G⁻¹ • h⁻¹ • basePoint
    set r : ℕ → UpperHalfSpace := fun n => G⁻¹ • h⁻¹ • g (φ n) • basePoint
    have hch : 1 < Real.cosh η := Real.one_lt_cosh.2 hη.ne'
    set T := Real.sqrt (normSq v / (2 * (Real.cosh η - 1)))
    have hrT : ∀ n, (r n).t ≤ T := by
      intro n
      have hd := hthick' (φ n) x₀ hx₀ h hh
      rw [mul_smul, mul_smul, ← dist_smul h⁻¹, inv_smul_smul, ← hG] at hd
      have hc : Real.cosh η ≤ 1 + normSq v / (2 * (r n).t ^ 2) :=
        cosh_dist_parabolic_smul hpar hfix (h⁻¹ • g (φ n) • basePoint) ▸
          (Real.cosh_le_cosh.2 (by rwa [abs_of_pos hη, abs_of_nonneg dist_nonneg]))
      have ht := (r n).t_pos
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ (by linarith)]
      have h3 : Real.cosh η - 1 ≤ normSq v / (2 * (r n).t ^ 2) := by linarith
      rw [le_div_iff₀ (by positivity)] at h3
      linarith
    have hr : Tendsto (fun n => ‖((r n).z, (r n).t)‖) atTop atTop := by
      have := (tendsto_smul_idealNhds G⁻¹ _).comp ((tendsto_smul_idealNhds h⁻¹ _).comp hlim)
      simp only [← moebiusAtInfinity.eq_def, moebiusAtInfinity_inv_apply] at this
      rw [← hG, moebiusAtInfinity_inv_apply, tendsto_idealNhds_infty_iff,
        ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded] at this
      exact this
    set K' : Set (OnePoint ℂ) := moebiusAtInfinity G ⁻¹' K
    have hK'inf : OnePoint.infty ∉ K' := fun e => hx₀K (hG ▸ e)
    obtain ⟨M, hM⟩ := ((OnePoint.isClosed_iff_of_notMem hK'inf).1
      (hK.isClosed.preimage (OnePoint.continuous_gl_smul _))).2.isBounded.exists_norm_le
    -- compare with the orbit point that the stabiliser brings near
    set B := Real.exp 1 * ((M + T + ‖b.z‖) ^ 2 + b.t ^ 2 + T ^ 2)
    have hbound : ∀ n, ‖(r n).z - b.z‖ ^ 2 ≤ B := by
      intro n
      obtain ⟨w, hwnear, hwend⟩ := exists_end_near (G⁻¹ * h⁻¹ * g (φ n))
      rw [mul_smul, mul_smul] at hwnear
      change ‖(r n).z - w‖ ≤ (r n).t at hwnear
      have hy : moebiusAtInfinity G (w : OnePoint ℂ) ∈ Λ := by
        rcases hwend with e | e <;>
          rw [← e, ← moebiusAtInfinity_mul, show G * (G⁻¹ * h⁻¹ * g (φ n)) = h⁻¹ * g (φ n) by
            group, moebiusAtInfinity_mul]
        exacts [hinv _ (inv_mem hh) _ (h0 _), hinv _ (inv_mem hh) _ (hinf _)]
      have hyx : moebiusAtInfinity G (w : OnePoint ℂ) ≠ x₀ := fun e =>
        OnePoint.coe_ne_infty w (MulAction.injective (SpecialLinearGroup.toGL G) (e.trans hG.symm))
      obtain ⟨δ', hδ', hfx, hmemK⟩ := hcov _ hy hyx
      set d := G⁻¹ * δ' * G with hd_def
      have hd0 : d 1 0 = 0 := by
        rw [← moebiusAtInfinity_infty_iff, hd_def, moebiusAtInfinity_mul, moebiusAtInfinity_mul,
          hG, hfx, ← hG, moebiusAtInfinity_inv_apply]
      have hd1 : ‖d 0 0‖ = 1 :=
        norm_apply_zero_zero_eq_one hτΓ hδ' hpar hfix (by rw [hG, hfx])
      have hdw : ‖d 0 0 ^ 2 * w + d 0 0 * d 0 1‖ ≤ M := by
        refine hM _ ?_
        show moebiusAtInfinity G (_ : OnePoint ℂ) ∈ K
        rw [← moebiusAtInfinity_coe_of_upper hd0, ← moebiusAtInfinity_mul, hd_def,
          show G * (G⁻¹ * δ' * G) = δ' * G by group, moebiusAtInfinity_mul]
        exact hmemK
      have hdr : ‖(d • r n).z - b.z‖ ≤ M + T + ‖b.z‖ := by
        have e : (d • r n).z = d 0 0 ^ 2 * ((r n).z - w) + (d 0 0 ^ 2 * w + d 0 0 * d 0 1) := by
          rw [smul_z_of_lower_left_eq_zero d hd0]; ring
        rw [e]
        refine (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans ?_) _)
        rw [norm_mul, norm_pow, hd1, one_pow, one_mul]
        linarith [hrT n]
      have hdt : (d • r n).t = (r n).t := by
        rw [smul_t_of_lower_left_eq_zero d hd0, normSq_eq_norm_sq, hd1, one_pow, one_mul]
      have hd' : dist b (r n) ≤ dist b (d • r n) + 1 := by
        have e : dist (d⁻¹ • b) (r n) =
            dist ((h * δ'⁻¹ * h⁻¹) • basePoint) (g (φ n) • basePoint) := by
          rw [← dist_smul (h * G)]
          congr 1 <;> simp [b, r, d, mul_smul]
        have e' : dist b (r n) = dist basePoint (g (φ n) • basePoint) := by
          simp only [b, r, dist_smul]
        rw [← dist_smul d⁻¹ b (d • r n), inv_smul_smul, e, e']
        exact hmin' _ _ (mul_mem (mul_mem hh (inv_mem hδ')) (inv_mem hh))
      have h1 := mul_le_mul_of_nonneg_right
        (cosh_le_exp_one_mul_cosh dist_nonneg dist_nonneg hd')
        (mul_nonneg (mul_nonneg zero_le_two b.t_pos.le) (r n).t_pos.le)
      rw [mul_assoc (Real.exp 1), cosh_dist_mul_two_t] at h1
      nth_rewrite 2 [← hdt] at h1
      rw [cosh_dist_mul_two_t, normSq_eq_norm_sq, normSq_eq_norm_sq, hdt, norm_sub_rev,
        norm_sub_rev b.z (d • r n).z] at h1
      refine le_trans (le_trans ?_ h1) (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le)
      · nlinarith [sq_nonneg b.t, sq_nonneg (r n).t]
      · have := pow_le_pow_left₀ (norm_nonneg _) hdr 2
        have := pow_le_pow_left₀ (r n).t_pos.le (hrT n) 2
        linarith
    obtain ⟨n, hn⟩ := (hr.eventually_gt_atTop (‖b.z‖ + Real.sqrt B + T)).exists
    have h2 : ‖(r n).z - b.z‖ ≤ Real.sqrt B := Real.le_sqrt_of_sq_le (hbound n)
    have h3 : ‖(r n).z‖ ≤ ‖b.z‖ + Real.sqrt B := by linarith [norm_sub_norm_le (r n).z b.z]
    refine absurd hn (not_lt.2 (max_le ?_ ?_))
    · linarith [(r n).t_pos, hrT n]
    · show ‖(r n).t‖ ≤ _
      rw [Real.norm_of_nonneg (r n).t_pos.le]
      linarith [hrT n, norm_nonneg b.z, Real.sqrt_nonneg B]

/-- In a discrete group parabolic elements move the points of a bounded set by a definite
amount. -/
theorem exists_pos_le_dist_smul (Γ : Subgroup SL(2, ℂ)) [DiscreteTopology Γ] (R : ℝ) :
    ∃ η > 0, η ≤ 1 ∧ ∀ σ ∈ Γ, (σ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic →
      (∃ x, moebiusAtInfinity σ x = x) → ∀ q, dist basePoint q ≤ R → η ≤ dist q (σ • q) := by
  by_cases hR : 0 ≤ R
  swap
  · exact ⟨1, one_pos, le_rfl, fun σ _ _ _ q hq => absurd (dist_nonneg.trans hq) hR⟩
  set Φ : Set SL(2, ℂ) := {σ | σ ∈ Γ ∧ dist basePoint (σ • basePoint) ≤ 2 * R + 1}
  have hΦ : Φ.Finite := finite_dist_basePoint_le Γ _
  have hpos : ∀ σ : SL(2, ℂ), ∃ η : ℝ, 0 < η ∧ (σ ∈ Γ →
      (σ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic → (∃ x, moebiusAtInfinity σ x = x) →
      ∀ q, dist basePoint q ≤ R → η ≤ dist q (σ • q)) := by
    intro σ
    by_cases hσ : (σ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧ ∃ x, moebiusAtInfinity σ x = x
    swap
    · exact ⟨1, one_pos, fun _ hp hx => absurd ⟨hp, hx⟩ hσ⟩
    obtain ⟨hpar, x, hx⟩ := hσ
    obtain ⟨g, rfl⟩ := exists_moebiusAtInfinity_infty_eq x
    obtain ⟨q₀, -, hq₀⟩ := (isCompact_closedBall basePoint R).exists_isMinOn
      ⟨basePoint, Metric.mem_closedBall_self hR⟩
      (continuous_id.dist (isometry_smul UpperHalfSpace σ).continuous).continuousOn
    exact ⟨_, dist_parabolic_smul_pos hpar hx q₀, fun _ _ _ q hq =>
      hq₀ (by simpa [Metric.mem_closedBall, dist_comm] using hq)⟩
  choose η hη hηle using hpos
  obtain ⟨η₀, hη₀, hη₀le⟩ : ∃ η₀ > 0, ∀ σ ∈ Φ, η₀ ≤ η σ := by
    rcases Φ.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨σ, hσ, hle⟩ := hΦ.exists_minimalFor η Φ h
      exact ⟨η σ, hη σ, fun σ' hσ' => le_of_not_gt fun hlt =>
        (hle hσ' hlt.le).not_gt hlt⟩
  refine ⟨min 1 η₀, lt_min one_pos hη₀, min_le_left _ _, fun σ hσ hpar hx q hq => ?_⟩
  by_cases hΦσ : σ ∈ Φ
  · exact (min_le_right _ _).trans ((hη₀le σ hΦσ).trans (hηle σ hσ hpar hx q hq))
  · refine (min_le_left _ _).trans (le_of_not_gt fun hlt => hΦσ ⟨hσ, ?_⟩)
    have h1 := dist_triangle basePoint q (σ • basePoint)
    have h2 := dist_triangle q (σ • q) (σ • basePoint)
    rw [dist_smul, dist_comm q basePoint] at h2
    linarith

/-- **Local finiteness of the translates of a wall**: if a subgroup `H` of the discrete group `Γ`
is geometrically finite on the closed invariant set `Λ`, then up to `H` only finitely many elements
of `Γ` bring a chord of `Λ` within a given distance of the base point. -/
theorem IsGeometricallyFiniteOn.exists_finite_cosets {H : Subgroup SL(2, ℂ)} [DiscreteTopology Γ]
    [DiscreteTopology H] (hle : H ≤ Γ) (hGF : IsGeometricallyFiniteOn H Λ X) (hΛ : IsClosed Λ)
    (hinv : ∀ γ ∈ H, ∀ x ∈ Λ, moebiusAtInfinity γ x ∈ Λ) (R : ℝ) :
    ∃ F : Set SL(2, ℂ), F.Finite ∧ ∀ γ ∈ Γ, ∀ p ∈ chords Λ,
      dist basePoint (γ • p) ≤ R → ∃ f ∈ F, f⁻¹ * γ ∈ H := by
  classical
  choose τ hτmem hτpar hτfix using fun x (hx : x ∈ X) => (hGF.isBoundedParabolicPoint x hx).1
  obtain ⟨η, hη, -, hηle⟩ := exists_pos_le_dist_smul Γ R
  obtain ⟨C, hC⟩ := hGF.exists_dist_le_or_dist_smul_lt hΛ hinv
    (τ := fun x => if hx : x ∈ X then τ x hx else 1)
    (fun x hx => by simp only [dif_pos hx]; exact ⟨hτmem x hx, hτpar x hx, hτfix x hx⟩) hη
  refine ⟨_, finite_dist_basePoint_le Γ (R + C), fun γ hγ p hp hd => ?_⟩
  rcases hC p hp with ⟨h, hh, hd'⟩ | ⟨x, hx, h, hh, hlt⟩
  · refine ⟨γ * h, ⟨mul_mem hγ (hle hh), (dist_triangle _ (γ • p) _).trans (add_le_add hd ?_)⟩, ?_⟩
    · rwa [mul_smul, dist_smul, dist_comm]
    · simpa [mul_assoc] using inv_mem hh
  · exfalso
    simp only [dif_pos hx] at hlt
    set g := γ * h
    have e : dist (γ • p) ((g * τ x hx * g⁻¹) • γ • p) = dist p ((h * τ x hx * h⁻¹) • p) := by
      rw [← dist_smul γ p]
      congr 1
      simp [g, mul_smul]
    have h1 := hηle (g * τ x hx * g⁻¹)
      (mul_mem (mul_mem (mul_mem hγ (hle hh)) (hle (hτmem x hx)))
        (inv_mem (mul_mem hγ (hle hh))))
      (by
        have := (isParabolic_conj_iff' g⁻¹ (τ x hx)).2 (hτpar x hx)
        rwa [inv_inv] at this)
      ⟨moebiusAtInfinity g x, by
        rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply,
          hτfix x hx]⟩ (γ • p) hd
    rw [e] at h1
    linarith

/-- **Horospheres at cusps of full rank are near the orbit**: if the stabiliser of `x` acts
cocompactly on the rest of the sphere, the points that a parabolic element at `x` moves by exactly
`η` are within a bounded distance of the orbit. -/
theorem IsBoundedParabolicPoint.exists_dist_le_of_dist_smul_eq [DiscreteTopology Γ]
    {x : OnePoint ℂ} (hx : IsBoundedParabolicPoint Γ Set.univ x) {τ : SL(2, ℂ)} (hτ : τ ∈ Γ)
    (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) (hfix : moebiusAtInfinity τ x = x)
    {η : ℝ} (hη : 0 < η) :
    ∃ C, ∀ p, dist p (τ • p) = η → ∃ δ ∈ Γ, dist (δ • basePoint) p ≤ C := by
  obtain ⟨-, K, hK, hxK, hcov⟩ := hx
  obtain ⟨G, hG⟩ := exists_moebiusAtInfinity_infty_eq x
  change moebiusAtInfinity G OnePoint.infty = x at hG
  subst hG
  set v := (G⁻¹ * τ * G) 0 0 * (G⁻¹ * τ * G) 0 1
  have hv : 0 < normSq v := normSq_pos.2 (parabolic_coordinates hpar hfix).2.2
  have hch : 1 < Real.cosh η := Real.one_lt_cosh.2 hη.ne'
  set T := Real.sqrt (normSq v / (2 * (Real.cosh η - 1)))
  have hT : 0 < T := Real.sqrt_pos.2 (div_pos hv (by linarith))
  set K' : Set (OnePoint ℂ) := moebiusAtInfinity G ⁻¹' K
  obtain ⟨M, hM⟩ := ((OnePoint.isClosed_iff_of_notMem (s := K') hxK).1
    (hK.isClosed.preimage (OnePoint.continuous_gl_smul _))).2.isBounded.exists_norm_le
  set b := G⁻¹ • basePoint
  refine ⟨((‖b.z‖ + M) ^ 2 + b.t ^ 2 + T ^ 2) / (2 * b.t * T) + 1, fun p hp => ?_⟩
  have hc := cosh_dist_parabolic_smul hpar hfix p
  rw [hp] at hc
  change Real.cosh η = 1 + normSq v / _ at hc
  set r := G⁻¹ • p with hr
  have hrt : r.t = T := by
    have ht := r.t_pos
    have e : normSq v = r.t ^ 2 * (2 * (Real.cosh η - 1)) := by
      rw [hc, add_sub_cancel_left]
      field_simp
    show r.t = Real.sqrt _
    rw [e, mul_div_cancel_right₀ _ (by linarith : 2 * (Real.cosh η - 1) ≠ 0), Real.sqrt_sq ht.le]
  obtain ⟨δ, hδ, hfx, hmem⟩ := hcov (moebiusAtInfinity G (r.z : OnePoint ℂ)) (Set.mem_univ _)
    fun e => OnePoint.coe_ne_infty _ (MulAction.injective (SpecialLinearGroup.toGL G) e)
  set d := G⁻¹ * δ * G with hd_def
  have hd0 : d 1 0 = 0 := by
    rw [← moebiusAtInfinity_infty_iff, hd_def, moebiusAtInfinity_mul, moebiusAtInfinity_mul,
      hfx, moebiusAtInfinity_inv_apply]
  have hd1 : ‖d 0 0‖ = 1 := norm_apply_zero_zero_eq_one hτ hδ hpar hfix hfx
  have hdz : ‖(d • r).z‖ ≤ M := by
    rw [smul_z_of_lower_left_eq_zero d hd0]
    refine hM _ ?_
    show moebiusAtInfinity G (_ : OnePoint ℂ) ∈ K
    rw [← moebiusAtInfinity_coe_of_upper hd0, ← moebiusAtInfinity_mul, hd_def,
      show G * (G⁻¹ * δ * G) = δ * G by group, moebiusAtInfinity_mul]
    exact hmem
  have hdt : (d • r).t = T := by
    rw [smul_t_of_lower_left_eq_zero d hd0, normSq_eq_norm_sq, hd1, one_pow, one_mul, hrt]
  refine ⟨δ⁻¹, inv_mem hδ, ?_⟩
  have e : dist (δ⁻¹ • basePoint) p = dist b (d • r) := by
    rw [← dist_smul δ, smul_inv_smul, ← dist_smul G⁻¹]
    simp [b, d, hr, mul_smul]
  rw [e]
  have hcd := cosh_dist_mul_two_t b (d • r)
  rw [hdt, normSq_eq_norm_sq] at hcd
  have hb := b.t_pos
  have hnum : ‖b.z - (d • r).z‖ ^ 2 ≤ (‖b.z‖ + M) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add_right hdz _)) 2
  have h1 : dist b (d • r) ≤ Real.cosh (dist b (d • r)) + 1 := by
    rw [Real.cosh_eq]
    linarith [Real.quadratic_le_exp_of_nonneg (dist_nonneg (x := b) (y := d • r)),
      Real.exp_pos (-dist b (d • r)), sq_nonneg (dist b (d • r) - 1)]
  refine h1.trans (add_le_add_left ?_ _)
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- A geodesic ray along which a parabolic element moves points by less than a given amount ends
at its fixed point. -/
theorem eq_of_forall_dist_smul_lt {g τ : SL(2, ℂ)}
    (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) {x : OnePoint ℂ}
    (hfix : moebiusAtInfinity τ x = x) {η t₀ : ℝ} (ht₀ : 0 < t₀)
    (h : ∀ t (ht : 0 < t), t ≤ t₀ →
      dist (g • UpperHalfSpace.mk 0 t ht) (τ • g • UpperHalfSpace.mk 0 t ht) < η) :
    moebiusAtInfinity g ((0 : ℂ) : OnePoint ℂ) = x := by
  obtain ⟨G, rfl⟩ := exists_moebiusAtInfinity_infty_eq x
  change moebiusAtInfinity τ (moebiusAtInfinity G OnePoint.infty) =
    moebiusAtInfinity G OnePoint.infty at hfix
  show moebiusAtInfinity g ((0 : ℂ) : OnePoint ℂ) = moebiusAtInfinity G OnePoint.infty
  by_contra hne
  set f := G⁻¹ * g with hf
  have hd : f 1 1 ≠ 0 := fun e => hne (by
    rw [show g = G * f by rw [hf, mul_inv_cancel_left], moebiusAtInfinity_mul]
    congr 1
    rw [moebiusAtInfinity_zero_eq, spherePoint, if_pos e])
  set v := (G⁻¹ * τ * G) 0 0 * (G⁻¹ * τ * G) 0 1
  have hv : 0 < normSq v := normSq_pos.2 (parabolic_coordinates hpar hfix).2.2
  have hη : 0 < η := lt_of_le_of_lt dist_nonneg (h t₀ ht₀ le_rfl)
  -- along the ray the heights tend to zero
  set t := min t₀ (normSq (f 1 1) * Real.sqrt (normSq v / (2 * Real.cosh η))) with ht_def
  have ht : 0 < t := lt_min ht₀ (mul_pos (normSq_pos.2 hd)
    (Real.sqrt_pos.2 (div_pos hv (by positivity))))
  have hlt := h t ht (min_le_left _ _)
  have hc := cosh_dist_parabolic_smul hpar hfix (g • UpperHalfSpace.mk 0 t ht)
  rw [← mul_smul G⁻¹, ← hf] at hc
  have hh : (f • UpperHalfSpace.mk 0 t ht).t ≤ Real.sqrt (normSq v / (2 * Real.cosh η)) := by
    rw [smul_t, mk_t, div_le_iff₀ (denom_pos _ _)]
    refine le_trans (min_le_right _ _) ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    simp only [denom, mk_z, mul_zero, zero_add]
    nlinarith [normSq_nonneg (f 1 0), sq_nonneg (UpperHalfSpace.mk 0 t ht).t]
  have hpos := (f • UpperHalfSpace.mk 0 t ht).t_pos
  have h2 : 2 * (f • UpperHalfSpace.mk 0 t ht).t ^ 2 * Real.cosh η ≤ normSq v := by
    have := pow_le_pow_left₀ hpos.le hh 2
    rw [Real.sq_sqrt (div_nonneg (normSq_nonneg v) (by positivity)),
      le_div_iff₀ (by positivity)] at this
    linarith
  have h3 : Real.cosh (dist (g • UpperHalfSpace.mk 0 t ht)
      (τ • g • UpperHalfSpace.mk 0 t ht)) < Real.cosh η := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hη]
    exact hlt
  rw [hc] at h3
  change 1 + normSq v / _ < _ at h3
  have h4 : Real.cosh η ≤ normSq v / (2 * (f • UpperHalfSpace.mk 0 t ht).t ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith

end Kleinian
