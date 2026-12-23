/-
The radius of a tube and the width of a cusp of a discrete group in a frame.
-/
import Canon.Lemmas.Hyperbolic.ThickTriangulation.Frames
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Tube radii and cusp widths

For a discrete subgroup of `SL(2, ℂ)` and a frame `P`, the axial part consists of the eigenvalues
of the elements that are diagonal in the frame and the translation part of the translations. The
tube radius is the least radius at which all axial elements move points enough, so inside it one of
them moves points less; the cusp width is the least length of a translation.

## Main results

* `Hyperbolic.ThickTriangulation.radius_lt_tubeRadius_iff`: the inside of a tube.
* `Hyperbolic.ThickTriangulation.cuspWidth_pos`: the width of a cusp is positive.
* `Hyperbolic.ThickTriangulation.exists_dilationDefect_lt_imp_le_tubeRadius`: a short element has
  a wide tube, uniformly in the group.
-/

noncomputable section

open Complex Matrix MatrixGroups Set Filter Topology

namespace Hyperbolic.ThickTriangulation

open Jorgensen SiteCells

variable (H : Subgroup SL(2, ℂ))

/-- The eigenvalues of the elements, other than `±1`, that are diagonal in the frame. -/
def axialPart (P : SL(2, ℂ)) : Set ℂˣ :=
  {u | P⁻¹ * diagHom u * P ∈ H ∧ (u : ℂ) ^ 2 ≠ 1}

/-- The nonzero translations of the frame in the group. -/
def transPart (P : SL(2, ℂ)) : Set ℂ :=
  {w | P⁻¹ * affineMatrix 0 w * P ∈ H ∧ w ≠ 0}

/-- The radii at which every axial element has displacement with hyperbolic cosine at least
`1 + E`. -/
def thickRadii (E : ℝ) (P : SL(2, ℂ)) : Set ℝ :=
  {σ | 0 ≤ σ ∧ ∀ u ∈ axialPart H P, E ≤ dilationDefect u + turnDefect u * σ ^ 2}

/-- The radius of the tube of the frame: the least thick radius, zero if there is none. -/
def tubeRadius (E : ℝ) (P : SL(2, ℂ)) : ℝ := sInf (thickRadii H E P)

/-- The width of the cusp of the frame: the least length of a translation, zero if there is
none. -/
def cuspWidth (P : SL(2, ℂ)) : ℝ := sInf ((fun w : ℂ => ‖w‖) '' transPart H P)

variable {H}

/-- The eigenvalue can be replaced by its negative. -/
theorem neg_mem_axialPart (hneg : -1 ∈ H) {P : SL(2, ℂ)} {u : ℂˣ} (hu : u ∈ axialPart H P) :
    -u ∈ axialPart H P := by
  refine ⟨?_, by simpa using hu.2⟩
  have e : diagHom (-u) = -1 * diagHom u := by
    obtain ⟨a, b, c, d⟩ := diagHom_apply (-u)
    obtain ⟨a', b', c', d'⟩ := diagHom_apply u
    refine ext_two ?_ ?_ ?_ ?_ <;> simp [a, b, c, d, a', b', c', d', inv_neg]
  rw [e, show P⁻¹ * (-1 * diagHom u) * P = -1 * (P⁻¹ * diagHom u * P) by simp]
  exact H.mul_mem hneg hu.1

/-- In a discrete subgroup the elements near the identity are trivial. -/
theorem exists_forall_entries_near_one [DiscreteTopology H] (P : SL(2, ℂ)) :
    ∃ η > 0, ∀ M : SL(2, ℂ), P⁻¹ * M * P ∈ H →
      (∀ i j, ‖(M.val - 1) i j‖ < η) → M = 1 := by
  by_contra! h
  choose M hM hn hne using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  have hlim : Tendsto (fun n => P⁻¹ * M n * P) atTop (𝓝 1) := by
    have hM1 : Tendsto M atTop (𝓝 1) := by
      have h : ∀ i j, Tendsto (fun n => M n i j) atTop (𝓝 ((1 : SL(2, ℂ)) i j)) := fun i j => by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hn n i j).le)
          tendsto_one_div_add_atTop_nhds_zero_nat
      exact tendsto_of_entries (h 0 0) (h 0 1) (h 1 0) (h 1 1)
    simpa using (tendsto_const_nhds (x := P⁻¹)).mul hM1 |>.mul (tendsto_const_nhds (x := P))
  obtain ⟨n, hn1⟩ := (eventually_eq_of_tendsto_of_mem_discrete hM hlim).exists
  exact hne n (by rwa [mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at hn1)

/-- An element near the identity in its diagonal frame has eigenvalue near one. -/
theorem exists_pos_le_norm_sq_sub_one [DiscreteTopology H] (hneg : -1 ∈ H) (P : SL(2, ℂ)) :
    ∃ η > 0, ∀ u ∈ axialPart H P, η ≤ ‖(u : ℂ) ^ 2 - 1‖ := by
  obtain ⟨η, hη, h⟩ := exists_forall_entries_near_one (H := H) P
  have key : ∀ u ∈ axialPart H P, min η 1 / 2 ≤ ‖(u : ℂ) - 1‖ := by
    intro u hu
    by_contra! hlt
    have hb : ‖(u : ℂ) - 1‖ < 1 / 2 := by linarith [min_le_right η 1]
    have hlow : 1 / 2 < ‖(u : ℂ)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (u : ℂ)
      rw [norm_one, norm_sub_rev] at this
      linarith
    have h1 : diagHom u = 1 := by
      obtain ⟨a, b, c, d⟩ := diagHom_apply u
      refine h _ hu.1 fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [a, b, c, d, hη]
      · linarith [min_le_left η 1]
      · rw [show (u : ℂ)⁻¹ - 1 = -(((u : ℂ) - 1) / (u : ℂ)) by field_simp [u.ne_zero]; ring,
          norm_neg, norm_div, div_lt_iff₀ (by linarith)]
        nlinarith [min_le_left η 1]
    exact (diagHom_ne hu.2).1 h1
  refine ⟨(min η 1 / 2) ^ 2, by positivity, fun u hu => ?_⟩
  have h1 := key u hu
  have h2 := key (-u) (neg_mem_axialPart hneg hu)
  rw [Units.val_neg, show -(u : ℂ) - 1 = -((u : ℂ) + 1) by ring, norm_neg] at h2
  rw [show (u : ℂ) ^ 2 - 1 = ((u : ℂ) - 1) * ((u : ℂ) + 1) by ring, norm_mul, sq]
  exact mul_le_mul h1 h2 (by positivity) (norm_nonneg _)

/-- Some radius is thick. -/
theorem thickRadii_nonempty [DiscreteTopology H] (hneg : -1 ∈ H) {E : ℝ} (hE : 0 < E)
    (P : SL(2, ℂ)) : (thickRadii H E P).Nonempty := by
  obtain ⟨η, hη, h⟩ := exists_pos_le_norm_sq_sub_one hneg P (H := H)
  refine ⟨√(4 * (E + 1) ^ 2) / η, by positivity, fun u hu => ?_⟩
  by_cases hA : E ≤ dilationDefect u
  · nlinarith [turnDefect_nonneg u, sq_nonneg (√(4 * (E + 1) ^ 2) / η)]
  set L := ‖(u : ℂ)‖ ^ 2
  have hL : 0 < L := pow_pos (norm_pos_iff.2 u.ne_zero) 2
  have hLb : L ≤ 2 * E + 2 := by
    rw [not_le, dilationDefect, div_lt_iff₀ (by positivity)] at hA
    nlinarith
  have hB : η ^ 2 / (2 * L) ≤ turnDefect u :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hη.le (h u hu) 2) (by positivity)
  have h2 : (√(4 * (E + 1) ^ 2) / η) ^ 2 * η ^ 2 = 4 * (E + 1) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  have h3 : E ≤ η ^ 2 / (2 * L) * (√(4 * (E + 1) ^ 2) / η) ^ 2 := by
    rw [div_mul_eq_mul_div, mul_comm, h2, le_div_iff₀ (by positivity)]
    nlinarith
  nlinarith [dilationDefect_nonneg u,
    mul_le_mul_of_nonneg_right hB (sq_nonneg (√(4 * (E + 1) ^ 2) / η))]

/-- The thick radii form a closed set. -/
theorem isClosed_thickRadii (E : ℝ) (P : SL(2, ℂ)) : IsClosed (thickRadii H E P) := by
  have : thickRadii H E P = Ici 0 ∩
      ⋂ u ∈ axialPart H P, {σ : ℝ | E ≤ dilationDefect u + turnDefect u * σ ^ 2} := by
    ext σ; simp [thickRadii]
  rw [this]
  exact isClosed_Ici.inter (isClosed_biInter fun u _ => isClosed_le continuous_const (by fun_prop))

/-- The tube radius is not negative. -/
theorem tubeRadius_nonneg (E : ℝ) (P : SL(2, ℂ)) : 0 ≤ tubeRadius H E P :=
  Real.sInf_nonneg fun _ h => h.1

/-- **The inside of a tube**: exactly below the tube radius some axial element moves less. -/
theorem radius_lt_tubeRadius_iff [DiscreteTopology H] (hneg : -1 ∈ H) {E : ℝ} (hE : 0 < E)
    (P : SL(2, ℂ)) {σ : ℝ} (hσ : 0 ≤ σ) :
    σ < tubeRadius H E P ↔
      ∃ u ∈ axialPart H P, dilationDefect u + turnDefect u * σ ^ 2 < E := by
  have hb : BddBelow (thickRadii H E P) := ⟨0, fun x hx => hx.1⟩
  constructor
  · intro h
    by_contra! hn
    exact not_le.2 h (csInf_le hb ⟨hσ, hn⟩)
  · rintro ⟨u, hu, hlt⟩
    by_contra! hle
    have hmem := (isClosed_thickRadii E P).csInf_mem (thickRadii_nonempty hneg hE P) hb
    have h := hmem.2 u hu
    have h2 : tubeRadius H E P ^ 2 ≤ σ ^ 2 :=
      pow_le_pow_left₀ (tubeRadius_nonneg E P) hle 2
    change E ≤ _ + _ * tubeRadius H E P ^ 2 at h
    nlinarith [turnDefect_nonneg u]

/-- At and beyond the tube radius every axial element moves enough, and at a fraction `c` of it by
the square of the fraction as much. -/
theorem le_of_mul_tubeRadius_le [DiscreteTopology H] (hneg : -1 ∈ H) {E : ℝ} (hE : 0 < E)
    {P : SL(2, ℂ)} {u : ℂˣ} (hu : u ∈ axialPart H P) {c σ : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hσ : c * tubeRadius H E P ≤ σ) :
    c ^ 2 * E ≤ dilationDefect u + turnDefect u * σ ^ 2 := by
  have hmem := (isClosed_thickRadii (H := H) E P).csInf_mem (thickRadii_nonempty hneg hE P)
    ⟨0, fun x hx => hx.1⟩
  have h := hmem.2 u hu
  change E ≤ _ + _ * tubeRadius H E P ^ 2 at h
  have hA := dilationDefect_nonneg u
  have hB := turnDefect_nonneg u
  have h0 := tubeRadius_nonneg (H := H) E P
  calc c ^ 2 * E ≤ c ^ 2 * (dilationDefect u + turnDefect u * tubeRadius H E P ^ 2) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg c)
    _ = c ^ 2 * dilationDefect u + turnDefect u * (c * tubeRadius H E P) ^ 2 := by ring
    _ ≤ _ := add_le_add (mul_le_of_le_one_left hA (pow_le_one₀ hc.1 hc.2))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hc.1 h0) hσ 2) hB)

/-- The width of a cusp is positive. -/
theorem cuspWidth_pos [DiscreteTopology H] {P : SL(2, ℂ)} (h : (transPart H P).Nonempty) :
    0 < cuspWidth H P := by
  obtain ⟨η, hη, hsmall⟩ := exists_forall_entries_near_one (H := H) P
  refine hη.trans_le (le_csInf (h.image _) ?_)
  rintro _ ⟨w, ⟨hw, hw0⟩, rfl⟩
  by_contra! hlt
  have h1 : affineMatrix 0 w = 1 := by
    obtain ⟨a, b, c, d⟩ := affineMatrix_apply 0 w
    refine hsmall _ hw fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [a, b, c, d, hη, hlt]
  have := congrArg (fun g : SL(2, ℂ) => g 0 1) h1
  simp [(affineMatrix_apply 0 w).2.1] at this
  exact hw0 this

/-- The width bounds every translation from below. -/
theorem cuspWidth_le {P : SL(2, ℂ)} {w : ℂ} (hw : w ∈ transPart H P) :
    cuspWidth H P ≤ ‖w‖ :=
  csInf_le ⟨0, by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg z⟩ ⟨w, hw, rfl⟩

/-- Every length above the width exceeds that of a translation. -/
theorem exists_norm_lt_of_cuspWidth_lt {P : SL(2, ℂ)} (h : (transPart H P).Nonempty) {x : ℝ}
    (hx : cuspWidth H P < x) : ∃ w ∈ transPart H P, ‖w‖ < x := by
  obtain ⟨_, ⟨w, hw, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (h.image _) hx
  exact ⟨w, hw, hlt⟩

/-- **Short elements have wide tubes**: the eigenvalue of some power turns little. -/
theorem exists_dilationDefect_lt_imp_le_tubeRadius {E R : ℝ} (hE : 0 < E) :
    ∃ a > 0, ∀ (H : Subgroup SL(2, ℂ)) [DiscreteTopology H], -1 ∈ H → ∀ (P : SL(2, ℂ)),
      (∀ u ∈ axialPart H P, ‖(u : ℂ)‖ ≠ 1) →
      ∀ u ∈ axialPart H P, dilationDefect u < a → R ≤ tubeRadius H E P := by
  -- the displacement is small when the translation and the turn are
  obtain ⟨ζ, hζ, hζE⟩ : ∃ ζ > 0, ∀ l t : ℝ, |l| < ζ → |t| < ζ →
      Real.cosh l - 1 + (Real.cosh l - Real.cos t) * R ^ 2 < E := by
    have hc : Continuous fun q : ℝ × ℝ =>
        Real.cosh q.1 - 1 + (Real.cosh q.1 - Real.cos q.2) * R ^ 2 := by fun_prop
    obtain ⟨ζ, hζ, hb⟩ := Metric.mem_nhds_iff.1
      (hc.continuousAt (x := (0, 0)) |>.preimage_mem_nhds (Iio_mem_nhds (show (_ : ℝ) < E by
        simpa using hE)))
    refine ⟨ζ, hζ, fun l t hl ht => hb (a := (l, t)) ?_⟩
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using ⟨hl, ht⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / ζ)
  have hπ := Real.pi_pos
  have hN0 : 0 < N := Nat.cast_pos.1 ((div_pos (by positivity) hζ).trans hN)
  refine ⟨Real.cosh (ζ / N) - 1, sub_pos.2 (Real.one_lt_cosh.2 (by positivity)),
    fun H _ hneg P hnorm u hu ha => ?_⟩
  by_contra! hlt
  set μ : ℂ := Complex.log ((u : ℂ) ^ 2) with hμ
  have hu0 : (u : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 u.ne_zero
  have hexp : Complex.exp μ = (u : ℂ) ^ 2 := Complex.exp_log hu0
  have hL : ‖(u : ℂ)‖ ^ 2 = Real.exp μ.re := by rw [← norm_pow, ← hexp, Complex.norm_exp]
  have hA : dilationDefect u = Real.cosh μ.re - 1 := by
    rw [dilationDefect, hL, Real.cosh_eq, Real.exp_neg]
    field_simp
    ring
  have hl : |μ.re| < ζ / N := by
    rw [hA, sub_lt_sub_iff_right] at ha
    simpa [abs_of_pos (div_pos hζ (show (0 : ℝ) < N by exact_mod_cast hN0))] using
      Real.cosh_lt_cosh.1 ha
  obtain ⟨j, k, hk0, hkN, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (μ.im / (2 * Real.pi)) hN0
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n := ⟨k.toNat, (Int.toNat_of_nonneg hk0.le).symm⟩
  have hn0 : 0 < n := by exact_mod_cast hk0
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast hkN
  have h1 : |(n : ℝ) * μ.re| < ζ := by
    rw [abs_mul, Nat.abs_cast]
    calc (n : ℝ) * |μ.re| ≤ N * |μ.re| := mul_le_mul_of_nonneg_right hnN (abs_nonneg _)
      _ < N * (ζ / N) := mul_lt_mul_of_pos_left hl (by exact_mod_cast hN0)
      _ = ζ := mul_div_cancel₀ _ (by positivity)
  set t := (n : ℝ) * μ.im - j * (2 * Real.pi) with ht
  have h2 : |t| < ζ := by
    have h3 : |t| = |(((n : ℤ) : ℝ) * (μ.im / (2 * Real.pi)) - j)| * (2 * Real.pi) := by
      rw [← abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity), ← abs_mul,
        abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity), ht]
      congr 1
      push_cast
      field_simp
    rw [h3]
    refine (mul_le_mul_of_nonneg_right hjk (by positivity)).trans_lt ?_
    rw [div_lt_iff₀ hζ] at hN
    rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
    nlinarith
  set v := u ^ n with hv
  have hv2 : (v : ℂ) ^ 2 = Complex.exp (n * μ) := by
    rw [Complex.exp_nat_mul, hexp, hv, Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul, mul_comm]
  have hvmem : v ∈ axialPart H P := by
    refine ⟨?_, fun h => hnorm u hu ?_⟩
    · rw [hv, map_pow, show P⁻¹ * diagHom u ^ n * P = P⁻¹ * diagHom u ^ n * P⁻¹⁻¹ by rw [inv_inv],
        ← conj_pow, inv_inv]
      exact H.pow_mem hu.1 n
    · have := congrArg (fun z : ℂ => ‖z‖) h
      rw [hv, Units.val_pow_eq_pow_val, ← pow_mul] at this
      simp only [norm_pow, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by positivity)).1 this
  have hLv : ‖(v : ℂ)‖ ^ 2 = Real.exp (n * μ.re) := by
    rw [← norm_pow, hv2, Complex.norm_exp]
    simp
  have hlt' : dilationDefect v + turnDefect v * R ^ 2 < E := by
    refine lt_of_eq_of_lt ?_ (hζE _ t h1 h2)
    have hsq : ‖(v : ℂ) ^ 2 - 1‖ ^ 2 =
        (‖(v : ℂ)‖ ^ 2) ^ 2 - 2 * ((v : ℂ) ^ 2).re + 1 := by
      rw [Complex.sq_norm ((v : ℂ) ^ 2 - 1), Complex.normSq_sub, Complex.normSq_eq_norm_sq,
        norm_pow]
      simp
      ring
    have hre : ((v : ℂ) ^ 2).re = ‖(v : ℂ)‖ ^ 2 * Real.cos t := by
      rw [hv2, Complex.exp_re, hLv, ht, Real.cos_sub_int_mul_two_pi]
      simp
    rw [dilationDefect, turnDefect, hsq, hre, hLv, Real.cosh_eq, Real.exp_neg]
    have := Real.exp_pos ((n : ℝ) * μ.re)
    field_simp
    ring
  obtain hR | hR := le_or_gt R 0
  · exact hlt.not_ge (hR.trans (tubeRadius_nonneg E P))
  · exact hlt.not_gt ((radius_lt_tubeRadius_iff hneg hE P hR.le).2 ⟨v, hvmem, hlt'⟩)

end Hyperbolic.ThickTriangulation
