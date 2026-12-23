/-
Discs around the central classes of the moduli space of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.CurveNorm
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.DiscLocal
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ModuliChart

/-!
# Discs around the central classes

The constant terms of the Szegő kernel of a representation with values in the centre vanish, because
they commute with the matrices in `SU(2)` and have trace zero.  So the norm of a homogeneous
coordinate of the moduli space of genus two is stationary at a central class, while `Tip.kink` grows
with the distance.

## Main results

* `FurtherTheory.Faithful.szegoDiagonal_eq_zero_of_central`
* `FurtherTheory.Faithful.hasDisc_of_central`: the discs around the central classes.
-/

open Complex FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge Filter Function Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator Quaternion

noncomputable section

namespace FurtherTheory.Faithful

variable {h : SurfaceGroupExtension 2 →* SL(2, ℝ)} {ρ₀ : Tip.Rep}

/-- Conjugation does not change a central representation. -/
theorem smul_eq_of_central (h₀ : ∀ x, Tip.quad ρ₀ x = (((Tip.quad ρ₀ x).re : ℝ) : ℍ[ℝ]))
    (k : Matrix.specialUnitaryGroup (Fin 2) ℂ) : ConjAct.toConjAct k • ρ₀ = ρ₀ :=
  Tip.quad_injective (funext fun x => by
    rw [Tip.quad_smul, Tip.conjQuad, h₀ x, ← Quaternion.coe_commutes, mul_assoc,
      Tip.mul_star_of_norm (Tip.norm_quat k), mul_one])

/-- **The constant terms of the Szegő kernel of a central representation vanish.** -/
theorem szegoDiagonal_eq_zero_of_central (hh : IsTeichmullerPoint h)
    (h₀ : ∀ x, Tip.quad ρ₀ x = (((Tip.quad ρ₀ x).re : ℝ) : ℍ[ℝ]))
    (hD : Quotient.mk'' ρ₀ ∉ spinorLocus h) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    szegoDiagonal (szegoKernel (markingHom h) (surfaceHom ρ₀)) z = 0 := by
  have hB := isFormField_szegoDiagonal le_rfl hh
  have : Nonempty (SpecialUnitaryModuli 2 2 0) := ⟨Quotient.mk'' ρ₀⟩
  obtain ⟨-, ρ, hρ, rfl⟩ := Tip.dense_irreducibleModuli.nonempty
  obtain ⟨c, hc⟩ := exists_eq_smul_one hρ
    (Y := szegoDiagonal (szegoKernel (markingHom h) (surfaceHom ρ₀)) z) fun x => by
      have h1 := hB.smul_eq 0 (mem_univ _) ρ₀ hD (ρ.1 x) z hz
      rw [smul_eq_of_central h₀] at h1
      conv_rhs => rw [h1, mul_assoc, su_star_mul, mul_one]
  have h1 := hB.trace_eq_zero 0 (mem_univ _) ρ₀ hD z hz
  rw [hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at h1
  rw [hc, (mul_eq_zero.1 h1).resolve_right (by norm_num), zero_smul]

/-- **The constant terms near a central representation are small.** -/
theorem eventually_norm_szegoDiagonal_lt (hh : IsTeichmullerPoint h)
    (h₀ : ∀ x, Tip.quad ρ₀ x = (((Tip.quad ρ₀ x).re : ℝ) : ℍ[ℝ]))
    (hD : Quotient.mk'' ρ₀ ∉ spinorLocus h) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ upperHalfPlaneSet) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ ρ in 𝓝 ρ₀, ∀ z ∈ K,
      ‖szegoDiagonal (szegoKernel (markingHom h) (surfaceHom ρ)) z‖ < ε := by
  refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
  obtain ⟨Φ, hΦ, hΦB⟩ := (isFormField_szegoDiagonal le_rfl hh).isEntrySmoothAt 0 (mem_univ _) ρ₀ hD
    z (hKU hz)
  have h1 : Tendsto (fun y : Tip.Rep × ℂ => (((0 : ℝ), y.2), y.1)) (𝓝 (ρ₀, z)) (𝓝 ((0, z), ρ₀)) :=
    Continuous.tendsto (by fun_prop) _
  have h2 : ContinuousAt (fun y : Tip.Rep × ℂ => Φ ((0, y.2), entries y.1)) (ρ₀, z) :=
    ContinuousAt.comp (g := Φ) (f := fun y : Tip.Rep × ℂ => (((0 : ℝ), y.2), entries y.1))
      hΦ.continuousAt ((continuous_const.prodMk continuous_snd).prodMk
        (continuous_entries.comp continuous_fst)).continuousAt
  have h3 : Φ ((0, z), entries ρ₀) = 0 :=
    hΦB.self_of_nhds.symm.trans (szegoDiagonal_eq_zero_of_central hh h₀ hD (hKU hz))
  have h4 : ∀ᶠ y : Tip.Rep × ℂ in 𝓝 (ρ₀, z), ‖Φ ((0, y.2), entries y.1)‖ < ε :=
    h2.norm.eventually_lt_const (by simpa only [h3, norm_zero] using hε)
  filter_upwards [h1.eventually hΦB, h4] with y h5 h6
  exact (congrArg norm h5).trans_lt h6

namespace Tip

/-- The coordinates of a quaternion are at most its norm. -/
theorem abs_imI_imJ_le (q : ℍ[ℝ]) : |q.imI| ≤ ‖q‖ ∧ |q.imJ| ≤ ‖q‖ := by
  have h1 := Quaternion.normSq_eq_norm_mul_self q
  rw [Quaternion.normSq_def', ← sq] at h1
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg q.re, sq_nonneg q.imJ, sq_nonneg q.imK])
    (norm_nonneg q), abs_le_of_sq_le_sq (by
      nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imK]) (norm_nonneg q)⟩

/-- **The kink near a central class** grows at least as the coordinates of the conical chart. -/
theorem norm_le_quadKink {y : Coord × Coord} (hs : IsSlit (centralFamily y))
    {ε : Fin 2 × Fin 2 → ℝ} (hε : ∀ x, ε x * ε x = 1) :
    ‖y‖ ≤ quadKink (shift hε 0 (toRep (centralFamily y))) := by
  set T := shift hε 0 (toRep (centralFamily y)) with hT
  have h1 : ∀ x, ‖T x - star (T x)‖ ≤ quadKink T := fun x =>
    (PiLp.norm_apply_le (imaginaryParts T) x).trans (le_add_of_nonneg_left (norm_nonneg _))
  have h2 : ∀ x, ‖T x - star (T x)‖ = ‖centralFamily y x - star (centralFamily y x)‖ := fun x => by
    set k := root (centralFamily y (x.1, 0)) (centralFamily y (x.1, 1)) with hk
    have hk1 : ‖k‖ = 1 := hs.norm_root x.1
    have h3 : T x = ε x • (star k * centralFamily y x * k) := by
      rw [hT, shift_apply, add_zero]
      rfl
    have h4 : T x - star (T x) =
        ε x • (star k * (centralFamily y x - star (centralFamily y x)) * k) := by
      rw [h3, Quaternion.star_smul, star_mul, star_mul, star_star, ← smul_sub, mul_sub, sub_mul,
        mul_assoc (star k) (star _) k]
    have h5 : ‖ε x‖ = 1 := by
      rcases mul_self_eq_one_iff.1 (hε x) with h | h <;> simp [h]
    rw [h4, norm_smul, norm_mul, norm_mul, norm_star, hk1, h5, one_mul, one_mul, mul_one]
  have h3 : ∀ x, |y.1 x| ≤ quadKink T ∧ |y.2 x| ≤ quadKink T := fun x => by
    obtain ⟨h4, h5⟩ := abs_imI_imJ_le (centralFamily y x - star (centralFamily y x))
    have e1 : (centralFamily y x - star (centralFamily y x)).imI = 2 * y.1 x := by
      simp [centralFamily]
      ring
    have e2 : (centralFamily y x - star (centralFamily y x)).imJ = 2 * y.2 x := by
      simp [centralFamily]
      ring
    rw [e1, ← h2, abs_mul, abs_two] at h4
    rw [e2, ← h2, abs_mul, abs_two] at h5
    exact ⟨by linarith [h1 x, abs_nonneg (y.1 x)], by linarith [h1 x, abs_nonneg (y.2 x)]⟩
  have h0 : 0 ≤ quadKink T := (norm_nonneg _).trans (h1 0)
  exact norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg h0).2 fun x => (h3 x).1,
    (pi_norm_le_iff_of_nonneg h0).2 fun x => (h3 x).2⟩

end Tip

open Tip in
/-- **The norm of a homogeneous coordinate is stationary at a central class**: near it the logarithm
changes at most by a small multiple of the kink, as long as the class is irreducible. -/
theorem eventually_abs_log_norm_le (Q : QuantumModuli 2 2 0) (hh : IsTeichmullerPoint h)
    {β : irreducibleModuli 2 2 0 → EuclideanSpace ℝ (Fin (moduliDim 2 2)) →L[ℝ] ℂ}
    (hβ : IsHiggsForm Q h (Subtype.val ⁻¹' (spinorLocus h)ᶜ)
      (fun ρ => szegoDiagonal (szegoKernel (markingHom h) (surfaceHom ρ.1))) β) {s : Q.Total → ℂ}
    (hs : IsPotentialFrame Q (spinorLocus h)ᶜ (fun m => β m) s)
    (h₀ : ∀ x, Tip.quad ρ₀ x = (((Tip.quad ρ₀ x).re : ℝ) : ℍ[ℝ]))
    (hD : Quotient.mk'' ρ₀ ∉ spinorLocus h) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ m in 𝓝[irreducibleModuli 2 2 0] Quotient.mk'' ρ₀, ∀ p p₀, Q.proj p = m →
      Q.proj p₀ = Quotient.mk'' ρ₀ → |Real.log ‖s p‖ - Real.log ‖s p₀‖| ≤ ζ * Tip.kink m := by
  -- the conical chart
  have hε : ∀ x, (quad ρ₀ x).re * (quad ρ₀ x).re = 1 := fun x => by
    have h1 := isUnitary_quad ρ₀ x
    rw [h₀ x, Quaternion.norm_coe, Real.norm_eq_abs] at h1
    rw [← abs_mul_abs_self, h1, one_mul]
  have hq₀ : quad ρ₀ = shift hε 0 fun _ => 1 := funext fun x => by
    rw [shift_apply]
    refine (h₀ x).trans ?_
    ext <;> simp
  have hcomm : IsCommuting fun _ => 1 := fun _ _ => Commute.refl _
  obtain ⟨r, hr, G, hG, hslit, hGq⟩ :=
    isQuadChart_centralCone.exists_isConeChart isSlit_one hcomm (isSymmetry_shift hε 0) hq₀
  set T : Coord × Coord → Quadruple := fun y => shift hε 0 (toRep (centralFamily y)) with hT
  have hTs : ∀ y ∈ Metric.ball (0 : Coord × Coord) r, ContDiffAt ℝ ∞ T y := fun y hy =>
    (shift hε 0).contDiff.contDiffAt.comp y ((contDiffAt_toRep (hslit y hy)).comp y
      (isQuadChart_centralCone.contDiffAt y (Metric.ball_subset_ball hr hy)))
  have h0r : (0 : Coord × Coord) ∈ Metric.ball (0 : Coord × Coord) r := Metric.mem_ball_self hG.pos
  have hT0 : T 0 = quad ρ₀ := by
    rw [hq₀, hT]
    beta_reduce
    rw [isQuadChart_centralCone.apply_zero, hcomm.toRep_eq isSlit_one]
  have hcl := hG.zero_mem_closure
  have hG0 : G 0 = ρ₀ := quad_injective ((hGq 0 ⟨hcl, h0r⟩).trans hT0)
  have hGt : Tendsto G (𝓝[closure centralCone] 0) (𝓝 ρ₀) := by
    rw [isInducing_quad.tendsto_nhds_iff, ← hT0]
    refine ((hTs 0 h0r).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hG.pos)]
      with y hy hyr using (hGq y ⟨hy, hyr⟩).symm
  -- the constants
  obtain ⟨K, C, hK, hKU, hC, hest⟩ := exists_abs_log_norm_le Q hh hβ hs
  set L := ‖fderiv ℝ T 0‖ + 1
  have hL : 0 < L := by positivity
  obtain ⟨η, hη, hηζ⟩ : ∃ η : ℝ, 0 < η ∧ C * η * (2 * L) ≤ ζ := by
    refine ⟨ζ / (C * (2 * L) + 1), by positivity, ?_⟩
    rw [mul_right_comm, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hC (mul_pos two_pos hL).le]
  -- the part of the cone where the estimates hold
  have h1 : ∀ᶠ y in 𝓝[closure centralCone] (0 : Coord × Coord), (∀ z ∈ K,
      ‖szegoDiagonal (szegoKernel (markingHom h) (surfaceHom (G y))) z‖ < η) ∧
        Quotient.mk'' (G y) ∉ spinorLocus h ∧ y ∈ Metric.ball (0 : Coord × Coord) r ∧
          ‖fderiv ℝ T y‖ < L := by
    have h2 := hGt.eventually (isOpenQuotientMap_mk.continuous.continuousAt.eventually
      ((isClosed_spinorLocus le_rfl hh).isOpen_compl.mem_nhds hD))
    have h3 := ((hTs 0 h0r).fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually_lt_const
      (lt_add_one _)
    filter_upwards [hGt.eventually (eventually_norm_szegoDiagonal_lt hh h₀ hD hK hKU hη), h2,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hG.pos), mem_nhdsWithin_of_mem_nhds h3]
      with y h4 h5 h6 h7 using ⟨h4, h5, h6, h7⟩
  obtain ⟨δ, hδ, hδ1⟩ := Metric.mem_nhdsWithin_iff.1 h1
  refine hG.nhdsWithin_le (mem_map.2 ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hδ)]
    with y hy hyδ p p₀ hp hp₀
  -- the curve
  let σ : ℝ → ℝ := fun t => (1 - Real.cos (Real.pi * t)) / 2
  have hσ : ∀ t, 0 ≤ σ t ∧ σ t ≤ 1 := fun t => by
    have h2 := Real.cos_le_one (Real.pi * t)
    have h3 := Real.neg_one_le_cos (Real.pi * t)
    simp only [σ]
    constructor <;> linarith
  have hσd : ∀ t, HasDerivAt σ (Real.pi * Real.sin (Real.pi * t) / 2) t := fun t => by
    have h2 := ((((hasDerivAt_id t).const_mul Real.pi).cos).const_sub 1).div_const 2
    refine h2.congr_deriv ?_
    simp only [id]
    ring
  have hσs : ContDiff ℝ ∞ σ := by
    have h2 : ContDiff ℝ ∞ fun t : ℝ => Real.cos (Real.pi * t) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    exact (contDiff_const.sub h2).div_const 2
  have hw : ∀ t, σ t • y ∈ Metric.ball (0 : Coord × Coord) δ ∩ closure centralCone := fun t => by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hσ t).1]
      exact (mul_le_of_le_one_left (norm_nonneg y) (hσ t).2).trans_lt (mem_ball_zero_iff.1 hyδ)
    · rcases (hσ t).1.eq_or_lt with h2 | h2
      · rwa [← h2, zero_smul]
      · exact subset_closure (hG.smoothCone.smul_mem _ h2 y hy)
  have hGw : ∀ t, quad (G (σ t • y)) = T (σ t • y) := fun t => hGq _ ⟨(hw t).2, (hδ1 (hw t)).2.2.1⟩
  have hTd : ∀ t, HasDerivAt (fun t => T (σ t • y))
      (fderiv ℝ T (σ t • y) ((Real.pi * Real.sin (Real.pi * t) / 2) • y)) t := fun t =>
    HasFDerivAt.comp_hasDerivAt (l := T) (f := fun t => σ t • y) t
      ((hTs _ (hδ1 (hw t)).2.2.1).differentiableAt (by simp)).hasFDerivAt ((hσd t).smul_const y)
  have h2 := hest (fun t => G (σ t • y)) (by
    simp only [hGw]
    exact contDiff_iff_contDiffAt.2 fun t => ContDiffAt.comp (g := T) (f := fun t => σ t • y) t
      (hTs _ (hδ1 (hw t)).2.2.1) (hσs.smul contDiff_const).contDiffAt) (fun t => (hδ1 (hw t)).2.1)
        (fun t ht => ?_) η (2 * L * ‖y‖) hη.le (fun t _ z hz => ((hδ1 (hw t)).1 z hz).le)
          (fun t _ => ?_) p p₀ ?_ ?_
  · refine h2.trans ?_
    have h4 : ‖y‖ ≤ kink (Quotient.mk'' (G y)) := by
      rw [kink_mk, hGq y ⟨subset_closure hy, (hδ1 ⟨hyδ, subset_closure hy⟩).2.2.1⟩]
      exact norm_le_quadKink (hslit y (hδ1 ⟨hyδ, subset_closure hy⟩).2.2.1) hε
    calc C * η * (2 * L * ‖y‖) = C * η * (2 * L) * ‖y‖ := by ring
      _ ≤ ζ * kink (Quotient.mk'' (G y)) := mul_le_mul hηζ h4 (norm_nonneg y) hζ.le
  · refine (hG.mem_iff _ ⟨(hw t).2, (hδ1 (hw t)).2.2.1⟩).2 (hG.smoothCone.smul_mem _ ?_ y hy)
    have h3 : Real.cos (Real.pi * t) < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
        (mul_le_of_le_one_right Real.pi_pos.le ht.2.le) (mul_pos Real.pi_pos ht.1)
    simp only [σ]
    linarith
  · simp only [hGw]
    rw [(hTd t).deriv]
    have h3 : ‖Real.pi * Real.sin (Real.pi * t) / 2‖ ≤ 2 := by
      rw [norm_div, norm_mul, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, Real.norm_two,
        div_le_iff₀ two_pos]
      nlinarith [Real.abs_sin_le_one (Real.pi * t), Real.pi_le_four, Real.pi_pos]
    calc _ ≤ ‖fderiv ℝ T (σ t • y)‖ * ‖(Real.pi * Real.sin (Real.pi * t) / 2) • y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ L * (2 * ‖y‖) := by
          rw [norm_smul]
          exact mul_le_mul (hδ1 (hw t)).2.2.2.le (mul_le_mul_of_nonneg_right h3 (norm_nonneg y))
            (by positivity) hL.le
      _ = 2 * L * ‖y‖ := by ring
  · rw [hp]
    simp [σ]
  · rw [hp₀]
    simp [σ, hG0]

open Tip in
/-- **The central classes are isolated** among the zeros of the kink. -/
theorem eventually_eq_of_kink_eq_zero
    (h₀ : ∀ x, Tip.quad ρ₀ x = (((Tip.quad ρ₀ x).re : ℝ) : ℍ[ℝ])) :
    ∀ᶠ m in 𝓝 (Quotient.mk'' ρ₀ : SpecialUnitaryModuli 2 2 0),
      kink m = 0 → m = Quotient.mk'' ρ₀ := by
  rw [← isOpenQuotientMap_mk.map_nhds_eq, eventually_map]
  filter_upwards [continuous_quad.continuousAt.eventually (Metric.ball_mem_nhds (quad ρ₀) one_pos)]
    with ρ hρ h1
  have h2 : imaginaryParts (quad ρ) = 0 := by
    rw [kink_mk, quadKink] at h1
    exact norm_eq_zero.1 (by
      linarith [norm_nonneg (commutators (quad ρ)), norm_nonneg (imaginaryParts (quad ρ))])
  refine congrArg _ (quad_injective (funext fun x => ?_))
  have h3 : quad ρ x = (((quad ρ x).re : ℝ) : ℍ[ℝ]) :=
    Quaternion.star_eq_self.1 (sub_eq_zero.1 (congrArg (fun v : PiLp 2 _ => v x) h2)).symm
  have h4 := isUnitary_quad ρ x
  have h5 := isUnitary_quad ρ₀ x
  have h6 := (norm_le_pi_norm (quad ρ - quad ρ₀) x).trans_lt (mem_ball_iff_norm.1 hρ)
  rw [Pi.sub_apply, h3, h₀ x, ← Quaternion.coe_sub, Quaternion.norm_coe, Real.norm_eq_abs,
    abs_lt] at h6
  rw [h3, Quaternion.norm_coe, Real.norm_eq_abs] at h4
  rw [h₀ x, Quaternion.norm_coe, Real.norm_eq_abs] at h5
  rw [h3, h₀ x]
  congr 1
  rcases eq_or_eq_neg_of_abs_eq h4 with h | h <;> rcases eq_or_eq_neg_of_abs_eq h5 with h' | h' <;>
    linarith

open Tip in
/-- **The discs around the central classes** for the homogeneous coordinates of the moduli space of
genus two. -/
theorem hasDisc_of_central {Q : QuantumModuli 2 2 0} (hh : IsTeichmullerPoint h) {x : Fin 3 → ℂ}
    {m : Fin 3 → ℂ → ℂ} (hx : Szego.IsTriple (markingHom h) x m)
    {β : irreducibleModuli 2 2 0 → EuclideanSpace ℝ (Fin (moduliDim 2 2)) →L[ℝ] ℂ}
    (hβ : IsHiggsForm Q h (Subtype.val ⁻¹' (spinorLocus h)ᶜ)
      (fun ρ => szegoDiagonal (szegoKernel (markingHom h) (surfaceHom ρ.1))) β)
    {f : Q.Total → Fin 4 → ℂ}
    (hf : ∀ y, IsSolutionAt Q 0 (spinorLocus h) (szegoCoordinates h x) (fun m => β m) f y)
    (hfs : ContMDiff (𝓡 (moduliDim 2 2 + 1)) 𝓘(ℝ, Fin 4 → ℂ) ∞ fun q : IrrTotal Q => f q.1)
    (h₀ : imaginaryParts (quad ρ₀) = 0) {p₀ : Q.Total} (hp₀ : Q.proj p₀ = Quotient.mk'' ρ₀)
    (hD : Q.proj p₀ ∉ spinorLocus h) : HasDisc Q f p₀ := by
  have h1 : ∀ x, quad ρ₀ x = (((quad ρ₀ x).re : ℝ) : ℍ[ℝ]) := fun x =>
    Quaternion.star_eq_self.1 (sub_eq_zero.1 (congrArg (fun v : PiLp 2 _ => v x) h₀)).symm
  have hk₀ : kink (Q.proj p₀) = 0 := by
    rw [hp₀, kink_mk, quadKink, h₀, norm_zero, add_zero, norm_eq_zero, commutators_eq_zero_iff]
    intro x y
    rw [h1 x]
    exact Quaternion.coe_commute _ _
  refine hasDisc_of_eventually hh hx hf hD fun ζ hζ => ⟨Pi.single 1 1, by simp, ?_⟩
  have hs := IsSolutionAt.isPotentialFrame hf hfs
  obtain ⟨N, hN, hNo, hN₀⟩ := eventually_nhds_iff.1 ((eventually_nhdsWithin_iff.1
    (eventually_abs_log_norm_le Q hh hβ hs h1 (hp₀ ▸ hD) (half_pos hζ))).and
      ((isClosed_spinorLocus le_rfl hh).isOpen_compl.mem_nhds (hp₀ ▸ hD)))
  filter_upwards [hp₀ ▸ hNo.mem_nhds hN₀, hp₀ ▸ eventually_eq_of_kink_eq_zero h1]
    with y hy hy0 s hs0 hys p hp
  -- the estimate at all classes
  have h2 : |Real.log ‖f p 0‖ - Real.log ‖f p₀ 0‖| ≤ ζ / 2 * kink y := by
    have h3 : (𝓝[Q.proj ⁻¹' irreducibleModuli 2 2 0] p).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1
        (dense_irreducibleModuli.preimage (isOpenQuotientMap_proj Q).isOpenMap p)
    have h4 : Tendsto (fun p => |Real.log ‖f p 0‖ - Real.log ‖f p₀ 0‖|) (𝓝 p)
        (𝓝 |Real.log ‖f p 0‖ - Real.log ‖f p₀ 0‖|) :=
      ((((continuous_apply (0 : Fin 4)).continuousAt.comp ((hf _).continuousAt p rfl)).norm.log
        (norm_ne_zero_iff.2 (hs.ne_zero p (hp ▸ (hN y hy).2)))).sub_const _).abs
    have h5 : Tendsto (fun p => ζ / 2 * kink (Q.proj p)) (𝓝 p) (𝓝 (ζ / 2 * kink (Q.proj p))) :=
      ((continuous_kink.comp (isOpenQuotientMap_proj Q).continuous).const_mul _).tendsto p
    rw [← hp]
    refine le_of_tendsto_of_tendsto (b := 𝓝[Q.proj ⁻¹' irreducibleModuli 2 2 0] p)
      (h4.mono_left nhdsWithin_le_nhds) (h5.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpenQuotientMap_proj Q).continuous.continuousAt.preimage_mem_nhds
        (hNo.mem_nhds (hp ▸ hy)))] with p' h6 h7 using (hN _ h7).1 h6 p' p₀ rfl hp₀
  have h3 : 0 < kink y := by
    refine (add_nonneg (norm_nonneg _) (norm_nonneg _)).lt_of_ne' fun h3 => hs0 ?_
    rw [hy0 h3, left_eq_add] at hys
    simpa using congrFun hys 1
  rw [hk₀, sub_zero]
  have h4 := (abs_le.1 h2).1
  nlinarith [mul_pos hζ h3]

end FurtherTheory.Faithful

end
