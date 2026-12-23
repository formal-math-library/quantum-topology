/-
The windings of the knot of a one bridge braid around the two inner circles.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.PhaseWinding
import Canon.Lemmas.FloerLinks.Greene.Recognition.RoundCircle
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.BraidSeam

/-!
# Crossings of the braid with the disc of the circle through the tunnel

Along the knot the phase of `z - 2 w` turns with the core, so `w` times.  The coordinate of the
circle through the tunnel is real exactly over the half turns, and positive only at the crossings
near the rim, so its phase turns `outerCrossings w a n` times.

## Main results

* `hasWinding_lineAngle_braidKnot`, `hasWinding_roundAngle_braidKnot`.
-/

open Set Manifold3 Manifold3.TunnelOne

noncomputable section

namespace FloerLinks.Greene.SolidTorusBraid

open Knot.SphereTunnel (S3)

variable {w : ℕ} {a : ℤ} {n : ℕ}

/-- A point of the surface in the two planes. -/
theorem surfacePoint_plane_bounds {α x : ℝ} (h : surfacePoint α x ∈ sideTwo) :
    surfaceHeight α x ^ 2 + axial α ^ 2 ≤ 1 := by
  obtain ⟨-, -, e2, e3⟩ := surfacePoint_coords α x
  have h := (sideTwo_bounds h).1
  have hN := surfaceNorm_pos α x
  rw [e2, e3, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, inv_pow,
    le_inv_comm₀ (by norm_num) (pow_pos hN 2), surfaceNorm_sq] at h
  norm_num at h
  linarith

/-- Near the rim the coordinate along the axis is large. -/
theorem axial_of_rim {α : ℝ} (h : 7 / 8 ≤ Real.cos α) : 1 / 5 ≤ axial α := by
  obtain ⟨s1, s2⟩ := slope_bounds
  obtain ⟨c1, c2⟩ := holeCentre_bounds
  obtain ⟨m1, m2⟩ := meridHalf_bounds
  have hR : 95 / 100 ≤ meridRadius α := by
    have : meridHalf * (1 - Real.cos α) ≤ 39 / 100 * (1 / 8) :=
      mul_le_mul m2.le (by linarith) (by linarith [Real.cos_le_one α]) (by norm_num)
    have e : meridRadius α = 1 - meridHalf * (1 - Real.cos α) := by
      unfold meridRadius meridHalf; ring
    linarith
  have hR2 := (meridRadius_mem α).2
  rw [axial, le_div_iff₀ (denom_meridRadius_pos α), denom, offset]
  nlinarith

/-- Up to the near end of the hole the coordinate along the axis is negative. -/
theorem axial_neg_of_le {α : ℝ} (h : meridRadius α ≤ lowEnd) : axial α < 0 := by
  refine div_neg_of_neg_of_pos ?_ (denom_meridRadius_pos α)
  nlinarith [meridRadius_pos α, holeCentre_bounds.1, lowEnd_bounds.2]

/-- One at a crossing near the rim. -/
def outerIndicator (w : ℕ) (a : ℤ) (n i : ℕ) : ℤ :=
  if 0 < i ∧ i < w ∧ residue a n i < residue a n w then 1 else 0

/-- The indicators of outer crossings add up to their number. -/
theorem sum_outerIndicator (w : ℕ) (a : ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range w, outerIndicator w a n i = outerCrossings w a n := by
  rw [outerCrossings, Finset.card_filter, Finset.range_eq_Ico, Nat.cast_sum]
  refine (Finset.sum_subset (Finset.Ico_subset_Ico_left (Nat.zero_le 1))
      fun i hi hni => ?_).symm.trans
    (Finset.sum_congr rfl fun i hi => ?_)
  · rw [Finset.mem_Ico] at hi hni
    have : i = 0 := by omega
    simp [outerIndicator, this]
  · rw [Finset.mem_Ico] at hi
    rw [outerIndicator, Nat.cast_ite]
    simp [show 0 < i by omega, hi.2]

/-- The sign of the coordinate of the circle at a crossing with the half sphere. -/
theorem roundCoord_surfacePoint (hw : 0 < w) (hn : 0 < n) {T : ℝ} (h0 : 0 ≤ T) (h1 : T ≤ w) :
    let y := (surfacePoint (braidAngle w a n T) T).1
    (roundCoord y).im = (surfaceNorm (braidAngle w a n T) T)⁻¹ * Real.sin (2 * Real.pi * T) ∧
    (∀ i : ℕ, T = i → (outerIndicator w a n i = 1 → 0 < (roundCoord y).re) ∧
      (outerIndicator w a n i = 0 → (roundCoord y).re < 0)) ∧
    (∀ i : ℕ, T = i + 1 / 2 → (roundCoord y).re < 0) := by
  intro y
  set α := braidAngle w a n T with hα
  obtain ⟨-, e1, e2, e3⟩ := surfacePoint_coords α T
  have hN := surfaceNorm_pos α T
  have hside : surfacePoint α T ∈ sideTwo := by
    have h := (braidKnot_mem hw hn (a := a) (2 * Real.pi * T / w)).2
    rwa [braidKnot_eq hw hn h0 h1, ← hα] at h
  have hb := surfacePoint_plane_bounds hside
  have hN2 := surfaceNorm_sq α T
  set ax := axial α
  set N := surfaceNorm α T
  have hre : (roundCoord y).re =
      N⁻¹ * ((12 * ax + 5 * Real.cos (2 * Real.pi * T) - 5 * N) / 13) := by
    simp only [roundCoord, y, ← hα, e1, e2, e3]
    simp [Complex.equivRealProdCLM_symm_apply, -Complex.ofReal_cos, -Complex.ofReal_sin]
    field_simp
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_⟩
  · simp only [roundCoord, y, ← hα, e1, e2, e3]
    simp [Complex.equivRealProdCLM_symm_apply, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · have hc : Real.cos (2 * Real.pi * T) = 1 := by
      rw [hi, mul_comm (2 * Real.pi), Real.cos_nat_mul_two_pi]
    have hflat : α = crossingAngle w a n i := by
      rw [hα, hi]
      exact_mod_cast braidAngle_intCast (w := w) (a := a) (n := n) i
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · rw [outerIndicator] at hu
      split_ifs at hu with hc'
      swap
      · simp at hu
      obtain ⟨i0, iw, hres⟩ := hc'
      have hax := axial_of_rim ((crossingAngle_spec hn i0 iw).1 hres)
      rw [← hflat] at hax
      rw [hre, hc]
      refine mul_pos (inv_pos.2 hN) (div_pos ?_ (by norm_num))
      have : N ≤ 1415 / 1000 := by nlinarith
      linarith
    · have hax : ax < 0 := by
        refine axial_neg_of_le (le_of_eq_or_lt ?_)
        have hiw : i ≤ w := by rw [hi] at h1; exact_mod_cast h1
        rcases Nat.eq_zero_or_pos i with hi0 | hi0
        · exact Or.inl (by rw [hflat, hi0]; exact meridRadius_crossingAngle_zero)
        rcases hiw.lt_or_eq with hiw' | hiw'
        · right
          rw [hflat]
          refine (outerRadius_lt_one ((crossingAngle_spec hn hi0 hiw').2 ?_) 0).1
          intro hres
          simp [outerIndicator, hi0, hiw', hres] at hu
        · exact Or.inl (by rw [hflat, hiw']; exact meridRadius_crossingAngle_last hw hn)
      have : 1 ≤ N := by nlinarith
      rw [hre, hc]
      exact mul_neg_of_pos_of_neg (inv_pos.2 hN) (div_neg_of_neg_of_pos (by linarith)
        (by norm_num))
  · have hc : Real.cos (2 * Real.pi * T) = -1 := by
      rw [hi, show 2 * Real.pi * ((i : ℝ) + 1 / 2) = Real.pi + i * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    rw [hre, hc]
    refine mul_neg_of_pos_of_neg (inv_pos.2 hN) (div_neg_of_neg_of_pos ?_ (by norm_num))
    rcases le_or_gt (12 * ax) 5 with hle | hlt
    · linarith
    · have h5 : (12 * ax - 5) ^ 2 < (5 * N) ^ 2 := by
        nlinarith [sq_nonneg (surfaceHeight α T), show ax ≤ 1 by nlinarith]
      nlinarith

/-- **The phase of the circle through the tunnel turns once for each outer crossing.** -/
theorem hasWinding_roundAngle_braidKnot (hw : 0 < w) (hn : 0 < n)
    (hoff : ∀ s, braidKnot hw hn a 0 s ∉ roundCircle.carrier) :
    HasWinding (fun s => roundAngle ⟨braidKnot hw hn a 0 s, hoff s⟩) (outerCrossings w a n) := by
  set f : ℝ → Circle := fun s => roundAngle ⟨braidKnot hw hn a 0 s, hoff s⟩ with hf
  have hfc : Continuous f :=
    roundAngle.continuous.comp (((braidKnot hw hn a).contMDiff 0).continuous.subtype_mk _)
  have hfper : f (2 * Real.pi) = f 0 := congrArg roundAngle
    (Subtype.ext (by simpa using (braidKnot hw hn a).periodic 0 0))
  obtain ⟨d, l, hlc, hle, hl2⟩ := exists_hasWinding hfc hfper
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  set g : ℝ → Circle := fun T => f (2 * Real.pi * T / w) with hg
  set L : ℝ → ℝ := fun T => l (2 * Real.pi * T / w) with hL
  have hgc : Continuous g := hfc.comp (by fun_prop)
  have hLc : Continuous L := hlc.comp (by fun_prop)
  have key : ∀ T ∈ Icc (0 : ℝ) w, (g T : ℂ) =
      (‖roundCoord (surfacePoint (braidAngle w a n T) T).1‖ : ℂ)⁻¹ *
        roundCoord (surfacePoint (braidAngle w a n T) T).1 := fun T hT => by
    rw [← braidKnot_eq hw hn hT.1 hT.2]
    rfl
  have him : ∀ T ∈ Icc (0 : ℝ) w, ∀ σ : ℝ, 0 ≤ σ * Real.sin (2 * Real.pi * T) →
      0 ≤ σ * (g T : ℂ).im := fun T hT σ hσ => by
    rw [key T hT, ← Complex.ofReal_inv, Complex.im_ofReal_mul,
      (roundCoord_surfacePoint hw hn hT.1 hT.2).1]
    have := inv_pos.2 (surfaceNorm_pos (braidAngle w a n T) T)
    rw [show σ * (‖roundCoord (surfacePoint (braidAngle w a n T) T).1‖⁻¹ *
      ((surfaceNorm (braidAngle w a n T) T)⁻¹ * Real.sin (2 * Real.pi * T))) =
      (‖roundCoord (surfacePoint (braidAngle w a n T) T).1‖⁻¹ *
        (surfaceNorm (braidAngle w a n T) T)⁻¹) * (σ * Real.sin (2 * Real.pi * T)) by ring]
    positivity
  have hend : ∀ T ∈ Icc (0 : ℝ) w, Real.sin (2 * Real.pi * T) = 0 → ∀ r : ℝ, (r = 1 ∨ r = -1) →
      0 < r * (roundCoord (surfacePoint (braidAngle w a n T) T).1).re →
      (g T : ℂ).re = r := fun T hT hs r hr hpos => by
    set c := roundCoord (surfacePoint (braidAngle w a n T) T).1 with hc
    have hci : c.im = 0 := by
      rw [hc, (roundCoord_surfacePoint hw hn hT.1 hT.2).1, hs, mul_zero]
    have hn' : ‖c‖ = |c.re| := by
      rw [show c = (c.re : ℂ) from Complex.ext rfl (by simp [hci]), Complex.norm_real,
        Real.norm_eq_abs, Complex.ofReal_re]
    rw [key T hT, ← hc, ← Complex.ofReal_inv, Complex.re_ofReal_mul, hn']
    rcases hr with rfl | rfl
    · rw [abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]
    · rw [abs_of_neg (by linarith), inv_neg, neg_mul, inv_mul_cancel₀ (by linarith)]
  have hstep : ∀ i : ℕ, i < w → L ((i + 1 : ℕ) : ℝ) - L i =
      Real.pi * (outerIndicator w a n i + outerIndicator w a n (i + 1)) := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ w := by exact_mod_cast hi
    have h01 : ∀ j : ℕ, outerIndicator w a n j = 0 ∨ outerIndicator w a n j = 1 := fun j => by
      unfold outerIndicator; split_ifs <;> simp
    have hat : ∀ j : ℕ, (j : ℝ) ≤ w → Real.arccos (g j : ℂ).re =
        Real.pi * (1 - outerIndicator w a n j) := fun j hj => by
      have hT : (j : ℝ) ∈ Icc (0 : ℝ) w := ⟨by positivity, hj⟩
      have hs : Real.sin (2 * Real.pi * j) = 0 := by
        rw [show 2 * Real.pi * (j : ℝ) = ((2 * j : ℕ) : ℝ) * Real.pi by push_cast; ring,
          Real.sin_nat_mul_pi]
      obtain ⟨hp, hm⟩ := (roundCoord_surfacePoint (a := a) hw hn hT.1 hT.2).2.1 j rfl
      rcases h01 j with h | h
      · rw [hend _ hT hs (-1) (Or.inr rfl) (by linarith [hm h]), Real.arccos_neg_one, h]
        simp
      · rw [hend _ hT hs 1 (Or.inl rfl) (by linarith [hp h]), Real.arccos_one, h]
        simp
    have hmid : Real.arccos (g ((i : ℝ) + 1 / 2) : ℂ).re = Real.pi := by
      have hT : (i : ℝ) + 1 / 2 ∈ Icc (0 : ℝ) w := ⟨by positivity, by linarith⟩
      rw [hend _ hT (by
          rw [show 2 * Real.pi * ((i : ℝ) + 1 / 2) = ((2 * i + 1 : ℕ) : ℝ) * Real.pi by
            push_cast; ring, Real.sin_nat_mul_pi]) (-1) (Or.inr rfl)
        (by linarith [(roundCoord_surfacePoint (a := a) hw hn hT.1 hT.2).2.2 i rfl]),
        Real.arccos_neg_one]
    have s1 := lift_sub_of_im_sign hgc hLc (fun T => hle _) (Or.inl rfl)
      (show (i : ℝ) ≤ i + 1 / 2 by linarith) fun T hT => him T ⟨le_trans (by positivity) hT.1,
        by linarith [hT.2]⟩ 1 (by
          rw [one_mul, show 2 * Real.pi * T = 2 * Real.pi * (T - i) + i * (2 * Real.pi) by ring,
            Real.sin_add_nat_mul_two_pi]
          refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_ <;>
            nlinarith [hT.1, hT.2, Real.pi_pos])
    have s2 := lift_sub_of_im_sign hgc hLc (fun T => hle _) (Or.inr rfl)
      (show (i : ℝ) + 1 / 2 ≤ ((i + 1 : ℕ) : ℝ) by push_cast; linarith) fun T hT => him T
        ⟨le_trans (by positivity) hT.1, by have := hT.2; push_cast at this; linarith⟩ (-1) (by
          have hT2 : T ≤ i + 1 := by have := hT.2; push_cast at this; linarith
          rw [neg_one_mul, neg_nonneg,
            show 2 * Real.pi * T =
              2 * Real.pi * (T - i - 1) + ((i + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
            Real.sin_add_nat_mul_two_pi]
          refine Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_ <;>
            nlinarith [hT.1, Real.pi_pos])
    rw [hat i (by linarith), hmid] at s1
    rw [hat (i + 1) (by exact_mod_cast hi), hmid] at s2
    linarith
  have hsum : ∀ m : ℕ, m ≤ w → L m - L 0 = Real.pi * (2 *
      (∑ j ∈ Finset.range m, outerIndicator w a n j : ℤ) + outerIndicator w a n m -
        outerIndicator w a n 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ]
      have := ih (by omega)
      have := hstep m (by omega)
      push_cast at *
      linarith
  have h := hsum w le_rfl
  rw [sum_outerIndicator, show outerIndicator w a n w = 0 by simp [outerIndicator],
    show outerIndicator w a n 0 = 0 by simp [outerIndicator], hL] at h
  simp only [mul_zero, zero_div, mul_div_cancel_right₀ _ hw'.ne'] at h
  have : (d : ℝ) * (2 * Real.pi) = (outerCrossings w a n : ℕ) * (2 * Real.pi) := by
    push_cast at h
    linarith
  have hd : d = outerCrossings w a n := by
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' this
  exact ⟨l, hlc, hle, hd ▸ hl2⟩

/-- **The phase of `z - 2 w` turns with the core.** -/
theorem hasWinding_lineAngle_braidKnot (hw : 0 < w) (hn : 0 < n)
    (hoff : ∀ s, braidKnot hw hn a 0 s ∉ (lineCircle 2).carrier) :
    HasWinding (fun s => lineAngle 2 ⟨braidKnot hw hn a 0 s, hoff s⟩) w := by
  have hc : Continuous fun s => lineCoord 2 (braidKnot hw hn a 0 s).1 :=
    ((Knot.SphereTube.differentiable_zCoord.continuous.sub
      (continuous_const.mul Knot.SphereTube.differentiable_wCoord.continuous)).comp
        (continuous_subtype_val.comp ((braidKnot hw hn a).contMDiff 0).continuous))
  refine hasWinding_of_re_pos
    ((lineAngle 2).continuous.comp (((braidKnot hw hn a).contMDiff 0).continuous.subtype_mk _))
    (congrArg (lineAngle 2) (Subtype.ext (by simpa using (braidKnot hw hn a).periodic 0 0)))
    hc (congrArg (fun y : S3 => lineCoord 2 y.1) (by simpa using (braidKnot hw hn a).periodic 0 0))
    (fun s _ => ?_) (θ := fun s => w * s + Real.pi) (by fun_prop) (by push_cast; ring)
    fun s hs => ?_
  · show (‖lineCoord 2 (braidKnot hw hn a 0 s).1‖ : ℂ)⁻¹ * _ * _ = _
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2
      fun h => hoff s ((mem_carrier_lineCircle_iff 2 _).2 h))), one_mul]
  · have hk := braidKnot_eq_seam hw hn (a := a) hs
    have hb : surfacePoint (braidAngle w a n (w * s / (2 * Real.pi))) (w * s / (2 * Real.pi)) ∈
        sideTwo := hk ▸ (braidKnot_mem hw hn (a := a) s).2
    have hb' := surfacePoint_plane_bounds hb
    rw [hk]
    set α := braidAngle w a n (w * s / (2 * Real.pi))
    set T := (w : ℝ) * s / (2 * Real.pi) with hT
    obtain ⟨e0, e1, e2, e3⟩ := surfacePoint_coords α T
    have hφ : 2 * Real.pi * T = w * s := by rw [hT]; field_simp
    rw [show -((w * s + Real.pi : ℝ) : ℂ) * Complex.I =
      ((-(w * s + Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.mul_re,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp only [lineCoord, Knot.SphereTube.zCoord, Knot.SphereTube.wCoord, e0, e1, e2, e3, hφ,
      Real.cos_neg, Real.sin_neg, Real.cos_add_pi, Real.sin_add_pi]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    have hN := inv_pos.2 (surfaceNorm_pos α T)
    set C := Real.cos ((w : ℝ) * s)
    set S := Real.sin ((w : ℝ) * s)
    have hCS : C ^ 2 + S ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have : 0 < 2 - surfaceHeight α T * C - axial α * S := by
      nlinarith [sq_nonneg (surfaceHeight α T - C), sq_nonneg (axial α - S)]
    nlinarith [mul_pos hN this]

end FloerLinks.Greene.SolidTorusBraid

end
