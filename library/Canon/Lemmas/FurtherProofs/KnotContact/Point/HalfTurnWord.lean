/-
The classes of the discs with two positive ends at a point near a knot.
-/
import Canon.KnotContact.LinkWord
import Canon.Lemmas.KnotContact.TorusCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearCylinders
import Canon.Lemmas.FurtherProofs.KnotContact.Point.HalfTurn
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# The classes of half turns

The boundary arc on the knot of a half turn stays over one point of the knot, and its covectors turn
there by half a turn about the knot.  The two half turns over a chord do so in opposite directions,
so their classes differ by one meridian.

## Main results

* `KnotContact.exists_hasKnotWord_halfTurn_of_pos`, `KnotContact.exists_hasKnotWord_halfTurn`: the
  classes of the two half turns.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- Far to the right the argument tends to zero. -/
private theorem tendsto_arg_atTop (w : ℂ) :
    Tendsto (fun t : ℝ => Complex.arg (t + w)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have h : Tendsto (fun t : ℝ => (1 : ℂ) + t⁻¹ • w) atTop (𝓝 (1 + (0 : ℝ) • w)) :=
    (h0.smul_const w).const_add 1
  rw [zero_smul, add_zero] at h
  have h1 := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp h
  rw [Complex.arg_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Function.comp_apply, ← Complex.arg_real_mul _ ht, mul_add, mul_one, Complex.real_smul,
    Complex.ofReal_inv, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 ht.ne')]

/-- Far to the left the argument tends to half a turn in the direction of the imaginary part. -/
private theorem tendsto_arg_atBot {w : ℂ} (hw : w.im ≠ 0) :
    Tendsto (fun t : ℝ => Complex.arg (t + w)) atBot (𝓝 (SignType.sign w.im * Real.pi)) := by
  have h := (tendsto_arg_atTop (-w)).comp tendsto_neg_atBot_atTop
  have e (t : ℝ) : (t + w : ℂ) = -(((-t : ℝ) : ℂ) + -w) := by
    push_cast
    ring
  have hi (t : ℝ) : (((-t : ℝ) : ℂ) + -w).im = -w.im := by simp
  obtain hw | hw := hw.lt_or_gt
  · have h1 := h.sub_const Real.pi
    rw [zero_sub] at h1
    rw [sign_neg hw, SignType.coe_neg_one, neg_one_mul]
    exact h1.congr fun t => by
      rw [e, Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by rw [hi]; exact neg_pos.2 hw)]
      rfl
  · have h1 := h.add_const Real.pi
    rw [zero_add] at h1
    rw [sign_pos hw, SignType.coe_one, one_mul]
    exact h1.congr fun t => by
      rw [e, Complex.arg_neg_eq_arg_add_pi_of_im_neg (by rw [hi]; exact neg_neg_iff_pos.2 hw)]
      rfl

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {N : ℝ → Space}

/-- The vector normal to the knot with given coordinates in the basis of the normal field. -/
private def normalVector (K : SpaceKnot) (N : ℝ → Space) (s : ℝ) : ℂ →ₗ[ℝ] Space :=
  Complex.reLm.smulRight (N s) + Complex.imLm.smulRight (cross (unitTangent K s) (N s))

private theorem norm_normalVector (hN : IsSeifertNormal K N) (s : ℝ) (z : ℂ) :
    ‖normalVector K N s z‖ = ‖z‖ := by
  obtain ⟨pp, ee, pe⟩ := (isUnitPair_unitTangent hN s).inner_self
  have hNc : ⟪N s, cross (unitTangent K s) (N s)⟫ = 0 := (inner_self_cross _ _).2
  have h : ‖normalVector K N s z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Complex.sq_norm, Complex.normSq_apply]
    simp only [normalVector, LinearMap.add_apply, LinearMap.smulRight_apply, Complex.reLm_coe,
      Complex.imLm_coe, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, inner_cross_cross, real_inner_comm (N s) (cross _ _), hNc, pp, ee, pe]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

private theorem torusPoint_eq (s θ : ℝ) :
    torusPoint K N s θ = (K 0 s, normalVector K N s (Complex.exp (θ * Complex.I))) := by
  simp [torusPoint, normalVector, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- A vector normal to the knot has coordinates. -/
private theorem exists_normalVector (hN : IsSeifertNormal K N) {s : ℝ} {v : Space}
    (hv : ⟪v, deriv (K 0) s⟫ = 0) : ∃ z, normalVector K N s z = v := by
  have h : ⟪v, unitTangent K s⟫ = 0 := by rw [unitTangent, real_inner_smul_right, hv, mul_zero]
  exact ⟨⟨_, _⟩, (eq_smul_add_smul_of_inner_eq_zero (isUnitPair_unitTangent hN s) h).symm⟩

/-- The direction of a vector normal to the knot. -/
private theorem smul_normalVector (hN : IsSeifertNormal K N) (s θ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ‖normalVector K N s (Complex.exp (θ * Complex.I) * z)‖⁻¹ •
        normalVector K N s (Complex.exp (θ * Complex.I) * z) =
      normalVector K N s (Complex.exp (((θ + z.arg : ℝ) : ℂ) * Complex.I)) := by
  have h : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  rw [norm_normalVector hN, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← map_smul]
  congr 1
  rw [Complex.real_smul, Complex.ofReal_add, add_mul, Complex.exp_add, mul_left_comm]
  congr 1
  nth_rw 2 [← Complex.norm_mul_exp_arg_mul_I z]
  rw [Complex.ofReal_inv, inv_mul_cancel_left₀ h]

/-- The cylinder over a chord, turned about, as one from the end of the chord. -/
private theorem cylinder_true (c : LinkChord K p) :
    c.cylinder true = flowCylinder c.finish (-c.length) := by
  funext z
  have h1 : (Real.pi - z.im) / Real.pi * c.length =
      c.length + z.im / Real.pi * -c.length := by
    field_simp
    ring
  have h2 : c.length / Real.pi * -z.re = -c.length / Real.pi * z.re := by ring
  simp [LinkChord.cylinder, LinkChord.finish, flowCylinder, reebFlow, h1, h2, add_smul, add_assoc]

/-- **The class of a half turn.**  The part `b` of its covectors across the chord tells the side on
which they turn, and the class is half a turn to this side, read from the ends' coordinates. -/
private theorem exists_hasArcClass (hN : IsSeifertNormal K N)
    {coord : LinkChord K p → Bool → ℝ × ℝ} (hcoord : IsEndCoordinates K N p coord)
    {D : LinkDisc K p J} {c c' : LinkChord K p} {b : Space}
    (hc : c.IsToKnot) (hD : D.HasTwoTops c c') (hp : ∀ i, D.puncture i = 0)
    (hb : EqOn D.toFun (c.halfTurn b) (puncturedHalf D.puncture)) :
    ∃ w : ℂ, w.im ≠ 0 ∧ normalVector K N (coord c true).1
        (Complex.exp ((coord c true).2 * Complex.I) * w) = b ∧
      ∃ m n : ℤ, (coord c true).1 - (coord c' false).1 = m * (2 * Real.pi) ∧
        (coord c true).2 + SignType.sign w.im * Real.pi - (coord c' false).2 =
          n * (2 * Real.pi) ∧
        ∀ j : Fin (D.arity + 1), (j : ℕ) = 0 → D.HasArcClass N coord j (.ofAdd (m, n)) := by
  obtain ⟨htop, hk, hch⟩ := hD
  set a := coord c true
  have ha : torusPoint K N a.1 a.2 = c.finish := hcoord.torusPoint_eq c true hc.2
  rw [torusPoint_eq] at ha
  have hq : K 0 a.1 = c.start.1 + c.length • c.start.2 := congrArg Prod.fst ha
  have he : normalVector K N a.1 (Complex.exp (a.2 * Complex.I)) = c.start.2 :=
    congrArg Prod.snd ha
  have hper : Function.Periodic (deriv (K 0)) (2 * Real.pi) := fun s => by
    rw [← deriv_comp_add_const, funext (K.periodic 0)]
  have hd {s : ℝ} (hs : K 0 s = K 0 a.1) : deriv (K 0) s = deriv (K 0) a.1 := by
    obtain ⟨-, k, hk⟩ := K.injective hs
    rw [show s = a.1 + k * (2 * Real.pi) by linarith, hper.int_mul k]
  -- the values on the arc
  let f : ℝ → ℝ := fun s => ‖b‖ * Real.sinh (c.length / Real.pi * Real.log |s|)
  have hf (s : ℝ) (hs : s < 0) : (s : ℂ) ∈ puncturedHalf D.puncture ∧
      D.toFun s = (K 0 a.1, f s • c.start.2 + b) := by
    have h : (s : ℂ) ∈ puncturedHalf D.puncture :=
      ⟨by simp, fun i h => hs.ne (by simpa [hp i] using h)⟩
    refine ⟨h, (hb h).trans (Prod.ext ?_ ?_)⟩
    · simp [LinkChord.halfTurn, Complex.arg_ofReal_of_neg hs, Real.pi_ne_zero, hq]
    · simp [LinkChord.halfTurn, f]
  have hne : K 0 a.1 ≠ p := fun h => by
    have h2 : c.length • c.start.2 = 0 := by rw [← add_eq_left (a := c.start.1), ← hq, hc.1.1, h]
    have h3 := hc.1.2
    rw [(smul_eq_zero.1 h2).resolve_left c.length_pos.ne', norm_zero] at h3
    exact zero_ne_one h3
  have hbK : ⟪b, deriv (K 0) a.1⟫ = 0 := by
    have h1 := D.boundary (-1) fun i => by rw [hp]; norm_num
    rw [(hf (-1) (by norm_num)).2] at h1
    obtain ⟨-, s, hs, h⟩ | ⟨h, -⟩ := h1
    · obtain ⟨s', hs', -, h'⟩ := hc.2
      rw [hd (hs'.trans (congrArg Prod.fst ha).symm)] at h'
      rwa [hd hs, inner_add_left, real_inner_smul_left,
        show ⟪c.start.2, deriv (K 0) a.1⟫ = 0 from h', mul_zero, zero_add] at h
    · exact absurd h hne
  obtain ⟨v, hv⟩ := exists_normalVector hN hbK
  obtain ⟨w, rfl⟩ : ∃ w, Complex.exp (a.2 * Complex.I) * w = v :=
    ⟨_, mul_inv_cancel_left₀ (Complex.exp_ne_zero _) v⟩
  have hf' (s : ℝ) (hs : s < 0) : (D.toFun s).2 =
      normalVector K N a.1 (Complex.exp (a.2 * Complex.I) * (f s + w)) := by
    rw [(hf s hs).2, ← he, ← hv, ← map_smul, ← map_add, Complex.real_smul, mul_comm, ← mul_add]
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 fun h => D.fibre_ne_zero ((-1 : ℝ) : ℂ)
    (hf (-1) (by norm_num)).1 (by rw [(hf (-1) (by norm_num)).2]; simp [f, h])
  have hw : w.im ≠ 0 := by
    intro h
    let s : ℝ := -Real.exp (Real.pi / c.length * Real.arsinh (-w.re / ‖b‖))
    have hs : s < 0 := neg_neg_iff_pos.2 (Real.exp_pos _)
    have h' : f s = -w.re := by
      have := c.length_pos.ne'
      have h1 (x : ℝ) : c.length / Real.pi * (Real.pi / c.length * x) = x := by field_simp
      simp only [f, s, abs_neg, Real.abs_exp, Real.log_exp]
      rw [h1, Real.sinh_arsinh, mul_div_cancel₀ _ hb0.ne']
    refine D.fibre_ne_zero s (hf s hs).1 ?_
    rw [hf' s hs, h', show ((-w.re : ℝ) : ℂ) + w = 0 from Complex.ext (by simp) (by simp [h]),
      mul_zero, map_zero]
  have hz (s : ℝ) : (f s + w : ℂ) ∈ Complex.slitPlane := .inr (by simpa using hw)
  have hlift (s : ℝ) (hs : s < 0) :
      torusPoint K N a.1 (a.2 + Complex.arg (f s + w)) = unitCovector (D.toFun s) := by
    rw [torusPoint_eq, ← smul_normalVector hN _ _ (Complex.slitPlane_ne_zero (hz s)), ← hf' s hs]
    exact Prod.ext (congrArg Prod.fst (hf s hs).2).symm rfl
  -- the limits of the angle
  have hl : 0 < c.length / Real.pi := div_pos c.length_pos Real.pi_pos
  have hbot : Tendsto f atBot atTop := (Real.sinhOrderIso.tendsto_atTop.comp
    ((Real.tendsto_log_atTop.comp tendsto_abs_atBot_atTop).const_mul_atTop hl)).const_mul_atTop hb0
  have hzero : Tendsto f (𝓝[<] 0) atBot := by
    simp only [f, Real.log_abs]
    exact (Real.sinhOrderIso.tendsto_atBot.comp (Real.tendsto_log_nhdsLT_zero.const_mul_atBot
      hl)).const_mul_atBot hb0
  have h0 := (tendsto_arg_atTop w).comp hbot
  have h1 := (tendsto_arg_atBot hw).comp hzero
  -- the other end of the arc
  have i : Fin D.arity := ⟨0, hk ▸ one_pos⟩
  have hstart : torusPoint K N a.1 (a.2 + SignType.sign w.im * Real.pi) = c'.start := by
    have h := D.asymptotic i
    rw [(hch i).1, (hch i).2, hp, cylinder_true] at h
    have h2 := h.tendsto_reebFlow (θ := Real.pi) c'.norm_start ⟨Real.pi_pos.le, le_rfl⟩
      (l := atBot) (by simpa using tendsto_neg_atBot_atTop)
    have h3 : Tendsto (fun r => -Real.exp r) atBot (𝓝[<] 0) := tendsto_nhdsWithin_iff.2
      ⟨by simpa using Real.tendsto_exp_atBot.neg, .of_forall fun r => neg_neg_iff_pos.2 r.exp_pos⟩
    have h4 : Continuous (torusPoint K N a.1) := by
      unfold torusPoint
      fun_prop
    have h5 := ((h4.tendsto _).comp (h1.const_add a.2)).comp h3
    refine (tendsto_nhds_unique h5 (h2.congr fun r => ?_)).trans ?_
    · rw [Complex.exp_add_pi_mul_I, Complex.ofReal_zero, zero_add, ← Complex.ofReal_exp,
        ← Complex.ofReal_neg, ← hlift _ (neg_neg_iff_pos.2 r.exp_pos)]
      rfl
    · simp [reebFlow, LinkChord.finish, Real.pi_ne_zero]
  have hmem : c'.start ∈ unitConormal K :=
    c'.start_mem.resolve_right fun h => hne ((congrArg Prod.fst hstart).trans h.1)
  obtain ⟨m, n, hm, hn⟩ := exists_int_of_torusPoint_eq hN (hstart.trans
    (hcoord.torusPoint_eq c' false hmem).symm)
  refine ⟨w, hw, hv, m, n, hm, hn, fun j hj => ?_⟩
  have harc {s : ℝ} (hs : s ∈ D.arc j) : s < 0 := hp i ▸ (hs i).2 (hj ▸ Nat.zero_le _)
  refine ⟨hN, hcoord, fun s => (a.1, a.2 + Complex.arg (f s + w)), fun s hs => ?_,
    fun s hs => hlift s (harc hs), ?_, ?_⟩
  · have h : ContinuousAt f s := by
      have := (abs_pos.2 (harc hs).ne).ne'
      fun_prop (disch := assumption)
    exact (continuousAt_const.prodMk (continuousAt_const.add ((Complex.continuousAt_arg
      (hz s)).comp (f := fun s => (f s + w : ℂ)) (by fun_prop)))).continuousWithinAt
  · have h := Tendsto.prodMk_nhds (tendsto_const_nhds (x := a.1)) (h0.const_add a.2)
    rw [add_zero] at h
    simp only [LinkDisc.arcBegin, LinkDisc.arcSource, hj, lt_irrefl, dite_false, htop]
    exact h
  · have h := Tendsto.prodMk_nhds (tendsto_const_nhds (x := a.1)) (h1.const_add a.2)
    have e : coord c' false + (2 * Real.pi) • ((m : ℝ), (n : ℝ)) =
        (a.1, a.2 + SignType.sign w.im * Real.pi) :=
      Prod.ext (by simp; linarith) (by simp; linarith)
    simp only [LinkDisc.arcEnd, LinkDisc.arcTarget, hj, hk, one_pos, dite_true, hp, (hch _).1,
      (hch _).2, Bool.not_true, toAdd_ofAdd, e]
    exact h

/-- The part across a chord of a vector normal to the knot. -/
private theorem inner_cross_normalVector (hN : IsSeifertNormal K N) (s θ : ℝ) (w : ℂ) :
    ⟪normalVector K N s (Complex.exp (θ * Complex.I) * w),
      cross (unitTangent K s) (normalVector K N s (Complex.exp (θ * Complex.I)))⟫ = w.im := by
  obtain ⟨pp, ee, pe⟩ := (isUnitPair_unitTangent hN s).inner_self
  have hNc : ⟪N s, cross (unitTangent K s) (N s)⟫ = 0 := (inner_self_cross _ _).2
  have hcc : ⟪cross (unitTangent K s) (N s), cross (unitTangent K s) (N s)⟫ = 1 := by
    rw [inner_cross_cross, pp, ee, pe]
    ring
  have h (z : ℂ) : normalVector K N s z = z.re • N s + z.im • cross (unitTangent K s) (N s) := rfl
  have h1 (z u : ℂ) : ⟪normalVector K N s z, cross (unitTangent K s) (normalVector K N s u)⟫ =
      u.re * z.im - u.im * z.re := by
    have h2 : ⟪normalVector K N s z, N s⟫ = z.re := by
      rw [h, inner_add_left, real_inner_smul_left, real_inner_smul_left, ee, real_inner_comm, hNc]
      ring
    have h3 : ⟪normalVector K N s z, cross (unitTangent K s) (N s)⟫ = z.im := by
      rw [h, inner_add_left, real_inner_smul_left, real_inner_smul_left, hcc, hNc]
      ring
    rw [← neg_eq_iff_eq_neg.2 (inner_cross_swap (unitTangent K s) _ _), h u, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, inner_cross_swap, inner_cross_cross, pp, pe, h2,
      h3]
    ring
  rw [h1, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination w.im * Real.sin_sq_add_cos_sq θ

section Two

variable (hN : IsSeifertNormal K N) {coord : LinkChord K p → Bool → ℝ × ℝ}
  (hcoord : IsEndCoordinates K N p coord) {D D' : LinkDisc K p J} {c c' : LinkChord K p} {b : Space}
  (hc : c.IsToKnot) (hD : D.HasTwoTops c c') (hD' : D'.HasTwoTops c c') (hp : ∀ i, D.puncture i = 0)
  (hp' : ∀ i, D'.puncture i = 0) (hb : EqOn D.toFun (c.halfTurn b) (puncturedHalf D.puncture))
  (hb' : EqOn D'.toFun (c.halfTurn (-b)) (puncturedHalf D'.puncture))

include hN hcoord hc hD hD' hp hp' hb hb'

/-- The classes of the half turns in coordinates across the chord. -/
private theorem exists_hasKnotWord_of_im_pos {w : ℂ} (hw : 0 < w.im)
    (hv : normalVector K N (coord c true).1 (Complex.exp ((coord c true).2 * Complex.I) * w) = b) :
    ∃ γ : Multiplicative (ℤ × ℤ),
      D.HasKnotWord N coord 0 (m := 0) (fun _ => γ * .ofAdd (0, 1)) Fin.elim0 ∧
      D'.HasKnotWord N coord 0 (m := 0) (fun _ => γ) Fin.elim0 := by
  have hinj {w w' : ℂ} (h : normalVector K N (coord c true).1
      (Complex.exp ((coord c true).2 * Complex.I) * w) = normalVector K N (coord c true).1
        (Complex.exp ((coord c true).2 * Complex.I) * w')) : w = w' := by
    rw [← sub_eq_zero, ← map_sub, ← mul_sub, ← norm_eq_zero, norm_normalVector hN, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul, norm_eq_zero, sub_eq_zero] at h
    exact h
  obtain ⟨w₁, -, hv₁, m, n, hm, hn, h⟩ := exists_hasArcClass hN hcoord hc hD hp hb
  obtain ⟨w₂, -, hv₂, m', n', hm', hn', h'⟩ := exists_hasArcClass hN hcoord hc hD' hp' hb'
  obtain rfl := hinj (hv₁.trans hv.symm)
  obtain rfl : w₂ = -w₁ := hinj (by rw [hv₂, mul_neg, map_neg, hv₁])
  obtain rfl : m' = m := by
    have e := mul_right_cancel₀ Real.two_pi_pos.ne' (hm'.symm.trans hm)
    exact_mod_cast e
  rw [Complex.neg_im, Left.sign_neg] at hn'
  simp only [sign_pos hw, SignType.coe_neg_one, SignType.coe_one] at hn hn'
  obtain rfl : n = n' + 1 := by
    have e : (n : ℝ) = n' + 1 := mul_right_cancel₀ Real.two_pi_pos.ne' (by linarith)
    exact_mod_cast e
  exact ⟨.ofAdd (m', n'), ⟨Nat.zero_le _, fun i => i.elim0, fun i => by
    rw [← ofAdd_add, Prod.mk_add_mk, add_zero]
    exact h _ (by simp)⟩, ⟨Nat.zero_le _, fun i => i.elim0, fun i => h' _ (by simp)⟩⟩

/-- **The half turn to the left over a chord has one meridian more** than the one to the right: the
tangent of the knot, the chord and the covectors across it are positively oriented there. -/
theorem exists_hasKnotWord_halfTurn_of_pos {s : ℝ} (hs : K 0 s = c.finish.1)
    (hpos : 0 < ⟪b, cross (unitTangent K s) c.start.2⟫) :
    ∃ γ : Multiplicative (ℤ × ℤ),
      D.HasKnotWord N coord 0 (m := 0) (fun _ => γ * .ofAdd (0, 1)) Fin.elim0 ∧
      D'.HasKnotWord N coord 0 (m := 0) (fun _ => γ) Fin.elim0 := by
  obtain ⟨w, -, hv, -⟩ := exists_hasArcClass hN hcoord hc hD hp hb
  refine exists_hasKnotWord_of_im_pos hN hcoord hc hD hD' hp hp' hb hb' ?_ hv
  have ha := hcoord.torusPoint_eq c true hc.2
  rw [torusPoint_eq] at ha
  have he : normalVector K N (coord c true).1 (Complex.exp ((coord c true).2 * Complex.I)) =
    c.start.2 := congrArg Prod.snd ha
  have hper : Function.Periodic (deriv (K 0)) (2 * Real.pi) := fun s => by
    rw [← deriv_comp_add_const, funext (K.periodic 0)]
  obtain ⟨-, k, hk⟩ := K.injective (hs.trans (congrArg Prod.fst ha).symm)
  rwa [unitTangent, show s = (coord c true).1 + k * (2 * Real.pi) by linarith, hper.int_mul k,
    ← unitTangent, ← hv, ← he, inner_cross_normalVector hN] at hpos

/-- **The two half turns over a chord differ by a meridian.** -/
theorem exists_hasKnotWord_halfTurn :
    ∃ γ γ' : Multiplicative (ℤ × ℤ), (γ' = γ * .ofAdd (0, 1) ∨ γ = γ' * .ofAdd (0, 1)) ∧
      D.HasKnotWord N coord 0 (m := 0) (fun _ => γ) Fin.elim0 ∧
      D'.HasKnotWord N coord 0 (m := 0) (fun _ => γ') Fin.elim0 := by
  obtain ⟨w, hw, hv, -⟩ := exists_hasArcClass hN hcoord hc hD hp hb
  obtain hw | hw := hw.lt_or_gt
  · obtain ⟨γ, h', h⟩ := exists_hasKnotWord_of_im_pos hN hcoord hc hD' hD hp' hp hb'
      (by rwa [neg_neg]) (w := -w) (by simpa using hw) (by rw [mul_neg, map_neg, hv])
    exact ⟨_, _, .inl rfl, h, h'⟩
  · obtain ⟨γ, h, h'⟩ := exists_hasKnotWord_of_im_pos hN hcoord hc hD hD' hp hp' hb hb' hw hv
    exact ⟨_, _, .inr rfl, h, h'⟩

end Two

end KnotContact

end
