/-
Nowhere vanishing functions on the punctured torus have logarithms on its rim.
-/
import Canon.Lemmas.FoamCategories.Kirby.FlatSpotTorus
import Canon.Lemmas.Topology.CircleLog

/-!
# The rim of the punctured torus

The rim of the torus without an open disc is a commutator of the two circles, so a nowhere
vanishing complex function on the punctured torus winds zero times along it: it has a continuous
logarithm there.  The function is spread radially over the disc without its centre and divided by
its values on a meridian and a longitude; on the square cut open along them it is then `1` on the
edges, so it is homotopic to `1` on the rim.

## Main results

* `FoamCat.FlatSpotTorus.exists_log_rim`: the logarithm on the rim.
-/

open scoped Topology
open Set Metric

noncomputable section

namespace FoamCat.FlatSpotTorus

/-- The centre of the flat disc. -/
def spot : torus := cap (⟨0, mem_closedBall_self zero_le_one⟩, ())

/-- The square of the distance to the centre of the flat disc. -/
def spotDist (y : torus) : ℝ := (y.1.1 - 2) ^ 2 + y.1.2.1 ^ 2 + (y.1.2.2 - 1) ^ 2

theorem continuous_spotDist : Continuous spotDist :=
  (show Continuous fun y : ℝ × ℝ × ℝ =>
    (y.1 - 2) ^ 2 + y.2.1 ^ 2 + (y.2.2 - 1) ^ 2 by fun_prop).comp continuous_subtype_val

theorem spotDist_pos {y : torus} (h : y ≠ spot) : 0 < spotDist y := by
  rcases (show 0 ≤ spotDist y by unfold spotDist; positivity).lt_or_eq with h0 | h0
  · exact h0
  refine absurd ?_ h
  unfold spotDist at h0
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [spot, cap, Complex.zero_re, Complex.zero_im, zero_div, add_zero] <;>
    nlinarith [sq_nonneg (y.1.1 - 2), sq_nonneg y.1.2.1, sq_nonneg (y.1.2.2 - 1)]

/-- Within the flat disc the height is `1`. -/
theorem height_eq_one {y : torus} (h : spotDist y ≤ 1 / 100) : y.1.2.2 = 1 := by
  unfold spotDist at h
  have h0 := torusFun_eq_of_near (y := y.1) (by linarith)
  rw [show torusFun y.1 = 0 from y.2] at h0
  rcases sq_eq_one_iff.1 (by linarith : y.1.2.2 ^ 2 = 1) with e | e
  · exact e
  · rw [e] at h; nlinarith [sq_nonneg (y.1.1 - 2), sq_nonneg y.1.2.1]

/-- The torus without the centre of the disc goes back onto the punctured torus, the disc
radially onto its rim. -/
def toRim (y : {y : torus // y ≠ spot}) : ℝ × ℝ × ℝ :=
  if 1 / 100 ≤ spotDist y.1 then y.1.1 else
    (2 + (y.1.1.1 - 2) / (10 * √(spotDist y.1)), y.1.1.2.1 / (10 * √(spotDist y.1)), 1)

theorem continuous_toRim : Continuous toRim := by
  have hd : Continuous fun y : {y : torus // y ≠ spot} => spotDist y.1 :=
    continuous_spotDist.comp continuous_subtype_val
  have hy : Continuous fun y : {y : torus // y ≠ spot} => y.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  have hden : ∀ y : {y : torus // y ≠ spot}, 10 * √(spotDist y.1) ≠ 0 := fun y =>
    mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (spotDist_pos y.2)).ne'
  refine Continuous.if (fun y hy' => ?_) hy ((((hy.fst.sub continuous_const).div
      (continuous_const.mul hd.sqrt) hden).const_add 2).prodMk
    ((hy.snd.fst.div (continuous_const.mul hd.sqrt) hden).prodMk continuous_const))
  have he : (1 : ℝ) / 100 = spotDist y.1 := frontier_le_subset_eq continuous_const hd hy'
  have hs : 10 * √(spotDist y.1) = 1 := by
    rw [← he, show (1 : ℝ) / 100 = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hs, div_one, div_one]
  exact Prod.ext (by simp) (Prod.ext rfl (height_eq_one he.ge))

theorem toRim_mem (y : {y : torus // y ≠ spot}) :
    ∃ h : toRim y ∈ torus, (⟨toRim y, h⟩ : torus) ∈ punctured := by
  unfold toRim
  split_ifs with h
  · exact ⟨y.1.2, h⟩
  have hd := spotDist_pos y.2
  have h2 := height_eq_one (not_le.1 h).le
  have hs : (y.1.1.1 - 2) ^ 2 + y.1.1.2.1 ^ 2 = spotDist y.1 := by simp [spotDist, h2]
  have hsq : ((y.1.1.1 - 2) / (10 * √(spotDist y.1))) ^ 2 +
      (y.1.1.2.1 / (10 * √(spotDist y.1))) ^ 2 = 1 / 100 := by
    rw [div_pow, div_pow, ← add_div, hs, mul_pow, Real.sq_sqrt hd.le]
    field_simp
    norm_num
  refine ⟨?_, ?_⟩
  · show torusFun _ = 0
    rw [torusFun_eq_of_near (by simp; linarith)]
    simp
  · show (1 : ℝ) / 100 ≤ _
    simp
    linarith

/-- The rim as a point of the punctured torus. -/
def rim (z : sphere (0 : ℂ) 1) : punctured :=
  ⟨cap (⟨z.1, sphere_subset_closedBall z.2⟩, ()),
    (cap_mem_punctured_iff _).2 (mem_sphere_zero_iff_norm.1 z.2)⟩

/-- The point of a pair of angles in the square around the centre, stopped at its edges. -/
def squareAngles (w : ℂ) : Circle × Circle :=
  (Circle.exp (max (-Real.pi) (min Real.pi w.re)),
    Circle.exp (Real.pi / 2 + max (-Real.pi) (min Real.pi w.im)))

theorem continuous_squareAngles : Continuous squareAngles := by
  unfold squareAngles
  fun_prop

theorem clamp_eq_zero_of_exp {x : ℝ}
    (h : Circle.exp (max (-Real.pi) (min Real.pi x)) = 1) : x = 0 := by
  obtain ⟨j, hj⟩ := Circle.exp_eq_one.1 h
  have hp := Real.pi_pos
  have h1 : -Real.pi ≤ max (-Real.pi) (min Real.pi x) := le_max_left _ _
  have h2 : max (-Real.pi) (min Real.pi x) ≤ Real.pi :=
    max_le (by linarith) (min_le_left _ _)
  have hj0 : j = 0 := by
    have a : (-1 : ℝ) < j := by nlinarith
    have b : (j : ℝ) < 1 := by nlinarith
    have a' : -1 < j := by exact_mod_cast a
    have b' : j < 1 := by exact_mod_cast b
    omega
  rw [hj0] at hj
  simp only [Int.cast_zero, zero_mul] at hj
  rcases le_total x 0 with hx | hx
  · rw [min_eq_right (by linarith)] at hj
    rcases le_total x (-Real.pi) with hx' | hx'
    · rw [max_eq_left hx'] at hj; linarith
    · rwa [max_eq_right hx'] at hj
  · rw [max_eq_right (by rcases le_total Real.pi x with hx' | hx' <;>
      simp [hx'] <;> linarith)] at hj
    rcases le_total Real.pi x with hx' | hx'
    · rw [min_eq_left hx'] at hj; linarith
    · rwa [min_eq_right hx'] at hj

theorem exp_pi_ne_one : Circle.exp Real.pi ≠ 1 := fun h => by
  have := congrArg Subtype.val h
  norm_num [Circle.coe_exp, Complex.exp_pi_mul_I] at this

theorem exp_neg_pi : Circle.exp (-Real.pi) = Circle.exp Real.pi :=
  Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩

/-- Beyond the edge the angle is that of the edge. -/
theorem exp_clamp_of_pi_le {x : ℝ} (h : Real.pi ≤ |x|) :
    Circle.exp (max (-Real.pi) (min Real.pi x)) = Circle.exp Real.pi := by
  have hp := Real.pi_pos
  rcases le_abs.1 h with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), exp_neg_pi]

theorem angles_spot : angles spot = (1, Circle.exp (Real.pi / 2)) := by
  have h1 : horiz spot.1 = ((2 : ℝ) : ℂ) := Complex.ext (by simp [horiz, spot, cap])
    (by simp [horiz, spot, cap])
  have h2 : merid spot.1 = Complex.I := Complex.ext (by norm_num [merid, spot, cap])
    (by simp [merid, spot, cap])
  simp [angles, h1, h2, Complex.arg_I]

theorem squareAngles_ne {w : ℂ} (hw : w ≠ 0) : squareAngles w ≠ angles spot := by
  rw [angles_spot]
  intro h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [squareAngles, Circle.exp_add, mul_eq_left] at h1 h2
  exact hw (Complex.ext (clamp_eq_zero_of_exp h1) (clamp_eq_zero_of_exp h2))

/-- **A nowhere vanishing function on the punctured torus has a logarithm on its rim.** -/
theorem exists_log_rim (f : punctured → ℂ) (hf : Continuous f) (h0 : ∀ y, f y ≠ 0) :
    ∃ l : sphere (0 : ℂ) 1 → ℂ, Continuous l ∧ ∀ z, Complex.exp (l z) = f (rim z) := by
  -- the function on the pairs of angles off the centre
  let D := {p : Circle × Circle // p ≠ angles spot}
  let Y : D → {y : torus // y ≠ spot} := fun p => ⟨anglesHomeomorph.symm p.1, fun h =>
    p.2 ((anglesHomeomorph.apply_symm_apply p.1).symm.trans (congrArg anglesHomeomorph h))⟩
  let F : D → ℂ := fun p =>
    f ⟨⟨toRim (Y p), (toRim_mem (Y p)).choose⟩, (toRim_mem (Y p)).choose_spec⟩
  have hF : Continuous F := hf.comp (Continuous.subtype_mk (Continuous.subtype_mk
    (continuous_toRim.comp (Continuous.subtype_mk
      (anglesHomeomorph.symm.continuous.comp continuous_subtype_val) _)) _) _)
  -- the two edges
  have hedge : ∀ t : Circle, (t, Circle.exp (Real.pi / 2) * Circle.exp Real.pi) ≠ angles spot :=
    fun t h => by
      rw [angles_spot] at h
      exact exp_pi_ne_one (mul_eq_left.1 (Prod.ext_iff.1 h).2)
  have hedge' : ∀ s : Circle, (Circle.exp Real.pi, s) ≠ angles spot := fun s h => by
    rw [angles_spot] at h
    exact exp_pi_ne_one (Prod.ext_iff.1 h).1
  let a : Circle → ℂ := fun t => F ⟨_, hedge t⟩
  let b : Circle → ℂ := fun s => F ⟨_, hedge' s⟩
  have ha : Continuous a := hF.comp (Continuous.subtype_mk (continuous_id.prodMk continuous_const) _)
  have hb : Continuous b := hF.comp (Continuous.subtype_mk (continuous_const.prodMk continuous_id) _)
  set c₀ := a (Circle.exp Real.pi)
  let g : D → ℂ := fun p => F p * c₀ / (a p.1.1 * b p.1.2)
  have hg : Continuous g := (hF.mul continuous_const).div
    ((ha.comp (continuous_fst.comp continuous_subtype_val)).mul
      (hb.comp (continuous_snd.comp continuous_subtype_val))) fun p => mul_ne_zero (h0 _) (h0 _)
  -- it is `1` on the edges
  have hg1 : ∀ p : D, p.1.1 = Circle.exp Real.pi ∨
      p.1.2 = Circle.exp (Real.pi / 2) * Circle.exp Real.pi → g p = 1 := by
    rintro ⟨⟨t, s⟩, hp⟩ h
    rcases h with h | h <;> simp only at h <;> subst h
    · show F _ * c₀ / (a _ * b _) = 1
      rw [mul_comm (a _), div_eq_one_iff_eq (mul_ne_zero (h0 _) (h0 _))]
    · show F _ * c₀ / (a _ * b _) = 1
      rw [div_eq_one_iff_eq (mul_ne_zero (h0 _) (h0 _))]
  let W := {w : ℂ // w ≠ 0}
  let G : W → ℂ := fun w => g ⟨squareAngles w.1, squareAngles_ne w.2⟩
  have hG : Continuous G :=
    hg.comp (Continuous.subtype_mk (continuous_squareAngles.comp continuous_subtype_val) _)
  -- the rim in the square
  let θ : sphere (0 : ℂ) 1 → ℝ := fun z => (horiz (rim z).1.1).arg
  let φ : sphere (0 : ℂ) 1 → ℝ := fun z => (merid (rim z).1.1).arg
  have hre : ∀ z : sphere (0 : ℂ) 1, 0 < (horiz (rim z).1.1).re := fun z => by
    have := Complex.abs_re_le_norm z.1
    rw [mem_sphere_zero_iff_norm.1 z.2] at this
    show (0 : ℝ) < 2 + z.1.re / 10
    linarith [(abs_le.1 this).1]
  have him : ∀ z : sphere (0 : ℂ) 1, (merid (rim z).1.1).im = 1 := fun z => rfl
  have hrimc : Continuous fun z : sphere (0 : ℂ) 1 => (rim z).1.1 :=
    continuous_subtype_val.comp (continuous_cap.comp
      ((Continuous.subtype_mk continuous_subtype_val _).prodMk continuous_const))
  have hh : Continuous fun z : sphere (0 : ℂ) 1 => horiz (rim z).1.1 :=
    Complex.equivRealProdCLM.symm.continuous.comp (hrimc.fst.prodMk hrimc.snd.fst)
  have hm : Continuous fun z : sphere (0 : ℂ) 1 => merid (rim z).1.1 :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((((hrimc.fst.pow 2).add (hrimc.snd.fst.pow 2)).sub continuous_const).prodMk
        hrimc.snd.snd)
  have hθ : Continuous θ := continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp (f := fun z : sphere (0 : ℂ) 1 => horiz (rim z).1.1) (x := z)
      (Complex.continuousAt_arg (Or.inl (hre z))) hh.continuousAt
  have hφ : Continuous φ := continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp (f := fun z : sphere (0 : ℂ) 1 => merid (rim z).1.1) (x := z)
      (Complex.continuousAt_arg (Or.inr (by rw [him]; norm_num))) hm.continuousAt
  let w : sphere (0 : ℂ) 1 → ℂ := fun z => ⟨θ z, φ z - Real.pi / 2⟩
  have hwc : Continuous w := Complex.equivRealProdCLM.symm.continuous.comp
    (hθ.prodMk (hφ.sub continuous_const))
  have hsq : ∀ z, squareAngles (w z) = angles (rim z).1 := fun z => by
    have h1 := abs_le.1 (Complex.abs_arg_le_pi (horiz (rim z).1.1))
    have h2 : 0 ≤ φ z := Complex.arg_nonneg_iff.2 (by rw [him]; norm_num)
    have h3 : φ z ≤ Real.pi := Complex.arg_le_pi _
    simp only [squareAngles, w]
    rw [min_eq_right h1.2, max_eq_right h1.1, min_eq_right (by linarith [Real.pi_pos]),
      max_eq_right (by linarith [Real.pi_pos]), add_sub_cancel]
    rfl
  have hrimne : ∀ z : sphere (0 : ℂ) 1, angles (rim z).1 ≠ angles spot := fun z h => by
    have := congrArg (fun p : closedBall (0 : ℂ) 1 × Unit => (p.1 : ℂ))
      (cap_injective (angles_injective h))
    simp only at this
    have hz := mem_sphere_zero_iff_norm.1 z.2
    rw [this, norm_zero] at hz
    exact zero_ne_one hz
  have hw0 : ∀ z, w z ≠ 0 := fun z h => hrimne z (by
    rw [← hsq, h, angles_spot]
    simp [squareAngles, Real.pi_pos.le])
  -- pushing the rim out to the edges
  let k : unitInterval × sphere (0 : ℂ) 1 → ℝ := fun q =>
    (1 - (q.1 : ℝ)) * (4 * Real.pi / ‖w q.2‖) + q.1
  have hk : ∀ q, 0 < k q := fun q => by
    have h1 : 0 < 4 * Real.pi / ‖w q.2‖ :=
      div_pos (by positivity) (norm_pos_iff.2 (hw0 _))
    rcases eq_or_lt_of_le q.1.2.1 with h | h
    · simp [k, ← h, h1]
    · have : 0 ≤ (1 - (q.1 : ℝ)) := by linarith [q.1.2.2]
      simp only [k]
      positivity
  have hkc : Continuous k := by
    have := hwc
    simp only [k]
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_const.div (hwc.norm.comp continuous_snd) fun q => by simp [hw0])).add
        (continuous_subtype_val.comp continuous_fst)
  let Φ : unitInterval × sphere (0 : ℂ) 1 → ℂ := fun q =>
    G ⟨(k q : ℂ) * w q.2, mul_ne_zero (by exact_mod_cast (hk q).ne') (hw0 _)⟩
  obtain ⟨l₁, hl₁, hexp₁⟩ := CircleLog.exists_log_of_homotopy Φ
    (hG.comp (Continuous.subtype_mk ((Complex.continuous_ofReal.comp hkc).mul
      (hwc.comp continuous_snd)) _))
    (fun q => div_ne_zero (mul_ne_zero (h0 _) (h0 _)) (mul_ne_zero (h0 _) (h0 _)))
    (fun _ => 0) continuous_const fun z => by
      rw [Complex.exp_zero]
      refine (hg1 _ ?_).symm
      have hn : ‖((k (0, z) : ℝ) : ℂ) * w z‖ = 4 * Real.pi := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hk _)]
        simp [k, hw0 z]
      have hor : Real.pi ≤ |(((k (0, z) : ℝ) : ℂ) * w z).re| ∨
          Real.pi ≤ |(((k (0, z) : ℝ) : ℂ) * w z).im| := by
        by_contra hne
        rw [not_or, not_le, not_le] at hne
        linarith [Complex.norm_le_abs_re_add_abs_im (((k (0, z) : ℝ) : ℂ) * w z), Real.pi_pos]
      refine hor.imp (fun h => exp_clamp_of_pi_le h) fun h => ?_
      show Circle.exp _ = _
      rw [Circle.exp_add, exp_clamp_of_pi_le h]
  -- the logarithms on the edges
  obtain ⟨la, hla, hexpa⟩ := CircleLog.exists_continuous_log (fun t : ℝ => a (Circle.exp t))
    (ha.comp Circle.exp.continuous) fun _ => h0 _
  obtain ⟨lb, hlb, hexpb⟩ := CircleLog.exists_continuous_log (fun t : ℝ => b (Circle.exp t))
    (hb.comp Circle.exp.continuous) fun _ => h0 _
  refine ⟨fun z => l₁ z + la (θ z) + lb (φ z) - Complex.log c₀,
    ((hl₁.add (hla.comp hθ)).add (hlb.comp hφ)).sub continuous_const, fun z => ?_⟩
  rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, hexp₁, hexpa, hexpb,
    Complex.exp_log (h0 _)]
  have e : (⟨squareAngles ((k (1, z) : ℂ) * w z),
      squareAngles_ne (mul_ne_zero (by exact_mod_cast (hk _).ne') (hw0 _))⟩ : D) =
      ⟨angles (rim z).1, hrimne z⟩ := Subtype.ext (by simp [k, hsq])
  show g _ * a _ * b _ / c₀ = _
  rw [e]
  have hFz : F ⟨angles (rim z).1, hrimne z⟩ = f (rim z) := by
    refine congrArg f (Subtype.ext (Subtype.ext ?_))
    show toRim _ = _
    have hy : anglesHomeomorph.symm (angles (rim z).1) = (rim z).1 :=
      anglesHomeomorph.symm_apply_apply _
    rw [toRim, if_pos (by rw [show (Y ⟨_, hrimne z⟩).1 = (rim z).1 from hy]; exact (rim z).2)]
    exact congrArg Subtype.val hy
  show F _ * c₀ / (a _ * b _) * a _ * b _ / c₀ = _
  rw [hFz]
  show f (rim z) * c₀ / (a (Circle.exp (θ z)) * b (Circle.exp (φ z))) * _ * _ / c₀ = _
  have : a (Circle.exp (θ z)) ≠ 0 := h0 _
  have : b (Circle.exp (φ z)) ≠ 0 := h0 _
  have : c₀ ≠ 0 := h0 _
  field_simp

end FoamCat.FlatSpotTorus
