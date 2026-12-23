/-
The one-holed torus times an interval is irreducible and orientable.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.SpaceRegion
import Canon.Lemmas.Manifold3.HoledTorusManifold

/-!
# The thickened one-holed torus

The exterior of a fibred knot of genus one, such as the trefoil or the figure-eight knot, cut along
its fibre, is the one-holed torus times an interval.  In space this is a thickened torus with a
column cut out, whose complement is connected.

## Main results

* `FurtherTheory.connectedSpace_holedTorus`.
* `FurtherTheory.isIrreducible_holedTorus`.
* `FurtherTheory.nonempty_orientation_holedTorus`.
-/

open Set Metric Topology TopManifold Manifold3

namespace FurtherTheory

/-- The one-holed torus is connected: it is made of two annuli which meet. -/
theorem connectedSpace_holedTorus : ConnectedSpace HoledTorus.Surface := by
  have hπ := Real.pi_pos
  let f : Icc (-(Real.pi / 2)) (Real.pi / 2) × Circle → HoledTorus.Surface := fun p =>
    ⟨(Circle.exp p.1, p.2), Or.inl (by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc p.1.2)⟩
  have hf : Continuous f := by fun_prop
  have : PreconnectedSpace (Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have h1 := isPreconnected_range hf
  have h2 := h1.image HoledTorus.swap HoledTorus.swap.continuous.continuousOn
  have h0 : f (⟨0, by linarith, by linarith⟩, 1) = ⟨(1, 1), Or.inl (by simp)⟩ :=
    Subtype.ext (Prod.ext Circle.exp_zero rfl)
  have hrange : ∀ q : HoledTorus.Surface, 0 ≤ (q.1.1 : ℂ).re → q ∈ range f := fun q hq =>
    ⟨(⟨Complex.arg q.1.1, abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hq)⟩, q.1.2),
      Subtype.ext (Prod.ext (Circle.exp_arg _) rfl)⟩
  have hpre : PreconnectedSpace HoledTorus.Surface := by
    refine ⟨?_⟩
    rw [← eq_univ_of_forall (s := range f ∪ HoledTorus.swap '' range f) fun q => ?_]
    · exact h1.union ⟨(1, 1), Or.inl (by simp)⟩ ⟨_, h0⟩ ⟨_, ⟨_, h0⟩, rfl⟩ h2
    · rcases q.2 with h | h
      exacts [Or.inl (hrange q h), Or.inr ⟨HoledTorus.swap q, hrange _ h, rfl⟩]
  exact ⟨⟨⟨(1, 1), Or.inl (by simp)⟩⟩⟩

/-- The thickened one-holed torus in space, around the circle of radius `2`. -/
noncomputable def holedTorusInSpace (q : HoledTorus.Surface × unitInterval) : ℂ × ℝ :=
  (((2 + (1 + (q.2 : ℝ)) / 2 * (q.1.1.2 : ℂ).re : ℝ) : ℂ) * (q.1.1.1 : ℂ),
    (1 + (q.2 : ℝ)) / 2 * (q.1.1.2 : ℂ).im)

theorem continuous_holedTorusInSpace : Continuous holedTorusInSpace := by
  unfold holedTorusInSpace
  fun_prop

/-- The distance from the axis. -/
theorem norm_holedTorusInSpace (q : HoledTorus.Surface × unitInterval) :
    ‖(holedTorusInSpace q).1‖ = 2 + (1 + (q.2 : ℝ)) / 2 * (q.1.1.2 : ℂ).re := by
  have h1 := (abs_le.1 ((Complex.abs_re_le_norm (q.1.1.2 : ℂ)).trans (Circle.norm_coe _).le)).1
  have h2 := q.2.2.1
  have h3 := q.2.2.2
  rw [holedTorusInSpace, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by nlinarith)]

/-- The distance from the core circle. -/
theorem sq_add_sq_holedTorusInSpace (q : HoledTorus.Surface × unitInterval) :
    (‖(holedTorusInSpace q).1‖ - 2) ^ 2 + (holedTorusInSpace q).2 ^ 2 =
      ((1 + (q.2 : ℝ)) / 2) ^ 2 := by
  have h := HoledTorus.re_sq_add_im_sq q.1.1.2
  rw [norm_holedTorusInSpace]
  simp only [holedTorusInSpace]
  linear_combination ((1 + (q.2 : ℝ)) / 2) ^ 2 * h

theorem injective_holedTorusInSpace : Function.Injective holedTorusInSpace := by
  intro p q h
  have hr := sq_add_sq_holedTorusInSpace p
  rw [h, sq_add_sq_holedTorusInSpace] at hr
  have h1 := p.2.2.1
  have h2 := q.2.2.1
  have ht : (p.2 : ℝ) = q.2 := by nlinarith
  have hn := norm_holedTorusInSpace p
  rw [h, norm_holedTorusInSpace, ht] at hn
  have hpos : 0 < (1 + (q.2 : ℝ)) / 2 := by linarith
  have hre : (p.1.1.2 : ℂ).re = (q.1.1.2 : ℂ).re := by
    have := add_left_cancel hn
    exact (mul_left_cancel₀ hpos.ne' this).symm
  have him : (p.1.1.2 : ℂ).im = (q.1.1.2 : ℂ).im := by
    have := congrArg Prod.snd h
    simp only [holedTorusInSpace, ht] at this
    exact mul_left_cancel₀ hpos.ne' this
  have hu : (p.1.1.1 : ℂ) = q.1.1.1 := by
    have := congrArg Prod.fst h
    simp only [holedTorusInSpace, ht, hre] at this
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ?_) this
    rw [← norm_holedTorusInSpace q, norm_holedTorusInSpace]
    have h4 := (abs_le.1 ((Complex.abs_re_le_norm (q.1.1.2 : ℂ)).trans (Circle.norm_coe _).le)).1
    have h5 := q.2.2.2
    nlinarith
  exact Prod.ext (Subtype.ext (Prod.ext (Circle.ext hu) (Circle.ext (Complex.ext hre him))))
    (Subtype.ext ht)

/-- The image is a thickened torus with a column cut out. -/
theorem mem_range_holedTorusInSpace {w : ℂ × ℝ} (h1 : 1 / 4 ≤ (‖w.1‖ - 2) ^ 2 + w.2 ^ 2)
    (h2 : (‖w.1‖ - 2) ^ 2 + w.2 ^ 2 ≤ 1) (h3 : 0 ≤ w.1.re ∨ 2 ≤ ‖w.1‖) :
    w ∈ range holedTorusInSpace := by
  set r := √((‖w.1‖ - 2) ^ 2 + w.2 ^ 2) with hr
  have hrr : r ^ 2 = (‖w.1‖ - 2) ^ 2 + w.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : 1 / 2 ≤ r := by nlinarith
  have hr2 : r ≤ 1 := by nlinarith
  have hw : 1 ≤ ‖w.1‖ := by nlinarith [sq_nonneg w.2, norm_nonneg w.1]
  let u : Circle := Circle.ofNormOne (w.1 / (‖w.1‖ : ℂ)) (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (by linarith)])
  let v : Circle := Circle.ofNormOne ⟨(‖w.1‖ - 2) / r, w.2 / r⟩ (by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    field_simp
    nlinarith)
  have hu : 0 ≤ w.1.re → 0 ≤ (u : ℂ).re := fun h => by
    show 0 ≤ (w.1 / (‖w.1‖ : ℂ)).re
    rw [Complex.div_ofReal_re]
    positivity
  refine ⟨(⟨(u, v), h3.imp hu fun h => div_nonneg (by linarith) hr0⟩,
    ⟨2 * r - 1, by constructor <;> linarith⟩), Prod.ext ?_ ?_⟩
  · show ((2 + (1 + (2 * r - 1)) / 2 * ((‖w.1‖ - 2) / r) : ℝ) : ℂ) * (w.1 / (‖w.1‖ : ℂ)) = w.1
    have e : 2 + (1 + (2 * r - 1)) / 2 * ((‖w.1‖ - 2) / r) = ‖w.1‖ := by
      field_simp
      ring
    rw [e, mul_div_cancel₀]
    exact Complex.ofReal_ne_zero.2 (by linarith)
  · show (1 + (2 * r - 1)) / 2 * (w.2 / r) = w.2
    field_simp
    ring

/-- The complement of the image is connected: the column joins the inside to the outside. -/
theorem isPreconnected_compl_range_holedTorusInSpace :
    IsPreconnected (range holedTorusInSpace)ᶜ := by
  let A : Set (ℂ × ℝ) := {w | (‖w.1‖ - 2) ^ 2 + w.2 ^ 2 < 1 / 4}
  let B : Set (ℂ × ℝ) := {w | 1 < (‖w.1‖ - 2) ^ 2 + w.2 ^ 2}
  let D : Set (ℂ × ℝ) := {w | w.1.re < 0 ∧ ‖w.1‖ < 2}
  have hA : A ⊆ (range holedTorusInSpace)ᶜ := by
    rintro _ hw ⟨q, rfl⟩
    have h1 : ((1 + (q.2 : ℝ)) / 2) ^ 2 < 1 / 4 := sq_add_sq_holedTorusInSpace q ▸ hw
    nlinarith [q.2.2.1]
  have hB : B ⊆ (range holedTorusInSpace)ᶜ := by
    rintro _ hw ⟨q, rfl⟩
    have h1 : 1 < ((1 + (q.2 : ℝ)) / 2) ^ 2 := sq_add_sq_holedTorusInSpace q ▸ hw
    nlinarith [q.2.2.1, q.2.2.2]
  have hD : D ⊆ (range holedTorusInSpace)ᶜ := by
    rintro _ ⟨hw, hw'⟩ ⟨q, rfl⟩
    have hpos : 0 < (1 + (q.2 : ℝ)) / 2 := by linarith [q.2.2.1]
    rw [norm_holedTorusInSpace] at hw'
    have hv : (q.1.1.2 : ℂ).re < 0 := by
      by_contra! h
      nlinarith [mul_nonneg hpos.le h]
    have hu : 0 ≤ (q.1.1.1 : ℂ).re := q.1.2.resolve_right (not_le.2 hv)
    have h4 := (abs_le.1 ((Complex.abs_re_le_norm (q.1.1.2 : ℂ)).trans (Circle.norm_coe _).le)).1
    have h5 := q.2.2.2
    simp only [holedTorusInSpace, Complex.re_ofReal_mul] at hw
    nlinarith [mul_nonneg (show 0 ≤ 2 + (1 + (q.2 : ℝ)) / 2 * (q.1.1.2 : ℂ).re by nlinarith) hu]
  have hDc : IsPreconnected D := by
    have hre : IsLinearMap ℝ fun w : ℂ × ℝ => w.1.re := ⟨fun _ _ => rfl, fun _ _ => by simp⟩
    have hfst : IsLinearMap ℝ fun w : ℂ × ℝ => w.1 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    convert ((convex_halfSpace_lt hre 0).inter
      ((convex_ball (0 : ℂ) 2).is_linear_preimage hfst)).isPreconnected using 1
    ext w
    simp [D]
  have hAc : IsPreconnected A := by
    have h1 : IsPreconnected ((univ : Set Circle) ×ˢ ball (0 : ℂ) (1 / 2)) :=
      isPreconnected_univ.prod (convex_ball _ _).isPreconnected
    convert h1.image (fun p : Circle × ℂ => (((2 + p.2.re : ℝ) : ℂ) * (p.1 : ℂ), p.2.im))
      (by fun_prop) using 1
    refine Subset.antisymm (fun w hw => ?_) ?_
    · have hw' : (‖w.1‖ - 2) ^ 2 + w.2 ^ 2 < 1 / 4 := hw
      have hn : 1 ≤ ‖w.1‖ := by nlinarith [sq_nonneg w.2]
      refine ⟨(Circle.ofNormOne (w.1 / (‖w.1‖ : ℂ)) (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (by linarith)]), ⟨‖w.1‖ - 2, w.2⟩),
        ⟨mem_univ _, ?_⟩, Prod.ext ?_ rfl⟩
      · rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm,
          Complex.normSq_mk]
        linarith
      · show ((2 + (‖w.1‖ - 2) : ℝ) : ℂ) * (w.1 / (‖w.1‖ : ℂ)) = w.1
        rw [add_sub_cancel, mul_div_cancel₀]
        exact Complex.ofReal_ne_zero.2 (by linarith)
    · rintro _ ⟨⟨u, z⟩, ⟨-, hz⟩, rfl⟩
      rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm,
        Complex.normSq_apply] at hz
      have h1 : 0 ≤ 2 + z.re := by nlinarith [mul_self_nonneg z.im]
      show (‖((2 + z.re : ℝ) : ℂ) * (u : ℂ)‖ - 2) ^ 2 + z.im ^ 2 < 1 / 4
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h1]
      linarith
  refine isPreconnected_of_forall (-1, 0) fun w hw => ?_
  by_cases hwD : w ∈ D
  · exact ⟨D, hD, ⟨by norm_num, by norm_num⟩, hwD, hDc⟩
  by_cases hwA : w ∈ A
  · exact ⟨A ∪ D, union_subset hA hD, Or.inr ⟨by norm_num, by norm_num⟩, Or.inl hwA,
      hAc.union (-2 + 1 / 4, 0) (by norm_num [A]) ⟨by norm_num, by norm_num⟩ hDc⟩
  have hwB : w ∈ B := by
    by_contra hwB
    exact hw (mem_range_holedTorusInSpace (not_lt.1 hwA) (not_lt.1 hwB) (by
      by_contra! h
      exact hwD h))
  -- go straight up or down from the point, and across to the column
  have hwB' : 1 < (‖w.1‖ - 2) ^ 2 + w.2 ^ 2 := hwB
  rcases le_total 0 w.2 with h0 | h0
  · let H : Set (ℂ × ℝ) := univ ×ˢ Ioi 1
    have hH : IsPreconnected H := isPreconnected_univ.prod isPreconnected_Ioi
    have hHB : H ⊆ B := fun x ⟨_, hx⟩ => by
      have hx' : 1 < x.2 := hx
      show 1 < (‖x.1‖ - 2) ^ 2 + x.2 ^ 2
      nlinarith [sq_nonneg (‖x.1‖ - 2)]
    have hR : ({w.1} ×ˢ Ici w.2 : Set (ℂ × ℝ)) ⊆ B := by
      rintro ⟨x, t⟩ ⟨rfl : x = w.1, ht⟩
      have ht' : w.2 ≤ t := ht
      show 1 < (‖w.1‖ - 2) ^ 2 + t ^ 2
      nlinarith
    refine ⟨D ∪ (H ∪ {w.1} ×ˢ Ici w.2), union_subset hD (union_subset (hHB.trans hB) (hR.trans hB)),
      Or.inl ⟨by norm_num, by norm_num⟩, Or.inr (Or.inr ⟨rfl, self_mem_Ici⟩),
      hDc.union (-1, 2) ⟨by norm_num, by norm_num⟩ (Or.inl ⟨mem_univ _, by norm_num⟩)
        (hH.union (w.1, w.2 + 2) ⟨mem_univ _, ?_⟩ ⟨rfl, ?_⟩
          (isPreconnected_singleton.prod isPreconnected_Ici))⟩
    · show 1 < w.2 + 2
      linarith
    · show w.2 ≤ w.2 + 2
      linarith
  · let H : Set (ℂ × ℝ) := univ ×ˢ Iio (-1)
    have hH : IsPreconnected H := isPreconnected_univ.prod isPreconnected_Iio
    have hHB : H ⊆ B := fun x ⟨_, hx⟩ => by
      have hx' : x.2 < -1 := hx
      show 1 < (‖x.1‖ - 2) ^ 2 + x.2 ^ 2
      nlinarith [sq_nonneg (‖x.1‖ - 2)]
    have hR : ({w.1} ×ˢ Iic w.2 : Set (ℂ × ℝ)) ⊆ B := by
      rintro ⟨x, t⟩ ⟨rfl : x = w.1, ht⟩
      have ht' : t ≤ w.2 := ht
      show 1 < (‖w.1‖ - 2) ^ 2 + t ^ 2
      nlinarith
    refine ⟨D ∪ (H ∪ {w.1} ×ˢ Iic w.2), union_subset hD (union_subset (hHB.trans hB) (hR.trans hB)),
      Or.inl ⟨by norm_num, by norm_num⟩, Or.inr (Or.inr ⟨rfl, self_mem_Iic⟩),
      hDc.union (-1, -2) ⟨by norm_num, by norm_num⟩ (Or.inl ⟨mem_univ _, by norm_num⟩)
        (hH.union (w.1, w.2 - 2) ⟨mem_univ _, ?_⟩ ⟨rfl, ?_⟩
          (isPreconnected_singleton.prod isPreconnected_Iic))⟩
    · show w.2 - 2 < -1
      linarith
    · show w.2 - 2 ≤ w.2
      linarith

/-- The thickened one-holed torus is irreducible. -/
theorem isIrreducible_holedTorus : IsIrreducible (HoledTorus.Surface × unitInterval) :=
  have := HoledTorus.compactSpace_surface
  isIrreducible_of_space continuous_holedTorusInSpace injective_holedTorusInSpace
    isPreconnected_compl_range_holedTorusInSpace

/-- The thickened one-holed torus is orientable. -/
theorem nonempty_orientation_holedTorus :
    Nonempty (Orientation 3 (HoledTorus.Surface × unitInterval)) :=
  have := HoledTorus.compactSpace_surface
  nonempty_orientation_of_space
    (HoledTorus.isTopologicalManifold_surface.prod_one isTopologicalManifold_unitInterval)
    continuous_holedTorusInSpace injective_holedTorusInSpace

end FurtherTheory
