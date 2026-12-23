/-
The complement of a great circle in the 3-sphere has infinite cyclic fundamental group.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Circle

/-!
# The complement of a great circle in the 3-sphere

The 3-sphere is the unit sphere of `EuclideanSpace ℝ (Fin 4)`.  The points whose last two
coordinates vanish form a great circle; its complement retracts by deformation onto the great
circle of the points whose first two coordinates vanish.  Hence the fundamental group of the
complement is infinite cyclic at every base point.

## Main definitions and results

* `FundamentalGroup.mulEquivOfHomotopyEquiv`: a homotopy equivalence induces an isomorphism of
  fundamental groups.
* `Sphere3.greatCircle`: the great circle `x 2 = x 3 = 0` of the 3-sphere.
* `Sphere3.greatCircleComplHomotopyEquiv`: the complement of the great circle is homotopy
  equivalent to the unit circle of the complex plane.
* `Sphere3.fundamentalGroupGreatCircleCompl`: its fundamental group is infinite cyclic.
* `Sphere3.card_fundamentalGroup_greatCircleCompl_monoidHom`: for every group `G`, the
  homomorphisms from this fundamental group to `G` are as many as the elements of `G`.
-/

open Metric

namespace FundamentalGroup

/-- A homotopy equivalence `e` between two spaces induces an isomorphism from the fundamental
group at `x` onto the fundamental group at `e x`. -/
noncomputable def mulEquivOfHomotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor.mulEquivEnd
    (FundamentalGroupoid.mk x)

end FundamentalGroup

namespace Sphere3

/-- The great circle of the 3-sphere formed by the points whose last two coordinates vanish. -/
def greatCircle : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | x.1 2 = 0 ∧ x.1 3 = 0}

/-- The sum of the squares of the last two coordinates is positive off the great circle. -/
theorem sq_add_sq_pos_of_notMem {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ greatCircleᶜ) : 0 < x.1 2 ^ 2 + x.1 3 ^ 2 := by
  have h : ¬ (x.1 2 = 0 ∧ x.1 3 = 0) := hx
  by_contra hcon
  have h2 : x.1 2 ^ 2 + x.1 3 ^ 2 = 0 :=
    le_antisymm (not_lt.1 hcon) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h3 : x.1 2 ^ 2 = 0 := by nlinarith [sq_nonneg (x.1 2), sq_nonneg (x.1 3)]
  have h4 : x.1 3 ^ 2 = 0 := by nlinarith [sq_nonneg (x.1 2), sq_nonneg (x.1 3)]
  exact h ⟨by simpa using h3, by simpa using h4⟩

/-- The squared norm of a vector of `ℝ⁴` in coordinates. -/
theorem norm_sq_eq (v : EuclideanSpace ℝ (Fin 4)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]

/-- The projection of the complement of the great circle onto the unit circle of the complex
plane: the last two coordinates, read as a complex number and normalised. -/
noncomputable def toCircle : C(↥(greatCircleᶜ), Circle) where
  toFun x :=
    ⟨((Real.sqrt (x.1.1 2 ^ 2 + x.1.1 3 ^ 2))⁻¹ : ℝ) * (⟨x.1.1 2, x.1.1 3⟩ : ℂ), by
      have hpos := sq_add_sq_pos_of_notMem x.2
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.2 hpos),
        Complex.norm_def, Complex.normSq_mk, ← sq, ← sq]
      exact inv_mul_cancel₀ (Real.sqrt_pos.2 hpos).ne'⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.mul ?_ ?_
    · refine Complex.continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) fun x => ?_)
      exact (Real.sqrt_pos.2 (sq_add_sq_pos_of_notMem x.2)).ne'
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        (Continuous.prodMk (f := fun x : ↥(greatCircleᶜ) => x.1.1 2)
          (g := fun x : ↥(greatCircleᶜ) => x.1.1 3) (by fun_prop) (by fun_prop))

/-- The real and imaginary parts of a point of the unit circle have squares summing to one. -/
theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Complex.sq_norm (z : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply] at h
  nlinarith

/-- The unit circle of the complex plane, included in the 3-sphere as the great circle of the
points whose first two coordinates vanish; it lies in the complement of `greatCircle`. -/
noncomputable def ofCircle : C(Circle, ↥(greatCircleᶜ)) where
  toFun z :=
    ⟨⟨!₂[0, 0, (z : ℂ).re, (z : ℂ).im], by
      rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
        norm_sq_eq]
      simpa using re_sq_add_im_sq z⟩, by
      intro h
      have h' : (!₂[0, 0, (z : ℂ).re, (z : ℂ).im] : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧
          (!₂[0, 0, (z : ℂ).re, (z : ℂ).im] : EuclideanSpace ℝ (Fin 4)) 3 = 0 := h
      have h1 := re_sq_add_im_sq z
      simp only [Matrix.cons_val] at h'
      rw [h'.1, h'.2] at h1
      norm_num at h1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have h1 : Continuous fun z : Circle => (z : ℂ).re :=
      Complex.continuous_re.comp continuous_subtype_val
    have h2 : Continuous fun z : Circle => (z : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    fun_prop

/-- Projecting the included circle back gives the identity of the circle. -/
theorem toCircle_ofCircle (z : Circle) : toCircle (ofCircle z) = z := by
  apply Circle.ext
  have h1 := re_sq_add_im_sq z
  show ((Real.sqrt ((!₂[0, 0, (z : ℂ).re, (z : ℂ).im] : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
      (!₂[0, 0, (z : ℂ).re, (z : ℂ).im] : EuclideanSpace ℝ (Fin 4)) 3 ^ 2))⁻¹ : ℝ) *
      (⟨(!₂[0, 0, (z : ℂ).re, (z : ℂ).im] : EuclideanSpace ℝ (Fin 4)) 2,
        (!₂[0, 0, (z : ℂ).re, (z : ℂ).im] : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ) = (z : ℂ)
  simp only [Matrix.cons_val]
  rw [h1]
  simp

/-- The distance of a point of the complement of the great circle to the axis `x 2 = x 3 = 0`:
the norm of its last two coordinates. -/
noncomputable def radius (x : ↥(greatCircleᶜ)) : ℝ := Real.sqrt (x.1.1 2 ^ 2 + x.1.1 3 ^ 2)

theorem radius_pos (x : ↥(greatCircleᶜ)) : 0 < radius x :=
  Real.sqrt_pos.2 (sq_add_sq_pos_of_notMem x.2)

theorem radius_sq (x : ↥(greatCircleᶜ)) : radius x ^ 2 = x.1.1 2 ^ 2 + x.1.1 3 ^ 2 :=
  Real.sq_sqrt (sq_add_sq_pos_of_notMem x.2).le

theorem continuous_radius : Continuous radius := by
  unfold radius
  fun_prop

/-- The factor by which the last two coordinates are stretched at time `t` of the deformation. -/
noncomputable def stretch (t : ℝ) (x : ↥(greatCircleᶜ)) : ℝ := t + (1 - t) / radius x

theorem stretch_pos {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (x : ↥(greatCircleᶜ)) : 0 < stretch t x := by
  unfold stretch
  rcases h0.eq_or_lt with h | h
  · subst h
    simpa using radius_pos x
  · have : 0 ≤ (1 - t) / radius x := div_nonneg (by linarith) (radius_pos x).le
    linarith

/-- The point of `ℝ⁴` on the segment from the projection of `x` to the circle `x 0 = x 1 = 0`
(time `0`) to `x` itself (time `1`). -/
noncomputable def segment (t : ℝ) (x : ↥(greatCircleᶜ)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[t * x.1.1 0, t * x.1.1 1, stretch t x * x.1.1 2, stretch t x * x.1.1 3]

theorem norm_segment_pos {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (x : ↥(greatCircleᶜ)) :
    0 < ‖segment t x‖ := by
  have hs := stretch_pos h0 h1 x
  have hr := radius_pos x
  have h : 0 < ‖segment t x‖ ^ 2 := by
    rw [norm_sq_eq]
    simp only [segment, Matrix.cons_val]
    have : 0 < (stretch t x) ^ 2 * radius x ^ 2 := by positivity
    rw [radius_sq] at this
    nlinarith [sq_nonneg (t * x.1.1 0), sq_nonneg (t * x.1.1 1)]
  by_contra hcon
  have : ‖segment t x‖ = 0 := le_antisymm (not_lt.1 hcon) (norm_nonneg _)
  rw [this] at h
  simp at h

theorem continuous_segment :
    Continuous fun p : ↥(Set.Icc (0 : ℝ) 1) × ↥(greatCircleᶜ) => segment p.1.1 p.2 := by
  have hr : Continuous fun p : ↥(Set.Icc (0 : ℝ) 1) × ↥(greatCircleᶜ) => radius p.2 :=
    continuous_radius.comp continuous_snd
  have hs : Continuous fun p : ↥(Set.Icc (0 : ℝ) 1) × ↥(greatCircleᶜ) => stretch p.1.1 p.2 := by
    unfold stretch
    exact (by fun_prop : Continuous fun p : ↥(Set.Icc (0 : ℝ) 1) × ↥(greatCircleᶜ) => p.1.1).add
      (((by fun_prop : Continuous fun p : ↥(Set.Icc (0 : ℝ) 1) × ↥(greatCircleᶜ) =>
        1 - p.1.1)).div hr fun p => (radius_pos p.2).ne')
  unfold segment
  fun_prop

/-- The deformation of the complement of the great circle onto the circle `x 0 = x 1 = 0`:
the segment towards the projection, pushed back radially to the sphere. -/
noncomputable def deformation :
    C(↥(Set.Icc (0 : ℝ) 1) × ↥(greatCircleᶜ), ↥(greatCircleᶜ)) where
  toFun p :=
    ⟨⟨‖segment p.1.1 p.2‖⁻¹ • segment p.1.1 p.2, by
      have h := norm_segment_pos p.1.2.1 p.1.2.2 p.2
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ h.ne'⟩, by
      intro h
      have hn := norm_segment_pos p.1.2.1 p.1.2.2 p.2
      have hs := stretch_pos p.1.2.1 p.1.2.2 p.2
      have h' : (‖segment p.1.1 p.2‖⁻¹ • segment p.1.1 p.2) 2 = 0 ∧
          (‖segment p.1.1 p.2‖⁻¹ • segment p.1.1 p.2) 3 = 0 := h
      simp only [segment, PiLp.smul_apply, Matrix.cons_val, smul_eq_mul, mul_eq_zero,
        inv_eq_zero] at h'
      have hx : ¬ (p.2.1.1 2 = 0 ∧ p.2.1.1 3 = 0) := p.2.2
      refine hx ⟨?_, ?_⟩
      · rcases h'.1 with h1 | h1 | h1
        · exact absurd h1 hn.ne'
        · exact absurd h1 hs.ne'
        · exact h1
      · rcases h'.2 with h1 | h1 | h1
        · exact absurd h1 hn.ne'
        · exact absurd h1 hs.ne'
        · exact h1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_segment.norm.inv₀ fun p =>
      (norm_segment_pos p.1.2.1 p.1.2.2 p.2).ne').smul continuous_segment

theorem segment_one (x : ↥(greatCircleᶜ)) : segment 1 x = x.1.1 := by
  ext i
  fin_cases i <;> simp [segment, stretch]

theorem segment_zero (x : ↥(greatCircleᶜ)) : segment 0 x = (ofCircle (toCircle x)).1.1 := by
  show segment 0 x = !₂[0, 0, ((toCircle x : Circle) : ℂ).re, ((toCircle x : Circle) : ℂ).im]
  have h : ((toCircle x : Circle) : ℂ) =
      ((radius x)⁻¹ : ℝ) * (⟨x.1.1 2, x.1.1 3⟩ : ℂ) := rfl
  have hre : ((toCircle x : Circle) : ℂ).re = (radius x)⁻¹ * x.1.1 2 := by
    rw [h, Complex.re_ofReal_mul]
  have him : ((toCircle x : Circle) : ℂ).im = (radius x)⁻¹ * x.1.1 3 := by
    rw [h, Complex.im_ofReal_mul]
  rw [hre, him]
  ext i
  fin_cases i <;> simp [segment, stretch, div_eq_inv_mul]

theorem deformation_zero (x : ↥(greatCircleᶜ)) :
    deformation (⟨0, by simp⟩, x) = ofCircle (toCircle x) := by
  apply Subtype.ext
  apply Subtype.ext
  show ‖segment 0 x‖⁻¹ • segment 0 x = (ofCircle (toCircle x)).1.1
  rw [segment_zero]
  have h : ‖((ofCircle (toCircle x)).1.1 : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (ofCircle (toCircle x)).1.2
  rw [h]
  simp

theorem deformation_one (x : ↥(greatCircleᶜ)) : deformation (⟨1, by simp⟩, x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  show ‖segment 1 x‖⁻¹ • segment 1 x = x.1.1
  rw [segment_one]
  have h : ‖(x.1.1 : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 x.1.2
  rw [h]
  simp

/-- The complement of the great circle `x 2 = x 3 = 0` in the 3-sphere is homotopy equivalent
to the unit circle of the complex plane. -/
noncomputable def greatCircleComplHomotopyEquiv :
    ContinuousMap.HomotopyEquiv ↥(greatCircleᶜ) Circle where
  toFun := toCircle
  invFun := ofCircle
  left_inv :=
    ⟨{ toContinuousMap := deformation
       map_zero_left := deformation_zero
       map_one_left := deformation_one }⟩
  right_inv := by
    have h : toCircle.comp ofCircle = ContinuousMap.id Circle :=
      ContinuousMap.ext toCircle_ofCircle
    rw [h]

/-- The fundamental group of the complement of a great circle in the 3-sphere is infinite
cyclic, at every base point. -/
noncomputable def fundamentalGroupGreatCircleCompl (x : ↥(greatCircleᶜ)) :
    FundamentalGroup ↥(greatCircleᶜ) x ≃* Multiplicative ℤ :=
  (FundamentalGroup.mulEquivOfHomotopyEquiv greatCircleComplHomotopyEquiv x).trans
    (Circle.fundamentalGroupEquiv _)

/-- The homomorphisms from the fundamental group of the complement of a great circle in the
3-sphere to a group `G` are as many as the elements of `G`. -/
theorem card_fundamentalGroup_greatCircleCompl_monoidHom (x : ↥(greatCircleᶜ)) (G : Type*)
    [Group G] : Nat.card (FundamentalGroup ↥(greatCircleᶜ) x →* G) = Nat.card G := by
  let e := fundamentalGroupGreatCircleCompl x
  let f : (FundamentalGroup ↥(greatCircleᶜ) x →* G) ≃ (Multiplicative ℤ →* G) :=
    { toFun := fun φ => φ.comp e.symm.toMonoidHom
      invFun := fun ψ => ψ.comp e.toMonoidHom
      left_inv := fun φ => by ext γ; simp
      right_inv := fun ψ => by ext; simp }
  exact Nat.card_congr (f.trans (zpowersHom G).symm)

end Sphere3
