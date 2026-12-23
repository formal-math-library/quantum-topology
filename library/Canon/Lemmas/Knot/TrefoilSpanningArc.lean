/-
The spanning arc of the Clifford annulus of the trefoil is not homotopic into the boundary torus.
-/
import Canon.Lemmas.Knot.TrefoilCliffordAnnulus
import Canon.Lemmas.Knot.TorusKnotMeridian
import Canon.Lemmas.FundamentalGroup.Commute
import Canon.Lemmas.Knot.TubeBoundary

/-!
# The spanning arc of the Clifford annulus of the trefoil

The Clifford annulus of the trefoil `T(2, 3)` is the part of the Clifford torus outside the open
tube of the knot (`Canon.Lemmas.Knot.TrefoilCliffordAnnulus`).  The arc
`s ↦ polar 2 3 (0, annulusPos s)` crosses it from one boundary circle to the other.  This file
proves that the arc is not homotopic, relative to its end points, to a path of the boundary torus
of the exterior: the annulus is boundary-incompressible.

The proof is a computation in the group `⟨x, y | x ^ 2 = y ^ 3⟩` of the trefoil.

* The spanning arc and an arc of the boundary torus, `Knot.TorusKnotTube.closingArc`, which runs
  halfway around the tube on the side of the Clifford torus where the second complex coordinate
  is the larger, form a loop of the first piece of the complement of the knot
  (`Canon.Lemmas.Knot.TorusKnotGroupModel`) along which the second coordinate turns once.  The
  isomorphism of `Knot.TorusKnotTube.exists_mulEquiv_presentedGroup_two_three` sends its class
  to the generator `x`.
* The same isomorphism sends the meridian of the tube to `x ^ i * y ^ j` with `j` prime to `3`
  (`Knot.TorusKnotTube.exists_mulEquiv_presentedGroup_pieces_meridian_two_three`).
* A path of the boundary torus closed by the same arc is a loop of the boundary torus, so its
  class commutes with the class of the meridian: the fundamental group of a torus is commutative
  (`Knot.Tube.homotopic_trans_comm_of_forall_mem_boundaryTorus`).
* In `⟨x, y | x ^ 2 = y ^ 3⟩` the generator `x` does not commute with `x ^ i * y ^ j` when `j` is
  prime to `3`, as the images in `SL₂(𝔽₃)` show
  (`Knot.TrefoilLongitude.not_commute_of_zero_zpow_mul_zpow`).

## Main results

* `Knot.TorusKnotTube.not_homotopic_of_forall_mem_boundaryTorus`: the spanning arc of the Clifford
  annulus of the trefoil is not homotopic relative to its end points to a path of the boundary
  torus.
-/

open scoped Manifold ContDiff
open Set Metric Real unitInterval

noncomputable section

namespace Knot.TrefoilLongitude

/-- The sixth power of the matrix `(0, -1; 1, 1)` of `SL₂(𝔽₃)` is the identity. -/
theorem genY_pow_six : genY ^ 6 = 1 := by decide +kernel

/-- The matrix `(0, -1; 1, 0)` of `SL₂(𝔽₃)` commutes with no power of the matrix `(0, -1; 1, 1)`
whose exponent is prime to `3`. -/
theorem genX_mul_genY_zpow_ne (j : ℤ) (hj : ¬ (3 : ℤ) ∣ j) :
    genX * genY ^ j ≠ genY ^ j * genX := by
  have h6 : genY ^ (6 : ℤ) = 1 := by
    rw [zpow_ofNat]
    exact genY_pow_six
  have hj' : genY ^ j = genY ^ (j % 6) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv j 6, zpow_add, zpow_mul, h6, one_zpow, mul_one]
  rw [hj']
  have hcases : j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 4 ∨ j % 6 = 5 := by omega
  rcases hcases with h | h | h | h
  · rw [h, zpow_ofNat]
    decide +kernel
  · rw [h, zpow_ofNat]
    decide +kernel
  · rw [h, zpow_ofNat]
    decide +kernel
  · rw [h, zpow_ofNat]
    decide +kernel

/-- In the group `⟨x, y | x ^ 2 = y ^ 3⟩` of the trefoil, the generator `x` does not commute with
`x ^ i * y ^ j` when `j` is prime to `3`: in `SL₂(𝔽₃)` the matrix `(0, -1; 1, 0)` does not commute
with such a power of `(0, -1; 1, 1)`. -/
theorem not_commute_of_zero_zpow_mul_zpow (i j : ℤ) (hj : ¬ (3 : ℤ) ∣ j) :
    ¬ Commute (PresentedGroup.of 0 : PresentedGroup {FreeGroup.zpowRelator 2 3})
      (PresentedGroup.of 0 ^ i * PresentedGroup.of 1 ^ j) := by
  intro hc
  have h1 : Commute (PresentedGroup.of 0 : PresentedGroup {FreeGroup.zpowRelator 2 3})
      (PresentedGroup.of 1 ^ j) := by
    have h2 : Commute (PresentedGroup.of 0 : PresentedGroup {FreeGroup.zpowRelator 2 3})
        ((PresentedGroup.of 0 ^ i)⁻¹ * (PresentedGroup.of 0 ^ i * PresentedGroup.of 1 ^ j)) :=
      ((Commute.refl _).zpow_right i).inv_right.mul_right hc
    rwa [inv_mul_cancel_left] at h2
  have h3 := congrArg toSL h1.eq
  rw [map_mul, map_mul, map_zpow, toSL_of_zero, toSL_of_one] at h3
  exact genX_mul_genY_zpow_ne j hj h3

end Knot.TrefoilLongitude

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  {n : ℕ} {L : Link (𝓡 3) M n}

/-- Two loops of a subspace `S` of a 3-manifold that stay on a boundary torus of a tube, itself
contained in `S`, commute up to homotopy in `S`: the fundamental group of the torus is
commutative. -/
theorem homotopic_trans_comm_of_forall_mem_boundaryTorus (T : Tube L) (i : Fin n) {S : Set M}
    (hS : T.boundaryTorus i ⊆ S) {w : ↥S} (a b : Path w w)
    (ha : ∀ t, ((a t : ↥S) : M) ∈ T.boundaryTorus i)
    (hb : ∀ t, ((b t : ↥S) : M) ∈ T.boundaryTorus i) :
    (a.trans b).Homotopic (b.trans a) := by
  obtain ⟨e⟩ := T.nonempty_homeomorph_boundaryTorus i
  have hw : w ∈ {z : ↥S | (z : M) ∈ T.boundaryTorus i} := by
    have h0 := ha 0
    rwa [a.source] at h0
  refine FundamentalGroup.homotopic_trans_comm_of_forall_mem hw ?_ a b ha hb
  let f : C(↥{z : ↥S | (z : M) ∈ T.boundaryTorus i}, Circle × Circle) :=
    ⟨fun z => e ⟨((z : ↥S) : M), z.2⟩, e.continuous.comp (Continuous.subtype_mk
      (continuous_subtype_val.comp continuous_subtype_val) _)⟩
  let g : C(Circle × Circle, ↥{z : ↥S | (z : M) ∈ T.boundaryTorus i}) :=
    ⟨fun c => ⟨⟨((e.symm c : ↥(T.boundaryTorus i)) : M), hS (e.symm c).2⟩, (e.symm c).2⟩,
      Continuous.subtype_mk (Continuous.subtype_mk
        (continuous_subtype_val.comp e.symm.continuous) _) _⟩
  refine FundamentalGroup.mul_comm_of_leftInverse f g (fun z => ?_)
    (FundamentalGroup.mul_comm_of_isTopologicalGroup _)
  apply Subtype.ext
  apply Subtype.ext
  show ((e.symm (e ⟨((z : ↥S) : M), z.2⟩) : ↥(T.boundaryTorus i)) : M) = _
  rw [e.symm_apply_apply]

end Knot.Tube

namespace Knot.TorusKnotTube

open TorusComplement TrefoilLongitude

/-- The disc coordinate on the boundary of the untwisted tube: `ε e^{ia} / √2`. -/
theorem bend_zero_exp (p q : ℤ) (t a : ℝ) :
    bend p q 0 (t, Complex.exp (a * Complex.I)) =
      ((eps p q / √2 : ℝ) : ℂ) * Complex.exp (a * Complex.I) := by
  have hρ : SphereTube.rho (t, Complex.exp (a * Complex.I)) = √2 := by
    unfold SphereTube.rho
    rw [Complex.norm_exp_ofReal_mul_I]
    norm_num
  unfold bend SphereTube.twist
  rw [hρ]
  simp

/-- The boundary torus of a tube of a torus knot does not depend on the twist: the points of the
boundary of the untwisted tube lie on the boundary torus of every tube. -/
theorem tube_zero_mem_boundaryTorus (p q : ℤ) (h : Int.gcd p q = 1) (k : ℤ) (t : ℝ) {w : ℂ}
    (hw : ‖w‖ = 1) : tube p q h 0 0 (t, w) ∈ (tube p q h k).boundaryTorus 0 := by
  have e : tube p q h 0 0 (t, w) =
      tube p q h k 0 (t, Complex.exp (((-(k * t) : ℝ) : ℂ) * Complex.I) * w) := by
    have h0 : (k : ℂ) * t * Complex.I + ((-(k * t) : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast
      ring
    apply Subtype.ext
    rw [coe_tube, coe_tube, tubeFun_eq_tubeFun_zero p q k, ← mul_assoc, ← Complex.exp_add, h0,
      Complex.exp_zero, one_mul]
  rw [e]
  refine (tube p q h k).apply_mem_boundaryTorus_iff.2 ⟨rfl, ?_⟩
  rw [norm_mul, hw, mul_one, Complex.norm_exp_ofReal_mul_I]

/-- The angle of the second complex coordinate along the arc `Knot.TorusKnotTube.closingArc`. -/
def closingAngle (s : ℝ) : ℝ :=
  2 * π + 2 * (-(10 * π / 13) * (1 - s)) + 3 * (eps 2 3 / √2 * cos (π * (1 + s)))

/-- The arc of the boundary torus of the trefoil that closes the spanning arc of the Clifford
annulus: `s ↦ T (-(10π/13) (1 - s), e^{iπ(1 + s)})` for the untwisted tube `T`.  It runs from the
end of the spanning arc to its origin, on the side of the Clifford torus where the second
coordinate is the larger. -/
def closingArc (h : Int.gcd 2 3 = 1) (s : ℝ) : ↥(Set.range (torusKnot 2 3 h 0))ᶜ :=
  ⟨tube 2 3 h 0 0 (-(10 * π / 13) * (1 - s), Complex.exp (((π * (1 + s) : ℝ) : ℂ) * Complex.I)),
    tube_notMem_range 2 3 h 0 _ (Complex.exp_ne_zero _)⟩

/-- The point of `ℝ⁴` underlying a point of the closing arc. -/
theorem coe_closingArc (h : Int.gcd 2 3 = 1) (s : ℝ) :
    (((closingArc h s : ↥(Set.range (torusKnot 2 3 h 0))ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 2 3 0 (-(10 * π / 13) * (1 - s),
        Complex.exp (((π * (1 + s) : ℝ) : ℂ) * Complex.I)) := rfl

/-- The closing arc is continuous. -/
theorem continuous_closingArc (h : Int.gcd 2 3 = 1) : Continuous (closingArc h) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  exact (contDiff_tubeFun 2 3 0).continuous.comp (by fun_prop)

/-- The closing arc lies on the boundary torus of every tube of the trefoil. -/
theorem closingArc_mem_boundaryTorus (h : Int.gcd 2 3 = 1) (k : ℤ) (s : ℝ) :
    ((closingArc h s : ↥(Set.range (torusKnot 2 3 h 0))ᶜ) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ (tube 2 3 h k).boundaryTorus 0 :=
  tube_zero_mem_boundaryTorus 2 3 h k _ (Complex.norm_exp_ofReal_mul_I _)

/-- The closing arc starts at the end of the spanning arc of the Clifford annulus. -/
theorem coe_closingArc_zero (h : Int.gcd 2 3 = 1) :
    (((closingArc h 0 : ↥(Set.range (torusKnot 2 3 h 0))ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      polar 2 3 (0, ((annulusPos 1 : ℝ) : ℂ)) := by
  rw [coe_closingArc, tubeFun_eq_polar, bend_zero_exp]
  unfold polar
  have hre : (((eps 2 3 / √2 : ℝ) : ℂ) *
      Complex.exp (((π * (1 + 0) : ℝ) : ℂ) * Complex.I)).re = -(eps 2 3 / √2) := by
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    simp
  have him : (((eps 2 3 / √2 : ℝ) : ℂ) *
      Complex.exp (((π * (1 + 0) : ℝ) : ℂ) * Complex.I)).im = 0 := by
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    simp
  simp only [hre, him, Complex.ofReal_re, Complex.ofReal_im, annulusPos_one]
  rw [torusPoint.eq_iff]
  exact ⟨Or.inr ⟨-1, by push_cast; ring⟩, Or.inr ⟨-1, by push_cast; ring⟩⟩

/-- The closing arc ends at the base point `T (0, 1)` of the tubes. -/
theorem coe_closingArc_one (h : Int.gcd 2 3 = 1) :
    (((closingArc h 1 : ↥(Set.range (torusKnot 2 3 h 0))ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 2 3 0 (0, 1) := by
  rw [coe_closingArc]
  have h1 : Complex.exp (((π * (1 + 1) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [show (((π * (1 + 1) : ℝ) : ℂ) * Complex.I) = 2 * π * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I]
  rw [h1]
  simp

/-- The closing arc lies in the first piece of the complement of the trefoil. -/
theorem closingArc_mem_pieceU (h : Int.gcd 2 3 = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    complexCoordinates (((closingArc h s : ↥(Set.range (torusKnot 2 3 h 0))ᶜ) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) ∈ pieceU 2 3 := by
  rw [coe_closingArc]
  refine complexCoordinates_tubeFun_mem_pieceU (Or.inl two_ne_zero) 0 (Complex.exp_ne_zero _) ?_
  rw [bend_zero_exp, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  refine mul_nonpos_of_nonneg_of_nonpos eps_div_sqrt_two_pos.le ?_
  rw [← Real.sin_sub_two_pi]
  exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos, hs.2])
    (by nlinarith [Real.pi_pos, hs.1])

/-- The direction of the second complex coordinate along the closing arc. -/
theorem dir_closingArc (h : Int.gcd 2 3 = 1) (s : ℝ) :
    dir (complexCoordinates (((closingArc h s : ↥(Set.range (torusKnot 2 3 h 0))ᶜ) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))).2 =
      (Circle.exp (closingAngle s) : ℂ) := by
  rw [coe_closingArc, complexCoordinates_tubeFun, dir_pt_snd (sin_angle_pos 2 3 0 _),
    bend_zero_exp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  refine congrArg (fun z : Circle => (z : ℂ)) (Circle.exp_eq_exp.2 ⟨-1, ?_⟩)
  unfold closingAngle
  push_cast
  ring

/-- The points `polar 2 3 (0, c)` of the Clifford torus between two neighbouring strands of the
trefoil lie in the first piece of the complement, with second complex coordinate of angle `3c`. -/
theorem polar_ofReal_mem_pieceU {c : ℝ} (hc : 0 < c) (hc' : c < 2 * π / 13) :
    complexCoordinates (polar 2 3 (0, (c : ℂ))) ∈ pieceU 2 3 ∧
      dir (complexCoordinates (polar 2 3 (0, (c : ℂ)))).2 = (Circle.exp (3 * c) : ℂ) := by
  have e : complexCoordinates (polar 2 3 (0, (c : ℂ))) =
      pt (cos (π / 4)) (sin (π / 4)) (-(2 * c)) (3 * c) := by
    unfold polar
    rw [complexCoordinates_torusPoint]
    simp only [Complex.ofReal_im, Complex.ofReal_re, sub_zero, mul_zero, zero_sub, zero_add,
      Int.cast_ofNat]
  have h1 : 0 < cos (π / 4) := by
    rw [Real.cos_pi_div_four]
    positivity
  have h2 : 0 < sin (π / 4) := by
    rw [Real.sin_pi_div_four]
    positivity
  rw [e]
  refine ⟨(pt_mem_inter h1 h2 (Real.cos_sq_add_sin_sq _) ?_).1, dir_pt_snd h2 _ _ _⟩
  intro heq
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 heq
  push_cast at hm
  have h3 : (0 : ℝ) < -m := by nlinarith [Real.pi_pos]
  have h4 : (-m : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have h5 : (0 : ℤ) < -m := by exact_mod_cast h3
  have h6 : -m < (1 : ℤ) := by exact_mod_cast h4
  omega

/-- **The spanning arc of the Clifford annulus of the trefoil is essential.**  In the exterior of
the trefoil `T(2, 3)`, the arc `κ s = polar 2 3 (0, annulusPos s)`, which crosses the Clifford
annulus from one boundary circle to the other, is not homotopic relative to its end points to
any path `β` of the boundary torus.

Closing both paths by an arc of the boundary torus gives two loops of the complement of the knot.
The first is a loop of the first piece of the complement along which the second coordinate turns
once, so it is the generator `x` of the group `⟨x, y | x ^ 2 = y ^ 3⟩` of the trefoil; the second
lies on the boundary torus, so it commutes with the meridian `x ^ i * y ^ j`, `j` prime to `3`.
But `x` does not commute with such an element. -/
theorem not_homotopic_of_forall_mem_boundaryTorus (h : Int.gcd 2 3 = 1)
    {x y : ↥(tube 2 3 h (-(2 * 3))).exterior} (κ β : Path x y)
    (hκ : ∀ s : I, (((κ s : ↥(tube 2 3 h (-(2 * 3))).exterior) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      polar 2 3 (0, ((annulusPos s : ℝ) : ℂ)))
    (hβ : ∀ s : I, ((β s : ↥(tube 2 3 h (-(2 * 3))).exterior) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ (tube 2 3 h (-(2 * 3))).boundaryTorus 0) :
    ¬ κ.Homotopic β := by
  intro hκβ
  -- the inclusion of the exterior into the complement of the knot
  let ι : C(↥(tube 2 3 h (-(2 * 3))).exterior, ↥(Set.range (torusKnot 2 3 h 0))ᶜ) :=
    ⟨Set.inclusion (exterior_subset_compl_range 2 3 h _), continuous_inclusion _⟩
  have hx : (((ι x : ↥(Set.range (torusKnot 2 3 h 0))ᶜ) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 2 3 0 (0, 1) := by
    have h0 := hκ 0
    rw [κ.source] at h0
    show ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) = _
    rw [h0, tubeFun_eq_polar, bend_zero_one, Icc.coe_zero, annulusPos_zero]
  have hy : (((ι y : ↥(Set.range (torusKnot 2 3 h 0))ᶜ) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      polar 2 3 (0, ((annulusPos 1 : ℝ) : ℂ)) := by
    have h1 := hκ 1
    rw [κ.target] at h1
    exact h1
  -- the arc of the boundary torus that closes the two paths
  let δ : Path (ι y) (ι x) :=
    { toFun := fun s => closingArc h s
      continuous_toFun := (continuous_closingArc h).comp continuous_subtype_val
      source' := Subtype.ext (Subtype.ext ((coe_closingArc_zero h).trans hy.symm))
      target' := Subtype.ext (Subtype.ext ((coe_closingArc_one h).trans hx.symm)) }
  -- the meridian
  let μ : Path (ι x) (ι x) :=
    { toFun := fun s => ⟨tube 2 3 h 0 0 (0, Complex.exp (2 * π * s * Complex.I)),
        tube_notMem_range 2 3 h 0 _ (Complex.exp_ne_zero _)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact (contDiff_tubeFun 2 3 0).continuous.comp (by fun_prop)
      source' := by
        apply Subtype.ext
        apply Subtype.ext
        rw [hx]
        show tubeFun 2 3 0 (0, Complex.exp (2 * π * ((0 : I) : ℝ) * Complex.I)) = _
        simp
      target' := by
        apply Subtype.ext
        apply Subtype.ext
        rw [hx]
        show tubeFun 2 3 0 (0, Complex.exp (2 * π * ((1 : I) : ℝ) * Complex.I)) = _
        simp }
  obtain ⟨Θ, hU, -, i, j, -, hj, hΘμ⟩ :=
    exists_mulEquiv_presentedGroup_pieces_meridian_two_three h hx μ (fun s => rfl)
  -- the first loop: the spanning arc closed by the arc of the torus
  have hω : Θ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((κ.map ι.continuous).trans δ))) = PresentedGroup.of 0 := by
    have hjoin : closingAngle ((0 : I) : ℝ) = 3 * annulusPos ((1 : I) : ℝ) := by
      rw [Icc.coe_zero, Icc.coe_one, annulusPos_one]
      unfold closingAngle
      simp only [add_zero, mul_one, Real.cos_pi]
      ring
    let P₁ : Path (3 * annulusPos ((0 : I) : ℝ)) (3 * annulusPos ((1 : I) : ℝ)) :=
      { toFun := fun s => 3 * annulusPos s
        continuous_toFun := continuous_const.mul
          (continuous_annulusPos.comp continuous_subtype_val)
        source' := rfl
        target' := rfl }
    let P₂ : Path (3 * annulusPos ((1 : I) : ℝ)) (closingAngle ((1 : I) : ℝ)) :=
      { toFun := fun s => closingAngle s
        continuous_toFun := by
          unfold closingAngle
          fun_prop
        source' := hjoin
        target' := rfl }
    have key := hU ((κ.map ι.continuous).trans δ) ⟨P₁.trans P₂, (P₁.trans P₂).continuous⟩ 1
      (fun s => ?_) (fun s => ?_) ?_
    · rw [key, zpow_one]
    · rw [Path.trans_apply]
      split_ifs with hs
      · show complexCoordinates (((κ _ : ↥(tube 2 3 h (-(2 * 3))).exterior) :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) ∈ pieceU 2 3
        rw [hκ]
        exact (polar_ofReal_mem_pieceU (annulusPos_pos (Subtype.coe_prop _))
          (annulusPos_lt (Subtype.coe_prop _))).1
      · exact closingArc_mem_pieceU h (Subtype.coe_prop _)
    · show dir (complexCoordinates ((((κ.map ι.continuous).trans δ) s :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))).2 =
        ((Circle.exp ((P₁.trans P₂) s) : Circle) : ℂ)
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs with hs
      · show dir (complexCoordinates (((κ _ : ↥(tube 2 3 h (-(2 * 3))).exterior) :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))).2 = _
        rw [hκ]
        exact (polar_ofReal_mem_pieceU (annulusPos_pos (Subtype.coe_prop _))
          (annulusPos_lt (Subtype.coe_prop _))).2
      · exact dir_closingArc h _
    · show (P₁.trans P₂) 1 = (P₁.trans P₂) 0 + ((1 : ℤ) : ℝ) * (2 * π)
      rw [Path.target, Path.source, Icc.coe_zero, Icc.coe_one, annulusPos_zero]
      unfold closingAngle
      have hc : cos (π * (1 + 1)) = 1 := by
        rw [show π * (1 + 1) = 2 * π by ring, Real.cos_two_pi]
      rw [hc]
      push_cast
      ring
  -- the second loop lies on the boundary torus, as does the meridian
  have hS : (tube 2 3 h (-(2 * 3))).boundaryTorus 0 ⊆ (Set.range (torusKnot 2 3 h 0))ᶜ :=
    ((tube 2 3 h (-(2 * 3))).boundaryTorus_subset_exterior 0).trans
      (exterior_subset_compl_range 2 3 h _)
  have hcomm := (tube 2 3 h (-(2 * 3))).homotopic_trans_comm_of_forall_mem_boundaryTorus 0 hS
    ((β.map ι.continuous).trans δ) μ (fun s => ?_)
    (fun s => tube_zero_mem_boundaryTorus 2 3 h _ _ (by
      rw [show (2 * π * (s : ℝ) * Complex.I : ℂ) = ((2 * π * s : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _))
  swap
  · rw [Path.trans_apply]
    split_ifs with hs
    · exact hβ _
    · exact closingArc_mem_boundaryTorus h _ _
  -- the two loops are homotopic
  have hhom : ((κ.map ι.continuous).trans δ).Homotopic ((β.map ι.continuous).trans δ) :=
    Path.Homotopic.hcomp (hκβ.map ι) (Path.Homotopic.refl δ)
  have hβ' : Θ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((β.map ι.continuous).trans δ))) = PresentedGroup.of 0 := by
    rw [← hω]
    exact congrArg (fun c => Θ (FundamentalGroup.fromPath c)) (Quotient.sound hhom.symm)
  have hmul : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((β.map ι.continuous).trans δ)) * FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((β.map ι.continuous).trans δ)) :=
    congrArg FundamentalGroup.fromPath (Quotient.sound hcomm.symm)
  have hΘ := congrArg Θ hmul
  rw [map_mul, map_mul, hβ', hΘμ] at hΘ
  exact not_commute_of_zero_zpow_mul_zpow i j hj hΘ

end Knot.TorusKnotTube
