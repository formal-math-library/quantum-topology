/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.CG.Seam.Copies
import Canon.Lemmas.TopologicalTheories.Rho.Bounding.Cocycle
import Canon.Lemmas.FurtherTheory.RhoInvariant.ProductSignature
import Canon.Lemmas.FundamentalGroup.PantsCircle
import Canon.Lemmas.FundamentalGroup.SheetPair
import Canon.Lemmas.Manifold.SublevelOfLevelSet
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# The boundary of a four-dimensional handlebody

Let `P` be the closed disc of radius `3` in the plane without the open discs of radius `1/2` about
`1` and `-1`, and `q` the polynomial that is positive inside `P` and zero on its boundary.  The
points `(u, v)` of `ℂ²` with `u ∈ P` and `‖v‖² ≤ q(u)` form a compact smooth domain `V`, a
handlebody with two handles of index one.  Its boundary is a closed 3-manifold, a connected sum of
two copies of `S¹ × S²`.

The rays from the two holes to the outer circle give two disjoint sheets in `V`.  Counting crossings
with two elements `g`, `h` of a group `Γ` gives a homomorphism from the fundamental group of `V` to
`Γ`, and two loops in the boundary, about the two holes, have the values `g` and `h`.  As `V`
deforms into its boundary, its signatures are zero, and so is the rho invariant of the boundary.

## Main results

* `FurtherTheory.RhoInvariant.exists_isRhoInvariant_range_eq_closure`: for any two elements of a
  PTFA group, a 3-manifold with a homomorphism onto the subgroup that they generate and with rho
  invariant zero.
-/

open Set Topology Module
open AlgebraicTopology TopManifold TopManifold.IsEquivariantL2Signature
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.RhoInvariant

namespace Handlebody

/-- The polynomial `q` that is not negative exactly on the disc with two holes. -/
def thickness (u : ℂ) : ℝ := (9 - ‖u‖ ^ 2) * (‖u - 1‖ ^ 2 - 1 / 4) * (‖u + 1‖ ^ 2 - 1 / 4)

/-- The square of the distance from `1`. -/
theorem sq_norm_sub_one (u : ℂ) : ‖u - 1‖ ^ 2 = ‖u‖ ^ 2 - 2 * u.re + 1 := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- The square of the distance from `-1`. -/
theorem sq_norm_add_one (u : ℂ) : ‖u + 1‖ ^ 2 = ‖u‖ ^ 2 + 2 * u.re + 1 := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- The real part is at most the norm, in squares. -/
theorem sq_re_le (u : ℂ) : u.re ^ 2 ≤ ‖u‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg u.im]

/-- The disc with two holes. -/
theorem thickness_nonneg_iff {u : ℂ} :
    0 ≤ thickness u ↔ ‖u‖ ≤ 3 ∧ 1 / 2 ≤ ‖u - 1‖ ∧ 1 / 2 ≤ ‖u + 1‖ := by
  have h := sq_re_le u
  rw [← sq_le_sq₀ (norm_nonneg u) (by norm_num), ← sq_le_sq₀ (by norm_num) (norm_nonneg (u - 1)),
    ← sq_le_sq₀ (by norm_num) (norm_nonneg (u + 1)), thickness, sq_norm_sub_one, sq_norm_add_one]
  generalize ‖u‖ ^ 2 = s at h ⊢
  generalize u.re = x at h ⊢
  refine ⟨fun h0 => ?_, fun ⟨h1, h2, h3⟩ => by
    apply mul_nonneg (mul_nonneg _ _) <;> linarith⟩
  by_contra hc
  rw [not_and_or, not_and_or, not_le, not_le, not_le] at hc
  refine h0.not_gt ?_
  rcases hc with hc | hc | hc
  · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by nlinarith)) (by nlinarith)
  · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by nlinarith) (by linarith)) (by nlinarith)
  · exact mul_neg_of_pos_of_neg (mul_pos (by nlinarith) (by nlinarith)) (by linarith)

/-- The polynomial `q` is continuous. -/
theorem continuous_thickness : Continuous thickness := by
  unfold thickness
  fun_prop

/-- The disc with two holes is path connected. -/
theorem isPathConnected_thickness : IsPathConnected {u : ℂ | 0 ≤ thickness u} := by
  rw [show {u : ℂ | 0 ≤ thickness u} = {u | ‖u‖ ≤ 3 ∧ 1 / 2 ≤ ‖u - 1‖ ∧ 1 / 2 ≤ ‖u + 1‖} from
    ext fun u => thickness_nonneg_iff]
  exact isPathConnected_iff_pathConnectedSpace.2 PantsCircle.pathConnectedSpace_pants

/-- The function `q(u) - ‖v‖²`. -/
def height (p : ℂ × ℂ) : ℝ := thickness p.1 - ‖p.2‖ ^ 2

/-- The function is smooth. -/
theorem contDiff_height : ContDiff ℝ ∞ height := by
  unfold height thickness
  exact (((contDiff_const.sub (contDiff_fst.norm_sq ℝ)).mul
    (((contDiff_fst.sub contDiff_const).norm_sq ℝ).sub contDiff_const)).mul
    (((contDiff_fst.add contDiff_const).norm_sq ℝ).sub contDiff_const)).sub
    (contDiff_snd.norm_sq ℝ)

/-- Zero is a regular value of the function. -/
theorem exists_fderiv_height_ne_zero {p : ℂ × ℂ} (h : height p = 0) :
    ∃ w, fderiv ℝ height p w ≠ 0 := by
  have ha := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).norm_sq.const_sub 9
  have hb := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub_const 1).norm_sq.sub_const (1 / 4)
  have hc := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add_const 1).norm_sq.sub_const (1 / 4)
  have e := (((ha.mul hb).mul hc).sub (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).norm_sq).fderiv
  change fderiv ℝ height p = _ at e
  have key : ∀ w, fderiv ℝ height p w =
      (9 - ‖p.1‖ ^ 2) * (‖p.1 - 1‖ ^ 2 - 1 / 4) * (2 * inner ℝ (p.1 + 1) w.1) +
        (‖p.1 + 1‖ ^ 2 - 1 / 4) * ((9 - ‖p.1‖ ^ 2) * (2 * inner ℝ (p.1 - 1) w.1) -
          (‖p.1 - 1‖ ^ 2 - 1 / 4) * (2 * inner ℝ p.1 w.1)) - 2 * inner ℝ p.2 w.2 := fun w => by
    rw [e]
    simp only [sub_apply, add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul,
      nsmul_eq_mul, Pi.mul_apply]
    push_cast
    ring
  simp only [key]
  by_cases hv : p.2 = 0
  · have hx := sq_re_le p.1
    have h0 : thickness p.1 = 0 := by simpa [height, hv] using h
    rw [thickness, mul_eq_zero, mul_eq_zero, or_assoc] at h0
    rcases h0 with h0 | h0 | h0
    · refine ⟨(p.1, 0), ?_⟩
      simp only [inner_zero_right, real_inner_self_eq_norm_sq, h0]
      rw [sq_norm_sub_one, sq_norm_add_one]
      generalize ‖p.1‖ ^ 2 = s at hx h0 ⊢
      generalize p.1.re = x at hx ⊢
      have h1 : 0 < s - 2 * x + 1 - 1 / 4 := by nlinarith
      have h2 : 0 < s + 2 * x + 1 - 1 / 4 := by nlinarith
      have h3 : 0 < s := by linarith
      have := mul_pos h2 (mul_pos h1 h3)
      nlinarith
    · refine ⟨(p.1 - 1, 0), ?_⟩
      simp only [inner_zero_right, real_inner_self_eq_norm_sq, h0]
      rw [sq_norm_sub_one] at h0 ⊢
      rw [sq_norm_add_one]
      generalize ‖p.1‖ ^ 2 = s at hx h0 ⊢
      generalize p.1.re = x at hx h0 ⊢
      have h1 : 0 < s + 2 * x + 1 - 1 / 4 := by nlinarith
      have h2 : 0 < 9 - s := by nlinarith
      rw [show s - 2 * x + 1 = 1 / 4 by linarith]
      have := mul_pos h1 h2
      nlinarith
    · refine ⟨(p.1 + 1, 0), ?_⟩
      simp only [inner_zero_right, real_inner_self_eq_norm_sq, h0]
      rw [sq_norm_add_one] at h0 ⊢
      rw [sq_norm_sub_one]
      generalize ‖p.1‖ ^ 2 = s at hx h0 ⊢
      generalize p.1.re = x at hx h0 ⊢
      have h1 : 0 < s - 2 * x + 1 - 1 / 4 := by nlinarith
      have h2 : 0 < 9 - s := by nlinarith
      rw [show s + 2 * x + 1 = 1 / 4 by linarith]
      have := mul_pos h1 h2
      nlinarith
  · refine ⟨(0, p.2), ?_⟩
    simp [hv]

end Handlebody

open Handlebody

/-- The four-dimensional handlebody over the disc with two holes. -/
def handlebody : Set (ℂ × ℂ) := {p | 0 ≤ height p}

/-- The boundary of the handlebody. -/
def handlebodyRim : Set (ℂ × ℂ) := {p | height p = 0}

namespace Handlebody

/-- The map from the product of the disc with two holes and a disc onto the handlebody. -/
def scale (p : ℂ × ℂ) : ℂ × ℂ := (p.1, √(thickness p.1) * p.2)

/-- The map is continuous. -/
theorem continuous_scale : Continuous scale := by
  have := continuous_thickness
  unfold scale
  fun_prop

/-- The values of the function on the images of the points of the product. -/
theorem height_scale {p : ℂ × ℂ} (h : 0 ≤ thickness p.1) :
    height (scale p) = thickness p.1 * (1 - ‖p.2‖ ^ 2) := by
  rw [height, scale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt h]
  ring

/-- Every point of the handlebody comes from the product, and every point of its boundary from the
boundary circle of the disc. -/
theorem exists_scale_eq {p : ℂ × ℂ} (h : 0 ≤ height p) : 0 ≤ thickness p.1 ∧
    ∃ w : ℂ, scale (p.1, w) = p ∧ ‖w‖ ≤ 1 ∧ (height p = 0 → ‖w‖ = 1) := by
  have h0 : 0 ≤ thickness p.1 := (sq_nonneg _).trans (sub_nonneg.1 h)
  refine ⟨h0, ?_⟩
  rcases h0.eq_or_lt with e | hpos
  · have hv : ‖p.2‖ ^ 2 ≤ 0 := (sub_nonneg.1 h).trans_eq e.symm
    exact ⟨1, Prod.ext rfl (by simp [scale, ← e, show p.2 = 0 by simpa using hv]), by simp, by simp⟩
  · have hr : (√(thickness p.1) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hpos).ne'
    have e : scale (p.1, p.2 / √(thickness p.1)) = p := Prod.ext rfl (mul_div_cancel₀ _ hr)
    have e' := height_scale (p := (p.1, p.2 / √(thickness p.1))) h0
    rw [e] at e'
    refine ⟨_, e, ?_, fun h1 => ?_⟩
    · have : 0 ≤ 1 - ‖p.2 / √(thickness p.1)‖ ^ 2 := nonneg_of_mul_nonneg_right (e' ▸ h) hpos
      exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith)
    · have : 1 - ‖p.2 / √(thickness p.1)‖ ^ 2 = 0 :=
        (mul_eq_zero.1 (e'.symm.trans h1)).resolve_left hpos.ne'
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)

/-- The handlebody is path connected. -/
theorem isPathConnected_handlebody : IsPathConnected handlebody := by
  convert (isPathConnected_thickness.prod ((convex_closedBall (0 : ℂ) 1).isPathConnected
    (by simp))).image continuous_scale using 1
  ext p
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨h0, w, hw, hw1, -⟩ := exists_scale_eq h
    exact ⟨(p.1, w), ⟨h0, mem_closedBall_zero_iff.2 hw1⟩, hw⟩
  · rintro ⟨q, ⟨h0, h1⟩, rfl⟩
    have : ‖q.2‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).2 (mem_closedBall_zero_iff.1 h1)
    exact (mul_nonneg h0 (by linarith)).trans_eq (height_scale h0).symm

/-- Its boundary is path connected. -/
theorem isPathConnected_handlebodyRim : IsPathConnected handlebodyRim := by
  convert (isPathConnected_thickness.prod (isPathConnected_sphere (by simp) (0 : ℂ)
    zero_le_one)).image continuous_scale using 1
  ext p
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨h0, w, hw, -, hw1⟩ := exists_scale_eq (p := p) (le_of_eq (Eq.symm h))
    exact ⟨(p.1, w), ⟨h0, mem_sphere_zero_iff_norm.2 (hw1 h)⟩, hw⟩
  · rintro ⟨q, ⟨h0, h1⟩, rfl⟩
    exact (height_scale h0).trans (by rw [mem_sphere_zero_iff_norm.1 h1]; ring)

/-- The handlebody is compact. -/
theorem isCompact_handlebody : IsCompact handlebody := by
  have hc : IsCompact ({u | 0 ≤ thickness u} ×ˢ Metric.closedBall (0 : ℂ) 1) :=
    ((isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset
      (isClosed_le continuous_const continuous_thickness) fun u hu =>
        mem_closedBall_zero_iff.2 (thickness_nonneg_iff.1 hu).1).prod (isCompact_closedBall _ _)
  refine (hc.image continuous_scale).of_isClosed_subset
    (isClosed_le continuous_const contDiff_height.continuous) fun p h => ?_
  obtain ⟨h0, w, hw, hw1, -⟩ := exists_scale_eq h
  exact ⟨(p.1, w), ⟨h0, mem_closedBall_zero_iff.2 hw1⟩, hw⟩

/-- The deformation of the handlebody into its boundary, which pushes every disc to the boundary
point with positive coordinate. -/
def pushToRim : C(ℝ × handlebody, handlebody) where
  toFun p := ⟨(p.2.1.1, (1 - (projIcc 0 1 zero_le_one p.1 : ℝ)) • p.2.1.2 +
      (projIcc 0 1 zero_le_one p.1 : ℝ) • (√(thickness p.2.1.1) : ℂ)), by
    obtain ⟨t, ht⟩ := projIcc (0 : ℝ) 1 zero_le_one p.1
    have h1 : ‖p.2.1.2‖ ≤ √(thickness p.2.1.1) :=
      Real.le_sqrt_of_sq_le (sub_nonneg.1 (show 0 ≤ height p.2.1 from p.2.2))
    refine sub_nonneg.2 ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 ?_ |>.trans_eq
      (Real.sq_sqrt (exists_scale_eq p.2.2).1))
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 ht.2),
      Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht.2)]⟩
  continuous_toFun := by
    have := continuous_thickness
    exact Continuous.subtype_mk (by fun_prop) _

/-- The deformation ends in the boundary. -/
theorem height_pushToRim (p : handlebody) : height (pushToRim (1, p)) = 0 := by
  simp [height, pushToRim, Real.sq_sqrt (exists_scale_eq p.2).1]

/-- The first coordinate avoids the centres of the holes. -/
theorem fst_ne (p : handlebody) : p.1.1 - 1 ≠ 0 ∧ -1 - p.1.1 ≠ 0 := by
  obtain ⟨-, h1, h2⟩ := thickness_nonneg_iff.1 (exists_scale_eq p.2).1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, norm_zero] at h1
    norm_num at h1
  · rw [← norm_neg, neg_add', sub_eq_add_neg, add_comm, ← sub_eq_add_neg, h, norm_zero] at h2
    norm_num at h2

/-- The direction of the first coordinate from the right hole: it is `1` over the ray that runs from
there to the outer circle. -/
def rightSheet : C(handlebody, Circle) :=
  Circle.unitDirection ⟨fun p => p.1.1 - 1, by fun_prop⟩ fun p => (fst_ne p).1

/-- The opposite of the direction of the first coordinate from the left hole. -/
def leftSheet : C(handlebody, Circle) :=
  Circle.unitDirection ⟨fun p => -1 - p.1.1, by fun_prop⟩ fun p => (fst_ne p).2

/-- A number with direction `1` is positive. -/
theorem re_pos_of_unitDirection_eq_one {X : Type} [TopologicalSpace X] {f : C(X, ℂ)}
    (hf : ∀ x, f x ≠ 0) {x : X} (h : Circle.unitDirection f hf x = 1) : 0 < (f x).re := by
  have h' : f x / ‖f x‖ = 1 := congrArg (fun z : Circle => (z : ℂ)) h
  rw [div_eq_one_iff_eq (by simpa using hf x)] at h'
  rw [h', Complex.ofReal_re]
  exact norm_pos_iff.2 (hf x)

/-- The two sheets are disjoint. -/
theorem sheet_ne_one (p : handlebody) : rightSheet p ≠ 1 ∨ leftSheet p ≠ 1 := by
  by_contra h
  simp only [not_or, not_not] at h
  have h1 := re_pos_of_unitDirection_eq_one _ h.1
  have h2 := re_pos_of_unitDirection_eq_one _ h.2
  simp at h1 h2
  linarith

/-- The curve in the boundary over a curve in the disc with two holes. -/
def rimCurve (c : C(ℝ, ℂ)) (hc : ∀ s, 0 ≤ thickness (c s)) : C(ℝ, handlebodyRim) where
  toFun s := ⟨scale (c s, 1), by
    show height (scale (c s, 1)) = 0
    rw [height_scale (p := (c s, 1)) (hc s), norm_one, one_pow, sub_self, mul_zero]⟩
  continuous_toFun :=
    Continuous.subtype_mk (continuous_scale.comp (c.continuous.prodMk continuous_const)) _

/-- A closed curve in the boundary gives an element of its fundamental group with the value that the
crossings of the curve have. -/
theorem exists_loop_of_arc {G : Type} [Group G] {Ψ : ∀ p q : handlebody, Path p q → G}
    (j : C(handlebodyRim, handlebody)) {x : handlebodyRim}
    {ψ : FundamentalGroup handlebody (j x) →* G}
    (hψ : ∀ l : Path (j x) (j x),
      ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = (Ψ _ _ l)⁻¹)
    (e : C(ℝ, handlebodyRim)) (h0 : e 0 = x) (h1 : e (2 * Real.pi) = x) :
    ∃ l, ψ (FundamentalGroup.map j x l) =
      (Ψ _ _ (FundamentalGroup.arcPath (j.comp e) 0 (2 * Real.pi)))⁻¹ := by
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((FundamentalGroup.arcPath e 0 (2 * Real.pi)).cast h0.symm h1.symm)), ?_⟩
  exact (hψ (((FundamentalGroup.arcPath e 0 (2 * Real.pi)).cast h0.symm h1.symm).map
    j.continuous)).trans (congrArg _ (VanKampen.congr_of_forall_eq Ψ _ _ fun t => rfl))

/-- **Two free values.**  A homomorphism from the fundamental group of the handlebody to any group
can have any two values on two elements that come from the boundary. -/
theorem exists_hom_of_pair {G : Type} [Group G] (g h : G) (j : C(handlebodyRim, handlebody))
    (hj : ∀ p, (j p : ℂ × ℂ) = p) :
    ∃ (x : handlebodyRim) (ψ : FundamentalGroup handlebody (j x) →* G),
      (∃ l, ψ (FundamentalGroup.map j x l) = g) ∧ ∃ l, ψ (FundamentalGroup.map j x l) = h := by
  have hn : ∀ s : ℝ, ‖Complex.exp (s * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have hn2 : ∀ s : ℝ, 1 ≤ ‖2 - Complex.exp (s * Complex.I)‖ := fun s => by
    have := norm_sub_norm_le (2 : ℂ) (Complex.exp (s * Complex.I))
    rw [hn, Complex.norm_ofNat] at this
    linarith
  have hn3 : ∀ s : ℝ, ‖1 - Complex.exp (s * Complex.I)‖ ≤ 3 := fun s => by
    have := norm_sub_le (1 : ℂ) (Complex.exp (s * Complex.I))
    rw [hn, norm_one] at this
    linarith
  -- the circles about the two holes through the origin
  let c : C(ℝ, ℂ) := ⟨fun s => 1 - Complex.exp (s * Complex.I), by fun_prop⟩
  have hc : ∀ s, 0 ≤ thickness (c s) := fun s => thickness_nonneg_iff.2 ⟨hn3 s, by
    show _ ≤ ‖1 - Complex.exp (s * Complex.I) - 1‖
    rw [sub_sub_cancel_left, norm_neg, hn]
    norm_num, by
    show _ ≤ ‖1 - Complex.exp (s * Complex.I) + 1‖
    rw [sub_add_eq_add_sub, one_add_one_eq_two]
    linarith [hn2 s]⟩
  let d : C(ℝ, ℂ) := ⟨fun s => -(1 - Complex.exp (s * Complex.I)), by fun_prop⟩
  have hd : ∀ s, 0 ≤ thickness (d s) := fun s =>
    thickness_nonneg_iff.2 ⟨(norm_neg _).trans_le (hn3 s), by
      show _ ≤ ‖-(1 - Complex.exp (s * Complex.I)) - 1‖
      rw [← neg_add', norm_neg, sub_add_eq_add_sub, one_add_one_eq_two]
      linarith [hn2 s], by
      show _ ≤ ‖-(1 - Complex.exp (s * Complex.I)) + 1‖
      rw [neg_sub, sub_add_cancel, hn]
      norm_num⟩
  have hc' : ∀ s, (j (rimCurve c hc s) : ℂ × ℂ).1 = 1 - Complex.exp (s * Complex.I) :=
    fun s => congrArg Prod.fst (hj _)
  have hd' : ∀ s, (j (rimCurve d hd s) : ℂ × ℂ).1 = -(1 - Complex.exp (s * Complex.I)) :=
    fun s => congrArg Prod.fst (hj _)
  -- each of them crosses one sheet once and avoids the other
  obtain ⟨Ψ, hΨ⟩ :=
    FundamentalGroup.exists_isSheetCocycle rightSheet leftSheet sheet_ne_one g⁻¹ h⁻¹
  have hfloor : ⌊(2 * Real.pi + Real.pi) / (2 * Real.pi)⌋ -
      ⌊(0 + Real.pi) / (2 * Real.pi)⌋ = 1 := by
    have h1 : (2 * Real.pi + Real.pi) / (2 * Real.pi) = 3 / 2 := by
      field_simp
      norm_num
    have h2 : (0 + Real.pi) / (2 * Real.pi) = 1 / 2 := by
      field_simp
      norm_num
    rw [h1, h2]
    norm_num
  have hexp : ∀ s : ℝ, (Circle.exp (s + Real.pi) : ℂ) = -Complex.exp (s * Complex.I) := fun s => by
    rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
      mul_neg_one]
  have hre : ∀ s : ℝ, (-1 - (1 - Complex.exp (s * Complex.I))).re ≤ 0 := fun s => by
    have := (Complex.re_le_norm (Complex.exp (s * Complex.I))).trans_eq (hn s)
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    linarith
  have hright :
      Ψ _ _ (FundamentalGroup.arcPath (j.comp (rimCurve c hc)) 0 (2 * Real.pi)) = g⁻¹ := by
    rw [hΨ.arcPath_left (j.comp (rimCurve c hc)) Real.two_pi_pos.le (Γ := fun s => s + Real.pi)
      (by fun_prop) (fun s _ h1 => ?_) (fun s _ => Circle.ext ?_), hfloor, zpow_one]
    · have h2 : 0 < (-1 - (j (rimCurve c hc s) : ℂ × ℂ).1).re := re_pos_of_unitDirection_eq_one _ h1
      rw [hc'] at h2
      exact (hre s).not_gt h2
    · show _ = ((j (rimCurve c hc s) : ℂ × ℂ).1 - 1) / ‖(j (rimCurve c hc s) : ℂ × ℂ).1 - 1‖
      rw [hexp, hc', sub_sub_cancel_left, norm_neg, hn, Complex.ofReal_one, div_one]
  have hleft :
      Ψ _ _ (FundamentalGroup.arcPath (j.comp (rimCurve d hd)) 0 (2 * Real.pi)) = h⁻¹ := by
    rw [hΨ.arcPath_right (j.comp (rimCurve d hd)) Real.two_pi_pos.le (Γ := fun s => s + Real.pi)
      (by fun_prop) (fun s _ h1 => ?_) (fun s _ => Circle.ext ?_), hfloor, zpow_one]
    · have h2 : 0 < ((j (rimCurve d hd s) : ℂ × ℂ).1 - 1).re := re_pos_of_unitDirection_eq_one _ h1
      rw [hd', ← neg_add', add_comm, neg_add'] at h2
      exact (hre s).not_gt h2
    · show _ = (-1 - (j (rimCurve d hd s) : ℂ × ℂ).1) / ‖-1 - (j (rimCurve d hd s) : ℂ × ℂ).1‖
      rw [hexp, hd', sub_neg_eq_add, neg_add_eq_sub, sub_sub_cancel_left, norm_neg, hn,
        Complex.ofReal_one, div_one]
  obtain ⟨ψ, hψ, -⟩ := hΨ.exists_monoidHom (j (rimCurve c hc 0))
  have hbase : ∀ (b : C(ℝ, ℂ)) (hb : ∀ s, 0 ≤ thickness (b s)) (s : ℝ), b s = 0 →
      rimCurve b hb s = rimCurve c hc 0 := fun b hb s h0 => Subtype.ext (congrArg (scale ⟨·, 1⟩)
    (h0.trans (by simp [c])))
  refine ⟨rimCurve c hc 0, ψ, ?_, ?_⟩
  · obtain ⟨l, hl⟩ := exists_loop_of_arc j hψ (rimCurve c hc) rfl (hbase _ _ _ (by simp [c]))
    exact ⟨l, by rw [hl, hright, inv_inv]⟩
  · obtain ⟨l, hl⟩ := exists_loop_of_arc j hψ (rimCurve d hd) (hbase _ _ _ (by simp [d]))
      (hbase _ _ _ (by simp [d]))
    exact ⟨l, by rw [hl, hleft, inv_inv]⟩

end Handlebody

/-- **Any two elements.**  For any two elements of a PTFA group, the boundary of the handlebody has
a homomorphism onto the subgroup that they generate, and its rho invariant is zero. -/
theorem exists_isRhoInvariant_range_eq_closure {Γ : Type} [Group Γ]
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) (g h : Γ) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M) (x : M)
      (φ : FundamentalGroup M x →* Γ), CompactSpace M ∧ φ.range = Subgroup.closure {g, h} ∧
        IsRhoInvariant o φ 0 := by
  -- the handlebody and its boundary as manifolds
  let Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 0) := fun _ => 0
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_const
  have hs : ∀ x, Φ x = 0 → Function.Surjective (fderiv ℝ Φ x) := fun x _ y =>
    ⟨0, Subsingleton.elim _ _⟩
  have hK : ∀ x, x ∈ handlebody ↔ Φ x = 0 ∧ 0 ≤ height x := fun x => (and_iff_right rfl).symm
  have hS : ∀ x, x ∈ handlebodyRim ↔ Φ x = 0 ∧ height x = 0 := fun x => (and_iff_right rfl).symm
  have hs₀ : ∀ x, Φ x = 0 → height x = 0 →
      Function.Surjective (fderiv ℝ (fun y => (Φ y, height y)) x) := fun x _ hx y => by
    obtain ⟨w, hw⟩ := exists_fderiv_height_ne_zero hx
    refine ⟨(y.2 / fderiv ℝ height x w) • w, Prod.ext (Subsingleton.elim _ _) ?_⟩
    rw [((hΦ.differentiable (by simp) x).hasFDerivAt.prodMk
      (contDiff_height.differentiable (by simp) x).hasFDerivAt).fderiv]
    simp [hw]
  have hE : finrank ℝ (ℂ × ℂ) = 3 + finrank ℝ (EuclideanSpace ℝ (Fin 0) × ℝ) := by simp
  have : CompactSpace handlebody := isCompact_iff_compactSpace.1 isCompact_handlebody
  have hSb := Manifold.isSubmersiveLevelSet_boundary hΦ contDiff_height hs₀ hS
  let _ := hSb.chartedSpace hE
  have := hSb.isManifold hE
  obtain ⟨_, _, j, hj, -, -, -, hr, o, oS, ho⟩ :=
    Manifold.exists_manifold_sublevel hΦ hs contDiff_height hK hs₀ (by simp) hS hE
  have : PathConnectedSpace handlebody :=
    isPathConnected_iff_pathConnectedSpace.1 isPathConnected_handlebody
  have : PathConnectedSpace handlebodyRim :=
    isPathConnected_iff_pathConnectedSpace.1 isPathConnected_handlebodyRim
  have : CompactSpace handlebodyRim := isCompact_iff_compactSpace.1
    (isCompact_handlebody.of_isClosed_subset
      (isClosed_eq contDiff_height.continuous continuous_const) fun p hp => hp.ge)
  have hr' : range j = boundary 4 handlebody := by
    rw [boundary_eq_modelBoundary]
    exact hr
  have hemb : IsEmbedding j := .of_comp j.continuous continuous_subtype_val (by
    rw [show (Subtype.val ∘ j : handlebodyRim → ℂ × ℂ) = Subtype.val from funext hj]
    exact .subtypeVal)
  -- the homomorphism
  obtain ⟨x, ψ, ⟨l, hl⟩, ⟨l', hl'⟩⟩ := exists_hom_of_pair
    (⟨g, Subgroup.subset_closure (by simp)⟩ : Subgroup.closure {g, h})
    ⟨h, Subgroup.subset_closure (by simp)⟩ j hj
  obtain ⟨a, ha, hφ⟩ := FarTopology.Rho.exists_isGroupCocycle_inducesHom j x
    ((Subgroup.closure {g, h}).subtype.comp ψ)
  -- the signatures
  obtain ⟨zM, hzM⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace oS
    (finrank_euclideanSpace_fin : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
  obtain ⟨z, hz, hd⟩ := ho zM hzM
  have hz' := FarTopology.CG.isRelativeFundamentalCycle_of_isFundamentalCycle hz
  have hsig : ∀ {G : Type} [Group G] (_ : Group.IsPolyTorsionFreeAbelian G)
      {a : singularCochain handlebody G 1} (_ : IsGroupCocycle a),
      IsEquivariantL2Signature a z 0 := fun hG _ ha =>
    isEquivariantL2Signature_zero_of_deformation hG ha hz'.1 (H := pushToRim)
      (fun p => Subtype.ext (Prod.ext rfl (by simp [pushToRim])))
      fun p => hr' ▸ ⟨⟨(pushToRim (1, p)).1, height_pushToRim p⟩, Subtype.ext (hj _)⟩
  refine ⟨handlebodyRim, inferInstance, inferInstance, inferInstance, oS, x, _, inferInstance, ?_,
    inferInstance, handlebody, inferInstance, j, zM, z, 0, a,
    FarTopology.CG.isTopologicalManifold_of_halfSpace handlebody, inferInstance, hemb, hr', hzM,
    hz', Submodule.zero_mem _, ?_, ha, hφ, 0, 0, hsig hΓ ha,
    hsig ⟨0, fun _ => ⊤, rfl, Subsingleton.elim _ _, by simp⟩ (fun _ => rfl), by simp⟩
  · refine le_antisymm ?_ ((Subgroup.closure_le _).2 ?_)
    · rintro _ ⟨c, rfl⟩
      exact Subtype.property _
    · rintro _ (rfl | rfl)
      · exact ⟨l, congrArg Subtype.val hl⟩
      · exact ⟨l', congrArg Subtype.val hl'⟩
  · rw [map_zero, add_zero]
    exact hd

end FurtherTheory.RhoInvariant

end
