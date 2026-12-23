/-
Circles about the Gaussian integers.
-/
import Canon.Lemmas.Links3.Hyperbolic.PlaneProduct
import Canon.Published3.Hyperbolic.CirclePattern
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Circles about the Gaussian integers

The circles of radius `1 / √2` about the Gaussian integers are orthogonal for neighbours and tangent
for diagonal neighbours.  The translations by Gaussian integers move them to each other.

## Main definitions and results

* `Published3.Hyperbolic.gaussianGrid`: the square grid.
* `Published3.Hyperbolic.gaussianPlane`: the planes over the circles.
* `Published3.Hyperbolic.gaussianTranslation`: the translations of hyperbolic space.
* `Published3.Hyperbolic.isCirclePattern_gaussianPlane`: the circles form a circle pattern.
* `Published3.Hyperbolic.side_gaussianPlane_smul`: it is invariant under the translations.
* `Published3.Hyperbolic.side_gaussianPlane_zpow`: the plane about the origin is invariant under the
  reflection in the real line.
-/

noncomputable section

namespace Published3.Hyperbolic

open _root_.Hyperbolic OrientedPlane

/-- The square grid: two Gaussian integers are neighbours when their distance is one. -/
def gaussianGrid : SimpleGraph GaussianInt where
  Adj v w := (v - w).norm = 1
  symm := ⟨fun v w h => by rwa [← neg_sub, Zsqrtd.norm_neg]⟩
  loopless := ⟨fun v h => by simp at h⟩

/-- The hemisphere over the circle of radius `1 / √2` about a Gaussian integer. -/
def gaussianPlane (v : GaussianInt) : OrientedPlane :=
  hemispherePlane v ⟨(√2)⁻¹, by positivity⟩

/-- The translations of hyperbolic space by Gaussian integers. -/
def gaussianTranslation : Multiplicative GaussianInt →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) where
  toFun g := translation (g.toAdd : ℂ)
  map_one' := IsometryEquiv.ext fun p => UpperHalfSpace.ext (by simp) rfl
  map_mul' g h := IsometryEquiv.ext fun p => UpperHalfSpace.ext
    (by simp [add_comm, add_left_comm]) rfl

/-- The circles form an orthogonal circle pattern. -/
theorem isCirclePattern_gaussianPlane : IsCirclePattern gaussianGrid gaussianPlane := by
  have hr : (√2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt two_pos.le]
  have hp : ∀ v w, (gaussianPlane v).lorentzProduct (gaussianPlane w) = 1 - (v - w).norm :=
    fun v w => by
    rw [gaussianPlane, gaussianPlane, lorentzProduct_hemispherePlane, ← GaussianInt.toComplex_sub,
      ← GaussianInt.intCast_real_norm]
    change ((√2)⁻¹ ^ 2 + (√2)⁻¹ ^ 2 - _) / (2 * (√2)⁻¹ * (√2)⁻¹) = _
    rw [mul_assoc, ← sq, hr]
    ring
  refine ⟨fun v w h => ?_, fun v w hne h => ?_⟩
  · rw [hp, show (v - w).norm = 1 from h, Int.cast_one, sub_self]
  · have h1 : 0 < (v - w).norm := GaussianInt.norm_pos.2 (sub_ne_zero.2 hne)
    have h2 : 2 ≤ (v - w).norm := by
      have : (v - w).norm ≠ 1 := h
      omega
    have h3 : (2 : ℝ) ≤ (v - w).norm := by exact_mod_cast h2
    have ho : ∀ u, 0 < (gaussianPlane u).side (.mk 0 1 one_pos) := fun u => by
      rw [gaussianPlane, side_hemispherePlane]
      refine div_pos ?_ (by simp)
      change 0 < Complex.normSq (0 - u) + 1 ^ 2 - (√2)⁻¹ ^ 2
      rw [hr]
      linarith [Complex.normSq_nonneg (0 - u)]
    exact side_pos_or_side_pos (by rw [hp]; linarith) (ho v) (ho w)

/-- At equal height two points have the same distance to two of the planes when their distances from
the centres agree. -/
theorem side_gaussianPlane_eq_iff {v w : GaussianInt} {p q : UpperHalfSpace} (ht : p.t = q.t) :
    (gaussianPlane v).side p = (gaussianPlane w).side q ↔
      Complex.normSq (p.z - v) = Complex.normSq (q.z - w) := by
  rw [gaussianPlane, gaussianPlane, side_hemispherePlane, side_hemispherePlane, ht,
    div_left_inj' (mul_ne_zero (by simp) q.t_pos.ne'), sub_left_inj, add_left_inj]

/-- The translations move the planes to each other. -/
theorem side_gaussianPlane_smul (g : Multiplicative GaussianInt) (v : GaussianInt)
    (p : UpperHalfSpace) :
    (gaussianPlane (g • v)).side (gaussianTranslation g p) = (gaussianPlane v).side p := by
  have h : p.z + (g.toAdd : ℂ) - ((g.toAdd + v : GaussianInt) : ℂ) = p.z - v := by
    rw [GaussianInt.toComplex_add]
    ring
  exact (side_gaussianPlane_eq_iff (v := g • v) (p := gaussianTranslation g p) (q := p) rfl).2
    (congrArg Complex.normSq h)

/-- The reflection in the real line keeps the plane about the origin. -/
theorem side_gaussianPlane_zpow (n : ℤ) (p : UpperHalfSpace) :
    (gaussianPlane 0).side ((_root_.Hyperbolic.reflection ^ n) p) = (gaussianPlane 0).side p := by
  have h : ∀ p, (gaussianPlane 0).side (_root_.Hyperbolic.reflection p) =
      (gaussianPlane 0).side p := fun p =>
    (side_gaussianPlane_eq_iff (p := _root_.Hyperbolic.reflection p) (q := p) rfl).2 (by
      rw [reflection_apply_z, GaussianInt.toComplex_zero, sub_zero, sub_zero, Complex.normSq_conj])
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [zpow_add_one, IsometryEquiv.mul_apply, ih, h]
  | pred n ih =>
    rw [zpow_sub_one, IsometryEquiv.mul_apply, ih, ← h, ← IsometryEquiv.mul_apply, mul_inv_cancel]
    rfl

end Published3.Hyperbolic
