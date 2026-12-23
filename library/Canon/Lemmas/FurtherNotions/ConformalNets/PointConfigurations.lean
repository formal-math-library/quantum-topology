/-
Sectors of the subset net from sets of points of the circle.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.PointSector
import Canon.Lemmas.VonNeumann.ConnesFusion.ChangeStandard
import Canon.Lemmas.VonNeumann.ConnesFusion.Coherence
import Canon.Lemmas.VonNeumann.ConnesFusion.Construction
import Canon.Lemmas.VonNeumann.ConnesFusion.MiddleTransport
import Canon.Lemmas.VonNeumann.ScalarBimodule
import Mathlib.Analysis.Normed.Lp.LpEquiv

/-!
# Sectors of sets of points

The subset net has the bounded functions on the sets of interior points of an interval. A set of
points of the circle gives such a function a value, at the points that lie in the interval, and so a
sector of dimension one. The points of the circle are the numbers from `-2` to `2`, with defect
points `0` and `±2`.

## Main definitions

* `FurtherNotions.Configurations.sector`: the sector of a set of points of the circle.

## Main results

* `FurtherNotions.Configurations.finrank_product`: the fusion of two such sectors is a line if the
  middle algebra sees the same points, and zero otherwise.
-/

open VonNeumannAlgebra GroupVonNeumann ConformalNet ConformalNet.SubsetNet
open FurtherNotions.ConformalNets

noncomputable section

namespace FurtherNotions.Configurations

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {J L : Interval} {g g' : ℝ → ℝ}

/-- The points of an interval that a map sends into a given set. -/
def restrict (J : Interval) (g : ℝ → ℝ) (S : Set ℝ) : Index J := ({x | g x ∈ S} : Set (Point J))

/-- Values of a function that is carried along an embedding. -/
theorem value_map (f : Interval.Emb L J) (h : ∀ x : Point L, g (point f x) = g' x) (S : Set ℝ)
    (y : (net.alg L).Elements) :
    value (restrict J g S) (net.map f y) = value (restrict L g' S) y := by
  refine (value_pullback (preimage f) y _).trans (congrArg (fun k => value k y) ?_)
  refine Set.ext fun x => ?_
  show g (point f x) ∈ S ↔ g' x ∈ S
  rw [h]

/-- The point of the circle with a given coordinate around the lower defect point. -/
def fromBelow (t : ℝ) : ℝ := if 0 < t then 2 - t else -2 - t

/-- White points are reflected about `-1`. -/
theorem fromBelow_white {x : ℝ} (hx : -2 < x) : fromBelow (-2 - x) = x := by
  rw [fromBelow, if_neg (by linarith), sub_sub_cancel]

/-- Black points are reflected about `1`. -/
theorem fromBelow_black {x : ℝ} (hx : x < 2) : fromBelow (2 - x) = x := by
  rw [fromBelow, if_pos (by linarith), sub_sub_cancel]

/-- The sector of a set of points of the circle: a function on sets of points of an interval acts by
its value at the points of `S` that lie in the interval. -/
def sector (S : Set ℝ) : Sector (BicolouredNet.identity net) (BicolouredNet.identity net) where
  space := GroupL2 Unit
  white J _ := multiply fun _ => value (restrict J id S)
  black J _ := multiply fun _ => value (restrict J id S)
  upper I _ := multiply fun _ => value (restrict I.oriented (fun t => I.sign * t) S)
  lower I _ := multiply fun _ => value (restrict I.oriented (fun t => fromBelow (I.sign * t)) S)
  white_normal _ _ := isNormalMap_multiply fun _ => isCoordinates_value.normal _
  black_normal _ _ := isNormalMap_multiply fun _ => isCoordinates_value.normal _
  upper_normal _ _ := isNormalMap_multiply fun _ => isCoordinates_value.normal _
  lower_normal _ _ := isNormalMap_multiply fun _ => isCoordinates_value.normal _
  white_incl _ _ h₁ h₂ x := multiply_congr fun _ =>
    value_map (Interval.Emb.incl h₁ h₂) (fun _ => rfl) S x
  black_incl _ _ h₁ h₂ x := multiply_congr fun _ =>
    value_map (Interval.Emb.incl h₁ h₂) (fun _ => rfl) S x
  upper_incl {I K} _ _ h₁ h₂ x := multiply_congr fun _ =>
    value_map (BiInterval.Emb.incl h₁ h₂).oriented (g := fun t => K.sign * t)
      (g' := fun t => I.sign * t) (fun t => K.sign_mul_sign_mul (I.sign * t)) S x
  lower_incl {I K} _ _ h₁ h₂ x := multiply_congr fun _ =>
    value_map (BiInterval.Emb.incl h₁ h₂).oriented (g := fun t => fromBelow (K.sign * t))
      (g' := fun t => fromBelow (I.sign * t))
      (fun t => congrArg fromBelow (K.sign_mul_sign_mul (I.sign * t))) S x
  upper_white {_ I} hJ _ h x := multiply_congr fun _ =>
    value_map (I.toOriented.comp (BiInterval.WhiteEmb.incl h hJ.2).toEmb) (g := fun t => I.sign * t)
      (g' := id) (fun t => I.sign_mul_sign_mul t) S x
  upper_black {_ I} hJ _ h x := multiply_congr fun _ =>
    value_map (I.toOriented.comp (BiInterval.BlackEmb.incl hJ.1 h).toEmb) (g := fun t => I.sign * t)
      (g' := id) (fun t => I.sign_mul_sign_mul t) S x
  lower_white {_ I} hJ _ h x := multiply_congr fun _ =>
    value_map (I.toOriented.comp (BiInterval.WhiteEmb.below hJ.1 h).toEmb)
      (g := fun t => fromBelow (I.sign * t)) (g' := id)
      (fun t => (congrArg fromBelow (I.sign_mul_sign_mul (-2 - t))).trans
        (fromBelow_white (hJ.1.trans t.2.1))) S x
  lower_black {_ I} hJ _ h x := multiply_congr fun _ =>
    value_map (I.toOriented.comp (BiInterval.BlackEmb.below hJ.2 h).toEmb)
      (g := fun t => fromBelow (I.sign * t)) (g' := id)
      (fun t => (congrArg fromBelow (I.sign_mul_sign_mul (2 - t))).trans
        (fromBelow_black (t.2.2.trans hJ.2))) S x
  white_white_comm _ _ _ := multiply_comm _ _
  black_black_comm _ _ _ := multiply_comm _ _
  white_black_comm _ _ := multiply_comm _ _
  white_upper_comm _ _ _ := multiply_comm _ _
  black_upper_comm _ _ _ := multiply_comm _ _
  white_lower_comm _ _ _ := multiply_comm _ _
  black_lower_comm _ _ _ := multiply_comm _ _
  upper_lower_comm _ _ _ _ := multiply_comm _ _

/-- A black interval acts by the value at the points that lie in it. -/
theorem black_sector (S : Set ℝ) (hJ : J.IsBlack) (x : (net.alg J).Elements) :
    (sector S).black J hJ x = value (restrict J id S) x • 1 :=
  ContinuousLinearMap.ext fun v => lp.ext (funext fun u => multiply_apply _ x v u)

/-- A white interval acts by the value at the points that lie in it. -/
theorem white_sector (S : Set ℝ) (hJ : J.IsWhite) (x : (net.alg J).Elements) :
    (sector S).white J hJ x = value (restrict J id S) x • 1 :=
  ContinuousLinearMap.ext fun v => lp.ext (funext fun u => multiply_apply _ x v u)

/-- A function on the sets of points of an interval that is zero at one set and one at another. -/
theorem exists_value {k k' : Index J} (h : k' ≠ k) :
    ∃ x : (net.alg J).Elements, value k x = 0 ∧ value k' x = 1 := by
  obtain ⟨x, hx⟩ := isCoordinates_value.exists_eq (fun i => if i = k then (0 : ℂ) else 1) 1
    fun i => by split_ifs <;> simp
  exact ⟨x, (hx k).trans (if_pos rfl), (hx k').trans (if_neg h)⟩

/-- If all elementary tensors are zero, then the fusion is zero. -/
theorem finrank_eq_zero {M N P : VonNeumannAlgCat.{0}} {T : StandardForm N.alg}
    {X₁ : Bimodule M.alg N.alg} {X₂ : Bimodule N.alg P.alg} {R : RelativeTensorProduct T X₁ X₂}
    (h : ∀ ξ η, R.tmul ξ η = 0) : Module.finrank ℂ R.toBimodule.space = 0 := by
  have h' : (1 : R.toBimodule.space →L[ℂ] R.toBimodule.space) = 0 := R.ext_tmul h
  have : Subsingleton R.toBimodule.space := ⟨fun v w => (DFunLike.congr_fun h' v).trans
    (DFunLike.congr_fun h' w).symm⟩
  exact Module.finrank_zero_of_subsingleton

section Functions

variable {Y : Type} [DecidableEq Y] {k k' : Y} {M P : VonNeumannAlgCat.{0}}
  {X₁ : Bimodule M.alg (alg Y).alg} {X₂ : Bimodule (alg Y).alg P.alg} {T : StandardForm (alg Y).alg}

/-- **The fusion of two lines on which functions act by their values at two points** is a line if
the points are equal, and otherwise zero. -/
theorem finrank_product (U : X₁.space ≃ₗᵢ[ℂ] GroupL2 Unit)
    (hU : ∀ y v, U ((X₁.right y).unop v) = multiply (fun _ => value k) y (U v))
    (V : X₂.space ≃ₗᵢ[ℂ] GroupL2 Unit)
    (hV : ∀ y v, V (X₂.left y v) = multiply (fun _ => value k') y (V v))
    (R : RelativeTensorProduct T X₁ X₂) :
    Module.finrank ℂ R.toBimodule.space = if k = k' then 1 else 0 := by
  have hn : ∀ y : Y, IsNormalCharacter (value y) := isCoordinates_value.normal
  obtain ⟨Q⟩ := T.nonempty_relativeTensorProduct
    (diagonalBimodule (fun _ : Unit => value k) (fun _ => value k) (fun _ => hn _) fun _ => hn _)
    (diagonalBimodule (fun _ : Unit => value k') (fun _ => value k') (fun _ => hn _) fun _ => hn _)
  obtain ⟨e, -⟩ := Q.exists_unitary_of_middle R U hU V hV
  obtain ⟨e', -⟩ := Q.exists_unitary_change (fibreProduct isCoordinates_value
    (diagonalCoordinates _ _ (fun _ => hn _) fun _ => hn _)
    (diagonalCoordinates _ _ (fun _ => hn _) fun _ => hn _) (j := fun _ => k) (j' := fun _ => k')
    (fun _ => rfl) (fun _ => rfl) (isFibreProduct_subtype _ _))
  have := Fintype.ofFinite {r : Unit × Unit // k = k'}
  refine ((e.trans e').toLinearEquiv.trans
    (lpPiLpₗᵢ (fun _ : {r : Unit × Unit // k = k'} => ℂ) ℂ).toLinearEquiv).finrank_eq.trans ?_
  refine finrank_euclideanSpace.trans ?_
  split_ifs with h <;> simp [h]

end Functions

end FurtherNotions.Configurations
