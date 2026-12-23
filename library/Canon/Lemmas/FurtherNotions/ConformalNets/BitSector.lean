/-
The functions of a bit as sectors.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.ConstantNet

/-!
# The functions of a bit as sectors

The functions of a bit are a defect between trivial nets. They are a sector of it in several ways,
as either half circle may read the bit through a function. Where neither does, the sector fuses with
itself to itself, and there both halves act alike.

## Main definitions

* `FurtherNotions.ConformalNets.bitDefect`, `FurtherNotions.ConformalNets.bitSector`: defect and sectors.

## Main results

* `FurtherNotions.ConformalNets.exists_bitProduct`: the fusion.
* `FurtherNotions.ConformalNets.bitSector_right_eq_left`,
  `FurtherNotions.ConformalNets.bitSector_right_ne_left`: the two halves.
-/

open ConformalNet GroupVonNeumann VonNeumannAlgebra
open ConformalNet.BiInterval (standard)

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- The functions of a bit, as a defect between trivial nets. -/
abbrev bitDefect : BicolouredNet Net.trivial Net.trivial :=
  functionDefect (R := Bool) (fun _ => trivialPoint) fun _ => trivialPoint

/-- The two points of this defect. -/
abbrev bitPoint : Bool → DefectPoint bitDefect :=
  functionPoint (fun _ => trivialPoint) fun _ => trivialPoint

/-- The functions of a bit as a sector on which the upper half reads the bit through `u` and the
lower half through `l`. -/
def bitSector (u l : Bool → Bool) : Sector bitDefect bitDefect :=
  pointSector (fun b => bitPoint (u b)) (fun b => bitPoint (l b)) (fun _ => rfl) fun _ => rfl

/-- Both halves act by multiplication. -/
def bitCoordinates (u l : Bool → Bool) : BimoduleCoordinates (bitSector u l).toBimodule Bool :=
  pointCoordinates _ _ _ _

/-- The values at the two points identify an algebra with functions. -/
theorem isCoordinates_bit : IsCoordinates fun b => (bitPoint b).character standard :=
  (isPointDefect_functionPoint _ _).coordinates standard

/-- **The halves act alike** when neither changes the bit. -/
theorem bitSector_right_eq_left (y : (bitDefect.alg standard).Elements) :
    ((bitSector id id).toBimodule.right y).unop = (bitSector id id).toBimodule.left y :=
  ContinuousLinearMap.ext fun v => (bitCoordinates id id).unitary.injective
    (((bitCoordinates id id).right_apply y v).trans ((bitCoordinates id id).left_apply y v).symm)

/-- **The halves act differently** when they read the bit `true` differently. -/
theorem bitSector_right_ne_left {u l : Bool → Bool} (h : u true ≠ l true) :
    ∃ y, ((bitSector u l).toBimodule.right y).unop ≠ (bitSector u l).toBimodule.left y := by
  obtain ⟨y, hy⟩ := isCoordinates_bit.exists_eq (fun b => if b = u true then 1 else 0) 1 fun b => by
    split <;> simp
  refine ⟨y, fun h' => one_ne_zero (α := ℂ) ?_⟩
  have h₁ := (bitCoordinates u l).right_apply y (lp.single 2 true 1)
  rw [h'] at h₁
  have h₂ := congrArg (fun v : GroupL2 Bool => v true)
    (((bitCoordinates u l).left_apply y (lp.single 2 true 1)).symm.trans h₁)
  have h₃ : (bitCoordinates u l).unitary (lp.single 2 true 1) true = 1 :=
    lp.single_apply_self 2 true 1
  simp only [multiply_apply, h₃, mul_one] at h₂
  exact ((hy (u true)).trans (if_pos rfl)).symm.trans
    (h₂.trans ((hy (l true)).trans (if_neg h.symm)))

/-- **The sector with unchanged halves fuses with itself to itself.** The upper half of the fusion
acts as that of every sector with the same upper half, and the lower half likewise. -/
theorem exists_bitProduct :
    ∃ (S : StandardForm (bitDefect.alg standard).alg)
      (R : RelativeTensorProduct S (bitSector id id).toBimodule (bitSector id id).toBimodule)
      (V : R.toBimodule.space ≃ₗᵢ[ℂ] GroupL2 Bool),
      (∀ x ξ, V (R.toBimodule.left x ξ) =
        multiply (fun b => (bitPoint b).character standard) x (V ξ)) ∧
      ∀ y ξ, V ((R.toBimodule.right y).unop ξ) =
        multiply (fun b => (bitPoint b).character standard.reverse)
          (bitDefect.map standard.flip y) (V ξ) :=
  isVerticalFusion_of_coordinates (j := id) (j' := id) (p := id) (q := id)
    (isPointDefect_functionPoint _ _) (bitCoordinates id id) (bitCoordinates id id)
    (bitCoordinates id id) ⟨fun _ => rfl, fun w _ h => ⟨w, ⟨rfl, h⟩, fun _ h => h.1⟩⟩ (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) fun _ => rfl

end FurtherNotions.ConformalNets
