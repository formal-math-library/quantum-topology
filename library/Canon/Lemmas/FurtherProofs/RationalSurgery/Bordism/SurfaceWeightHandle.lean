/-
Euler weights of the handles, the handled spiders and the closed surfaces.
-/
import Canon.Lemmas.Bordism.Handle
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bordism.SurfaceWeight
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bordism.SurfaceWeightDisc

/-!
# Euler weights of the connected surfaces

For `ℓ = 1 / 2` the weight `exp (κ * (χ(W) - χ(∂W) / 2))` of the Euler characteristic theory is
`exp κ` on the disc and the reversed disc, `exp (-κ)` on the pair of pants and its reverse,
`exp (κ * (2 - 2 * h - (k + 1)))` on the handled spider with `h` handles and `k + 1` legs, and
`exp (κ * (2 - 2 * h))` on the closed surface with `h` handles.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace FurtherProofs.RationalSurgery.BordismB

open _root_.BordismB
open FurtherProofs.RationalSurgery
open ClosedOrientedManifold

variable {m : ℕ} {M N : ClosedOrientedManifold m} {κ ℓ : ℂ}

/-- For `ℓ = 1 / 2` a bordism and its reverse have the same weight. -/
theorem eulerWeight_reverse (W : BordismB M N) :
    eulerWeight κ (1 / 2) W.reverse = eulerWeight κ (1 / 2) W := by
  have h : AlgebraicTopology.eulerCharacteristic W.reverse.carrier =
      AlgebraicTopology.eulerCharacteristic W.carrier := rfl
  simp only [eulerWeight, h]
  congr 1
  ring

namespace Hom

/-- For `ℓ = 1 / 2` a class of bordisms and its reverse have the same weight. -/
theorem eulerWeight_reverse (f : Hom M N) :
    f.reverse.eulerWeight κ (1 / 2) = f.eulerWeight κ (1 / 2) := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  rw [Hom.reverse_mk, eulerWeight_mk, eulerWeight_mk, BordismB.eulerWeight_reverse]

/-- The disjoint union with an identity does not change the weight. -/
theorem eulerWeight_whiskerLeft (X : ClosedOrientedManifold m) (f : M ⟶ N) :
    Hom.eulerWeight κ ℓ (X ◁ f) = Hom.eulerWeight κ ℓ f := by
  rw [whiskerLeft_eq, eulerWeight_tensor, eulerWeight_id, one_mul]

/-- The disjoint union with an identity does not change the weight. -/
theorem eulerWeight_whiskerRight (f : M ⟶ N) (X : ClosedOrientedManifold m) :
    Hom.eulerWeight κ ℓ (f ▷ X) = Hom.eulerWeight κ ℓ f := by
  rw [whiskerRight_eq, eulerWeight_tensor, eulerWeight_id, mul_one]

end Hom

variable {κ : ℂ}

/-- The class of the disc has weight `exp κ`. -/
theorem eulerWeight_mk_disc : Hom.eulerWeight κ (1 / 2) (Hom.mk disc) = Complex.exp κ :=
  eulerWeight_disc

/-- The class of the reversed disc has weight `exp κ`. -/
theorem eulerWeight_mk_cap : Hom.eulerWeight κ (1 / 2) (Hom.mk cap) = Complex.exp κ := by
  rw [← reverse_mk_disc, Hom.eulerWeight_reverse, eulerWeight_mk_disc]

/-- The class of the pair of pants has weight `exp (-κ)`. -/
theorem eulerWeight_mk_pants : Hom.eulerWeight κ (1 / 2) (Hom.mk pants) = Complex.exp (-κ) := by
  have h := congrArg (Hom.eulerWeight κ (1 / 2))
    (rightUnitor_inv_comp_whiskerLeft_mk_disc_comp_mk_pants (𝟙 circle))
  rw [Hom.eulerWeight_categoryComp, Hom.eulerWeight_categoryComp, Hom.eulerWeight_categoryComp,
    Hom.eulerWeight_whiskerLeft, Hom.eulerWeight_id, rightUnitor_eq, isoOfDiffeo_inv,
    Hom.eulerWeight_ofDiffeo, eulerWeight_mk_disc, one_mul, mul_one] at h
  rw [Complex.exp_neg]
  exact eq_inv_of_mul_eq_one_right h

/-- The class of the reversed pair of pants has weight `exp (-κ)`. -/
theorem eulerWeight_mk_copants :
    Hom.eulerWeight κ (1 / 2) (Hom.mk copants) = Complex.exp (-κ) := by
  rw [← reverse_mk_pants, Hom.eulerWeight_reverse, eulerWeight_mk_pants]

/-- The handle has weight `exp (-(2 * κ))`. -/
theorem eulerWeight_handle : Hom.eulerWeight κ (1 / 2) handle = Complex.exp (-(2 * κ)) := by
  rw [handle, Hom.eulerWeight_categoryComp, eulerWeight_mk_copants, eulerWeight_mk_pants,
    ← Complex.exp_add]
  congr 1
  ring

/-- The composite of `h` handles has weight `exp (-(2 * h * κ))`. -/
theorem eulerWeight_handlePow (h : ℕ) :
    Hom.eulerWeight κ (1 / 2) (handlePow h) = Complex.exp (-(2 * h * κ)) := by
  induction h with
  | zero => simp [Hom.eulerWeight_id]
  | succ h ih =>
    rw [handlePow_succ, Hom.eulerWeight_categoryComp, ih, eulerWeight_handle, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- The iterated reversed pair of pants with `k + 1` outgoing circles has weight
`exp (-(k * κ))`. -/
theorem eulerWeight_coprodIter (k : ℕ) :
    Hom.eulerWeight κ (1 / 2) (coprodIter k) = Complex.exp (-(k * κ)) := by
  induction k with
  | zero =>
    have h : Hom.eulerWeight κ (1 / 2) (ρ_ circle).inv = 1 := by
      rw [rightUnitor_eq, isoOfDiffeo_inv, Hom.eulerWeight_ofDiffeo]
    exact h.trans (by simp)
  | succ k ih =>
    have hα : Hom.eulerWeight κ (1 / 2) (α_ circle circle (BraidRep.tensorPow circle k)).hom =
        1 := by
      rw [associator_eq, isoOfDiffeo_hom, Hom.eulerWeight_ofDiffeo]
    have e : Hom.eulerWeight κ (1 / 2) (coprodIter (k + 1)) =
        Hom.eulerWeight κ (1 / 2) (coprodIter k) *
          (Hom.eulerWeight κ (1 / 2) (Hom.mk copants ▷ BraidRep.tensorPow circle k) *
            Hom.eulerWeight κ (1 / 2) (α_ circle circle (BraidRep.tensorPow circle k)).hom) :=
      (Hom.eulerWeight_categoryComp _ _).trans
        (congrArg _ (Hom.eulerWeight_categoryComp _ _))
    rw [e, ih, Hom.eulerWeight_whiskerRight, eulerWeight_mk_copants, hα, mul_one,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- The handled spider with `h` handles and `k + 1` legs has weight
`exp (κ * (2 - 2 * h - (k + 1)))`: its Euler characteristic is `2 - 2 * h - (k + 1)`. -/
theorem eulerWeight_hspider (h k : ℕ) :
    Hom.eulerWeight κ (1 / 2) (hspider h k) = Complex.exp (κ * (2 - 2 * h - (k + 1))) := by
  rw [hspider, Hom.eulerWeight_categoryComp, Hom.eulerWeight_categoryComp, eulerWeight_mk_disc,
    eulerWeight_handlePow, eulerWeight_coprodIter, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

/-- The closed surface with `h` handles has weight `exp (κ * (2 - 2 * h))`: its Euler
characteristic is `2 - 2 * h`. -/
theorem eulerWeight_closedSurface (h : ℕ) :
    Hom.eulerWeight κ (1 / 2) (closedSurface h) = Complex.exp (κ * (2 - 2 * h)) := by
  rw [closedSurface, Hom.eulerWeight_categoryComp, Hom.eulerWeight_categoryComp,
    eulerWeight_mk_disc, eulerWeight_handlePow, eulerWeight_mk_cap, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  ring

end FurtherProofs.RationalSurgery.BordismB
