/-
Families of frames that turn once.
-/
import Canon.Lemmas.FurtherTheorems.TorusFrames.Automorphism

/-!
# Frames that turn once around a circle

The circle in the plane bounds a disc, and the coordinates of the plane turn once against its
tangent and its normal.  So a family of frames over a torus is replaced by one that bounds along
the circle `i` when its slice at `1` is composed with the rotation of the plane of the circle `i`
and the line by the angle of the coordinate `i`.

## Main definitions

* `FurtherTheorems.TorusFrames.turn v z`: the rotation of the plane of `v` and the line.
* `FurtherTheorems.TorusFrames.Framing.turned`: the frames that turn once along a circle.
-/

noncomputable section

open Bundle Set Function HigherBord HigherBord.Torus
open scoped unitInterval

namespace FurtherTheorems.TorusFrames

variable {κ : Type}

section Shear

variable [DecidableEq κ]

/-- The speeds after a shear of strength `p`. -/
def shearSpeeds (i j : κ) (p : ℝ) : Speeds κ →L[ℝ] Speeds κ :=
  ContinuousLinearMap.id ℝ _ + p • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) j).comp
    (ContinuousLinearMap.fst ℝ _ ℝ)).smulRight ((Pi.single i 1, 0) : Speeds κ)

theorem shearSpeeds_apply (i j : κ) (p : ℝ) (w : Speeds κ) :
    shearSpeeds i j p w = (update w.1 i (w.1 i + p * w.1 j), w.2) := by
  refine Prod.ext (funext fun k => ?_) (by simp [shearSpeeds])
  by_cases hk : k = i
  · subst hk
    simp [shearSpeeds]
  · simp [shearSpeeds, hk]

theorem injective_shearSpeeds {i j : κ} (hij : i ≠ j) (p : ℝ) : Injective (shearSpeeds i j p) :=
  LeftInverse.injective (g := shearSpeeds i j (-p)) fun w => by
    rw [shearSpeeds_apply, shearSpeeds_apply]
    simp [hij.symm]

theorem continuous_shearSpeeds (i j : κ) : Continuous (shearSpeeds i j) :=
  continuous_const.add (continuous_id.smul continuous_const)

end Shear

variable [Fintype κ]

/-- The rotation by `z` of the plane of the vector `v` of speeds along the circles and the line. -/
def turn (v : κ → ℝ) (z : Circle) : Speeds κ →L[ℝ] Speeds κ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (w.1 + (((z : ℂ).re - 1) * (v ⬝ᵥ w.1) + (z : ℂ).im * w.2) • v,
        (z : ℂ).re * w.2 - (z : ℂ).im * (v ⬝ᵥ w.1))
      map_add' := fun w w' => Prod.ext (by simp [dotProduct_add]; module)
        (by simp [dotProduct_add]; ring)
      map_smul' := fun c w => Prod.ext (by simp; module) (by simp; ring) }

theorem turn_apply (v : κ → ℝ) (z : Circle) (w : Speeds κ) :
    turn v z w = (w.1 + (((z : ℂ).re - 1) * (v ⬝ᵥ w.1) + (z : ℂ).im * w.2) • v,
      (z : ℂ).re * w.2 - (z : ℂ).im * (v ⬝ᵥ w.1)) :=
  rfl

theorem turn_one (v : κ → ℝ) : turn v 1 = ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun w => ?_
  simp [turn_apply]

theorem turn_mul {v : κ → ℝ} (hv : v ⬝ᵥ v = 1) (z z' : Circle) (w : Speeds κ) :
    turn v z (turn v z' w) = turn v (z * z') w := by
  simp only [turn_apply, Circle.coe_mul, Complex.mul_re, Complex.mul_im, dotProduct_add,
    dotProduct_smul, hv, smul_eq_mul, mul_one]
  refine Prod.ext ?_ ?_
  · simp only
    module
  · simp only
    ring

theorem injective_turn {v : κ → ℝ} (hv : v ⬝ᵥ v = 1) (z : Circle) : Injective (turn v z) :=
  LeftInverse.injective (g := turn v z⁻¹) fun w => by
    rw [turn_mul hv, inv_mul_cancel, turn_one]
    rfl

/-- The rotations depend continuously on the vector and on the angle. -/
theorem continuous_turn {P : Type*} [TopologicalSpace P] {f : P → κ → ℝ} (hf : Continuous f)
    {g : P → Circle} (hg : Continuous g) : Continuous fun p => turn (f p) (g p) := by
  refine continuous_clm_apply.2 fun w => ?_
  have hre := Complex.continuous_re.comp (continuous_subtype_val.comp hg)
  have him := Complex.continuous_im.comp (continuous_subtype_val.comp hg)
  have hd : Continuous fun p => f p ⬝ᵥ w.1 := hf.dotProduct continuous_const
  exact (continuous_const.add ((((hre.sub continuous_const).mul hd).add
    (him.mul continuous_const)).smul hf)).prodMk ((hre.mul continuous_const).sub (him.mul hd))

variable [DecidableEq κ]

theorem single_dotProduct_single (i : κ) :
    (Pi.single i 1 : κ → ℝ) ⬝ᵥ (Pi.single i 1 : κ → ℝ) = 1 := by
  simp

variable {X : Type} [TopologicalSpace X] {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]

namespace Framing

/-- The slice at `1` of the coordinate `i`, turned once along the circle `i`. -/
def turned (ℓ : Framing F E (κ → Circle) (Speeds κ)) (i : κ) :
    Framing F E (κ → Circle) (Speeds κ) :=
  ℓ.pull (f := fun z => update z i 1) (continuous_id.update i continuous_const)
    (A := fun z => turn (Pi.single i 1) (z i))
    (continuous_turn continuous_const (continuous_apply i))
    fun _ => injective_turn (single_dotProduct_single i) _

theorem total_turned (ℓ : Framing F E (κ → Circle) (Speeds κ)) (i : κ) (z : κ → Circle)
    (w : Speeds κ) :
    (ℓ.turned i).total z w = ℓ.total (update z i 1) (turn (Pi.single i 1) (z i) w) :=
  rfl

/-- The frames that depend only on the coordinates in `s` and turn once along the circle `i`. -/
def turnedOn (ℓ : Framing F E (κ → Circle) (Speeds κ)) (s : Finset κ) (i : κ) :
    Framing F E (κ → Circle) (Speeds κ) :=
  ℓ.pull (f := fun z => s.piecewise z 1)
    (continuous_pi fun k => by
      by_cases hk : k ∈ s
      · simpa [hk] using continuous_apply k
      · simpa [hk] using continuous_const)
    (A := fun z => turn (Pi.single i 1) (z i))
    (continuous_turn continuous_const (continuous_apply i))
    fun _ => injective_turn (single_dotProduct_single i) _

theorem total_turnedOn (ℓ : Framing F E (κ → Circle) (Speeds κ)) (s : Finset κ) (i : κ)
    (z : κ → Circle) (w : Speeds κ) : (ℓ.turnedOn s i).total z w =
      ℓ.total (s.piecewise z 1) (turn (Pi.single i 1) (z i) w) :=
  rfl

end Framing

end FurtherTheorems.TorusFrames
