/-
The Hecke algebra acting on the tensor powers of an object with a crossing relation.
-/
import Canon.Hecke.BraidHom
import Canon.Hecke.Tower
import Canon.Lemmas.Homfly.SkeinCategory.RowAlgebra
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The Hecke algebra on tensor powers

Let `Y` be an object of a linear braided category with `x⁻¹ c - x c⁻¹ = z` for its braiding `c`
with itself.  Then `T i ↦ x⁻¹ σ i` makes the Hecke algebra with `T² = z T + 1` act on `Y^{⊗n}`,
and the braid `b` is the image of the element `Homfly.crossingHom x z n b`.

## Main results

* `Homfly.crossingHom`: the braid group in the Hecke algebra by `σ i ↦ x T i`.
* `Homfly.heckeEnd`: the action.
* `Homfly.heckeEnd_crossingHom`: compatibility with the braids.
-/

open CategoryTheory MonoidalCategory BraidRep

universe w v u

noncomputable section

namespace Homfly

section Algebra

variable {R : Type w} [CommRing R] (x : Rˣ) (z : R) (n : ℕ)

/-- The generator scaled by `x`, as a unit of the Hecke algebra. -/
def crossingUnit (i : Fin (n - 1)) : (HeckeAlgebraB R z 1 n)ˣ :=
  Units.map (algebraMap R (HeckeAlgebraB R z 1 n)).toMonoidHom x *
    (letI : Invertible (1 : R) := invertibleOne; HeckeAlgebraB.unitT z 1 n i)

/-- The value of the scaled generator. -/
theorem crossingUnit_val (i : Fin (n - 1)) :
    (crossingUnit x z n i : HeckeAlgebraB R z 1 n) = (x : R) • HeckeAlgebraB.T z 1 i :=
  (Algebra.smul_def _ _).symm

/-- The braid group in the Hecke algebra with `T² = z T + 1`, by `σ i ↦ x T i`. -/
def crossingHom : Braid.BraidGroup n →* HeckeAlgebraB R z 1 n :=
  (Units.coeHom _).comp (Braid.BraidGroup.lift (crossingUnit x z n)
    (fun i j h => Units.ext (by
      simp only [Units.val_mul, crossingUnit_val, smul_mul_smul_comm]
      rw [HeckeAlgebraB.T_comm z 1 i j h]))
    (fun i j h => Units.ext (by
      simp only [Units.val_mul, crossingUnit_val, smul_mul_smul_comm]
      rw [HeckeAlgebraB.T_braid z 1 i j h.symm])))

/-- The image of a generator. -/
theorem crossingHom_σ (i : Fin (n - 1)) :
    crossingHom x z n (Braid.BraidGroup.σ i) = (x : R) • HeckeAlgebraB.T z 1 i := by
  rw [crossingHom, MonoidHom.comp_apply, Braid.BraidGroup.lift_σ]
  exact crossingUnit_val x z n i

end Algebra

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]

/-- The crossing relation holds for the generators on tensor powers. -/
theorem crossing_gen (x : Rˣ) (z : R) {Y : C}
    (hY : (↑x⁻¹ : R) • (β_ Y Y).hom - (x : R) • (β_ Y Y).inv = z • 𝟙 (Y ⊗ Y)) :
    ∀ (n : ℕ) (i : Fin n), (↑x⁻¹ : R) • (gen Y n i).hom - (x : R) • (gen Y n i).inv =
      z • 𝟙 (tensorPow Y (n + 1))
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      have h := congrArg (fun g => (α_ Y Y (tensorPow Y n)).inv ≫ g ▷ tensorPow Y n ≫
        (α_ Y Y (tensorPow Y n)).hom) hY
      simp only [sub_eq_add_neg, MonoidalPreadditive.add_whiskerRight, ← neg_smul,
        MonoidalLinear.smul_whiskerRight, id_whiskerRight, Preadditive.add_comp,
        Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
        Iso.inv_hom_id] at h
      have hi : (braidFirst Y (tensorPow Y n)).inv = (α_ Y Y (tensorPow Y n)).inv ≫
          (β_ Y Y).inv ▷ tensorPow Y n ≫ (α_ Y Y (tensorPow Y n)).hom := by simp [braidFirst]
      simp only [gen_zero]
      rw [hi, sub_eq_add_neg]
      simp only [neg_smul] at h
      exact h
    | succ j =>
      have h := congrArg (fun g => Y ◁ g) (crossing_gen x z hY n j)
      simp only [sub_eq_add_neg, MonoidalPreadditive.whiskerLeft_add, ← neg_smul,
        MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id] at h
      rw [sub_eq_add_neg, ← neg_smul]
      exact h

variable (x : Rˣ) (z : R) (Y : C)
  (hY : (↑x⁻¹ : R) • (β_ Y Y).hom - (x : R) • (β_ Y Y).inv = z • 𝟙 (Y ⊗ Y))

include hY in
/-- The quadratic relation of the scaled generators. -/
theorem quadratic_rep (n : ℕ) (i : Fin (n - 1)) :
    ((↑x⁻¹ : R) • End.of (rep Y n (Braid.BraidGroup.σ i)).hom) *
        ((↑x⁻¹ : R) • End.of (rep Y n (Braid.BraidGroup.σ i)).hom) =
      z • ((↑x⁻¹ : R) • End.of (rep Y n (Braid.BraidGroup.σ i)).hom) +
        algebraMap R (End (tensorPow Y n)) 1 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [rep_σ Y m i, map_one]
    show ((↑x⁻¹ : R) • (gen Y m i).hom) ≫ ((↑x⁻¹ : R) • (gen Y m i).hom) =
      z • (↑x⁻¹ : R) • (gen Y m i).hom + 𝟙 _
    have h := congrArg (fun g => ((↑x⁻¹ : R) • (gen Y m i).hom) ≫ g) (crossing_gen x z hY m i)
    simp only [Preadditive.comp_sub, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
      smul_smul, Units.mul_inv, one_smul] at h
    rw [sub_eq_iff_eq_add] at h
    simp only [Linear.comp_smul, Linear.smul_comp, smul_smul]
    exact h.trans (congrArg _ (gen Y m i).hom_inv_id)

/-- **The action of the Hecke algebra on a tensor power.** -/
def heckeEnd (n : ℕ) : HeckeAlgebraB R z 1 n →ₐ[R] End (tensorPow Y n) :=
  HeckeAlgebraB.lift z 1 (fun i => (↑x⁻¹ : R) • End.of (rep Y n (Braid.BraidGroup.σ i)).hom)
    (quadratic_rep x z Y hY n)
    (fun i j h => by
      simp only [smul_mul_smul_comm]
      refine congrArg (_ • ·) (congrArg (fun g : Aut (tensorPow Y n) => End.of g.hom)
        (show _ * _ * _ = _ * _ * _ from ?_))
      simp only [← map_mul]
      rw [Braid.BraidGroup.σ_braid h.symm])
    (fun i j h => by
      simp only [smul_mul_smul_comm]
      refine congrArg (_ • ·) (congrArg (fun g : Aut (tensorPow Y n) => End.of g.hom)
        (show _ * _ = _ * _ from ?_))
      simp only [← map_mul]
      rw [Braid.BraidGroup.σ_comm h])

/-- The action of a generator. -/
theorem heckeEnd_T (n : ℕ) (i : Fin (n - 1)) :
    heckeEnd x z Y hY n (HeckeAlgebraB.T z 1 i) =
      (↑x⁻¹ : R) • End.of (rep Y n (Braid.BraidGroup.σ i)).hom :=
  HeckeAlgebraB.lift_T _ _ _ _ _ _ i

/-- **The braids are in the image.** -/
theorem heckeEnd_crossingHom (n : ℕ) (b : Braid.BraidGroup n) :
    heckeEnd x z Y hY n (crossingHom x z n b) = End.of (rep Y n b).hom := by
  let e : Aut (tensorPow Y n) →* End (tensorPow Y n) :=
    { toFun := fun g => End.of g.hom, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let f : Braid.BraidGroup n →* (End (tensorPow Y n))ˣ :=
    ((heckeEnd x z Y hY n : HeckeAlgebraB R z 1 n →* End (tensorPow Y n)).comp
      (crossingHom x z n)).toHomUnits
  have h : f = (e.comp (rep Y n)).toHomUnits := by
    refine Braid.BraidGroup.hom_ext fun i => Units.ext ?_
    show heckeEnd x z Y hY n (crossingHom x z n (Braid.BraidGroup.σ i)) = _
    rw [crossingHom_σ, map_smul, heckeEnd_T, smul_smul, Units.mul_inv, one_smul]
    rfl
  exact congrArg Units.val (DFunLike.congr_fun h b)

end Homfly

end
