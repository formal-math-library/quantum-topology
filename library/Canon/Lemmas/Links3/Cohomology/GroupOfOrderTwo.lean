/-
The group algebra of the group of order two over the field with two elements.
-/
import Canon.RingTheory.Bialgebra.ExtAlgebra
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.LocalRing.Module

/-!
# The group algebra of the group of order two in characteristic two

* `Published3.GroupOfOrderTwo.exists_shortExact`: the exact sequence `0 → k → k[ℤ/2] → k → 0`.
* `Published3.GroupOfOrderTwo.even_finrank_of_projective`: the algebra is local, so a projective
  module has even dimension.
-/

noncomputable section

open CategoryTheory Bialgebra
open Coalgebra (counit)
open scoped ModuleCat

namespace Published3.GroupOfOrderTwo

/-- The group algebra. -/
abbrev A : Type := MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))

/-- The element of order two. -/
def g : A := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1

/-- The square of `g` is `1`. -/
theorem g_mul_g : g * g = 1 := by
  rw [g, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]
  rfl

/-- The elements of the algebra are the sums `r + s g`. -/
theorem exists_coord (y : A) : ∃ r s : ZMod 2, y = r • 1 + s • g := by
  induction y using MonoidAlgebra.induction_on with
  | of a =>
    fin_cases a
    · exact ⟨1, 0, by simp; rfl⟩
    · exact ⟨0, 1, by simp [g]; rfl⟩
  | add y z hy hz =>
    obtain ⟨r, s, rfl⟩ := hy
    obtain ⟨r', s', rfl⟩ := hz
    exact ⟨r + r', s + s', by simp only [add_smul]; abel⟩
  | smul t y hy =>
    obtain ⟨r, s, rfl⟩ := hy
    exact ⟨t * r, t * s, by simp only [smul_add, smul_smul]⟩

/-- The counit sends `r + s g` to `r + s`. -/
theorem counit_coord (r s : ZMod 2) : counit (R := ZMod 2) (r • (1 : A) + s • g) = r + s := by
  simp [g]

/-- The product of an element with `1 + g` depends on its counit only. -/
theorem mul_one_add_g (y : A) : y * (1 + g) = counit (R := ZMod 2) y • (1 + g) := by
  obtain ⟨r, s, rfl⟩ := exists_coord y
  rw [counit_coord]
  simp only [add_mul, mul_add, smul_mul_assoc, one_mul, mul_one, g_mul_g, add_smul, smul_add]
  abel

/-- The multiple of `1 + g` by a nonzero scalar is not zero. -/
theorem smul_one_add_g_eq_zero {r : ZMod 2} (hr : r • (1 + g) = 0) : r = 0 := by
  have h : (r • (1 + g)).coeff 1 = r := by simp [g]
  rw [← h, hr]
  rfl

/-- The exact sequence `0 → k → k[ℤ/2] → k → 0` in characteristic two: the first map sends `1` to
`1 + g`, the second is the counit. -/
theorem exists_shortExact :
    ∃ (i : trivialModule (ZMod 2) A ⟶ ModuleCat.of A A)
      (p : ModuleCat.of A A ⟶ trivialModule (ZMod 2) A) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact := by
  let e := trivialModuleEquiv (ZMod 2) A
  let i : trivialModule (ZMod 2) A ⟶ ModuleCat.of A A :=
    ModuleCat.ofHom (X := trivialModule (ZMod 2) A) (Y := A)
      { toFun := fun c => e c • (1 + g)
        map_add' := fun a b => by rw [map_add, add_smul]
        map_smul' := fun a c => (congrArg (· • (1 + g)) (trivialModuleEquiv_smul a c)).trans (by
          show (counit (R := ZMod 2) a * e c) • (1 + g) = a * (e c • (1 + g))
          rw [mul_smul, smul_comm, ← mul_one_add_g, mul_smul_comm]) }
  let p : ModuleCat.of A A ⟶ trivialModule (ZMod 2) A :=
    ModuleCat.ofHom (X := A) (Y := trivialModule (ZMod 2) A)
      { toFun := fun y => e.symm (counit y)
        map_add' := fun a b => by rw [map_add, map_add]
        map_smul' := fun a y => e.injective (((e.apply_symm_apply _).trans (by
          rw [e.apply_symm_apply, smul_eq_mul, Bialgebra.counit_mul])).trans
            (trivialModuleEquiv_smul a (e.symm (counit y))).symm) }
  have h0 : ∀ r : ZMod 2, counit (R := ZMod 2) (r • ((1 : A) + g)) = 0 := fun r => by
    rw [smul_add, counit_coord]
    exact CharTwo.add_self_eq_zero r
  have hp : ∀ c, p.hom (i.hom c) = 0 := fun c => (congrArg e.symm (h0 (e c))).trans (map_zero _)
  refine ⟨i, p, ModuleCat.hom_ext (LinearMap.ext hp), ?_⟩
  refine ModuleCat.shortComplex_shortExact _ (fun y => ⟨fun hy => ?_, ?_⟩) ?_ fun c =>
    ⟨e c • (1 : A), ?_⟩
  · obtain ⟨r, s, rfl⟩ := exists_coord y
    have h1 : r + s = 0 := (counit_coord r s).symm.trans ((LinearEquiv.map_eq_zero_iff e.symm).1 hy)
    refine ⟨e.symm r, ?_⟩
    show e (e.symm r) • (1 + g) = _
    rw [LinearEquiv.apply_symm_apply, smul_add,
      (by decide : ∀ r s : ZMod 2, r + s = 0 → s = r) r s h1]
  · rintro ⟨c, rfl⟩
    exact hp c
  · exact (injective_iff_map_eq_zero i.hom).2 fun c hc =>
      (LinearEquiv.map_eq_zero_iff e).1 (smul_one_add_g_eq_zero hc)
  · show e.symm (counit (e c • (1 : A))) = c
    simp

/-- The free module of rank one is projective. -/
instance : Projective (ModuleCat.of A A) :=
  (IsProjective.iff_projective (R := A) A).1 inferInstance

/-- A finitely generated module has finite dimension. -/
theorem finite_of_finite (M : ModuleCat.{0} A) [Module.Finite A M] : Module.Finite (ZMod 2) M :=
  Module.Finite.trans A M

/-- The square of an element is its counit. -/
theorem mul_self (y : A) : y * y = algebraMap (ZMod 2) A (counit (R := ZMod 2) y) := by
  obtain ⟨r, s, rfl⟩ := exists_coord y
  have h : ∀ r s : ZMod 2, r * r + s * s = r + s ∧ r * s + s * r = 0 := by decide
  have h1 : (r • (1 : A) + s • g) * (r • 1 + s • g) =
      (r * r + s * s) • (1 : A) + (r * s + s * r) • g := by
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, g_mul_g, add_smul]
    abel
  rw [h1, (h r s).1, (h r s).2, zero_smul, add_zero, counit_coord, Algebra.algebraMap_eq_smul_one]

/-- The units are the elements with counit `1`. -/
theorem isUnit_iff (y : A) : IsUnit y ↔ counit (R := ZMod 2) y ≠ 0 := by
  refine ⟨fun h => (h.map (counitAlgHom (ZMod 2) A)).ne_zero, fun h => ?_⟩
  have h1 := mul_self y
  rw [(by decide : ∀ r : ZMod 2, r ≠ 0 → r = 1) _ h, map_one] at h1
  exact IsUnit.of_mul_eq_one y h1

instance : IsLocalRing A := by
  refine IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun a b hab => ?_
  rw [isUnit_iff] at hab ⊢
  rw [isUnit_iff, ← not_and_or]
  rintro ⟨ha, hb⟩
  exact hab (by rw [map_add, ha, hb, add_zero])

/-- A projective module of finite dimension has even dimension. -/
theorem even_finrank_of_projective (P : ModuleCat.{0} A) [Projective P] [Module.Finite (ZMod 2) P] :
    Even (Module.finrank (ZMod 2) P) := by
  have : Module.Projective A P := (IsProjective.iff_projective P).2 inferInstance
  have : Module.Finite A P := Module.Finite.of_restrictScalars_finite (ZMod 2) _ P
  have : Module.Free A P := Module.free_of_flat_of_isLocalRing
  rw [← Module.finrank_mul_finrank (ZMod 2) A P]
  refine Even.mul_right ?_ _
  rw [(MonoidAlgebra.coeffLinearEquiv (ZMod 2)).finrank_eq, Module.finrank_finsupp_self]
  exact even_two

end Published3.GroupOfOrderTwo

end
