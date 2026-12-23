/-
Skein functions on the braid group descend to the Hecke algebra.
-/
import Canon.Hecke.BraidHom
import Canon.Lemmas.Braid.Stabilisation
import Canon.Lemmas.Hecke.Generators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Skein functions on the braid group descend to the Hecke algebra

Let `π : B_n → H_n` be a monoid homomorphism from Artin's braid group to the Hecke algebra with
quadratic relation `T² = a T + 1` that sends each Artin generator `σ i` to `T i`.

* `HeckeAlgebraB.span_range_of_map_σ`: the images of the braids span the Hecke algebra.

The linear map is obtained from the action of the Hecke algebra on the module of all functions
with the skein relation, where `T i` acts as right translation by `σ i`.

The second half of the file applies this to `HeckeAlgebraB.braidHom` and to functions on the braids
with any number of strands:

* `HeckeAlgebraB.braidHom_σ`, `HeckeAlgebraB.braidHom_σ_inv`, `HeckeAlgebraB.incl_braidHom`: the
  values of the canonical homomorphism on generators and its compatibility with the towers.
* `HeckeAlgebraB.map_mul_comm_of_map_σ`: a linear map that is a class function on the images of the
  braids is a trace.
-/

open Braid

namespace FurtherProofs.RationalSurgery.HeckeAlgebraB

open _root_.HeckeAlgebraB

variable {R : Type*} [CommRing R] (a : R) (n : ℕ)

/-- The Hecke algebra is spanned by the images of the braids under a monoid homomorphism that
sends the Artin generators to the generators. -/
theorem span_range_of_map_σ (π : BraidGroup n →* HeckeAlgebraB R a 1 n)
    (hπ : ∀ i, π (BraidGroup.σ i) = T a 1 i) : Submodule.span R (Set.range π) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using Induced.induction_left with
  | h1 => exact Submodule.subset_span ⟨1, map_one π⟩
  | hadd x y hx hy => exact Submodule.add_mem _ hx hy
  | hsmul r x hx => exact Submodule.smul_mem _ r hx
  | hmul i x hx =>
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨β, rfl⟩ := hy
      exact Submodule.subset_span ⟨BraidGroup.σ i * β, by rw [map_mul, hπ]⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy

/-- Two linear maps on the Hecke algebra that agree on the images of all braids are equal. -/
theorem linearMap_ext_of_map_σ {M : Type*} [AddCommMonoid M] [Module R M]
    (π : BraidGroup n →* HeckeAlgebraB R a 1 n) (hπ : ∀ i, π (BraidGroup.σ i) = T a 1 i)
    {f g : HeckeAlgebraB R a 1 n →ₗ[R] M} (h : ∀ β : BraidGroup n, f (π β) = g (π β)) :
    f = g := by
  apply LinearMap.ext_on (span_range_of_map_σ a n π hπ)
  rintro _ ⟨β, rfl⟩
  exact h β

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- The module of the functions `f` on the braid group that satisfy the skein relation
`f (x σᵢ y) - f (x σᵢ⁻¹ y) = a • f (x y)`. -/
def skeinFunctions : Submodule R (BraidGroup n → M) where
  carrier := {f | ∀ (x y : BraidGroup n) (i : Fin (n - 1)),
    f (x * BraidGroup.σ i * y) - f (x * (BraidGroup.σ i)⁻¹ * y) = a • f (x * y)}
  add_mem' {f g} hf hg x y i := by
    simp only [Pi.add_apply, smul_add, ← hf x y i, ← hg x y i]
    abel
  zero_mem' x y i := by simp
  smul_mem' r f hf x y i := by
    simp only [Pi.smul_apply, ← smul_sub, hf x y i, smul_comm r a]

/-- Right translation by a braid, on the functions that satisfy the skein relation. -/
def skeinTranslate : BraidGroup n →* Module.End R (skeinFunctions (M := M) a n) where
  toFun g :=
    { toFun := fun f => ⟨fun x => f.1 (x * g), fun x y i => by
        simpa only [mul_assoc] using f.2 x (y * g) i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f x
    simp
  map_mul' g₁ g₂ := by
    ext f x
    simp [mul_assoc]

theorem skeinTranslate_apply (g : BraidGroup n) (f : skeinFunctions (M := M) a n)
    (x : BraidGroup n) : (skeinTranslate a n g f).1 x = f.1 (x * g) :=
  rfl

/-- The action of the Hecke algebra on the functions that satisfy the skein relation: the
generator `T i` acts as right translation by `σ i`. -/
noncomputable def skeinAction :
    HeckeAlgebraB R a 1 n →ₐ[R] Module.End R (skeinFunctions (M := M) a n) :=
  lift a 1 (fun i => skeinTranslate a n (BraidGroup.σ i))
    (fun i => by
      ext f x
      have := f.2 x (BraidGroup.σ i) i
      rw [inv_mul_cancel_right, sub_eq_iff_eq_add] at this
      simp [skeinTranslate_apply, this])
    (fun i j h => by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, BraidGroup.σ_braid h.symm])
    (fun i j h => by rw [← map_mul, ← map_mul, BraidGroup.σ_comm h])

/-- The image of a braid acts as right translation by the braid. -/
theorem skeinAction_apply_of_map_σ (π : BraidGroup n →* HeckeAlgebraB R a 1 n)
    (hπ : ∀ i, π (BraidGroup.σ i) = T a 1 i) (β : BraidGroup n) :
    skeinAction (M := M) a n (π β) = skeinTranslate a n β := by
  have h : ((skeinAction (M := M) a n).toMonoidHom.comp π).toHomUnits =
      (skeinTranslate a n).toHomUnits := by
    apply BraidGroup.hom_ext
    intro i
    ext1
    simp [skeinAction, lift_T, hπ]
  have := congrArg (fun φ => (φ β : Module.End R (skeinFunctions (M := M) a n))) h
  simpa using this

/-- The linear map on the Hecke algebra defined by a function on the braid group that satisfies
the skein relation: the value at the trivial braid of the function moved by the action. -/
noncomputable def skeinDescent (f : skeinFunctions (M := M) a n) :
    HeckeAlgebraB R a 1 n →ₗ[R] M where
  toFun u := (skeinAction a n u f).1 1
  map_add' u v := by simp
  map_smul' r u := by simp

/-- On the image of a braid the linear map of a function is the value of the function. -/
theorem skeinDescent_apply_of_map_σ (π : BraidGroup n →* HeckeAlgebraB R a 1 n)
    (hπ : ∀ i, π (BraidGroup.σ i) = T a 1 i) (f : skeinFunctions (M := M) a n)
    (β : BraidGroup n) : skeinDescent a n f (π β) = f.1 β := by
  simp [skeinDescent, skeinAction_apply_of_map_σ a n π hπ, skeinTranslate_apply]

end FurtherProofs.RationalSurgery.HeckeAlgebraB

namespace FurtherProofs.RationalSurgery.HeckeAlgebraB

open _root_.HeckeAlgebraB

section BraidHom

variable {R : Type*} [CommRing R] (a b : R) [Invertible b] {n : ℕ}

/-- The canonical homomorphism sends each Artin generator to the generator with the same
index. -/
theorem braidHom_σ (i : Fin (n - 1)) : braidHom a b n (BraidGroup.σ i) = T a b i := by
  simp only [braidHom, braidUnitHom, MonoidHom.comp_apply, BraidGroup.lift_σ]
  rfl

/-- The canonical homomorphisms commute with the inclusions of the two towers. -/
theorem incl_braidHom (β : BraidGroup n) :
    incl a b (Nat.le_succ n) (braidHom a b n β) =
      braidHom a b (n + 1) (BraidGroup.inclSucc n β) := by
  have h : (Units.map (incl a b (Nat.le_succ n)).toMonoidHom).comp (braidUnitHom a b n) =
      (braidUnitHom a b (n + 1)).comp (BraidGroup.inclSucc n) :=
    BraidGroup.hom_ext fun i => Units.ext (by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Units.coe_map, BraidGroup.inclSucc_σ]
      show incl a b (Nat.le_succ n) (braidHom a b n (BraidGroup.σ i)) =
        braidHom a b (n + 1) (BraidGroup.σ _)
      rw [braidHom_σ, braidHom_σ]
      simp only [incl, lift_T]
      rfl)
  exact congrArg (fun f : BraidGroup n →* (HeckeAlgebraB R a b (n + 1))ˣ =>
    ((f β : (HeckeAlgebraB R a b (n + 1))ˣ) : HeckeAlgebraB R a b (n + 1))) h

end BraidHom

end FurtherProofs.RationalSurgery.HeckeAlgebraB

namespace FurtherProofs.RationalSurgery.HeckeAlgebraB

open _root_.HeckeAlgebraB

section Trace

variable {R : Type*} [CommRing R] (a : R) (n : ℕ) {M : Type*} [AddCommMonoid M] [Module R M]

/-- The linear map `x ↦ t (x * c)` on the Hecke algebra, for a linear map `t` and an element
`c`. -/
def compMulRight (t : HeckeAlgebraB R a 1 n →ₗ[R] M) (c : HeckeAlgebraB R a 1 n) :
    HeckeAlgebraB R a 1 n →ₗ[R] M where
  toFun x := t (x * c)
  map_add' x y := by rw [add_mul, map_add]
  map_smul' r x := by rw [smul_mul_assoc, map_smul, RingHom.id_apply]

/-- The linear map `x ↦ t (c * x)` on the Hecke algebra, for a linear map `t` and an element
`c`. -/
def compMulLeft (t : HeckeAlgebraB R a 1 n →ₗ[R] M) (c : HeckeAlgebraB R a 1 n) :
    HeckeAlgebraB R a 1 n →ₗ[R] M where
  toFun x := t (c * x)
  map_add' x y := by rw [mul_add, map_add]
  map_smul' r x := by rw [mul_smul_comm, map_smul, RingHom.id_apply]

/-- A linear map on the Hecke algebra that takes the same value on the images of `α * β` and of
`β * α`, for all braids `α` and `β`, is a trace. -/
theorem map_mul_comm_of_map_σ (π : BraidGroup n →* HeckeAlgebraB R a 1 n)
    (hπ : ∀ i, π (BraidGroup.σ i) = T a 1 i) (t : HeckeAlgebraB R a 1 n →ₗ[R] M)
    (h : ∀ α β : BraidGroup n, t (π (α * β)) = t (π (β * α))) (x y : HeckeAlgebraB R a 1 n) :
    t (x * y) = t (y * x) := by
  have hB : ∀ (β : BraidGroup n) (x : HeckeAlgebraB R a 1 n), t (x * π β) = t (π β * x) := by
    intro β x
    have e : compMulRight a n t (π β) = compMulLeft a n t (π β) :=
      linearMap_ext_of_map_σ a n π hπ fun α => by
        show t (π α * π β) = t (π β * π α)
        rw [← map_mul, ← map_mul, h]
    exact congrArg (fun f : HeckeAlgebraB R a 1 n →ₗ[R] M => f x) e
  have e : compMulLeft a n t x = compMulRight a n t x :=
    linearMap_ext_of_map_σ a n π hπ fun β => hB β x
  exact congrArg (fun f : HeckeAlgebraB R a 1 n →ₗ[R] M => f y) e

end Trace

end FurtherProofs.RationalSurgery.HeckeAlgebraB
