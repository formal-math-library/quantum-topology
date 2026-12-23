import Canon.Lemmas.FoamCategories.Kirby.SymmetrizerAbsorption
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Symmetrizers under functors and cups

In a linear category, additive functors carry the symmetrizing idempotent of parallel strands to
that of the images of their turnbacks, and a cup on two neighbouring strands is killed by the
symmetrizer of the bundle containing it.

## Main results

* `FoamCat.Kirby.TLElements.map_symmetrizer`: additive functors preserve symmetrizers.
* `FoamCat.Kirby.TLElements.comp_symmetrizer_eq_zero`: symmetrizers kill cups.
-/

namespace FoamCat.Kirby.TLElements

open CategoryTheory

section Category

variable {C : Type*} [Category C] [Preadditive C] {n : ℕ} {X Y : C} (k : Type*) [Field k]
  [Linear k C]

/-- An additive functor carries the Temperley–Lieb relations along. -/
theorem map_of_additive {D : Type*} [Category D] [Preadditive D] (G : C ⥤ D) [G.Additive]
    {e : Fin n → End X} (he : TLElements e) : TLElements fun i => G.mapEnd X (e i) where
  sq i := by
    rw [← map_mul, he.sq, two_mul, two_mul]
    exact G.map_add
  zigzag_right i j h := by rw [← map_mul, ← map_mul, he.zigzag_right i j h]
  zigzag_left i j h := by rw [← map_mul, ← map_mul, he.zigzag_left i j h]
  comm i j h := by rw [← map_mul, ← map_mul, he.comm i j h]

variable [CharZero k]

/-- An additive functor into a linear category carries the symmetrizer to the symmetrizer of the
images of the turnbacks. -/
theorem map_symmetrizer {D : Type*} [Category D] [Preadditive D] [Linear k D]
    (G : C ⥤ D) [G.Additive] {e : Fin n → End X} (he : TLElements e) :
    G.map (End.asHom (he.symmetrizer k)) =
      End.asHom ((he.map_of_additive G).symmetrizer k) := by
  have hw : (G.mapEnd X).comp he.permHom = (he.map_of_additive G).permHom :=
    (he.map_of_additive G).permHom_unique _ fun i => by
      rw [MonoidHom.comp_apply, he.permHom_swap]
      change G.map (𝟙 X - End.asHom (e i)) = 𝟙 (G.obj X) - G.map (End.asHom (e i))
      rw [G.map_sub, G.map_id]
  have hne : (Nat.factorial (n + 1) : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h := congrArg (fun f => G.map f) (show Nat.factorial (n + 1) •
      End.asHom (he.symmetrizer k) = ∑ w, End.asHom (he.permHom w) by
    rw [← Nat.cast_smul_eq_nsmul k]
    change (Nat.factorial (n + 1) : k) • ((Nat.factorial (n + 1) : k)⁻¹ •
      ∑ w, End.asHom (he.permHom w)) = _
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul])
  rw [Functor.map_nsmul, G.map_sum, ← Nat.cast_smul_eq_nsmul k,
    ← eq_inv_smul_iff₀ hne] at h
  rw [h, symmetrizer, ← hw]
  rfl

/-- A map that doubles under a turnback, as a cup does under the turnback below it, is killed
by the symmetrizer. -/
theorem comp_symmetrizer_eq_zero {e : Fin n → End Y} (he : TLElements e) (c : X ⟶ Y) (i : Fin n)
    (hc : c ≫ End.asHom (e i) = c + c) : c ≫ End.asHom (he.symmetrizer k) = 0 := by
  have h : c ≫ End.asHom (e i) ≫ End.asHom (he.symmetrizer k) = 0 := by
    have h' : End.asHom (e i) ≫ End.asHom (he.symmetrizer k) = 0 := he.symmetrizer_mul_e k i
    rw [h', Limits.comp_zero]
  rw [← Category.assoc, hc, Preadditive.add_comp, ← two_nsmul,
    ← Nat.cast_smul_eq_nsmul k] at h
  simpa using (smul_eq_zero.mp h).resolve_left two_ne_zero

end Category

end FoamCat.Kirby.TLElements

namespace FoamCat.Kirby.TLTwo

open CategoryTheory

variable {C : Type*} [Category C] [Preadditive C] {n : ℕ} {X Y : C} (k : Type*) [Field k]
  [Linear k C] [CharZero k]

/-- An additive functor into a linear category carries the symmetrizer to the symmetrizer of the
images of the turnbacks. -/
theorem map_symmetrizer {D : Type*} [Category D] [Preadditive D] [Linear k D]
    (G : C ⥤ D) [G.Additive] {e : Fin n → End X} (he : TLTwo e) :
    G.map (End.asHom (he.symmetrizer k)) =
      End.asHom ((he.elements.map_of_additive G).symmetrizer k) :=
  he.elements.map_symmetrizer k G

/-- A map that doubles under a turnback is killed by the symmetrizer. -/
theorem comp_symmetrizer_eq_zero {e : Fin n → End Y} (he : TLTwo e) (c : X ⟶ Y) (i : Fin n)
    (hc : c ≫ End.asHom (e i) = c + c) : c ≫ End.asHom (he.symmetrizer k) = 0 :=
  he.elements.comp_symmetrizer_eq_zero k c i hc

end FoamCat.Kirby.TLTwo
