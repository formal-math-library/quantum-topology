/-
The Hecke maps of an object whose tensor powers have only scalar endomorphisms.
-/
import Canon.Hecke.Tower
import Canon.Lemmas.KazhdanWenzl.PowerHecke

/-!
# Hecke maps for scalar endomorphism algebras

When every endomorphism of every tensor power of `X` is a scalar, the Hecke algebras act on the
tensor powers through the sign character `T_i ↦ -1`, which is `t - (1 + t) e_i` for the
identity `e` of `X ⊗ X`.

* `HeckeAlgebraB.signHom`: the algebra homomorphism `T_i ↦ -1` from the Hecke algebra with the
  quadratic relation `(g - t) (g + 1) = 0` to any algebra.
* `KazhdanWenzl.ePlace_id`: the identity of `X ⊗ X` placed on two factors of a tensor power is
  the identity.
* `KazhdanWenzl.signHom_surjective_of_scalar`, `KazhdanWenzl.signHom_eq_zero_iff`: if the
  endomorphisms of a tensor power are scalars, the sign homomorphism is onto its endomorphism
  algebra, and it kills an element exactly when the sign character does or the power is zero.
-/

universe w v u v' u'

namespace HeckeAlgebraB

variable {k : Type w} [CommRing k] (t : k) (A : Type*) [Ring A] [Algebra k A]

/-- The sign homomorphism of the Hecke algebra on `m` strands with the quadratic relation
`(g - t) (g + 1) = 0` into an algebra `A`: the algebra homomorphism that sends every generator
to `-1`. -/
noncomputable def signHom (m : ℕ) : HeckeAlgebraB k (t - 1) t m →ₐ[k] A :=
  lift (t - 1) t (fun _ => -1)
    (fun _ => by
      rw [Algebra.algebraMap_eq_smul_one, smul_neg, sub_smul, one_smul]
      simp)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- The sign homomorphism sends every generator to `-1`. -/
@[simp]
theorem signHom_T (m : ℕ) (i : Fin (m - 1)) : signHom t A m (T (t - 1) t i) = -1 :=
  lift_T _ _ _ _ _ _ i

/-- The sign homomorphism into an algebra is the sign character followed by the structure map
of the algebra. -/
theorem signHom_eq_algebraMap (m : ℕ) (x : HeckeAlgebraB k (t - 1) t m) :
    signHom t A m x = algebraMap k A (signHom t k m x) := by
  have key : signHom t A m = (Algebra.ofId k A).comp (signHom t k m) :=
    algHom_ext (t - 1) t fun i => by
      rw [AlgHom.comp_apply, signHom_T, signHom_T, map_neg, map_one]
  rw [key]
  rfl

end HeckeAlgebraB

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

section Place

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]

/-- The identity of `X ⊗ X` placed on the factors `i + 1` and `i + 2` of a tensor power is the
identity. -/
theorem ePlace_id (X : C) : ∀ {m i : ℕ}, i + 2 ≤ m → ePlace (𝟙 (X ⊗ X)) m i = 𝟙 (lpow X m)
  | 0, _, h => absurd h (by omega)
  | 1, _, h => absurd h (by omega)
  | m + 2, i, h => by
    by_cases hi : i = m
    · subst hi
      rw [ePlace_last, lastTwo_id]
    · rw [ePlace_succ _ (by omega), ePlace_id X (by omega), id_whiskerRight]

end Place

section Scalar

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']

/-- The sign homomorphism into the endomorphism algebra of a tensor power sends the `i`-th
generator to `t - (1 + t) e_i`, for the identity `e` of `X ⊗ X`. -/
theorem signHom_T_eq_ePlace (X : C) (t : k) (m : ℕ) (i : Fin (m - 1)) :
    HeckeAlgebraB.signHom t (End (lpow X m)) m (HeckeAlgebraB.T (t - 1) t i) =
      t • 𝟙 (lpow X m) - (1 + t) • ePlace (𝟙 (X ⊗ X)) m i := by
  have hi : (i : ℕ) + 2 ≤ m := by
    have := i.isLt
    omega
  rw [HeckeAlgebraB.signHom_T, ePlace_id X hi, add_smul, one_smul, sub_add_cancel_right]
  rfl

/-- If every endomorphism of the `m`-th tensor power is a scalar, the sign homomorphism is
onto its endomorphism algebra. -/
theorem signHom_surjective_of_scalar (X : C) (t : k) (m : ℕ)
    (hsc : ∀ f : lpow X m ⟶ lpow X m, ∃ c : k, f = c • 𝟙 (lpow X m)) :
    Function.Surjective (HeckeAlgebraB.signHom t (End (lpow X m)) m) := by
  intro f
  obtain ⟨c, hc⟩ := hsc f
  refine ⟨algebraMap k _ c, ?_⟩
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  exact hc.symm

/-- The sign homomorphism into the endomorphism algebra of a tensor power kills `x` exactly
when the sign character does or the tensor power is zero. -/
theorem signHom_eq_zero_iff (X : C) (t : k) (m : ℕ) (x : HeckeAlgebraB k (t - 1) t m) :
    HeckeAlgebraB.signHom t (End (lpow X m)) m x = 0 ↔
      HeckeAlgebraB.signHom t k m x = 0 ∨ 𝟙 (lpow X m) = 0 := by
  rw [HeckeAlgebraB.signHom_eq_algebraMap, Algebra.algebraMap_eq_smul_one]
  exact smul_eq_zero

end Scalar

end KazhdanWenzl
