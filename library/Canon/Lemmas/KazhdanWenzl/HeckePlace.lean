import Canon.Lemmas.Hecke.ShiftOne
import Canon.Lemmas.KazhdanWenzl.PowerHecke

/-!
# Hecke homomorphisms onto tensor powers, the tower maps and the shift

Let `φ m` be algebra homomorphisms from the Hecke algebras `H_m(q)` to the endomorphism algebras
of the tensor powers of an object `X`, sending the generator `T i` to `q - (1 + q) e` with an
endomorphism `e` of `X ⊗ X` placed on the factors `i + 1`, `i + 2`.

* `KazhdanWenzl.hom_incl_of_ePlace`: the tower map `H_m → H_(m+1)` becomes tensoring with `X`
  on the right.
* `KazhdanWenzl.hom_shiftOne_of_ePlace`: the shift by one strand `H_m → H_(m+1)` becomes
  tensoring with `X` on the left.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : C}
  {e : X ⊗ X ⟶ X ⊗ X} {q : k}
  (φ : ∀ m, HeckeAlgebraB k (q - 1) q m →ₐ[k] End (lpow X m))

include φ in
/-- Homomorphisms from the Hecke algebras to the endomorphism algebras of the tensor powers of
`X` that send the generators to `q - (1 + q) e`, with `e` on the corresponding factors, turn the
tower maps of the Hecke algebras into tensoring with `X` on the right. -/
theorem hom_incl_of_ePlace
    (hT : ∀ (m : ℕ) (i : Fin (m - 1)), φ m (HeckeAlgebraB.T (q - 1) q i) =
      q • 𝟙 (lpow X m) - (1 + q) • ePlace e m i)
    (m : ℕ) (x : HeckeAlgebraB k (q - 1) q m) :
    φ (m + 1) (HeckeAlgebraB.incl (q - 1) q (Nat.le_succ m) x) = φ m x ▷ X := by
  have key : (φ (m + 1)).comp (HeckeAlgebraB.incl (q - 1) q (Nat.le_succ m)) =
      (whiskerRightAlgHom k (lpow X m) X).comp (φ m) := by
    refine HeckeAlgebraB.algHom_ext (q - 1) q fun i => ?_
    have hi : (i : ℕ) + 2 ≤ m := by
      have := i.isLt
      omega
    rw [AlgHom.comp_apply, AlgHom.comp_apply, HeckeAlgebraB.incl_T, hT, hT, Fin.val_castLE]
    change _ = whiskerRightAlgHom k (lpow X m) X
      (q • (1 : End (lpow X m)) - (1 + q) • (show End (lpow X m) from ePlace e m i))
    rw [map_sub, map_smul, map_smul, map_one, whiskerRightAlgHom_apply, ← ePlace_succ e hi]
    rfl
  exact congrArg (fun f => f x) key

include φ in
/-- Homomorphisms from the Hecke algebras to the endomorphism algebras of the tensor powers of
`X` that send the generators to `q - (1 + q) e`, with `e` on the corresponding factors, turn the
shift by one strand of the Hecke algebras into tensoring with `X` on the left. -/
theorem hom_shiftOne_of_ePlace
    (hT : ∀ (m : ℕ) (i : Fin (m - 1)), φ m (HeckeAlgebraB.T (q - 1) q i) =
      q • 𝟙 (lpow X m) - (1 + q) • ePlace e m i)
    (m : ℕ) (x : HeckeAlgebraB k (q - 1) q m) :
    φ (m + 1) (HeckeAlgebraB.shiftOne (q - 1) q m x) = shiftL (φ m x) := by
  have key : (φ (m + 1)).comp (HeckeAlgebraB.shiftOne (q - 1) q m) =
      (shiftLAlgHom k X m).comp (φ m) := by
    refine HeckeAlgebraB.algHom_ext (q - 1) q fun i => ?_
    have hi : (i : ℕ) + 2 ≤ m := by
      have := i.isLt
      omega
    rw [AlgHom.comp_apply, AlgHom.comp_apply, HeckeAlgebraB.shiftOne_T, hT, hT,
      HeckeAlgebraB.shiftOneIdx_val]
    change _ = shiftLAlgHom k X m
      (q • (1 : End (lpow X m)) - (1 + q) • (show End (lpow X m) from ePlace e m i))
    rw [map_sub, map_smul, map_smul, map_one, shiftLAlgHom_apply, shiftL_ePlace e hi]
    rfl
  exact congrArg (fun f => f x) key

end KazhdanWenzl
