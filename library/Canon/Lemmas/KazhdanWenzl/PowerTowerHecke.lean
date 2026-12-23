import Canon.Lemmas.KazhdanWenzl.PowerHecke
import Canon.Lemmas.KazhdanWenzl.PowerTower
import Canon.Lemmas.KazhdanWenzl.TowerHecke

/-!
# The Hecke homomorphisms of the tower of the tensor powers

Let `X` be an object of a linear monoidal category over a field and `e` an endomorphism of
`X ⊗ X`. For a tower, in the sense of `KazhdanWenzl.Tower`, on the endomorphism algebras of the
left-normed tensor powers of `X`, whose inclusions are `f ↦ f ▷ X` and whose idempotents are
`e` on the last two factors (such as `KazhdanWenzl.powerTower`), the idempotents of the levels
are `e` placed on two neighbouring factors, and the Hecke homomorphisms of the tower send the
generators to `q - (1 + q) e` on two neighbouring factors.

* `KazhdanWenzl.Tower.ePos_eq_ePlace`: `T.ePos m i = ePlace e m i`.
* `KazhdanWenzl.Tower.heckeHom_T_eq_ePlace`: the Hecke homomorphism sends the `i`-th generator
  to `q - (1 + q) e`, with `e` on the factors `i + 1` and `i + 2`.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : C}

namespace Tower

variable (T : Tower k (fun m => End (lpow X m))) (e : X ⊗ X ⟶ X ⊗ X)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- In a tower on the endomorphism algebras of the tensor powers of `X` whose inclusions are
`f ↦ f ▷ X` and whose idempotents are `e` on the last two factors, the idempotent of level `m`
on the strands `i + 1` and `i + 2` is `e` placed on the factors `i + 1` and `i + 2`. -/
theorem ePos_eq_ePlace (hι : ∀ (m : ℕ) (a : End (lpow X m)), T.ι m a = a ▷ X)
    (hT : ∀ m, T.e m = lastTwo e (lpow X m)) : ∀ m i : ℕ, T.ePos m i = ePlace e m i
  | 0, _ => rfl
  | 1, i => by
    rw [T.ePos_succ_of_ne (Nat.succ_ne_zero i), ePos_zero, map_zero]
    rfl
  | m + 2, i => by
    by_cases h : i = m
    · subst h
      rw [ePos_last, hT, ePlace_last]
    · rw [T.ePos_succ_of_ne (by omega), hι, ePos_eq_ePlace hι hT (m + 1) i]
      change _ = if i = m then lastTwo e (lpow X m) else ePlace e (m + 1) i ▷ X
      rw [if_neg h]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The Hecke homomorphism of a tower on the endomorphism algebras of the tensor powers of `X`,
with inclusions `f ↦ f ▷ X` and idempotents `e` on the last two factors, sends the `i`-th
generator to `q - (1 + q) e`, with `e` placed on the factors `i + 1` and `i + 2`. -/
theorem heckeHom_T_eq_ePlace (hι : ∀ (m : ℕ) (a : End (lpow X m)), T.ι m a = a ▷ X)
    (hT : ∀ m, T.e m = lastTwo e (lpow X m)) (q : k) (hq : T.τ * (1 + q) ^ 2 = q) (m : ℕ)
    (i : Fin (m - 1)) :
    T.heckeHom q hq m (HeckeAlgebraB.T (q - 1) q i) =
      q • 𝟙 (lpow X m) - (1 + q) • ePlace e m i := by
  rw [heckeHom_T, T.ePos_eq_ePlace e hι hT]
  rfl

end Tower

end KazhdanWenzl
