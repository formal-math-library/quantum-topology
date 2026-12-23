/-
The Hecke maps of alcove Pieri systems at level one.
-/
import Canon.Lemmas.KazhdanWenzl.AlcoveLabels
import Canon.Lemmas.KazhdanWenzl.PieriCyclicType
import Canon.Lemmas.KazhdanWenzl.PieriScalar

/-!
# Alcove Pieri systems at level one

At level `1`, that is for `l = n + 1`, there is one alcove diagram with `m` cells for every `m`,
so the tensor powers of an object with an alcove Pieri system are simple and the Hecke algebras
act on them through the sign character (`KazhdanWenzl.PieriSystem.exists_heckeHom_of_subsingleton`).
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe w v u v' u'

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] {n : ℕ}

/-- **The Hecke maps at level `1`.** For alcove Pieri systems of cyclic type with `l = n + 1`
every tensor power of `X` is simple or zero; the Hecke algebras map onto the endomorphism
algebras of the tensor powers of `X` and of `X'` by `T_i ↦ -1`, with the same kernels, and the
unit objects are retracts of the `n`-th powers with `ν' ≫ ν = 𝟙 = φ 1`. -/
theorem PieriSystem.exists_heckeHom_of_alcove_level_one (hn : 2 ≤ n) {X : C} {X' : C'}
    (P : PieriSystem k X (Alc n (n + 1)) (Alc.edge n (n + 1)))
    (hP : P.IsCyclicType n (Alc.colLabel n (n + 1) (by omega) le_rfl))
    (P' : PieriSystem k X' (Alc n (n + 1)) (Alc.edge n (n + 1)))
    (hP' : P'.IsCyclicType n (Alc.colLabel n (n + 1) (by omega) le_rfl)) (t : k) :
    ∃ (φ : ∀ m, HeckeAlgebraB k (t - 1) t m →ₐ[k] End (lpow X m))
      (φ' : ∀ m, HeckeAlgebraB k (t - 1) t m →ₐ[k] End (lpow X' m)),
      (∀ (m : ℕ) (i : Fin (m - 1)), φ m (HeckeAlgebraB.T (t - 1) t i) =
        t • 𝟙 (lpow X m) - (1 + t) • ePlace (𝟙 (X ⊗ X)) m i) ∧
      (∀ (m : ℕ) (i : Fin (m - 1)), φ' m (HeckeAlgebraB.T (t - 1) t i) =
        t • 𝟙 (lpow X' m) - (1 + t) • ePlace (𝟙 (X' ⊗ X')) m i) ∧
      (∀ m, Function.Surjective (φ m)) ∧ (∀ m, Function.Surjective (φ' m)) ∧
      (∀ m x, φ m x = 0 ↔ φ' m x = 0) ∧
      ∃ (ν : 𝟙_ C ⟶ lpow X n) (ν' : lpow X n ⟶ 𝟙_ C)
        (μ : 𝟙_ C' ⟶ lpow X' n) (μ' : lpow X' n ⟶ 𝟙_ C'),
        ν ≫ ν' = 𝟙 (𝟙_ C) ∧ μ ≫ μ' = 𝟙 (𝟙_ C') ∧ ν' ≫ ν = φ n 1 ∧ μ' ≫ μ = φ' n 1 := by
  have := Alc.subsingleton_of_level_one n
  obtain ⟨p⟩ := Alc.nonempty_pieriPath n (n + 1) hn (by omega) n
    (Alc.colLabel n (n + 1) (by omega) le_rfl)
  exact P.exists_heckeHom_of_subsingleton P' p hP.det hP'.det t

end KazhdanWenzl
