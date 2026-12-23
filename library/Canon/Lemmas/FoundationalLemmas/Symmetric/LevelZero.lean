import Canon.Lemmas.FoundationalLemmas.Symmetric.TrivialStructure

/-!
# Symmetric spectra supported in level zero

For a pointed set `(K, k₀)`, the symmetric spectrum with the discrete simplicial set `K` in level
`0` and a point in every higher level. It separates the axioms of bimorphisms and ring spectra.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace FoundationalLemmas.Symmetric

variable (K : Type u) (k₀ : K)

/-- The levels of the spectrum supported in level zero: `K`, then points. -/
def levelZeroLevel : ℕ → SSet.{u}
  | 0 => (CategoryTheory.Functor.const _).obj K
  | _ + 1 => 𝟙_ SSet.{u}

/-- The higher levels are points. -/
instance subsingleton_levelZeroLevel_succ (n : ℕ) (j : SimplexCategoryᵒᵖ) :
    Subsingleton ((levelZeroLevel K (n + 1)).obj j) :=
  inferInstanceAs (Subsingleton PUnit.{u + 1})

/-- The basepoints of `levelZeroLevel`: `k₀` in level zero. -/
def levelZeroBase : ∀ n, 𝟙_ SSet.{u} ⟶ levelZeroLevel K n
  | 0 => { app := fun _ => TypeCat.ofHom fun _ => k₀
           naturality := fun _ _ _ => rfl }
  | _ + 1 => 𝟙 _

/-- The spectrum with the discrete simplicial set `K` in level zero and points above. -/
def levelZero : SSet.SymmetricSpectrum.{u} :=
  trivialStructure (levelZeroLevel K) (levelZeroBase K k₀) (fun _ => 1)
    fun _ _ => Category.comp_id _

/-- All simplices of a level above zero of `levelZero` are equal. -/
theorem levelZero_ext {n : ℕ} (hn : n ≠ 0) {j : SimplexCategoryᵒᵖ}
    (x y : ((levelZero K k₀).X n).obj j) : x = y := by
  match n, hn with
  | n + 1, _ => exact @Subsingleton.elim _ (subsingleton_levelZeroLevel_succ K n j) _ _

variable {K} {L M : Type u}

/-- A pairing `K × L → M` in level zero, collapsed to a point above. -/
def levelZeroPairing (f : K → L → M) :
    ∀ p q k, p + q = k → (levelZeroLevel K p ⊗ levelZeroLevel L q ⟶ levelZeroLevel M k)
  | 0, 0, 0, _ => { app := fun _ => TypeCat.ofHom fun x => f x.1 x.2
                    naturality := fun _ _ _ => rfl }
  | _, _, _ + 1, _ => toUnit _
  | _ + 1, _, 0, h => absurd h (by omega)
  | _, _ + 1, 0, h => absurd h (by omega)

end FoundationalLemmas.Symmetric
