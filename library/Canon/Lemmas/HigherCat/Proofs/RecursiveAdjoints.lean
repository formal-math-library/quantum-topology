/-
Adjoints in the levels of a complete n-fold Segal space are adjoints in homotopy 2-categories.
-/
import Canon.CobordismLurie.RecursiveAdjoints.Proofs.Recursive

/-!
# Adjoints in the levels and adjoints in homotopy 2-categories

`HigherCat.AdmitsAdjoints` reads units, counits and their whiskerings in the levels of an n-uple
simplicial space. In a complete n-fold Segal space it asks for the same as the recursion
`CobordismLurie.AdmitsAdjointsRec`: adjoints in the homotopy 2-category, and in each category of
morphisms.  This is Lurie's definition (Definition 2.3.13), with Mathlib's adjunctions in a
bicategory.

## Main results

* `HigherCat.admitsAdjoints_iff_homotopyBicategory` and `HigherCat.admitsAdjoints_iff_rec`, for
  `k`-morphisms
* `HigherCat.hasAdjoints_iff_homotopyBicategory` and `HigherCat.hasAdjoints_iff_rec`, for morphisms
  of all dimensions
-/

universe u

open CategoryTheory CobordismLurie

namespace HigherCat

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} n}

/-- Adjoints for `k`-morphisms in the levels of `X` are adjoints in homotopy 2-categories, though
horizontal composites in the levels (`AdmitsAdjoints.IsHorizontalComposite`) may have several
values. -/
theorem admitsAdjoints_iff_rec {k : ℕ} (hX : IsCompleteNFoldSegal X) (hk : 0 < k) (hkn : k < n) :
    AdmitsAdjoints k X ↔ AdmitsAdjointsRec k X hX.1 :=
  (admitsAdjointsRec_iff_admitsAdjoints hX hX.1 hk hkn).symm

/-- `X` has adjoints exactly when the homotopy 2-categories have them, in every dimension. -/
theorem hasAdjoints_iff_rec (hX : IsCompleteNFoldSegal X) :
    HasAdjoints X ↔ ∀ k, 0 < k → k < n → AdmitsAdjointsRec k X hX.1 :=
  forall₃_congr fun _ hk hkn => admitsAdjoints_iff_rec hX hk hkn

/-- **Adjoints for `k`-morphisms as Lurie defines them**: an `(∞, n + 2)`-category `X` admits
adjoints for 1-morphisms when every 1-morphism of its homotopy 2-category has a left and a right
adjoint there, and for `(k + 1)`-morphisms when its `(∞, n + 1)`-categories of morphisms admit them
for `k`-morphisms. -/
theorem admitsAdjoints_iff_homotopyBicategory {X : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsCompleteNFoldSegal X) :
    (AdmitsAdjoints 1 X ↔ ∀ (a b : HomotopyBicategory X hX.1) (f : a ⟶ b),
      (∃ l : b ⟶ a, Nonempty (Bicategory.Adjunction l f)) ∧
        ∃ r : b ⟶ a, Nonempty (Bicategory.Adjunction f r)) ∧
    ∀ k, 0 < k → k ≤ n →
      (AdmitsAdjoints (k + 1) X ↔ ∀ a b : X.Obj, AdmitsAdjoints k (X.homSpace a b)) := by
  refine ⟨(RecursiveAdjoints.admitsAdjoints_one_iff_homotopyBicategory hX).symm,
    fun k hk hkn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [admitsAdjoints_iff_rec hX (by omega) (by omega)]
  exact forall₂_congr fun a b => admitsAdjointsRec_iff_admitsAdjoints
    (RecursiveAdjoints.isCompleteNFoldSegal_homSpace hX a b) _ (by omega) (by omega)

/-- **Adjoints as Lurie defines them**: an `(∞, n + 2)`-category `X` has adjoints exactly when every
1-morphism of its homotopy 2-category has a left and a right adjoint there and its
`(∞, n + 1)`-categories of morphisms have adjoints. -/
theorem hasAdjoints_iff_homotopyBicategory {X : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsCompleteNFoldSegal X) :
    HasAdjoints X ↔
      (∀ (a b : HomotopyBicategory X hX.1) (f : a ⟶ b),
        (∃ l : b ⟶ a, Nonempty (Bicategory.Adjunction l f)) ∧
          ∃ r : b ⟶ a, Nonempty (Bicategory.Adjunction f r)) ∧
      ∀ a b : X.Obj, HasAdjoints (X.homSpace a b) := by
  obtain ⟨h₁, h₂⟩ := admitsAdjoints_iff_homotopyBicategory hX
  rw [← h₁]
  refine ⟨fun h => ⟨h 1 one_pos (by omega), fun a b k hk hkn =>
    (h₂ k hk (by omega)).1 (h _ (by omega) (by omega)) a b⟩, fun ⟨h, h'⟩ k hk hkn => ?_⟩
  obtain _ | _ | k := k
  · exact absurd hk (lt_irrefl 0)
  · exact h
  · exact (h₂ _ k.succ_pos (by omega)).2 fun a b => h' a b _ k.succ_pos (by omega)

end HigherCat
