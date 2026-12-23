import Canon.CobordismLurie.RecursiveAdjoints.Proofs.Objects
import Canon.HigherCat.KDualizable
import Canon.Lemmas.HigherCat.Proofs.RecursiveAdjoints

/-!
# Dualizability up to a degree in homotopy categories

* `HigherCat.isKDualizable_iff_isDualizable`: a symmetric monoidal `(∞, n)`-category is
  `k`-dualizable exactly when its objects have duals and its morphisms of degree less than `k` have
  adjoints, in homotopy categories.
-/

universe u

open CategoryTheory CobordismLurie

namespace HigherCat

/-- **Dualizability up to a degree**: a symmetric monoidal `(∞, n)`-category is `k`-dualizable
(`HigherCat.IsKDualizable`) exactly when every object has a dual in the homotopy category and every
morphism of degree less than `k` has a left and a right adjoint in a homotopy 2-category: for
1-morphisms the one of `A`, for the others those of the categories of morphisms. -/
theorem isKDualizable_iff_isDualizable {n k : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hA : IsSymmetricMonoidalComplete A) (hk : k ≤ n) :
    IsKDualizable k A ↔
      (∀ x, CobordismLow.IsDualizable (isSymmetricMonoidal_comp_underlyingOne hA) x) ∧
        ∀ j, 0 < j → j < k → AdmitsAdjointsRec j (A.obj (1 : ℕ)) (hA.2 (1 : ℕ)).1 :=
  and_congr (admitsAdjoints_one_deloopingSpace_iff_isDualizable hA)
    (forall₃_congr fun _ hj hjk => admitsAdjoints_iff_rec (hA.2 (1 : ℕ)) hj (hjk.trans_le hk))

end HigherCat
