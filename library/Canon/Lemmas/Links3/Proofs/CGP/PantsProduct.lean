import Canon.Lemmas.SharedLemmasB.Proofs.PantsProduct

/-!
# The two products of the pants agree

The product of the pants in the proofs of the non-semisimple field theory is one bilinear map of
the whole graded spaces, the official one is given in every pair of degrees. They are the same
product, the spheres of the degrees being turned into the grading spheres and the vectors of each
degree being multiplied by a scalar that does not depend on the surfaces.
-/

open scoped Manifold ContDiff TensorProduct
open CGP

noncomputable section

namespace Published3.Links.PantsProduct

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- **The two products of the pants agree.** There are nonzero scalars `b k`, one for every degree,
such that for all decorated surfaces `S` and `T` and all degrees `k` and `l` the official product
`p` is the part in these degrees of the product `F` of the whole graded spaces, the vectors of
degree `k` being multiplied by `b k`; and the official product is the only bilinear map with this
property. -/
theorem exists_isPantsProduct_iff (h4 : ¬ 4 ∣ r) {P : Canon.StatePairing r}
    (hP : Canon.IsStatePairing P) : ∃ b : ℤ → ℂ, (∀ k, b k ≠ 0) ∧
      ∀ (S T : DecoratedSurface r) (k l j : ℤ) (h : j = k + l)
        (p : StateSpace r (S.sum (sphere r k)) →ₗ[ℂ] StateSpace r (T.sum (sphere r l)) →ₗ[ℂ]
          StateSpace r ((S.sum T).sum (sphere r j)))
        (F : Canon.gradedStateSpace P S.toOther ⊗[ℂ] Canon.gradedStateSpace P T.toOther →ₗ[ℂ]
          Canon.gradedStateSpace P (S.toOther.disjointUnion T.toOther)),
        Canon.IsPantsProduct P S.toOther T.toOther F →
          let e := (isMonoidalTranslation_toOther h4).spherePart hP h4 (sphereAdaptor r)
          IsPantsProduct S T k l j h p ↔ ∀ x y,
            DirectSum.lof ℂ ℤ (fun m => Canon.decoratedStateSpace P
                ((S.toOther.disjointUnion T.toOther).disjointUnion
                  (Canon.DecoratedSurface.gradingSphere r (-m)))) j
              (hP.relabelSpace h4 ((S.toOtherSum T).sum (Canon.DecoratedSurface.Relabelling.refl
                (Canon.DecoratedSurface.gradingSphere r (-j)))) (b j • e (S.sum T) j (p x y))) =
              F (DirectSum.lof ℂ ℤ _ k (b k • e S k x) ⊗ₜ[ℂ]
                DirectSum.lof ℂ ℤ _ l (b l • e T l y)) :=
  SharedLemmasB.exists_isPantsProduct_iff h4 hP

end Published3.Links.PantsProduct
