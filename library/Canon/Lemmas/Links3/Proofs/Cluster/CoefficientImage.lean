import Canon.Lemmas.Cluster.Bipartite.SeedBridge
import Canon.MarkedSurface.BandGraph.GeometricType

/-!
# Seeds with a frozen copy of their vertices

In the proofs `Cluster.IsCoefficientImage` compares a seed whose coefficients lie in the tropical
semifield on `n` generators with a family of `n + n` elements of a field and a matrix with `n + n`
rows.  It says that the seed is of geometric type, with this matrix as its extended exchange matrix,
and that the family consists of the images of the cluster variables and of the given values of the
frozen variables.

## Main result

* `Published3.Links.CoefficientImage.isCoefficientImage_iff`
-/

open ClusterAlgebra

namespace Published3.Links.CoefficientImage

variable {n : ℕ} {K : Type*} [Field K]

/-- The tropical semifield of the proofs is the official one on its generators. -/
theorem isTropicalSemifield_generator (J : Type*) :
    Cluster.IsTropicalSemifield (FreeTropicalSemifield.generator (I := J)) :=
  ⟨MulEquiv.refl _, fun _ => rfl, fun _ _ => rfl⟩

/-- **Seeds of geometric type.**  The pair of the family `T.1` and the matrix `T.2` is the image of
the seed `S` in the sense of the proofs exactly when `S` is officially of geometric type, its
extended exchange matrix being `T.2`, and `T.1` consists of the images under `f` of the cluster
variables and of the values `b` of the frozen variables. -/
theorem isCoefficientImage_iff
    (S : Cluster.SemifieldSeed (FreeTropicalSemifield (Fin n))
      (AmbientField (FreeTropicalSemifield (Fin n)) (Fin n)) (Fin n))
    (f : AmbientField (FreeTropicalSemifield (Fin n)) (Fin n) →+* K) (b : Fin n → K)
    (T : (Fin (n + n) → K) × Matrix (Fin (n + n)) (Cluster.mutableLabels n) ℤ) :
    Cluster.IsCoefficientImage S f b T ↔
      S.IsGeometricType FreeTropicalSemifield.generator
          (T.2.submatrix finSumFinEquiv (Cluster.mutableEquiv n)) ∧
        T.1 ∘ finSumFinEquiv = Sum.elim (f ∘ S.x) b := by
  have hy (k : Fin n) (c : Fin n → ℤ) :
      (∀ s, (S.y k).toAdd s = c s) ↔ S.y k = ∏ s, FreeTropicalSemifield.generator s ^ c s := by
    have h (s : Fin n) : (∏ s, FreeTropicalSemifield.generator s ^ c s).toAdd s = c s := by
      simp [FreeTropicalSemifield.generator, toAdd_prod, Finsupp.finsetSum_apply,
        Finsupp.single_apply]
    exact ⟨fun h' => Multiplicative.toAdd.injective (Finsupp.ext fun s => (h' s).trans (h s).symm),
      fun h' s => h' ▸ h s⟩
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨isTropicalSemifield_generator _, Matrix.ext h3, fun k => (hy k _).1 fun s => h4 s k⟩,
      funext fun | .inl i => h1 i | .inr s => h2 s⟩
  · rintro ⟨⟨-, h3, h4⟩, h⟩
    exact ⟨fun i => congrFun h (.inl i), fun s => congrFun h (.inr s),
      fun i j => congrFun (congrFun h3 i) j, fun s j => (hy j _).2 (h4 j) s⟩

end Published3.Links.CoefficientImage
