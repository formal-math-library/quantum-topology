/-
The isomorphisms of local homology for convex sets and for pairs of points agree.
-/
import Canon.Lemmas.Links2.Proofs.LocalHomology.ConvexRestrict
import Canon.Lemmas.Links2.Proofs.LocalHomology.Integer
import Canon.Models.ConvexUnionLocalHomology
import Canon.Published2.LocalHomology.Convex

/-!
# Local homology of a normed space at convex sets: the two versions agree

For a compact convex set `K` of a real normed space `E` and a point `x` of `K`, restriction is an
isomorphism `H_k(E, E ∖ K; R) → H_k(E, E ∖ x; R)`, and for an interior point `x` the homology of `K`
modulo its frontier is isomorphic to `H_k(E, E ∖ x; R)`.  The proofs have these isomorphisms on the
homology of all singular chains, the official ones are on normalized singular chains.  The
comparison of the two homology groups carries the first to the second.

## Main results

* `Published2.Links.LocalHomology.convexLHEquiv`: the local homology groups.
* `Published2.Links.LocalHomology.lhIso_convexRestrictEquiv`: restriction to a point.
* `Published2.Links.LocalHomology.lhIso_convexPointEquiv`: the isomorphisms between two points.
* `Published2.Links.LocalHomology.lhIso_convexBodyIso`,
  `Published2.Links.LocalHomology.lhIso_convexBodyEquiv`: convex bodies modulo their frontiers.
-/

universe u

open CategoryTheory TopCat Set

noncomputable section

namespace Published2.Links.LocalHomology

variable (R : Type u) [CommRing R]

/-- **Local homology groups.**  The local homology `H_k(M, M ∖ K; R)` used for convex sets is, for
every subset `K` of a space `M` and every degree `k`, the official local homology with coefficients
in the additive group of the ring `R`. -/
def convexLHEquiv {M : Type u} [TopologicalSpace M] (K : Set M) (k : ℕ) :
    ConvexLocalHomology.LH R M K k ≃+ AlgebraicTopology.localHomology R M K k :=
  IntegerLocalHomology.lhAddEquiv R K k

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Restriction to a point of a convex set.**  For every compact convex set `K`, every point `x`
of `K` and every degree, the isomorphism of the proofs is the official one. -/
theorem lhIso_convexRestrictEquiv {K : Set E} (hK : Convex ℝ K) (hKc : IsCompact K) {x : E}
    (hx : x ∈ K) (k : ℕ) (a : ConvexLocalHomology.LH R E K k) :
    (lhIso R {x} k).hom (ConvexLocalHomology.convexRestrictEquiv R hK hKc hx k a) =
      (Published2.LocalHomology.convexRestrictIso R hKc hK hx k).hom ((lhIso R K k).hom a) :=
  lhIso_restrict R (singleton_subset_iff.2 hx) k a

/-- The second copy of the isomorphism in the proofs is the official one, too. -/
theorem lhIso_convexRestrictEquiv' {K : Set E} (hK : Convex ℝ K) (hKc : IsCompact K) {x : E}
    (hx : x ∈ K) (k : ℕ) (a : ConvexLocalHomology.LH R E K k) :
    (lhIso R {x} k).hom (ConvexUnionLocalHomology.convexRestrictEquiv R hK hKc hx k a) =
      (Published2.LocalHomology.convexRestrictIso R hKc hK hx k).hom ((lhIso R K k).hom a) :=
  lhIso_restrict R (singleton_subset_iff.2 hx) k a

/-- **Two points.**  For all points `x` and `y` of a real normed space and every degree, the
isomorphism of the local homologies at `x` and at `y` in the proofs is the official one. -/
theorem lhIso_convexPointEquiv (x y : E) (k : ℕ) (a : LocalHomologyPairs.LH R E {x} k) :
    (lhIso R {y} k).hom (ConvexUnionLocalHomology.pointEquiv R x y k a) =
      (Published2.LocalHomology.pointIso R x y k).hom ((lhIso R {x} k).hom a) := by
  have key : ∀ (K : Set E) (hK : K = segment ℝ x y) (hKc : Convex ℝ K) (hKk : IsCompact K)
      (hx : x ∈ K) (hy : y ∈ K) (c : LocalHomologyPairs.LH R E K k),
      (lhIso R {y} k).hom (ConvexUnionLocalHomology.convexRestrictEquiv R hKc hKk hy k c) =
        (Published2.LocalHomology.pointIso R x y k).hom ((lhIso R {x} k).hom
          (ConvexUnionLocalHomology.convexRestrictEquiv R hKc hKk hx k c)) := by
    rintro _ rfl hKc hKk hx hy c
    rw [lhIso_convexRestrictEquiv', lhIso_convexRestrictEquiv', Published2.LocalHomology.pointIso]
    simp
  obtain ⟨c, rfl⟩ := (ConvexUnionLocalHomology.convexRestrictEquiv R
    (ConvexUnionLocalHomology.convex_hullPair x y) (ConvexUnionLocalHomology.isCompact_hullPair x y)
    (subset_convexHull ℝ _ (mem_insert x _)) k).surjective a
  rw [ConvexUnionLocalHomology.pointEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact key _ (convexHull_pair x y) _ _ _ _ c

/-- The relative homology `H_k(X, A; R)` of all singular chains is that of the normalized ones, for
every subspace `A` of a space `X`. -/
def pairIso {X : Type u} [TopologicalSpace X] (A : Set X) (k : ℕ) :
    TopPair.singularHomology R (TopPair.ofSubset (X := of X) A) k ≅
      (relativeSingularHomologyFunctor R (k : ℤ)).obj (pair (of X) A) :=
  (relativeSingularHomologyIso R (pair (of X) A).hom k).symm

/-- The comparison is natural for maps of pairs. -/
theorem singularHomologyMap_comp_pairIso_hom {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (g : TopPair.ofSubset (X := of X) A ⟶ TopPair.ofSubset (X := of Y) B) (k : ℕ) :
    TopPair.singularHomologyMap R g k ≫ (pairIso R B k).hom =
      (pairIso R A k).hom ≫ (relativeSingularHomologyFunctor R (k : ℤ)).map
        ((MorphismProperty.Arrow.forget TopCat.isEmbedding ⊤ ⊤).map g) :=
  paste_squares
    (homologyCokernelSingularIsoNormalized_hom_naturality R (pair (of X) A).hom
      (pair (of Y) B).hom g.hom.left g.hom.right (Arrow.w g.hom).symm k)
    (relativeSingularHomologyIsoNormalizedNat_hom_naturality R (pair (of X) A).hom
      (pair (of Y) B).hom g.hom.left g.hom.right (Arrow.w g.hom).symm k)

/-- **Convex bodies.**  For every compact convex set `D`, every interior point `x` of `D` and every
degree, the isomorphism of `H_k(D, frontier D; R)` with `H_k(E, E ∖ x; R)` in the proofs is the
official one. -/
theorem lhIso_convexBodyIso {D : Set E} (hD : Convex ℝ D) (hDc : IsCompact D) {x : E}
    (hx : x ∈ interior D) (k : ℕ) :
    (ConvexLocalHomology.convexBodyIso R hD hDc hx k).hom ≫ (lhIso R {x} k).hom =
      (pairIso R (Subtype.val ⁻¹' frontier D : Set D) k).hom ≫
        (Published2.LocalHomology.convexBodyIso R hDc hD hx k).hom := by
  have h1 := singularHomologyMap_comp_pairIso_hom R (ConvexLocalHomology.bodyPairMap hx) k
  have h2 := singularHomologyMap_comp_pairIso_hom R
    (SingularExcision.pairIncl (of E) ({x}ᶜ : Set E) D) k
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (Functor.map_comp _ _ _).symm

/-- **Convex bodies**, as an equivalence: the equivalence of the proofs is the official one. -/
theorem lhIso_convexBodyEquiv {D : Set E} (hD : Convex ℝ D) (hDc : IsCompact D) {x : E}
    (hx : x ∈ interior D) (k : ℕ) (a : TopPair.singularHomology R
      (TopPair.ofSubset (ConvexLocalHomology.bodyFrontier D)) k) :
    (lhIso R {x} k).hom (ConvexLocalHomology.convexBodyEquiv R hD hDc hx k a) =
      (Published2.LocalHomology.convexBodyIso R hDc hD hx k).hom
        ((pairIso R (Subtype.val ⁻¹' frontier D : Set D) k).hom a) :=
  ConcreteCategory.congr_hom (lhIso_convexBodyIso R hD hDc hx k) a

end Published2.Links.LocalHomology
