import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.HigherCat.DiscreteSegal
import Canon.Lemmas.HigherCat.DiscreteMapSpace
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.Nerve
import Mathlib.CategoryTheory.SingleObj

/-!
# The nerve of a monoid as a test object for Segal spaces

The nerve of the one-object category of a monoid `M` has one vertex and the elements of `M` as
edges. It serves twice. With discrete levels it is a simplicial space, the classifying diagram
of `M` without completion: a Segal space with a set of objects, which is not complete as soon
as `M` is a non-trivial group, since every element is then an invertible arrow that is not an
identity. Taken as a single space, the nerve of a non-trivial group is a Kan complex that is
not discrete.

## Main results

* `HigherCat.isNFoldSegal_const`: constant diagrams on Kan complexes are n-fold Segal spaces.
* `HigherCat.σ_δ_eq_of_iso_discrete`: in a discrete simplicial set every edge is degenerate.
* `HigherCat.isEmpty_iso_discrete_nerve_singleObj`: the nerve of a non-trivial monoid is not
  discrete.
* `HigherCat.exists_σ_eq_of_isInvertible`: in a complete Segal space with discrete levels every
  invertible arrow is degenerate.
* `HigherCat.not_isCompleteSegalSpace_nerve_singleObj`: the nerve of a non-trivial group, with
  discrete levels, is not a complete Segal space.
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

/-! ### Constant diagrams -/

/-- A constant n-uple simplicial space on a Kan complex is an n-fold Segal space. -/
theorem isNFoldSegal_const (n : ℕ) (K : SSet.{u}) [SSet.KanComplex K] :
    IsNFoldSegal (NUpleSimplicialSpace.const n K) :=
  ⟨fun _ _ => isSegalSpace_const K, fun _ _ _ => isWeakEquivalence_id K⟩

/-! ### Discrete simplicial sets -/

/-- In a simplicial set isomorphic to a discrete one every edge is degenerate: it is the
degenerate edge on its source. -/
theorem σ_δ_eq_of_iso_discrete {K : SSet.{u}} {S : Type u} (φ : K ≅ discrete.obj S)
    (e : K _⦋1⦌) : K.σ 0 (K.δ 1 e) = e := by
  have h1 : φ.hom.app (op ⦋1⦌) (K.σ 0 (K.δ 1 e)) = φ.hom.app (op ⦋0⦌) (K.δ 1 e) :=
    NatTrans.naturality_apply φ.hom (SimplexCategory.σ 0).op (K.δ 1 e)
  have h2 : φ.hom.app (op ⦋0⦌) (K.δ 1 e) = φ.hom.app (op ⦋1⦌) e :=
    NatTrans.naturality_apply φ.hom (SimplexCategory.δ 1).op e
  have hinj : Function.Injective (φ.hom.app (op ⦋1⦌)) := by
    intro a b hab
    have := congrArg (φ.inv.app (op ⦋1⦌)) hab
    simpa using this
  exact hinj (h1.trans h2)

/-! ### The nerve of a monoid -/

/-- In the nerve of the one-object category of a monoid, an edge that is degenerate is the
edge of the unit element. -/
theorem eq_one_of_σ_eq_mk₁ (M : Type u) [Monoid M] (g : M)
    (v : (nerve (SingleObj M)) _⦋0⦌)
    (h : (nerve (SingleObj M)).σ 0 v =
      ComposableArrows.mk₁ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) g) : g = 1 := by
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective v
  have h' : (nerve.edgeMk (𝟙 c)).edge = (nerve.edgeMk (C := SingleObj M) (x := c) (y := c) g).edge := by
    rw [nerve.edgeMk_edge, nerve.edgeMk_edge, ← h]
    exact (nerve.σ₀_mk₀_eq c).symm
  have h'' := (bijective_nerve_edgeMk c c).injective (SSet.Edge.ext h')
  exact h''.symm

/-- The nerve of the one-object category of a non-trivial monoid is not isomorphic to a
discrete simplicial set. -/
theorem isEmpty_iso_discrete_nerve_singleObj (M : Type u) [Monoid M] [Nontrivial M]
    (S : Type u) : IsEmpty (nerve (SingleObj M) ≅ discrete.obj S) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : M)
  exact hg (eq_one_of_σ_eq_mk₁ M g _ (σ_δ_eq_of_iso_discrete φ
    (ComposableArrows.mk₁ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) g)))

/-- The nerve of a category, with discrete levels, regarded as a 1-uple simplicial space, is a
1-fold Segal space. -/
theorem isNFoldSegal_ofSimplicial_nerve (C : Type u) [Category.{v} C] :
    IsNFoldSegal (ofSimplicial.obj (nerve C ⋙ discrete)) :=
  (isNFoldSegal_ofSimplicial_iff _).2
    ⟨fun _ => discrete_kanComplex _,
      (forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal (nerve C)).2 inferInstance⟩

/-- Behind the `0` in its only direction, the 1-uple simplicial space with discrete levels of a
simplicial set `Y` is the constant diagram at the set of vertices of `Y`. -/
def ofSimplicialFreezeIso (Y : SSet.{u}) (k : Fin 1 → SimplexCategory) :
    (freezeFunctor (0 : Fin 1) k).op ⋙ ofSimplicial.obj (Y ⋙ discrete) ≅
      NUpleSimplicialSpace.const 1 ((SimplicialObject.const (Type u)).obj (Y _⦋0⦌)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    have hmap : ((freezeFunctor (0 : Fin 1) k).op ⋙ ofSimplicial.obj (Y ⋙ discrete)).map f =
        𝟙 _ := (Y ⋙ discrete).map_id _
    rw [hmap]
    rfl)

/-! ### Invertible arrows and completeness -/

/-- In a complete Segal space with discrete levels every invertible arrow is degenerate: it is
the identity arrow of an object. -/
theorem exists_σ_eq_of_isInvertible (Y : SSet.{u}) (h : IsCompleteSegalSpace (Y ⋙ discrete))
    (e : Y _⦋1⦌) (he : IsInvertible (Y ⋙ discrete) e) : ∃ v : Y _⦋0⦌, Y.σ 0 v = e := by
  obtain ⟨φ, hφ, hw⟩ := h.exists_comp_ι
  let p : ((invSpace (Y ⋙ discrete) : SSet.{u})) _⦋0⦌ := ⟨e, fun _ => he⟩
  obtain ⟨c, hc⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk p)
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  have hc' := congrArg (SSet.mapπ₀ (invSpace (Y ⋙ discrete)).ι) hc
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hc'
  have hc'' := congrArg (π₀DiscreteEquiv (Y _⦋1⦌)) hc'
  have hσ : (invSpace (Y ⋙ discrete)).ι.app (op ⦋0⦌) (φ.app (op ⦋0⦌) v) = Y.σ 0 v :=
    congrArg (fun ψ : (Y ⋙ discrete) _⦋0⦌ ⟶ (Y ⋙ discrete) _⦋1⦌ => ψ.app (op ⦋0⦌) v) hφ
  exact ⟨v, hσ.symm.trans hc''⟩

/-- In the nerve of a category, with discrete levels, every isomorphism is an invertible
arrow. -/
theorem isInvertible_nerve_comp_discrete_of_isIso {C : Type u} [Category.{v} C] {a b : C}
    (f : a ⟶ b) [IsIso f] : IsInvertible (nerve C ⋙ discrete) (ComposableArrows.mk₁ f) := by
  obtain ⟨⟨g, hg⟩, ⟨k, hk⟩⟩ := (exists_compStruct_edgeOfSimplex_mk₁_iff_isIso f).2 inferInstance
  exact ⟨⟨SSet.π₀.mk (edgePoint g), (exists_π₀_mk_app_hoPullback_map_eq_iff
      (edgeOfSimplex (nerve C) (ComposableArrows.mk₁ f)) g (SSet.Edge.id _) _ _ _ _ _ _ _ _ _).2 hg⟩,
    ⟨SSet.π₀.mk (edgePoint k), (exists_π₀_mk_app_hoPullback_map_eq_iff
      k (edgeOfSimplex (nerve C) (ComposableArrows.mk₁ f)) (SSet.Edge.id _) _ _ _ _ _ _ _ _ _).2 hk⟩⟩

/-- The nerve of the one-object category of a non-trivial group, with discrete levels, is not
a complete Segal space: every group element is an invertible arrow, and only the unit is an
identity arrow. -/
theorem not_isCompleteSegalSpace_nerve_singleObj (G : Type u) [Group G] [Nontrivial G] :
    ¬ IsCompleteSegalSpace (nerve (SingleObj G) ⋙ discrete) := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨v, hv⟩ := exists_σ_eq_of_isInvertible _ h
    (ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) g)
    (isInvertible_nerve_comp_discrete_of_isIso _)
  exact hg (eq_one_of_σ_eq_mk₁ G g v hv)

end HigherCat
