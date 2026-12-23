/-
Framed manifolds over the link as a fibre product.
-/
import Canon.Lemmas.FurtherTheory.LinkManifold.SpacesFibration
import Canon.Lemmas.InfinityCat.CoherentNervePullback

/-!
# Framed manifolds over the link as a fibre product

A framed manifold over the link is a framed manifold with a map of its points to the link, and an
embedding over the link is an embedding whose map of points is a map over the link.  So the coherent
nerve of framed manifolds over the link is the fibre product of framed manifolds and of locally
compact spaces over the link.

## Main results

* `FurtherTheory.OverLink.isPullback_toLCOver`
-/

open CategoryTheory Topology Simplicial SimplicialCategory Opposite MonoidalCategory
open InfinityCat InfinityCat.OperadicNerve CoherentNerve FactorizationHomology
open scoped NNReal

noncomputable section

namespace FurtherTheory.OverLink

variable {d n : ℕ}

/-- The objects of the simplicial category of framed manifolds over the link. -/
abbrev LinkObj (d n : ℕ) : Type 1 := Objects (LinkManifold.continuous_comp (d := d) (n := n))

/-- The framed manifold over the link of an object. -/
def LinkObj.over (M : LinkObj d n) : LinkManifold d n := M

/-- A framed manifold as an object of the category of all embeddings. -/
def framedObj (P : Piece n) : EmbClass.Obj.{1} (EmbClass.all n) := ⟨⟨P, trivial⟩⟩

/-- The framed embeddings of embeddings over the link. -/
def embMap (M N : LinkObj d n) : C(M ⟶ N, (framedObj M.over.piece ⟶ framedObj N.over.piece)) :=
  ⟨fun f => ⟨LinkManifold.Hom.emb f, trivial⟩,
    (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩

/-- The simplicial functor that forgets the map to the link and the homotopies. -/
def forgetLink (d n : ℕ) : EnrichedFunctor SSet.{0} (LinkObj d n)
    (EmbClass.Obj.{1} (EmbClass.all n)) where
  obj M := framedObj M.over.piece
  map M N := TopCat.toSSet.map (TopCat.ofHom (embMap M N))
  map_id a := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    rfl
  map_comp a b c := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl

/-- The points of a framed manifold over the link, with their map to the link. -/
def toLCOver (d n : ℕ) : LinkObj d n ⥤ LCOver.Obj (Link d n) where
  obj M := (⟨⟨M.over.piece.pts⟩, M.over.toLink⟩ : LCOver (Link d n))
  map f := ⟨((LinkManifold.Hom.emb f).map, LinkManifold.Hom.length f, LinkManifold.Hom.path f), f.2⟩

/-- The map over the link of an embedding over the link depends continuously on it. -/
theorem continuous_toLCOver (M N : LinkObj d n) :
    Continuous fun f : M ⟶ N => (toLCOver d n).map f :=
  Continuous.subtype_mk (((Emb1.continuous_map _ _).comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _

/-- The simplicial functor from framed manifolds over the link to spaces over the link. -/
abbrev toLCOverFunctor (d n : ℕ) : EnrichedFunctor SSet.{0} (LinkObj d n)
    (LCOver.Obj (Link d n)) :=
  Objects.functor (toLCOver d n) continuous_toLCOver

/-- **Framed manifolds over the link form the fibre product** of framed manifolds and of locally
compact spaces over the link. -/
theorem isPullback_toLCOver (d n : ℕ) : IsPullback (mapOfEnriched (forgetLink d n))
    (mapOfEnriched (toLCOverFunctor d n)) (mapOfEnriched (lcPointsFunctor n))
      (mapOfEnriched (LCOver.forgetFunctor (Link d n))) := by
  refine isPullback_mapOfEnriched ?_ ?_ ?_ rfl ?_
  · rintro a ⟨X, f⟩ rfl
    exact ⟨⟨a.down.1, f⟩, rfl, rfl⟩
  · intro X Y m x y h₁ h₂
    refine Objects.simplexMap_injective (ContinuousMap.ext fun t => LinkManifold.Hom.ext ?_ ?_ ?_)
    · exact congrArg Subtype.val (congrArg (fun z => TopCat.toSSetObjEquiv (TopCat.of
        (framedObj X.over.piece ⟶ framedObj Y.over.piece)) m z t) h₁)
    · exact congrArg (fun z => LCOver.Hom.length (Objects.simplexMap z t)) h₂
    · exact congrArg (fun z => LCOver.Hom.path (Objects.simplexMap z t)) h₂
  · intro X Y m a e h
    have h' := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    let a' : C(stdSimplex ℝ (Fin (m.unop.len + 1)),
        (framedObj X.over.piece ⟶ framedObj Y.over.piece)) := TopCat.toSSetObjEquiv _ m a
    let e' := Objects.simplexMap e
    have he : ∀ t, (a' t).1.map = LCOver.Hom.map (e' t) := fun t => congrArg (fun z =>
      TopCat.toSSetObjEquiv (TopCat.of (lcPoints X.over.piece ⟶ lcPoints Y.over.piece)) m z t) h'
    let f : C(stdSimplex ℝ (Fin (m.unop.len + 1)), X ⟶ Y) :=
      ⟨fun t => ⟨((a' t).1, LCOver.Hom.length (e' t), LCOver.Hom.path (e' t)),
        LCOver.Hom.path_zero (e' t), fun s p hs => (LCOver.Hom.path_of_le (e' t) s p hs).trans
          (congrArg (fun u : C(X.over.piece.pts, Y.over.piece.pts) => Y.over.toLink (u p))
            (he t).symm)⟩, Continuous.subtype_mk ((continuous_subtype_val.comp a'.continuous).prodMk
              (continuous_snd.comp (continuous_subtype_val.comp e'.continuous))) _⟩
    refine ⟨(TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) m).symm f, ?_, ?_⟩
    · exact (TopCat.toSSetObjEquiv _ m).injective (ContinuousMap.ext fun t => rfl)
    · exact Objects.simplexMap_injective (ContinuousMap.ext fun t =>
        LCOver.Hom.ext (he t) rfl rfl)
  · rintro ⟨P, f⟩ ⟨Q, g⟩ h h'
    obtain rfl : P = Q := congrArg (fun a : EmbClass.Obj.{1} (EmbClass.all n) => a.down.1) h
    exact congrArg (LinkManifold.of P) (eq_of_heq (LCOver.mk.inj h').2)

end FurtherTheory.OverLink
