/-
Classes of oriented families of surfaces with open boundaries.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OrientedClasses
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Classes

/-!
# Classes of open surfaces

For surfaces with open boundaries only, orientations relative to all outgoing boundaries are those
relative to the open ones, so their classes are the same.

## Main definitions

* `FurtherNotions.OpenClosedModuli.openMap`: the comparison of classes.
-/

open AlgebraicTopology CategoryTheory ChainFactorization Function Set Simplicial
  StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

open PairOrientation

variable {L : Type u} {α β : OpenBoundary L} {m n : ℕ}

/-- Without outgoing closed boundaries, all outgoing boundaries are open. -/
theorem isPairIso_id (X : OpenClosedFamily α.1 β.1 n) : IsPairIso X.outgoingPart (outgoingEnds X)
    (ContinuousMap.id (ExtendedSimplex n × X.carrier)) where
  isOpenEmbedding := .id
  surjective := surjective_id
  mem_iff q := by
    refine ⟨fun ⟨k, z, h⟩ => ⟨.inr k, z, h⟩, ?_⟩
    rintro ⟨k | k, z, h⟩
    · exact (Fin.cast β.2 k).elim0
    · exact ⟨k, z, h⟩

/-- The orientation of an open surface relative to the outgoing open boundaries. -/
def openOrientation {X : OpenClosedFamily α.1 β.1 n} (o : PairOrientation (outgoingEnds X)) :
    X.toOpen.DetOrientation :=
  o.pull (.id _) (isPairIso_id X).mapsTo (isPairIso_id X).bijective

theorem isPullback_openOrientation {X : OpenClosedFamily α.1 β.1 n}
    (o : PairOrientation (outgoingEnds X)) : IsPullback (.id _) (openOrientation o) o :=
  ⟨_, _, rfl⟩

theorem openOrientation_surjective (X : OpenClosedFamily α.1 β.1 n) :
    Surjective (openOrientation (X := X)) := fun o =>
  exists_pull_eq (isPairIso_id X).bijective o

theorem openOrientation_injective (X : OpenClosedFamily α.1 β.1 n) :
    Injective (openOrientation (X := X)) := fun o o' h =>
  (isPairIso_id X).eq_of_isPullback (isPullback_openOrientation o)
    (h ▸ isPullback_openOrientation o')

/-- Pullbacks of orientations relative to the open boundaries. -/
theorem openOrientation_pull {X : OpenClosedFamily α.1 β.1 m} {Y : OpenClosedFamily α.1 β.1 n}
    (f : X.simplex ⟶ Y.simplex) (o : PairOrientation (outgoingEnds Y)) :
    (openOrientation o).pull (ModuliSimplex.total f) (ModuliSimplex.mapsTo_total f)
      (ModuliSimplex.bijective_total f) = openOrientation (o.pull (ModuliSimplex.total f)
        (mapsTo_outgoingEnds f) (bijective_total f)) := by
  have : Nonempty (DetCohomology.Res (relCoboundary Y.outgoingPart)) := Y.nonempty_res
  refine IsPullback.eq (o' := o) (f := ModuliSimplex.total f) ?_ ?_
  · exact IsPullback.trans (f := ModuliSimplex.total f) (g := .id _) ⟨_, _, rfl⟩
      (isPullback_openOrientation o)
  · exact (isPullback_openOrientation _).trans (o'' := o)
      ⟨mapsTo_outgoingEnds f, bijective_total f, rfl⟩

/-- An oriented open surface with its orientation relative to the outgoing open boundaries. -/
abbrev OrientedFamily.toOpen (x : OrientedFamily α.1 β.1 n) :
    StatementNotions.OpenModuli.OrientedFamily α β n :=
  ⟨x.1, openOrientation x.2⟩

theorem toOpen_cls_eq {x y : OrientedFamily α.1 β.1 n} :
    x.toOpen.cls = y.toOpen.cls ↔ x.IsIso y := by
  constructor
  · intro h
    obtain ⟨f, hf, e⟩ := SurfaceChains.exists_pull_total_eq h
    rw [openOrientation_pull] at e
    exact ⟨f, hf, Sigma.ext rfl (heq_of_eq (openOrientation_injective _ e))⟩
  · rintro ⟨f, hf, h⟩
    refine Eq.trans (congrArg (fun o => StatementNotions.OpenModuli.OrientedFamily.cls ⟨x.1, o⟩) ?_)
      (TwistedSimplex.cls_pull_total f hf (openOrientation y.2))
    rw [← eq_of_heq (Sigma.ext_iff.1 h).2]
    exact (openOrientation_pull f y.2).symm

theorem exists_toOpen_cls_eq
    (σ : ((StatementNotions.OpenModuli.surfaceCategory L).hom α β).simplices _⦋n⦌) :
    ∃ x : OrientedFamily α.1 β.1 n, x.toOpen.cls = σ := by
  obtain ⟨⟨X, o⟩, rfl⟩ := StatementNotions.OpenModuli.OrientedFamily.cls_surjective σ
  obtain ⟨o, rfl⟩ := openOrientation_surjective X o
  exact ⟨⟨X, o⟩, rfl⟩

/-- The class of an open surface, with its orientation relative to the outgoing open boundaries. -/
def openClass (σ : ((surfaceCategory L).hom α.1 β.1).simplices _⦋n⦌) :
    ((StatementNotions.OpenModuli.surfaceCategory L).hom α β).simplices _⦋n⦌ :=
  (surjInv OrientedFamily.cls_surjective σ).toOpen.cls

theorem openClass_cls (x : OrientedFamily α.1 β.1 n) : openClass x.cls = x.toOpen.cls :=
  toOpen_cls_eq.2 (OrientedFamily.cls_eq_cls.1 (surjInv_eq _ _))

theorem bijective_openClass : Bijective (openClass (α := α) (β := β) (n := n)) := by
  refine ⟨fun σ σ' h => ?_, fun σ => ?_⟩
  · obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective σ
    obtain ⟨y, rfl⟩ := OrientedFamily.cls_surjective σ'
    rw [openClass_cls, openClass_cls, toOpen_cls_eq] at h
    exact OrientedFamily.cls_eq_cls.2 h
  · obtain ⟨x, rfl⟩ := exists_toOpen_cls_eq σ
    exact ⟨x.cls, openClass_cls x⟩

variable (α β) in
/-- The classes of oriented open surfaces. -/
def openMap : ((surfaceCategory L).hom α.1 β.1).Hom
    ((StatementNotions.OpenModuli.surfaceCategory L).hom α β) where
  toFun _ := openClass
  map_toFun θ σ := by
    obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective σ
    rw [OrientedFamily.map_cls, openClass_cls, openClass_cls,
      StatementNotions.OpenModuli.OrientedFamily.map_cls]
    exact congrArg (fun o => StatementNotions.OpenModuli.OrientedFamily.cls ⟨_, o⟩)
      (openOrientation_pull (ModuliSimplex.proj θ.toOrderHom x.1) x.2)
  reverse_toFun n σ := by
    obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective σ
    rw [OrientedFamily.reverse_cls, openClass_cls, openClass_cls,
      StatementNotions.OpenModuli.OrientedFamily.reverse_cls]
    rfl
  degree_toFun n σ := by
    obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective σ
    rw [OrientedFamily.degree_cls, openClass_cls,
      StatementNotions.OpenModuli.OrientedFamily.degree_cls]

theorem openMap_cls (x : OrientedFamily α.1 β.1 n) :
    (openMap α β).toFun n x.cls = x.toOpen.cls := openClass_cls x

end FurtherNotions.OpenClosedModuli
