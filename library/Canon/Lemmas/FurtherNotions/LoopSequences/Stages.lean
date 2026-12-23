import Canon.Lemmas.DerivedGeometry.ReducedPoints.LaftPoints
import Canon.Lemmas.InfinityCat.ElementsOverCone
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.StagesOfPoints
import Canon.Lemmas.SSet.FilteredNerveHomotopy

/-!
# Elements over the stages of a filtered colimit of animated algebras

The elements of a functor along an invariant of animated algebras form a prestack.  If it takes a
filtered cocone to a colimit, elements over a stage with one image over the apex have one image over
a later stage.  Sequences in an invariant need not have this property, since their terms may become
equal at stages that have no bound.

## Main results

* `FurtherNotions.LoopSequences.exists_edge_map_eq`: elements over a stage.
* `FurtherNotions.LoopSequences.not_isWeakEquivalence_sequences`: the case of sequences.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  DerivedGeometry

noncomputable section

namespace FurtherNotions.LoopSequences

open DerivedAlgebras

variable {B : Type (u + 1)} [Category.{u} B]

/-- An edge lifts to the points given by an element and its image. -/
theorem exists_edge_elementsOverVertex {S : SSet.{u + 1}} (r : S ⟶ nerve B) (F : B ⥤ Type (u + 1))
    {s s' : S _⦋0⦌} (e : SSet.Edge s s') {a : F.obj (baseObject r s)} {a' : F.obj (baseObject r s')}
    (h : F.map (baseHom r e) a = a') :
    ∃ E : SSet.Edge (elementsOverVertex r F s a) (elementsOverVertex r F s' a'),
      (nerveElements r F).hom.app _ E.edge = e.edge := by
  obtain ⟨y, ⟨hy, h₀⟩, -⟩ := isDiscreteLeftFibration_nerveElements r F 1 e.edge
    (elementsOverVertex r F s a)
    ((hom_elementsOverVertex r F s a).trans ((vertexOf_zero_one _).trans e.src_eq).symm)
  obtain ⟨c, hc⟩ := exists_eq_elementsOverVertex r F (s := s') (vertexOf y (1 : Fin 2)) (by
    rw [← vertexOf_app, hy, vertexOf_edge_one, e.tgt_eq])
  obtain rfl : c = a' := (map_eq_of_elementsOver_edge r F e y hy h₀ hc).symm.trans h
  exact ⟨SSet.Edge.mk y ((vertexOf_zero_one y).symm.trans h₀) ((vertexOf_edge_one y).symm.trans hc),
    hy⟩

variable {k : Type u} [CommRing k] {r : animatedAlgebras k ⟶ nerve B} {F : B ⥤ Type (u + 1)}
  {J : Type u} [SmallCategory J] [IsFiltered J]

/-- If a prestack of elements takes a filtered cocone to a colimit, elements over a stage with one
image over the apex have one image over a later stage. -/
theorem exists_edge_map_eq {H : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ animatedAlgebras k}
    {x : (animatedAlgebras k) _⦋0⦌} (hx : ι₁ ≫ H = SSet.const x)
    (hw : SSet.IsWeakEquivalence (Prestack.pointsAtStart
      ⟨nerveElements r F, leftFibrations_elementsOver r F⟩ H)) {v : nerve (AsSmall.{u + 1} J) _⦋0⦌}
    {b b' : F.obj (baseObject r ((ι₀ ≫ H).app _ v))}
    (hb : F.map (baseHom r (homotopyEdge H v)) b = F.map (baseHom r (homotopyEdge H v)) b') :
    ∃ (v' : _) (e : SSet.Edge v v'), F.map (baseHom r (e.map (ι₀ ≫ H))) b =
      F.map (baseHom r (e.map (ι₀ ≫ H))) b' := by
  have := IsFiltered.of_equivalence (AsSmall.equiv.{u, u, u + 1} (C := J))
  let y := elementsOverVertex r F _ (F.map (baseHom r (homotopyEdge H v)) b)
  have hy : ι₁ ≫ H = SSet.const ((nerveElements r F).hom.app _ y) := by
    rw [hom_elementsOverVertex, hx, InfinityCat.const_app_vertex]
  obtain ⟨E, hE⟩ := exists_edge_elementsOverVertex r F (homotopyEdge H v) (a := b) rfl
  obtain ⟨E', hE'⟩ := exists_edge_elementsOverVertex r F (homotopyEdge H v) hb.symm
  have ht := SSet.Eventual.eventuallyTrivial_conePointsBase (leftFibrations_elementsOver r F)
    (fun A _ s => exists_homotopy_const_nerve_of_isFiltered A s)
    ((Prestack.isWeakEquivalence_fst_iff_pointsAtStart
      ⟨nerveElements r F, leftFibrations_elementsOver r F⟩ H rfl).2
        (CobordismProgram.isWeakEquivalence_of_sSet hw)) y hy
  obtain ⟨v', e, c, α, α', hα, hα'⟩ := exists_edges_of_eventuallyTrivial
    (isDiscreteLeftFibration_nerveElements r F) ht E hE E' hE'
  obtain ⟨c, rfl⟩ := exists_eq_elementsOverVertex r F (s := (ι₀ ≫ H).app _ v') c (by
    have := congrArg (vertexOf · (1 : Fin 2)) hα
    rwa [vertexOf_app, vertexOf_app, vertexOf_edge_one, vertexOf_edge_one, α.tgt_eq, e.tgt_eq]
      at this)
  have key : ∀ {b : F.obj (baseObject r ((ι₀ ≫ H).app _ v))}
      (β : SSet.Edge (elementsOverVertex r F _ b) (elementsOverVertex r F _ c)),
      (nerveElements r F).hom.app _ β.edge = (ι₀ ≫ H).app _ e.edge →
        F.map (baseHom r (e.map (ι₀ ≫ H))) b = c := fun β hβ =>
    map_eq_of_elementsOver_edge r F (e.map (ι₀ ≫ H)) β.edge hβ
      ((vertexOf_zero_one _).trans β.src_eq) ((vertexOf_edge_one _).trans β.tgt_eq)
  exact ⟨v', e, (key α hα).trans (key α' hα').symm⟩

/-- The sequences in a set. -/
abbrev sequences : Type u ⥤ Type (u + 1) :=
  coyoneda.obj (op (ULift.{u} ℕ)) ⋙ CategoryTheory.uliftFunctor.{u + 1}

/-- The prestack of sequences in an invariant does not take a filtered cocone to a colimit if over a
stage there are two sequences that agree in each place over some later stage, but over no later
stage in all places. -/
theorem not_isWeakEquivalence_sequences {r : animatedAlgebras k ⟶ nerve (Type u)}
    {H : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ animatedAlgebras k}
    {x : (animatedAlgebras k) _⦋0⦌} (hx : ι₁ ≫ H = SSet.const x)
    {t : nerve (AsSmall.{u + 1} J) ⟶ nerve (Type u)} (ht : ι₀ ≫ H ≫ r = t)
    {v : nerve (AsSmall.{u + 1} J) _⦋0⦌} (b b' : ℕ → nerveEquiv (t.app _ v))
    (h : ∀ i, ∃ (v' : _) (e : SSet.Edge v v'),
      nerve.homEquiv (e.map t) (b i) = nerve.homEquiv (e.map t) (b' i))
    (h' : ∀ (v' : _) (e : SSet.Edge v v'), ∃ i,
      nerve.homEquiv (e.map t) (b i) ≠ nerve.homEquiv (e.map t) (b' i)) :
    ¬SSet.IsWeakEquivalence (Prestack.pointsAtStart
      ⟨nerveElements r sequences, leftFibrations_elementsOver r sequences⟩ H) := fun hw => by
  subst ht
  have hb : ∀ i, baseHom r (homotopyEdge H v) (b i) = baseHom r (homotopyEdge H v) (b' i) :=
    fun i => by
    obtain ⟨v', e, he⟩ := h i
    have : IsIso (baseHom r (e.map (ι₁ ≫ H))) := by
      refine (isInvertibleEdge_iff_isIso_homEquiv _).1 (isInvertibleEdge_of_edge_eq
        (f := (Edge.id x).map r) (congrArg (r.app _) ?_) ((isInvertibleEdge_id x).map r))
      exact ((congrArg (fun φ => φ.app _ e.edge) hx).trans
        (InfinityCat.const_app_edge x e.edge)).symm
    refine ((isIso_iff_bijective (baseHom r (e.map (ι₁ ≫ H)))).1 this).1 ?_
    have hn : baseHom r (e.map (ι₀ ≫ H)) ≫ baseHom r (homotopyEdge H v') =
        baseHom r (homotopyEdge H v) ≫ baseHom r (e.map (ι₁ ≫ H)) :=
      (nerve.homEquiv_comp ((homotopyUpper H e).map r)).trans
        (nerve.homEquiv_comp ((homotopyLower H e).map r)).symm
    have he' : baseHom r (e.map (ι₀ ≫ H)) (b i) = baseHom r (e.map (ι₀ ≫ H)) (b' i) := he
    have h₀ := ConcreteCategory.congr_hom hn (b i)
    have h₁ := ConcreteCategory.congr_hom hn (b' i)
    have h₂ := congrArg (baseHom r (homotopyEdge H v')) he'
    exact h₀.symm.trans (h₂.trans h₁)
  obtain ⟨v', e, he⟩ := exists_edge_map_eq hx hw (b := ⟨↾fun i => b i.down⟩)
    (b' := ⟨↾fun i => b' i.down⟩)
    (ULift.ext _ _ (ConcreteCategory.hom_ext _ _ fun i => hb i.down))
  obtain ⟨i, hi⟩ := h' v' e
  exact hi (ConcreteCategory.congr_hom (congrArg ULift.down he) ⟨i⟩)

end FurtherNotions.LoopSequences
