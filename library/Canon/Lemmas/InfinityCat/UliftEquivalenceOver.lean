import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.Transport.UliftColimit
import Canon.Lemmas.SSet.UliftEquivalence

/-!
# Equivalences over a base in a larger universe

Lifting simplicial sets to a larger universe keeps and reflects lifting properties, so inner
fibrations, and it is fully faithful.  So it keeps and reflects natural equivalences over a base
and equivalences over a base, and every equivalence over a base between lifts is a lift.

## Main results

* `SSet.Ulift.innerFibration_map_iff`: inner fibrations in a larger universe.
* `SSet.Ulift.exists_iso_over`: maps with small sets of simplices to a lift are lifts.
* `InfinityCat.areNaturallyEquivalentOver_ulift_iff`, `InfinityCat.isEquivalenceOver_ulift_iff`.
* `InfinityCat.exists_isEquivalenceOver_of_ulift`: an equivalence over a base between lifts comes
  from one below.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet.Ulift

/-- Inner fibrations do not depend on the universe. -/
theorem innerFibration_map_iff {X Y : SSet.{u}} (q : X ⟶ Y) :
    InnerFibration (uliftFunctor.{v}.map q) ↔ InnerFibration q := by
  have key : ∀ {n : ℕ} (i : Fin (n + 3)),
      HasLiftingProperty (uliftFunctor.{v, u}.map Λ[n + 2, i].ι) (uliftFunctor.{v}.map q) ↔
        HasLiftingProperty (Λ[n + 2, i].ι : _ ⟶ (Δ[n + 2] : SSet.{u})) q := by
    refine fun i => ⟨fun _ => ⟨fun {f g} sq => ?_⟩, fun _ => ⟨fun {f g} sq => ?_⟩⟩
    · have sq' := sq.map uliftFunctor.{v}
      obtain ⟨l, hl⟩ := fullyFaithful.{v}.map_surjective sq'.lift
      exact ⟨⟨⟨l, fullyFaithful.{v}.map_injective (by rw [Functor.map_comp, hl, sq'.fac_left]),
        fullyFaithful.{v}.map_injective (by rw [Functor.map_comp, hl, sq'.fac_right])⟩⟩⟩
    · obtain ⟨f, rfl⟩ := fullyFaithful.{v}.map_surjective f
      obtain ⟨g, rfl⟩ := fullyFaithful.{v}.map_surjective g
      have sq' : CommSq f _ q g := ⟨fullyFaithful.{v}.map_injective (by
        simpa only [Functor.map_comp] using sq.w)⟩
      exact ⟨⟨⟨uliftFunctor.{v}.map sq'.lift, by rw [← Functor.map_comp, sq'.fac_left],
        by rw [← Functor.map_comp, sq'.fac_right]⟩⟩⟩
  constructor
  · refine fun h => ⟨fun _ _ i hi => ?_⟩
    obtain @⟨n, j, h0, hn⟩ := hi
    exact (key j).1 ((HasLiftingProperty.iff_of_arrow_iso_left (hornArrowIso.{v} j) _).2
      (h.mem _ (.intro j h0 hn)))
  · refine fun h => ⟨fun _ _ i hi => ?_⟩
    obtain @⟨n, j, h0, hn⟩ := hi
    exact (HasLiftingProperty.iff_of_arrow_iso_left (hornArrowIso.{v} j) _).1
      ((key j).2 (h.mem _ (.intro j h0 hn)))

/-- A map with small sets of simplices to a lifted simplicial set is a lifted map. -/
theorem exists_iso_over {S : SSet.{u}} {E : SSet.{max u v}} [∀ m, Small.{u} (E.obj m)]
    (p : E ⟶ uliftFunctor.{v}.obj S) :
    ∃ (E₀ : SSet.{u}) (p₀ : E₀ ⟶ S) (e : uliftFunctor.{v}.obj E₀ ≅ E),
      e.hom ≫ p = uliftFunctor.{v}.map p₀ := by
  obtain ⟨E₀, ⟨e⟩⟩ := exists_iso.{v} E
  obtain ⟨p₀, hp₀⟩ := fullyFaithful.{v}.map_surjective (e.hom ≫ p)
  exact ⟨E₀, p₀, e, hp₀.symm⟩

/-- An edge that is invertible in a larger universe is invertible. -/
theorem isInvertibleEdge_of_edgeUp {X : SSet.{u}} {x y : X _⦋0⦌} {f : Edge x y}
    (h : InfinityCat.IsInvertibleEdge (edgeUp.{v} f)) : InfinityCat.IsInvertibleEdge f := by
  obtain ⟨g, l, ⟨c⟩, ⟨d⟩⟩ := h
  exact ⟨Edge.mk g.edge.down (congrArg ULift.down g.src_eq) (congrArg ULift.down g.tgt_eq),
    Edge.mk l.edge.down (congrArg ULift.down l.src_eq) (congrArg ULift.down l.tgt_eq),
    ⟨Edge.CompStruct.mk c.simplex.down (congrArg ULift.down c.d₂) (congrArg ULift.down c.d₀)
      (congrArg ULift.down c.d₁)⟩,
    ⟨Edge.CompStruct.mk d.simplex.down (congrArg ULift.down d.d₂) (congrArg ULift.down d.d₀)
      (congrArg ULift.down d.d₁)⟩⟩

end SSet.Ulift

namespace InfinityCat

variable {C D S X Y : SSet.{u}}

/-- Transformations are invertible exactly when their lifts are. -/
theorem isInvertibleTransformation_uliftCylinder_iff (h : C ⊗ Δ[1] ⟶ D) :
    IsInvertibleTransformation (uliftCylinder.{v} h) ↔ IsInvertibleTransformation h :=
  ⟨fun H k => Ulift.isInvertibleEdge_of_edgeUp.{v} (H (ULift.up k)),
    fun H k => Ulift.isInvertibleEdge_edgeUp.{v} (H k.down)⟩

/-- Natural equivalence over a base does not depend on the universe. -/
theorem areNaturallyEquivalentOver_ulift_iff (q : D ⟶ S) (F G : C ⟶ D) :
    AreNaturallyEquivalentOver (uliftFunctor.{v}.map q) (uliftFunctor.{v}.map F)
        (uliftFunctor.{v}.map G) ↔ AreNaturallyEquivalentOver q F G := by
  constructor
  · intro h
    have := (Ulift.innerFibration_map_iff.{v} q).1 h.innerFibration
    obtain ⟨h', h₀, h₁, hq, hh⟩ := h.exists_invertibleTransformation
    obtain ⟨h, rfl⟩ := exists_uliftCylinder_eq h'
    rw [ι₀_uliftCylinder] at h₀
    rw [ι₁_uliftCylinder] at h₁
    refine areNaturallyEquivalentOver_of_transformation h (Ulift.fullyFaithful.{v}.map_injective h₀)
      (Ulift.fullyFaithful.{v}.map_injective h₁) (Ulift.fullyFaithful.{v}.map_injective ?_)
      ((isInvertibleTransformation_uliftCylinder_iff.{v} h).1 hh)
    rw [← cancel_epi (uliftCylinderIso C).inv, Functor.map_comp, ← Category.assoc]
    refine hq.trans ?_
    rw [← Functor.map_comp]
    rfl
  · intro h
    have := h.innerFibration
    have := (Ulift.innerFibration_map_iff.{v} q).2 this
    obtain ⟨h, h₀, h₁, hq, hh⟩ := h.exists_invertibleTransformation
    refine areNaturallyEquivalentOver_of_transformation (uliftCylinder.{v} h)
      (by rw [ι₀_uliftCylinder, h₀]) (by rw [ι₁_uliftCylinder, h₁]) ?_
      ((isInvertibleTransformation_uliftCylinder_iff.{v} h).2 hh)
    rw [← uliftCylinder_comp, hq, ← Functor.map_comp]
    rfl

/-- Being an equivalence over a base does not depend on the universe. -/
theorem isEquivalenceOver_ulift_iff (q : X ⟶ S) (q' : Y ⟶ S) (e : X ⟶ Y) :
    IsEquivalenceOver (uliftFunctor.{v}.map q) (uliftFunctor.{v}.map q')
        (uliftFunctor.{v}.map e) ↔ IsEquivalenceOver q q' e := by
  constructor
  · rintro ⟨he, g, hg, h, h'⟩
    obtain ⟨g, rfl⟩ := Ulift.fullyFaithful.{v}.map_surjective g
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id] at h h'
    exact ⟨Ulift.fullyFaithful.{v}.map_injective (by rw [Functor.map_comp, he]), g,
      Ulift.fullyFaithful.{v}.map_injective (by rw [Functor.map_comp, hg]),
      (areNaturallyEquivalentOver_ulift_iff.{v} _ _ _).1 h,
      (areNaturallyEquivalentOver_ulift_iff.{v} _ _ _).1 h'⟩
  · rintro ⟨he, g, hg, h, h'⟩
    refine ⟨by rw [← Functor.map_comp, he], uliftFunctor.{v}.map g,
      by rw [← Functor.map_comp, hg], ?_, ?_⟩
    · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
      exact (areNaturallyEquivalentOver_ulift_iff.{v} _ _ _).2 h
    · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
      exact (areNaturallyEquivalentOver_ulift_iff.{v} _ _ _).2 h'

/-- An equivalence over a base between two lifts comes from an equivalence below. -/
theorem exists_isEquivalenceOver_of_ulift {q : X ⟶ S} {q' : Y ⟶ S}
    {e : uliftFunctor.{v}.obj X ⟶ uliftFunctor.{v}.obj Y}
    (h : IsEquivalenceOver (uliftFunctor.{v}.map q) (uliftFunctor.{v}.map q') e) :
    ∃ e₀ : X ⟶ Y, uliftFunctor.{v}.map e₀ = e ∧ IsEquivalenceOver q q' e₀ := by
  obtain ⟨e, rfl⟩ := Ulift.fullyFaithful.{v}.map_surjective e
  exact ⟨e, rfl, (isEquivalenceOver_ulift_iff.{v} q q' e).1 h⟩

end InfinityCat
