/-
The composition and the tensor product of admissible Kirby tangles are those of 2-handlebodies.
-/
import Canon.Lemmas.FurtherNotions.KirbySum.Monoidal

/-!
# Relative 2-handlebodies as morphisms of the category of Kirby tangles

A relative 2-handlebody between two sums of solid tori has a class in `Kirby.HandlebodyCat`.  Its
identities, its composition and its tensor product are those of the 2-handlebodies: cylinders,
gluing along the common solid tori, and boundary connected sum.

## Main results

* `Kirby.HandlebodyCat.exists_handlebody_class`: the category and its tensor product are the
  relative 2-handlebodies up to 2-equivalence with their gluing and boundary connected sum.
* `Kirby.HandlebodyCat.exists_braided_equivalence`: the two braided monoidal categories are
  equivalent.
-/

open FurtherNotions.RelativeHandlebody

namespace Kirby.HandlebodyCat

/-- **The category of relative 2-handlebodies up to 2-deformation.**  Every relative 2-handlebody
has a class, and each morphism is such a class.  Two have the same one exactly when they are
2-equivalent: isotopies of the attaching maps, cancelling pairs and handle slides lead from one to
the other.  The identities are the classes of the cylinders, the composition is gluing, and the
tensor product is the boundary connected sum. -/
theorem exists_handlebody_class :
    ∃ c : ∀ {s t : ℕ}, Handlebody s t → (mk s ⟶ mk t),
      (∀ {s t : ℕ} (f : mk s ⟶ mk t), ∃ W : Handlebody s t, c W = f) ∧
      (∀ {s t : ℕ} (W W' : Handlebody s t), c W = c W' ↔ W.TwoEquivalent W') ∧
      (∀ s : ℕ, c (.cylinder s) = HandlebodyCat.category.id (mk s)) ∧
      (∀ {s t u : ℕ} (W : Handlebody s t) (W' : Handlebody t u),
        c (W.stack W') = HandlebodyCat.category.comp (c W) (c W')) ∧
      ∀ {s t s' t' : ℕ} (W : Handlebody s t) (W' : Handlebody s' t'),
        c (W.beside W') = HandlebodyCat.monoidalCategory.tensorHom (c W) (c W') := by
  let F := handlebodyEquivalence.functor
  refine ⟨fun {s t} W => F.map (Genus.homMk W : Genus.mk s ⟶ ⟨t⟩), fun {s t} f => ?_,
    fun W W' => F.map_injective.eq_iff.trans Genus.homMk_eq_homMk_iff, fun s => F.map_id ⟨s⟩,
    fun {s t u} W W' =>
      F.map_comp (Genus.homMk W : Genus.mk s ⟶ ⟨t⟩) (Genus.homMk W' : Genus.mk t ⟶ ⟨u⟩),
    fun W W' => hom_ext (kirbyTangle_beside W W')⟩
  obtain ⟨p, hp⟩ : ∃ p : Genus.mk s ⟶ ⟨t⟩, F.map p = f := F.map_surjective f
  obtain ⟨W, rfl⟩ := Genus.surjective_homMk p
  exact ⟨W, hp⟩

/-- **Relative 2-handlebodies form an equivalent braided monoidal category.**  The equivalence keeps
the number of 1-handles. -/
theorem exists_braided_equivalence : ∃ e : Genus ≌ HandlebodyCat,
    Nonempty e.functor.Braided ∧ ∀ s : Genus, (e.functor.obj s).genus = s.handles :=
  ⟨handlebodyEquivalence, ⟨inferInstance⟩, fun _ => rfl⟩

end Kirby.HandlebodyCat
