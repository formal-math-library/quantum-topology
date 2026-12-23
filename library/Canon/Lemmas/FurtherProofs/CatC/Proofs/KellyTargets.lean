/-
Right exact functors from Kelly products to small categories.
-/
import Canon.Lemmas.FurtherProofs.CatC.Proofs.KellySmall

/-!
# Right exact functors from Kelly products to small categories

## Main results

* `FurtherProofs.CatC.IsKelly.bijective_whiskerLeft_small`,
  `FurtherProofs.CatC.IsKelly.exists_extension_small`: the universal property of Kelly products
  for small targets.
* `FurtherProofs.CatC.IsMultiRex.pi`: right exact functors in each variable before a functor of
  several variables.
-/

open CategoryTheory CategoryTheory.Limits

namespace FurtherProofs.CatC

variable {ι : Type} {A : ι → Type} [∀ i, SmallCategory (A i)] [∀ i, Preadditive (A i)]
  [∀ i, Linear ℂ (A i)] {S : Set ι} {K : Type} [SmallCategory K] [Preadditive K] [Linear ℂ K]
  {q : (∀ i, A i) ⥤ K} {E : Type} [SmallCategory E] [Preadditive E] [Linear ℂ E]

/-- Transformations of right exact functors on a Kelly product are known on the families of
objects. -/
theorem IsKelly.bijective_whiskerLeft_small (hq : IsKelly S q) {G G' : K ⥤ E} (hG : IsRex G)
    (hG' : IsRex G') : Function.Bijective (Functor.whiskerLeft q : (G ⟶ G') → _) := by
  obtain ⟨E', _, _, _, e, he, -⟩ := exists_isRex_lift E
  have h := e.fullyFaithfulFunctor.whiskeringRight
  exact (Function.Bijective.of_comp_iff' ((h _).map_bijective (q ⋙ G) (q ⋙ G')) _).1
    ((hq.bijective_whiskerLeft (hG.comp he) (hG'.comp he)).comp ((h _).map_bijective G G'))

/-- Functors of several variables extend to the Kelly product. -/
theorem IsKelly.exists_extension_small (hq : IsKelly S q) [HasFiniteColimits E]
    {T : (∀ i, A i) ⥤ E} (hT : IsMultiRex S T) :
    ∃ G : K ⥤ E, IsRex G ∧ Nonempty (q ⋙ G ≅ T) := by
  obtain ⟨E', _, _, _, e, he, he'⟩ := exists_isRex_lift E
  have : HasFiniteColimits E' :=
    ⟨fun _ => Adjunction.hasColimitsOfShape_of_equivalence e.inverse⟩
  obtain ⟨G, hG, ⟨i⟩⟩ := hq.exists_extension (hT.comp he)
  exact ⟨G ⋙ e.inverse, hG.comp he',
    ⟨Functor.isoWhiskerRight i e.inverse ≪≫ Functor.isoWhiskerLeft T e.unitIso.symm⟩⟩

/-- Right exact functors in each variable, followed by a functor that is right exact in some
variables and does not depend on the others. -/
theorem IsMultiRex.pi [∀ i, HasFiniteColimits (A i)] {A' : ι → Type} [∀ i, SmallCategory (A' i)]
    [∀ i, Preadditive (A' i)] [∀ i, Linear ℂ (A' i)] {T : (∀ i, A' i) ⥤ E} (hT : IsMultiRex S T)
    {L : ∀ i, A i ⥤ A' i} (hL : ∀ i, IsRex (L i)) : IsMultiRex S (Functor.pi L ⋙ T) := by
  have := IsMultiRex.pi_comp (S := fun i => {i}) (fun i j h => Set.disjoint_singleton.2 h)
    (fun i => (isKelly_eval i).isMultiRex.comp (hL i)) hT
  rwa [Set.biUnion_of_singleton] at this

end FurtherProofs.CatC
