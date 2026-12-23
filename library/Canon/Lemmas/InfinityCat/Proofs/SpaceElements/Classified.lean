import Canon.Lemmas.InfinityCat.PathFibreProduct.SliceBase
import Canon.Lemmas.InfinityCat.Proofs.SpaceElements.PointedSpaces
import Canon.Lemmas.InfinityCat.UliftEquivalenceOver

/-!
# Left fibrations classified by a diagram of spaces

A diagram of spaces classifies a left fibration if this is equivalent over the base to the
unstraightening of the diagram.

See more: Lurie, *Higher topos theory*, Definition 3.3.2.2 and Proposition 3.3.2.5.

## Main results

* `InfinityFoundations.isClassifiedBySpaces_iff_isEquivalenceOver_elements`
* `InfinityFoundations.isClassifiedBySpaces_iff_exists_isClassifyingEquivalenceOfSpaces`: for small
  simplicial sets, the two library notions of a classified left fibration agree.
-/

universe v u

open CategoryTheory SSet InfinityCat Simplicial

namespace InfinityFoundations

/-- **A diagram of spaces classifies the left fibrations that are equivalent to its
unstraightening**, for a diagram on a small simplicial set. -/
theorem isClassifiedBySpaces_iff_isEquivalenceOver_elements {B : SSet.{u}} {E : SSet.{u + 1}}
    {q : E ⟶ SSet.uliftFunctor.{u + 1, u}.obj B}
    {p : SSet.uliftFunctor.{u + 1, u}.obj B ⟶ infinityCategoryOfSpaces.{u}} :
    IsClassifiedBySpaces q p ↔ leftFibrations q ∧
      ∃ e : SSet.uliftFunctor.{u + 1, u}.obj (spaceElements p) ⟶ E,
        IsEquivalenceOver (SSet.uliftFunctor.{u + 1, u}.map (spaceElements.proj p)) q e := by
  obtain ⟨hp, χ, hχ⟩ := SpaceElements.isClassifiedBySpaces_proj p
  have hc := leftFibrations_classifiedFibration_proj p
  refine and_congr_right fun hq => ⟨fun ⟨φ, hφ⟩ => ?_, fun ⟨e, he⟩ => ?_⟩
  · obtain ⟨ψ, hψ⟩ := IsEquivalenceOver.exists_overHom_inverse (X := Over.mk q)
      (Y := Over.mk (classifiedFibration.proj p)) (e := Over.homMk φ hφ.1) hq hc hφ
    exact ⟨χ ≫ ψ.left, hχ.trans hp hq hψ⟩
  · obtain ⟨ψ, hψ⟩ := IsEquivalenceOver.exists_overHom_inverse (Y := Over.mk q)
      (X := Over.mk (SSet.uliftFunctor.{u + 1, u}.map (spaceElements.proj p)))
      (e := Over.homMk e he.1) hp hq he
    exact ⟨ψ.left ≫ χ, hψ.trans hq hc hχ⟩

/-- Being a left fibration does not depend on the universe. -/
theorem leftFibrations_uliftFunctor_map_iff {X Y : SSet.{u}} {f : X ⟶ Y} :
    leftFibrations (SSet.uliftFunctor.{v, u}.map f) ↔ leftFibrations f := by
  refine ⟨fun hf => ?_, SpaceElements.leftFibrations_uliftFunctor_map⟩
  rintro _ _ _ ⟨i, hi⟩
  rename_i n
  have := hf Λ[n + 1, i].ι ⟨i, hi⟩
  have := HasLiftingProperty.of_arrow_iso_left (Ulift.hornArrowIso.{v} i).symm
    (SSet.uliftFunctor.{v, u}.map f)
  refine ⟨fun {a b} sq => ?_⟩
  have sq' := sq.map SSet.uliftFunctor.{v, u}
  obtain ⟨l, hl⟩ := Ulift.fullyFaithful.{v}.map_surjective sq'.lift
  exact ⟨⟨⟨l, Ulift.fullyFaithful.{v}.map_injective (by
      rw [Functor.map_comp, hl, sq'.fac_left]), Ulift.fullyFaithful.{v}.map_injective (by
      rw [Functor.map_comp, hl, sq'.fac_right])⟩⟩⟩

/-- For small simplicial sets a diagram of spaces classifies the left fibration `q` if and only if a
map out of the unstraightening of the diagram exhibits `q` as classified by it. -/
theorem isClassifiedBySpaces_iff_exists_isClassifyingEquivalenceOfSpaces {K X : SSet.{u}}
    {q : X ⟶ K} {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ infinityCategoryOfSpaces.{u}} :
    IsClassifiedBySpaces (SSet.uliftFunctor.{u + 1, u}.map q) p ↔
      ∃ e : spaceElements p ⟶ X, IsClassifyingEquivalenceOfSpaces p q e := by
  rw [isClassifiedBySpaces_iff_isEquivalenceOver_elements, leftFibrations_uliftFunctor_map_iff]
  exact ⟨fun ⟨hq, _, he⟩ => (exists_isEquivalenceOver_of_ulift he).imp fun _ h => ⟨hq, h.2⟩,
    fun ⟨e, hq, he⟩ => ⟨hq, _, (isEquivalenceOver_ulift_iff.{u + 1} _ _ e).2 he⟩⟩

end InfinityFoundations
