import Canon.Bridge.Proofs.InfinityCat.Presheaves.CorepresentedDetection
import Canon.Lemmas.InfinityCat.CompactlyGeneratedDualisable
import Canon.Lemmas.InfinityCat.Proofs.ClosurePresentable
import Canon.Lemmas.InfinityCat.UniversalArrowRestriction

/-!
# Compact generation from jointly conservative functors with universal arrows

An edge with extensions of sections in the slice under the target of a universal arrow to `G` has
them, after applying `G`, in the slice under the source of the arrow.  So the targets of universal
arrows out of a small set of compact detecting objects, for a small jointly conservative family of
functors preserving filtered colimits, are compact and detect invertible edges.

See more: Lurie, *Higher topos theory*, Proposition 5.5.7.2; Drinfeld and Gaitsgory's
paper on compact generators for D-modules on `Bun_G`, Section 1.3.

## Main results

* `LanglandsSpectral.solvesBoxes_of_isUniversalArrow`
* `LanglandsSpectral.isCompactlyGenerated_of_universalArrows`
-/

universe w u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace LanglandsSpectral

/-- Extension of sections over an edge passes from a base change to the map it is changed from,
over the image of the edge. -/
theorem solvesBoxes_map_of_isPullback {E S X D : SSet.{u}} {π : X ⟶ S} {t : E ⟶ X} {q : E ⟶ D}
    {G : D ⟶ S} (sq : IsPullback t q π G) {e : Δ[1] ⟶ D} (h : SolvesBoxes q e) :
    SolvesBoxes π (e ≫ G) := fun B A a b ha hb hab => by
  let a' := sq.lift a (fst _ _ ≫ e) (by rw [ha, Category.assoc])
  let b' := sq.lift b (HomInitial.endMap 1 B ≫ fst _ _ ≫ e) (by rw [hb]; simp only [Category.assoc])
  obtain ⟨l, hla, hlb, hl⟩ := h A a' b' (sq.lift_snd _ _ _) (sq.lift_snd _ _ _) <| sq.hom_ext
    (by simp only [a', b', Category.assoc, IsPullback.lift_fst, hab])
    (by
      simp only [a', b', Category.assoc, IsPullback.lift_snd]
      simp [HomInitial.endMap])
  refine ⟨l ≫ t, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hla, sq.lift_fst]
  · rw [← Category.assoc, hlb, sq.lift_fst]
  · rw [Category.assoc, sq.w, reassoc_of% hl]

section

variable {D S : SSet.{u}} [Quasicategory D] [Quasicategory S] {G : D ⟶ S} {s : S _⦋0⦌}
  {d : D _⦋0⦌}

/-- Along a universal arrow `s ⟶ G d`, extension of sections in the slice under `d` over an edge
gives it in the slice under `s` over the image of the edge. -/
theorem solvesBoxes_of_isUniversalArrow {η : Edge s (G.app _ d)} (hη : IsUniversalArrow G η)
    {a b : D _⦋0⦌} (e : Edge a b)
    (he : SolvesBoxes (altSlice.forget (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D))
      (SSet.yonedaEquiv.symm e.edge)) :
    SolvesBoxes (altSlice.forget (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))
      (SSet.yonedaEquiv.symm (e.map G).edge) := by
  obtain ⟨w, hw, hinit, -⟩ := exists_isStronglyInitial_of_isUniversalArrow η hη
  let π : altSliceUnder s ⟶ S := altSlice.forget _
  let sq := baseChange.isPullback π G
  have hπ : SSet.leftFibrations π := altSlice.leftFibrations_forget _
  have hq : SSet.leftFibrations ((baseChange.complex π G).ι ≫ fst _ _) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq hπ
  obtain ⟨Φ, Ψ, H, hΦ, hΨ, H₀, H₁, hH⟩ := exists_retract_of_isStronglyInitial hq
    (altSlice.leftFibrations_forget _) hinit (HomInitial.isStronglyInitial_identity d)
    (SSet.yonedaEquiv_const d).symm
  have h := solvesBoxes_map_of_isPullback sq (SolvesBoxes.of_retract hq Φ Ψ H hΦ hΨ H₀ H₁ hH he)
  rwa [SSet.yonedaEquiv_symm_comp] at h

end

variable {C : SSet.{u}} [Quasicategory C] {ι : Type*} [Small.{w} ι] {D : ι → SSet.{u}}
  [∀ i, Quasicategory (D i)]

/-- **Compact generation from a jointly conservative family of functors.** A cocomplete locally
small quasicategory is compactly generated if it has a small jointly conservative family of
functors that preserve filtered colimits to quasicategories with small sets of compact detecting
objects, each with a universal arrow to its functor. -/
theorem isCompactlyGenerated_of_universalArrows (hC : SSet.IsCocomplete.{w} C)
    (hloc : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ SSet.homSpace C a b), SSet.IsWeakEquivalence f)
    (G : ∀ i, C ⟶ D i) (hG : ∀ i, InfinityCat.PreservesFilteredColimits.{w} (G i))
    (S : ∀ i, Set ((D i) _⦋0⦌)) [∀ i, Small.{w} (S i)]
    (hS : ∀ i, ∀ s ∈ S i, SSet.IsCardinalCompact.{w} Cardinal.aleph0 s)
    (hdet : ∀ i, DetectsInvertible (S i))
    (harr : ∀ i, ∀ s ∈ S i, ∃ (a : C _⦋0⦌) (η : Edge s ((G i).app _ a)),
      IsUniversalArrow (G i) η)
    (hcons : ∀ ⦃x y : C _⦋0⦌⦄ (e : Edge x y),
      (∀ i, InfinityCat.IsInvertibleEdge (e.map (G i))) → InfinityCat.IsInvertibleEdge e) :
    InfinityCat.IsCompactlyGenerated.{w} C := by
  choose a η hη using harr
  have := fun i => small_range.{w} fun s : S i => a i s.1 s.2
  refine isCompactlyGenerated_of_detecting hC hloc (⋃ i, Set.range fun s : S i => a i s.1 s.2) ?_
    fun x y e he => hcons e fun i => hdet i (e.map (G i)) fun s hs => ?_
  · intro v hv
    obtain ⟨i, ⟨s, hs⟩, rfl⟩ := Set.mem_iUnion.1 hv
    exact (hη i s hs).isCardinalCompact (hG i) (hS i s hs)
  · exact solvesBoxes_of_isUniversalArrow (hη i s hs) e
      (he _ (Set.mem_iUnion.2 ⟨i, ⟨s, hs⟩, rfl⟩))

/-- A cocomplete locally small quasicategory with a small jointly conservative family of functors
that preserve filtered colimits to compactly generated quasicategories is compactly generated
when every compact object there has a universal arrow. -/
theorem isCompactlyGenerated_of_compactlyGenerated {C : SSet.{u + 1}} [Quasicategory C]
    {ι : Type*} [Small.{u} ι] {D : ι → SSet.{u + 1}}
      (hD : ∀ i, InfinityCat.IsCompactlyGenerated.{u} (D i))
    (hC : SSet.IsCocomplete.{u} C)
    (hloc : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u + 1}) (_ : ∀ n, Small.{u} (Y.obj n))
      (f : Y ⟶ SSet.homSpace C a b), SSet.IsWeakEquivalence f)
    (G : ∀ i, C ⟶ D i) (hG : ∀ i, InfinityCat.PreservesFilteredColimits.{u} (G i))
    (harr : ∀ i (s : (D i) _⦋0⦌), SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} s →
      ∃ (a : C _⦋0⦌) (η : Edge s ((G i).app _ a)), IsUniversalArrow (G i) η)
    (hcons : ∀ ⦃x y : C _⦋0⦌⦄ (e : Edge x y),
      (∀ i, InfinityCat.IsInvertibleEdge (e.map (G i))) → InfinityCat.IsInvertibleEdge e) :
    InfinityCat.IsCompactlyGenerated.{u} C := by
  have := fun i => (hD i).1
  choose S hSs hS hdet using fun i => (hD i).exists_detectsInvertible
  exact isCompactlyGenerated_of_universalArrows hC hloc G hG S hS hdet
    (fun i s hs => harr i s (hS i s hs)) hcons

end LanglandsSpectral

end
