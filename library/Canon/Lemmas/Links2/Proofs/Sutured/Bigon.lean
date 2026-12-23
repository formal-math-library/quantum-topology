import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Bigon
import Canon.Published2.Bigon
import Canon.Surface.Curve

/-!
# Discs and bigons given by maps of the plane, and the official ones

`Canon.Sutured.IsBigon A B g` is about a map `g` of the complex plane that is an embedding on the
closed unit disc; the official `Published2.Bigon.IsBigon A B D` is about the set `D` that the disc
covers. In a Hausdorff space the official bigons are exactly the images of the first ones, and
`Canon.Sutured.HasBigon U A B` says that some official bigon lies in `U`. In the same way
`Canon.Sutured.NoTrivialCircle U A` says that no part of `A` bounds an official disc in `U`.

## Main results

* `Published2.Links.Sutured.isBigon_iff`, `Published2.Links.Sutured.hasBigon_iff`
* `Published2.Links.Sutured.noTrivialCircle_iff`
-/

open Metric Set Topology

namespace Published2.Links.Sutured

variable {X : Type*} [TopologicalSpace X] [T2Space X] {A B D U : Set X}

/-- A map that is continuous and injective on the closed disc embeds the disc. -/
theorem isEmbedding_domRestrict {g : ℂ → X} (hg : Canon.IsDiscMap g) :
    IsEmbedding ((closedBall 0 1).domRestrict g) :=
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  ((continuousOn_iff_continuous_domRestrict.1 hg.continuousOn).isClosedEmbedding
    (injOn_iff_injective.1 hg.injOn)).isEmbedding

omit [T2Space X] in
/-- An embedding of the closed disc is given by a map of the plane. -/
theorem exists_isDiscMap {f : closedBall (0 : ℂ) 1 → X} (hf : IsEmbedding f) :
    ∃ g : ℂ → X, Canon.IsDiscMap g ∧ ∀ z : closedBall (0 : ℂ) 1, g z = f z := by
  classical
  let g : ℂ → X := fun z => if h : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, h⟩ else
    f ⟨0, mem_closedBall_self zero_le_one⟩
  have hgf : (closedBall (0 : ℂ) 1).domRestrict g = f := funext fun z => dif_pos z.2
  refine ⟨g, ⟨?_, ?_⟩, congrFun hgf⟩
  · rw [continuousOn_iff_continuous_domRestrict, hgf]
    exact hf.continuous
  · rw [injOn_iff_injective, hgf]
    exact hf.injective

/-- The official bigons are the images of the bigon maps. -/
theorem isBigon_iff :
    Published2.Bigon.IsBigon A B D ↔
      ∃ g : ℂ → X, Canon.Sutured.IsBigon A B g ∧ g '' closedBall 0 1 = D := by
  have hs : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz => by simp [hz]
  constructor
  · rintro ⟨f, hf, rfl, hAB⟩
    obtain ⟨g, hg, hgf⟩ := exists_isDiscMap hf
    refine ⟨g, ⟨hg, fun z hz => ?_, fun z hz => ?_⟩, ?_⟩
    · exact (hgf ⟨z, hs z hz.1⟩).symm ▸ (hAB ⟨z, hs z hz.1⟩ hz.1).1 hz.2
    · exact (hgf ⟨z, hs z hz.1⟩).symm ▸ (hAB ⟨z, hs z hz.1⟩ hz.1).2 hz.2
    · rw [← range_domRestrict]
      exact congrArg range (funext hgf)
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, isEmbedding_domRestrict hg.isDiscMap, range_domRestrict _ _,
      fun z hz => ⟨fun h => hg.upper ⟨hz, h⟩, fun h => hg.lower ⟨hz, h⟩⟩⟩

/-- Two sets have a bigon in `U` exactly if an official bigon between them lies in `U`. -/
theorem hasBigon_iff :
    Canon.Sutured.HasBigon U A B ↔ ∃ D ⊆ U, Published2.Bigon.IsBigon A B D := by
  simp only [isBigon_iff]
  constructor
  · rintro ⟨g, hg, hU⟩
    exact ⟨_, image_subset_iff.2 hU, g, hg, rfl⟩
  · rintro ⟨_, hD, g, hg, rfl⟩
    exact ⟨g, hg, image_subset_iff.1 hD⟩

/-- There is no trivial circle in `A` exactly if no part of `A` bounds an official disc in `U`. -/
theorem noTrivialCircle_iff :
    Canon.Sutured.NoTrivialCircle U A ↔
      ∀ C : Set U, (↑) '' C ⊆ A → ¬ Surface.BoundsDisk C := by
  constructor
  · rintro h _ hC ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hgf⟩ := exists_isDiscMap (IsEmbedding.subtypeVal.comp hf)
    refine h g hg (fun z hz => hgf ⟨z, hz⟩ ▸ (f ⟨z, hz⟩).2) fun z hz => ?_
    have hz' := sphere_subset_closedBall hz
    exact hgf ⟨z, hz'⟩ ▸ hC (mem_image_of_mem _ ⟨⟨z, hz'⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩)
  · intro h g hg hU hA
    have hf := isEmbedding_domRestrict hg
    refine h _ ?_ ⟨codRestrict ((closedBall 0 1).domRestrict g) U fun z => hU z.2,
      hf.codRestrict _ _, rfl⟩
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact hA (mem_sphere_zero_iff_norm.2 hz)

end Published2.Links.Sutured
