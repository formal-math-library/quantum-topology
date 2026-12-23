/-
The curves, the regions and the generators of identified bordered diagrams.
-/
import Canon.Lemmas.FurtherProofs.BorderedInvariance.EndMatch

/-!
# Generators under matches

An identification of bordered diagrams that is smooth off the punctures carries the curves to the
curves, so it carries the regions to the regions and the generators to the generators, with the
same occupied arcs.

## Main definitions

* `FurtherProofs.BorderedInvariance.EndMatch.generatorEquiv`: the generators correspond.

## Main results

* `FurtherProofs.BorderedInvariance.EndMatch.occupied_generatorEquiv`: the occupied arcs.
* `FurtherProofs.BorderedInvariance.EndMatch.image_region`: the regions correspond.
-/

open Set BorderedFloer

noncomputable section

namespace FurtherProofs.BorderedInvariance.EndMatch

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}
  (e : EndMatch H H')

/-- The α-curves correspond. -/
theorem image_alphaSet : e.map '' H.alphaSet = H'.alphaSet := by
  simp only [AnalyticBorderedDiagram.alphaSet, image_union, image_iUnion, image_singleton,
    e.map_puncture, e.alpha_image, e.arc_image]
  rw [e.alphaPerm.surjective.iUnion_comp fun i => range (H'.alpha i)]

/-- The β-circles correspond. -/
theorem image_betaSet : e.map '' H.betaSet = H'.betaSet := by
  simp only [AnalyticBorderedDiagram.betaSet, image_iUnion, e.beta_image]
  exact e.betaPerm.surjective.iUnion_comp fun j => range (H'.beta j)

/-- A point is carried into the α-curves exactly if it is on them. -/
theorem map_mem_alphaSet_iff {a : H.Surface} : e.map a ∈ H'.alphaSet ↔ a ∈ H.alphaSet := by
  rw [← e.image_alphaSet]
  exact e.map.injective.mem_set_image

/-- A point is carried into the β-circles exactly if it is on them. -/
theorem map_mem_betaSet_iff {a : H.Surface} : e.map a ∈ H'.betaSet ↔ a ∈ H.betaSet := by
  rw [← e.image_betaSet]
  exact e.map.injective.mem_set_image

/-- A point is carried into the curves exactly if it is on them. -/
theorem map_mem_curves_iff {a : H.Surface} :
    e.map a ∈ H'.alphaSet ∪ H'.betaSet ↔ a ∈ H.alphaSet ∪ H.betaSet :=
  or_congr e.map_mem_alphaSet_iff e.map_mem_betaSet_iff

/-- **The regions correspond.** -/
theorem image_region {a : H.Surface} (ha : a ∉ H.alphaSet ∪ H.betaSet) :
    e.map '' connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a =
      connectedComponentIn (H'.alphaSet ∪ H'.betaSet)ᶜ (e.map a) := by
  rw [← e.image_alphaSet, ← e.image_betaSet, ← image_union, ← image_compl_eq e.map.bijective]
  exact e.map.image_connectedComponentIn ha

/-- A function on the regions is carried to one. -/
theorem apply_symm_eq {n : H.Surface → ℤ} (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
    ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a) :
    ∀ a ∉ H'.alphaSet ∪ H'.betaSet, ∀ b ∈ connectedComponentIn (H'.alphaSet ∪ H'.betaSet)ᶜ a,
      n (e.map.symm b) = n (e.map.symm a) := by
  intro a ha b hb
  obtain ⟨a, rfl⟩ := e.map.surjective a
  rw [e.map_mem_curves_iff] at ha
  rw [← e.image_region ha] at hb
  obtain ⟨b, hb, rfl⟩ := hb
  simpa only [Homeomorph.symm_apply_apply] using hn a ha b hb

/-- The image of a generator is a generator. -/
theorem isGenerator_image {x : Set H.Surface} (hx : H.IsGenerator x) :
    H'.IsGenerator (e.map '' x) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have key : ∀ s : Set H.Surface, (∃! a, a ∈ x ∧ a ∈ s) →
      ∃! b, b ∈ e.map '' x ∧ b ∈ e.map '' s := by
    rintro s ⟨a, ⟨ha, has⟩, hu⟩
    refine ⟨e.map a, ⟨mem_image_of_mem _ ha, mem_image_of_mem _ has⟩, ?_⟩
    rintro _ ⟨⟨c, hc, rfl⟩, hcs⟩
    exact congrArg e.map (hu c ⟨hc, e.map.injective.mem_set_image.1 hcs⟩)
  refine ⟨?_, fun j => ?_, fun i => ?_, fun i => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨⟨e.map_mem_alphaSet_iff.2 (h1 ha).1.1, fun h => (h1 ha).1.2 (e.map_eq_puncture_iff.1 h)⟩,
      e.map_mem_betaSet_iff.2 (h1 ha).2⟩
  · rw [← e.betaPerm.apply_symm_apply j, ← e.beta_image]
    exact key _ (h2 _)
  · rw [← e.alphaPerm.apply_symm_apply i, ← e.alpha_image]
    exact key _ (h3 _)
  · rw [← e.arc_image, ← image_inter e.map.injective]
    exact (h4 i).image _

/-- **The generators correspond.** -/
def generatorEquiv : H.Generator ≃ H'.Generator where
  toFun x := ⟨e.map '' x.1, e.isGenerator_image x.2⟩
  invFun y := ⟨e.map.symm '' y.1, e.symm.isGenerator_image y.2⟩
  left_inv x := Subtype.ext (e.map.toEquiv.symm_image_image x.1)
  right_inv y := Subtype.ext (e.map.toEquiv.image_symm_image y.1)

/-- The generator that corresponds to one is its image. -/
theorem generatorEquiv_coe (x : H.Generator) : (e.generatorEquiv x).1 = e.map '' x.1 := rfl

/-- **The occupied arcs are the same.** -/
theorem occupied_generatorEquiv (x : H.Generator) :
    H'.occupied (e.generatorEquiv x) = H.occupied x := by
  classical
  ext i
  simp only [AnalyticBorderedDiagram.occupied, Finset.mem_filter, Finset.mem_univ, true_and,
    e.generatorEquiv_coe, ← e.arc_image, ← image_inter e.map.injective, image_nonempty]

end FurtherProofs.BorderedInvariance.EndMatch

end
