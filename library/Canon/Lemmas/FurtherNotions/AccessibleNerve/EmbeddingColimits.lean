import Canon.Lemmas.InfinityCat.PresentableTensor.FullEmbedding
import Canon.Lemmas.InfinityCat.SectionColimitFull
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Colimits and full embeddings

## Main results

* `FurtherNotions.AccessibleNerve.isColimitCocone_comp_of_isFullEmbedding`: a full embedding preserves
  a colimit if the diagram has a colimit in its essential image.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat

namespace FurtherNotions.AccessibleNerve

variable {A K X : SSet.{u}} [Quasicategory X] {f : A ⟶ X}

/-- A full embedding preserves a colimit as soon as the diagram has a colimit in its essential
image. -/
theorem isColimitCocone_comp_of_isFullEmbedding (hf : IsFullEmbedding f) {h : K ⊗ Δ[1] ⟶ A}
    {x : A _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x) {c : K ⊗ Δ[1] ⟶ X} {y : X _⦋0⦌}
    (hc : InfinityCat.IsColimitCocone c y) (h₀ : ι₀ ≫ c = ι₀ ≫ h ≫ f)
    (hy : y ∈ imageClosure f) : InfinityCat.IsColimitCocone (h ≫ f) (f.app _ x) := by
  let ι := (InfinityCat.fullSubcomplex X (imageClosure f)).ι
  have hι : IsFullInclusion ι := isFullInclusion_infinityCat_fullSubcomplex _
  have hht := (IsEquivalence.isColimitCocone_comp_iff hf hh.1).2 hh
  obtain ⟨c', hc', rfl⟩ := exists_coconeCylinder_eq
    (p := (ι₀ ≫ h ≫ toImageClosure f) ≫ ι) c y
    (by rw [h₀, Category.assoc, Category.assoc, toImageClosure_ι]) hc.1
  rw [← hc'] at hc
  obtain ⟨d, hd, -, hdc⟩ := hι.exists_isColimitCocone _ hc.sset
    (x := ⟨coconeApex c', (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hy⟩) rfl
  have key := isColimitCocone_comp_of_eq ι (by rw [ι₀_coconeCylinder])
    (isColimitCocone_of_sset hdc) (by
      rwa [← hd, coconeCylinder_coconeSpaceMap, coconeApex_coconeSpaceMap] at hc) hht
  rwa [Category.assoc, toImageClosure_ι] at key

end FurtherNotions.AccessibleNerve
