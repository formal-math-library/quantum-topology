import Canon.HigherFusion.Condensation.Envelope.Proofs

/-!
# The characterisation of the condensation completion

The condensation completions of a category are the fully faithful functors into condensation
complete categories in which every object is a condensate of one in the image.

## Main results

* `HigherFusion.isCondensationEnvelope_iff`: this characterisation.
-/

universe u

open CategoryTheory HigherCat

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace HigherFusion

/-- **The condensation completion** of a locally condensation complete `C` is, up to equivalence,
the fully faithful functor from `C` to a category with all condensates in which every object is a
condensate of an object of `C`. -/
theorem isCondensationEnvelope_iff {n : ℕ} {C K : InftyNCat.{u} (n + 1)}
    {ι : (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj C ⟶
      (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K} :
    IsCondensationEnvelope ι ↔ IsLocallyCondensationComplete C.obj ∧
      ∃ (K' : InftyNCat.{u} (n + 1)) (f : C ⟶ K')
        (e : (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K' ≅
          (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K),
        IsFullyFaithful f.hom ∧ CondensatesExhaust f.hom ∧ IsCondensationComplete K'.obj ∧
          ι = (levelwiseWeakEquivalences (n + 1)).Q.map f ≫ e.hom := by
  constructor
  · intro h
    obtain ⟨K', f, hf, he, cK⟩ := Condensation.exists_extension C h.1
    obtain ⟨e, h'⟩ := Condensation.exists_iso_of_isCondensationEnvelope
      (Condensation.restrictionEquivalence n) f hf he cK h
    exact ⟨h.1, K', f, e, hf, he, cK, h'⟩
  · rintro ⟨hC, K', f, e, hf, he, cK, rfl⟩
    obtain ⟨-, T, c, e', hc, h⟩ := Condensation.isCondensationEnvelope_map
      (Condensation.restrictionEquivalence n) f hC hf he cK
    refine ⟨hC, T, c, e' ≪≫ e, hc, ?_⟩
    rw [h]
    simp only [Category.assoc, Iso.trans_hom]

end HigherFusion
