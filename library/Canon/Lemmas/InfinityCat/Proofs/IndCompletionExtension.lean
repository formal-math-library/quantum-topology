/-
Functors that exhibit an Ind-completion, and the extension to the Ind-category.
-/
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.IndObjects
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.SmallModel
import Canon.Lemmas.InfinityCat.IndEquivalence.Completions
import Canon.Lemmas.FurtherTheorems.SmallTensor.Proofs.FilteredColimits

/-!
# The Ind-completion and the extension to the Ind-category

`InfinityCat.IsIndCompletion f` says that `f : C ⟶ D` is fully faithful with compact values which
generate `D` under small filtered colimits.  For a small infinity-category `C` with the Yoneda
embedding `j : C ⟶ Ind(C)` this says that the extension of `f` to `Ind(C)` that preserves small
filtered colimits is an equivalence.

See more: J. Lurie, *Higher topos theory*, Definition 5.3.5.1 and Propositions 5.3.5.10 and
5.3.5.11.

## Main results

* `InfinityCat.indCategory_eq_fullSubcomplex_elements`: the objects of the Ind-category.
* `InfinityCat.isIndCompletion_iff_isEquivalence`: for a given extension.
* `InfinityCat.isIndCompletion_iff_exists_isEquivalence`: without one.
-/

universe w

open CategoryTheory Simplicial Opposite SSet Cardinal InfinityFoundations

namespace InfinityCat

/-- The Ind-category of a small infinity-category `C` is the full subcategory of the presheaves on
`C` that classify right fibrations over `C` with filtered total space. -/
theorem indCategory_eq_fullSubcomplex_elements (C : SSet.{w + 1}) [Quasicategory C]
    [∀ n, Small.{w} (C.obj n)] : indCategory C ℵ₀ isRegular_aleph0 =
      fullSubcomplex (presheaves.{w} C)
        {X | SSet.IsCardinalFiltered.{w} ℵ₀ (presheaves.elements X).op} := by
  ext n x
  refine ⟨fun h v => (mem_indCategory_iff (hκ := isRegular_aleph0)).1
    ((indCategory C ℵ₀ isRegular_aleph0).map v.op h), fun h v => ?_⟩
  have h' := (mem_indCategory_iff (hκ := isRegular_aleph0)).2 (h v) (𝟙 _)
  rwa [op_id, Functor.map_id_apply] at h'

variable {C D : SSet.{w + 1}} [Quasicategory C] [∀ n, Small.{w} (C.obj n)]
  {j : C ⟶ (indCategory C ℵ₀ isRegular_aleph0 : SSet.{w + 1})}

/-- The Yoneda embedding exhibits the Ind-category as the Ind-completion. -/
theorem isIndCompletion_of_isYonedaEmbedding
    (hj : IsYonedaEmbedding (j ≫ (indCategory C ℵ₀ isRegular_aleph0).ι)) :
    IsIndCompletion.{w} j := by
  obtain ⟨i, hi, h⟩ := exists_isIndCompletion_indCategory hj
  rwa [(cancel_mono _).1 hi] at h

/-- **Ind-completions and extensions to the Ind-category.**  Let `j : C ⟶ Ind(C)` be the Yoneda
embedding of a small infinity-category and `D` an infinity-category with small filtered colimits.
Then `f : C ⟶ D` exhibits `D` as the Ind-completion of `C` if and only if its extension
`F : Ind(C) ⟶ D` that preserves small filtered colimits is an equivalence. -/
theorem isIndCompletion_iff_isEquivalence [Quasicategory D]
    (hj : IsYonedaEmbedding (j ≫ (indCategory C ℵ₀ isRegular_aleph0).ι))
    (hD : HasFilteredColimits.{w} D) {f : C ⟶ D}
    {F : (indCategory C ℵ₀ isRegular_aleph0 : SSet.{w + 1}) ⟶ D}
    (hF : IsFilteredExtension.{w} j f F) : IsIndCompletion.{w} f ↔ IsEquivalence F := by
  obtain ⟨_, _, hI, hff, hcpt, hgen⟩ := isIndCompletion_of_isYonedaEmbedding hj
  refine Iff.trans ?_ (isEquivalence_iff_of_isFilteredExtension (D := D)
    (fun K hK hf p => hI K hK p hf) hff.toInfinityCat hcpt
    (fun P hP hcl => hgen P (fun a => hP _ ⟨a, rfl⟩) hcl) hF).symm
  constructor
  · rintro ⟨_, _, -, hf, hc, hg⟩
    exact ⟨hf.toInfinityCat, hc, fun P hP hcl => hg P (fun a => hP _ ⟨a, rfl⟩) hcl⟩
  · rintro ⟨hf, hc, hg⟩
    exact ⟨‹_›, ‹_›, fun K hK p hf => hD K hK hf p, hf.toQuasicategory, hc,
      fun P hP hcl => hg P (by rintro _ ⟨a, rfl⟩; exact hP a) hcl⟩

/-- **The Ind-completion is the Ind-category.**  A functor `f` out of a small infinity-category `C`
exhibits `D` as the Ind-completion of `C` if and only if it has an extension `F : Ind(C) ⟶ D` along
the Yoneda embedding that preserves small filtered colimits and is an equivalence.  Here `Ind(C)`
consists of the presheaves that classify right fibrations with filtered total space
(`indCategory_eq_fullSubcomplex_elements`). -/
theorem isIndCompletion_iff_exists_isEquivalence
    (hj : IsYonedaEmbedding (j ≫ (indCategory C ℵ₀ isRegular_aleph0).ι)) {f : C ⟶ D} :
    IsIndCompletion.{w} f ↔ ∃ F, IsFilteredExtension.{w} j f F ∧ IsEquivalence F := by
  have h := isIndCompletion_of_isYonedaEmbedding hj
  constructor
  · intro hf
    have := hf.2.1
    have hD : HasFilteredColimits.{w} D := fun K hK hfil p => hf.2.2.1 K hK p hfil
    obtain ⟨F, hF⟩ := h.exists_isFilteredExtension (φ := 𝟙 C)
      ⟨‹_›, ‹_›, 𝟙 C, areNaturallyEquivalent_refl _, areNaturallyEquivalent_refl _⟩ hD f
    exact ⟨F, hF, (isIndCompletion_iff_isEquivalence hj hD hF).1 hf⟩
  · rintro ⟨F, hF, he⟩
    have := he.2.1
    exact FurtherTheorems.SmallTensor.isIndCompletion_of_areNaturallyEquivalent
      (h.comp_isEquivalence he) hF.2

end InfinityCat
