import Canon.Other.Proofs.Lemmas.Category.Splitting.Inverse
import Canon.Published3.Category.SemisimpleAbelian

/-!
# Categories split by a family of objects as semisimple categories

The proofs about fusion categories give an idempotent complete linear category with finite
biproducts the structure of an abelian category as soon as a family of objects splits it. Such a
category is semisimple in the official sense, and the structure is the official one. The semisimple
categories that arise are those whose simple objects have only scalar endomorphisms.

## Main results

* `Published3.Links.exists_isSplittingFamily_iff`: the categories split by a family.
* `Published3.Links.isSplittingFamily_abelian_eq`: the two structures of an abelian category agree.
-/

universe v u w

open CategoryTheory Limits

namespace Published3.Links

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- A category split by a family is presemisimple in the official sense. -/
theorem isPresemisimple_of_isSplittingFamily {ι : Type w} {s : ι → C}
    (h : Canon.IsSplittingFamily k s) : IsPresemisimple C where
  isSemisimpleObject X := by
    obtain ⟨n, idx, b, hb, rfl⟩ := h.exists_fin_bicone X
    exact ⟨n, fun a => s (idx a), b, fun a => h.simple (idx a), hb, ⟨Iso.refl _⟩⟩
  comp_ne_zero {X Y Z} hX hY hZ f g hf hg := by
    have := h.isSemisimpleCategory.isIso_of_ne_zero hX hY hf
    exact fun h0 => hg (by simpa using h0)

/-- A morphism between simple objects of a presemisimple category is zero or an isomorphism. -/
theorem isIso_of_ne_zero_of_isPresemisimple [IsPresemisimple C] {X Y : C} [Simple X] [Simple Y]
    (f : X ⟶ Y) (hf : f ≠ 0) : IsIso f := by
  obtain ⟨g, hg⟩ := exists_section_of_ne_zero f hf
  have : Mono g := mono_of_mono_fac hg
  have : IsIso g := isIso_of_mono_of_nonzero fun h => id_nonzero Y (by rw [← hg, h, zero_comp])
  exact ⟨g, by rw [← cancel_epi g, reassoc_of% hg, Category.comp_id], hg⟩

variable (k C) in
/-- An idempotent complete linear category with finite biproducts is split by a family of objects
exactly when it is semisimple in the official sense and its simple objects have only scalar
endomorphisms. -/
theorem exists_isSplittingFamily_iff [IsIdempotentComplete C] [HasFiniteBiproducts C] :
    (∃ (ι : Type u) (s : ι → C), Canon.IsSplittingFamily k s) ↔
      IsSemisimpleCategory C ∧ ∀ (X : C) [Simple X] (f : X ⟶ X), ∃ c : k, f = c • 𝟙 X := by
  constructor
  · rintro ⟨ι, s, h⟩
    have := isPresemisimple_of_isSplittingFamily h
    refine ⟨{}, fun X _ f => ?_⟩
    obtain ⟨i, ⟨e⟩⟩ := h.exists_iso_of_simple X
    obtain ⟨c, hc⟩ := h.exists_smul i (e.inv ≫ f ≫ e.hom)
    refine ⟨c, ?_⟩
    have := congrArg (fun t => e.hom ≫ t ≫ e.inv) hc
    simpa using this
  · rintro ⟨_, hC⟩
    let S : Setoid {X : C // Simple X} :=
      ⟨fun X Y => Nonempty (X.1 ≅ Y.1), fun X => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩,
        fun ⟨e⟩ ⟨e'⟩ => ⟨e ≪≫ e'⟩⟩
    refine ⟨Quotient S, fun q => q.out.1, ⟨fun i j hij f => ?_, fun i f => ?_, fun i => ?_,
      fun X => ?_⟩⟩
    · have := i.out.2
      have := j.out.2
      by_contra hf
      have := isIso_of_ne_zero_of_isPresemisimple f hf
      exact hij (Quotient.out_equiv_out.1 ⟨asIso f⟩)
    · have := i.out.2
      exact hC _ f
    · have := i.out.2
      exact id_nonzero _
    · obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
      have h1 : 𝟙 X = ∑ j, (e.inv ≫ b.π j) ≫ b.ι j ≫ e.hom := by
        have := congrArg (fun t => e.inv ≫ t ≫ e.hom) (IsBilimit.total hb)
        simpa [Preadditive.sum_comp, Preadditive.comp_sum] using this.symm
      rw [h1]
      refine Submodule.sum_mem _ fun j _ => Submodule.subset_span ?_
      obtain ⟨d⟩ : Nonempty ((⟦⟨T j, hT j⟩⟧ : Quotient S).out.1 ≅ T j) :=
        Quotient.mk_out (s := S) ⟨T j, hT j⟩
      exact ⟨_, (e.inv ≫ b.π j) ≫ d.inv, d.hom ≫ b.ι j ≫ e.hom, by simp⟩

/-- The structure of an abelian category on an idempotent complete linear category with finite
biproducts that is split by a family is the official structure of a semisimple category. -/
theorem isSplittingFamily_abelian_eq [IsIdempotentComplete C] [HasFiniteBiproducts C]
    {ι : Type w} {s : ι → C} (h : Canon.IsSplittingFamily k s) :
    ∃ _ : IsSemisimpleCategory C, h.abelian = semisimpleAbelian C :=
  have := isPresemisimple_of_isSplittingFamily h
  ⟨{}, rfl⟩

end Published3.Links
