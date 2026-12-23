import Canon.Lemmas.FurtherTheory.InfinityCat.IndOfCompactObjects
import Canon.Lemmas.InfinityCat.CompactlyGeneratedDualisable
import Canon.Lemmas.InfinityCat.Proofs.IndCompletionExtension

/-!
# Compactly generated infinity-categories are presentable Ind-categories

An infinity-category is compactly generated if and only if it is presentable and `ℵ₀`-accessible,
that is, equivalent to the Ind-category of a small infinity-category.

See more: J. Lurie, *Higher topos theory*, Definitions 5.4.2.1 and 5.5.7.1.

## Main results

* `InfinityCat.isCompactlyGenerated_iff_exists_isEquivalence`: the statement.
-/

universe w

open CategoryTheory Simplicial SSet Cardinal InfinityFoundations

namespace InfinityCat

/-- **An infinity-category is compactly generated if and only if it is presentable and
`ℵ₀`-accessible**: equivalent to the Ind-category of a small infinity-category. -/
theorem isCompactlyGenerated_iff_exists_isEquivalence {C : SSet.{w + 1}} [Quasicategory C] :
    IsCompactlyGenerated.{w} C ↔ IsPresentable.{w} C ∧
      ∃ (D : SSet.{w + 1}) (_ : Quasicategory D) (_ : ∀ n, Small.{w} (D.obj n))
        (F : (indCategory D ℵ₀ isRegular_aleph0 : SSet.{w + 1}) ⟶ C), IsEquivalence F := by
  constructor
  · intro h
    refine ⟨h.isPresentable, ?_⟩
    obtain ⟨-, hco, hloc, S, _, hS, hgen⟩ := h
    have hi : IsIndCompletion.{w} (fullSubcomplex C S).ι :=
      ⟨inferInstance, ‹_›, fun K hK p _ => hco K hK p,
        (isFullyFaithful_fullSubcomplex_ι S).toQuasicategory,
        fun a => hS _ ((vertex_mem_fullSubcomplex_iff _).1 a.2), fun Q hQ hcl x => by
          obtain ⟨K, hK, p, c, hf, hk, hc, rfl⟩ := hgen x
          exact hcl K hK p c hf hc fun k => hQ ⟨_, (vertex_mem_fullSubcomplex_iff _).2 (hk k)⟩⟩
    have : Quasicategory (fullSubcomplex C S : SSet.{w + 1}) := hi.1
    have : Small.{w} ((fullSubcomplex C S : SSet.{w + 1}) _⦋0⦌) := small_of_injective
      (f := fun x => (⟨x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2⟩ : S))
      fun x y h => Subtype.ext (congrArg (fun z : S => z.1) h)
    obtain ⟨A, hA, φ, hφ⟩ := exists_small_model
      ((hasSmallFillers_of_locallySmall hloc).fullSubcomplex S) Set.univ
      fun c => ⟨c, trivial, ⟨Iso.refl _⟩⟩
    obtain ⟨-, F, -, hF, -⟩ := hi.exists_equivalence_indCategory hφ
    exact ⟨A, hφ.1, hA, F, hF⟩
  · rintro ⟨⟨hco, hloc, -⟩, D, _, _, F, hF⟩
    obtain ⟨y, hy⟩ := exists_isYonedaEmbedding D
    obtain ⟨j, -, hj⟩ := exists_isIndCompletion_indCategory hy
    obtain ⟨_, _, hfil, hff, hc, hgen⟩ := hj.comp_isEquivalence hF
    let P : Set (C _⦋0⦌) := Set.range ((j ≫ F).app _)
    refine isCompactlyGenerated_of_isIndCompletion (P := P) (S := P)
      ⟨inferInstance, ‹_›, hfil, (isFullyFaithful_fullSubcomplex_ι P).toQuasicategory,
        fun a => ?_, fun Q hQ hcl => hgen Q (fun d => ?_) hcl⟩ hco hloc subset_rfl ?_
    · obtain ⟨d, hd⟩ := (vertex_mem_fullSubcomplex_iff _).1 a.2
      exact show SSet.IsCardinalCompact.{w} ℵ₀ a.1 from hd ▸ hc d
    · exact hQ ⟨_, (vertex_mem_fullSubcomplex_iff _).2 ⟨d, rfl⟩⟩
    · exact fun x hx => ⟨x, hx, _, isInvertibleEdge_id x⟩

end InfinityCat
