import Canon.HigherCat.AlgUple

/-!
# Uniqueness of the uple space of composite algebras

The predicate `IsAlgUple p Y` determines `Y` up to isomorphism: an embedding as the uple space
of composite algebras is injective at every level with a prescribed image, so two such
embeddings differ by an isomorphism of the uple spaces.

## Main results

* `HigherCat.IsAlgUple.of_iso`: the predicate is stable under isomorphisms.
* `HigherCat.IsAlgEmbedding.exists_iso_comp_eq`: two embeddings as the uple space of composite
  algebras differ by an isomorphism compatible with them.
* `HigherCat.IsAlgUple.nonempty_iso`: two uple spaces of composite algebras are isomorphic.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

namespace HigherCat

variable {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n} {Y Y' : NUpleSimplicialSpace.{u} (n + 1)}

/-- Being the uple space of composite algebras is stable under isomorphisms. -/
theorem IsAlgUple.of_iso (h : IsAlgUple p Y) (e : Y ≅ Y') : IsAlgUple p Y' := by
  obtain ⟨ι, hι⟩ := h
  refine ⟨e.inv ≫ ι, fun K => ?_⟩
  have hm := (hι K).1
  refine ⟨?_, ?_⟩
  · rw [NatTrans.comp_app]
    infer_instance
  · rw [NatTrans.comp_app, Subcomplex.range_comp, Subcomplex.range_eq_top, Subcomplex.image_top]
    exact (hι K).2

/-- Two embeddings as the uple space of composite algebras of `p` differ by an isomorphism of
the uple spaces: there is an isomorphism compatible with the two embeddings. -/
theorem IsAlgEmbedding.exists_iso_comp_eq {ι : Y ⟶ (algAmbient n).obj C}
    {ι' : Y' ⟶ (algAmbient n).obj C} (hι : IsAlgEmbedding p ι) (hι' : IsAlgEmbedding p ι') :
    ∃ e : Y ≅ Y', e.hom ≫ ι' = ι := by
  have hm : ∀ K, Mono (ι.app (op K)) := fun K => (hι K).1
  have hm' : ∀ K, Mono (ι'.app (op K)) := fun K => (hι' K).1
  have hr : ∀ K, Subcomplex.range (ι.app (op K)) = Subcomplex.range (ι'.app (op K)) :=
    fun K => (hι K).2.trans (hι' K).2.symm
  let φ : ∀ K : Fin (n + 1) → SimplexCategory, Y.obj (op K) ≅ Y'.obj (op K) := fun K =>
    asIso (Subcomplex.toRange (ι.app (op K))) ≪≫ Subcomplex.eqToIso (hr K) ≪≫
      (asIso (Subcomplex.toRange (ι'.app (op K)))).symm
  have hφ : ∀ K, (φ K).hom ≫ ι'.app (op K) = ι.app (op K) := by
    intro K
    have h1 : inv (Subcomplex.toRange (ι'.app (op K))) ≫ ι'.app (op K) =
        (Subcomplex.range (ι'.app (op K))).ι := by
      rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
    simp only [φ, Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv, Subcomplex.eqToIso_hom,
      Category.assoc, h1, Subcomplex.homOfLE_ι, Subcomplex.toRange_ι]
  refine ⟨NatIso.ofComponents (fun K => φ K.unop) ?_, ?_⟩
  · intro K K' f
    have := hm' K'.unop
    rw [← cancel_mono (ι'.app (op K'.unop)), Category.assoc, Category.assoc, hφ]
    erw [ι'.naturality f, ι.naturality f]
    rw [← Category.assoc]
    erw [hφ K.unop]
  · ext K : 2
    exact hφ K.unop

/-- Any two uple spaces of composite algebras of `p` are isomorphic: the predicate determines
the uple space up to isomorphism. -/
theorem IsAlgUple.nonempty_iso (h : IsAlgUple p Y) (h' : IsAlgUple p Y') : Nonempty (Y ≅ Y') := by
  obtain ⟨ι, hι⟩ := h
  obtain ⟨ι', hι'⟩ := h'
  obtain ⟨e, -⟩ := hι.exists_iso_comp_eq hι'
  exact ⟨e⟩

end HigherCat
