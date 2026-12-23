/-
Graded 2-vector spaces with the trivial braiding have no gapped boundary.
-/
import Canon.HigherFusion.FusionTwo.EmergentFermions.TopologicalOrder
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Degrees
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Objects
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVectBraided
import Canon.Lemmas.FurtherNotions.FusionTwo.TrivialLines

/-!
# Graded 2-vector spaces have no gapped boundary

The 2-vector spaces graded by a nontrivial commutative group, with the trivial braiding, are a
degenerate braided fusion 2-category. The lines in it are trivial, and there are no nonzero
1-morphisms between objects of different degrees. So it is not the Drinfeld centre of a fusion
2-category.

* `FurtherNotions.FusionTwo.not_areBraidedEquivalent_gradedTwoVect`.
-/

universe u v

open CategoryTheory Bicategory HigherFusion HigherFusion.GradedTwoVect Limits

noncomputable section

namespace FurtherNotions.FusionTwo

variable {k : Type u} [Field k] {G : Type v} {X Y : GradedTwoVect k G}

/-- A simple functor between graded 2-vector spaces has one basis vector. -/
theorem exists_single_iso (f : X ⟶ Y) (hf : Simple f) : ∃ p, Nonempty (single p ≅ f) := by
  rcases isEmpty_or_nonempty f.basis with h | ⟨⟨b⟩⟩
  · exact absurd (isZero_of_isEmpty h) (Simple.not_isZero f)
  · have : IsSplitMono (vectorι f b) := .mk' ⟨vectorπ f b, vectorι_π f b⟩
    have := isIso_of_mono_of_nonzero (f := vectorι f b) fun h0 =>
      single_id_ne_zero (place f b) (by rw [← vectorι_π, h0, zero_comp])
    exact ⟨_, ⟨asIso (vectorι f b)⟩⟩

/-- The simple endomorphisms of simple graded 2-vector spaces are trivial. -/
theorem nonempty_iso_id_of_simple (hX : Simple (𝟙 X)) (f : X ⟶ X) (hf : Simple f) :
    Nonempty (f ≅ 𝟙 X) := by
  obtain ⟨p, ⟨e⟩⟩ := exists_single_iso f hf
  obtain ⟨q, ⟨e'⟩⟩ := exists_single_iso _ hX
  have : Subsingleton X.ι := Fintype.card_le_one_iff_subsingleton.1 (card_of_simple_id X hX).le
  obtain rfl : p = q := Subsingleton.elim _ _
  exact ⟨e.symm ≪≫ e'⟩

/-- A simple graded 2-vector space has only zero functors to some other, if there are two degrees.
-/
theorem exists_forall_isZero [Nontrivial G] (hX : Simple (𝟙 X)) :
    ∃ Y : GradedTwoVect k G, ¬ IsZero (𝟙 Y) ∧ ∀ f : X ⟶ Y, IsZero f := by
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 (card_of_simple_id X hX)
  obtain ⟨g, hg⟩ := exists_ne (X.deg x)
  let Y : GradedTwoVect k G := ⟨Unit, fun _ => g⟩
  have : Unique Y.ι := inferInstanceAs (Unique Unit)
  have := simple_id_of_unique Y
  exact ⟨Y, Simple.not_isZero _, fun f => isZero_of_isPure hg.symm f (fun y => by rw [hx y])
    fun _ => rfl⟩

/-- **Graded 2-vector spaces with the trivial braiding are equivalent to no Drinfeld centre** of a
fusion 2-category, if the group of degrees is not trivial. -/
theorem not_areBraidedEquivalent_gradedTwoVect {Z : Type*} [Bicategory Z]
    [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear ℂ (a ⟶ b)] {MZ : MonoidalBicategory Z}
    {Bz : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
      MZ.tensorUnit MZ.twoUnitors} (hb : HasGappedBoundary Bz) (G : Type v) [CommGroup G]
    [Nontrivial G] : ¬ AreBraidedEquivalent ℂ Bz (GradedTwoVect.braided ℂ G) := by
  rintro ⟨H, hH⟩
  obtain ⟨C, _, _, _, MC, hC, hZ⟩ := hb
  have hF := hH.isEquivalence.isBiequivalence
  obtain ⟨b, hb, hb'⟩ := exists_generator_of_trivialLines hC hZ fun b hb =>
    nonempty_iso_id_of_isBiequivalence hF (nonempty_iso_id_of_simple (simple_id_obj hF hb))
  obtain ⟨Y, hY, hY'⟩ := exists_forall_isZero (simple_id_obj hF hb)
  obtain ⟨f, hf⟩ := exists_hom_of_isBiequivalence hF hb' Y hY
  exact hf (hY' f)

end FurtherNotions.FusionTwo

end
