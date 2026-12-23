/-
The linear Gray category of words over algebroids of frames is a Morita context.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.ExistsImage
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.FrameRelation
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Spans
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.UnitEquivalence

/-!
# Morita contexts of words

The objects of a Morita context have frames over one of them.  The linear Gray category of words of
free left modules over the algebroids of these frames is again a Morita context, since it is related
to the given one.

* `invertibleContext_of_frames`: the linear Gray category of words is a Morita context.
-/

universe u

open CategoryTheory Bicategory HigherFusion Limits
open LinearGrayCat.Functor (IsWeakEquivalence)
open ShortProofs.HigherFusion (InvertibleContext)

namespace FurtherProofs.MultifusionClassification

open Algebroid

variable {k : Type u} [Field k] {n : ℕ} (W : BimoduleContext k n) {o : Fin (n + 1)}
  {z : BimoduleContext k 0} (θ : (corner o).obj W ⟶ z) {G : Fin (n + 1) → Type u}
  {y : ∀ i, G i → Frame (gray W) i o} {A : ∀ i, Algebroid (gray z) (G i)}
  (hy : ∀ i, A i = (ofFrames (gray W) o (y i)).map θ.1.functor) (hA : ∀ i, (A i).IsCoherent)
  (hG : ∀ i, Nonempty (G i)) (hs : ∀ i, (A i).IsSplit) {e : G o} (he : (A o).IsTrivial e)
  (h₁ : (y o e).obj = (gray W).unit o) (h₂ : (y o e).dual = (gray W).unit o)

include hy he h₁ h₂

/-- **The linear Gray category of words** over the algebroids of frames of a Morita context is a
Morita context. -/
theorem invertibleContext_of_frames :
    InvertibleContext k (wordCentralCat hA hG hs z.toCentralCat.central) := by
  have hW := W.isInvertible
  have hR : (frameRelation hy (words hA hG hs)).HasDuals :=
    frameRelation_hasDuals hy hG hs (fun f => hW.hasAdjoints f) hW.hasDuals
  have hΦ : IsWeakEquivalence (frameRelation hy (words hA hG hs)).fstFunctor := by
    refine GrayRelation.isWeakEquivalence_fst hW hR (o := o) (fun i => ?_) fun {i j a b} p => ?_
    · obtain ⟨g⟩ := hG i
      refine ⟨⟨_, ⟨_, .word g _ e⟩, .word g ((gray W).unit o) e⟩, ?_⟩
      have h : (gray W).tensor (y i g).obj ((gray W).tensor ((gray W).unit o) (y o e).dual) =
          (y i g).obj := by
        rw [h₂, (gray W).tensor_unit, (gray W).tensor_unit]
      have h' (x : (gray W).hom i o) (hx : x = (y i g).obj) : ¬ IsZero (𝟙 x) := by
        subst hx
        exact (y i g).2.2
      exact h' _ h
    · exact exists_isImage hy a.mem b.mem p
  refine InvertibleContext.of_products hW hΦ (GrayRelation.hasDuals_gray hR hΦ)
    (frameRelation hy (words hA hG hs)).sndFunctor o θ.1 θ.2
    (cornerHom hA hG hs z.toCentralCat.central he) (isWeakEquivalence_unitValueFunctor hA hG hs he)
    ?_ (frameRelation_corner hy hG hs he h₁ h₂) ?_
  · exact fun r => ⟨⟨word hA e r e, .word e r e⟩, he.value_wordObj (hA o) r⟩
  · rintro i j ⟨U, hU⟩
    cases hU with
    | one => exact Or.inl ⟨⟨_, ⟨_, .one i⟩, .one i⟩, rfl⟩
    | word g r h =>
      refine Or.inr ⟨⟨_, ⟨_, .word g _ e⟩, .word g ((gray W).unit o) e⟩,
        ⟨word hA e r e, .word e r e⟩, ⟨_, ⟨_, .word e _ h⟩, .word e ((gray W).unit o) h⟩,
          Subtype.ext ?_⟩
      have h₃ : θ.1.functor.obj 0 0 ((gray W).unit o) = (gray z).unit 0 := θ.1.functor.obj_unit 0
      refine (congrArg (fun V => (word hA g _ e).comp V) (Algebroid.word_comp hA e r e e _ h)).trans
        ((Algebroid.word_comp hA g _ e e _ h).trans (congrArg (word hA g · h) ?_))
      rw [h₃, he.obj, (gray z).unit_tensor, (gray z).unit_tensor, (gray z).unit_tensor,
        (gray z).tensor_unit]

end FurtherProofs.MultifusionClassification
