/-
Relative 2-handlebodies in standard form carried by isotopies of the front face.
-/
import Canon.Lemmas.FurtherNotions.KirbySteps.ThinImage
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Carry

/-!
# Isotopies of the front face that keep a standard form

An isotopy of the front face may end with a map that carries the feet of the 1-handles and the legs
of a relative 2-handlebody in standard form to those of another standard form, or keeps them.  When
it carries the ribbon of the framed tangle to the ribbon of another one, the handlebody is isotopic
to one built from the other tangle.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.IsBuiltFrom.exists_isIsotopic_of_isCarriedTo`
* `FurtherNotions.RelativeHandlebody.Handlebody.IsBuiltFrom.exists_isIsotopic`
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s t a c a' c' m : ℕ} {k k' : ℕ → ℕ} {S : FramedTangleB a c} {S' : FramedTangleB a' c'}
  {F : ℝ → Space → Space} {ε : ℝ}

namespace Handlebody

/-- An isotopy of the front face that carries the 1-handles to those of another slab carries the
points outside the feet to such points. -/
theorem image_outside_eq {V V' : OneHandlebody s t} (hF : IsFaceIsotopy s t V.height V'.height F)
    (h : V.IsCarriedTo V' (F 1)) :
    F 1 '' (V.region.outside : Set Space) = V'.region.outside := by
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact (h.isEmbedding hF).mem_outside p hp
  obtain ⟨p, rfl⟩ := (hF.bijective 1).2 q
  refine ⟨p, ⟨hF.apply_mem_slab_iff.1 hq.1, fun hp => hq.2 ?_⟩, rfl⟩
  simp only [mem_iUnion] at hp ⊢
  obtain ⟨φ, hφ, b, v, hv, rfl⟩ := hp
  obtain ⟨ψ, hψ, e⟩ := h.exists_feet hF hφ
  exact ⟨ψ, hψ, b, v, hv, e b (closedBall_subset_closedBall (by norm_num) hv)⟩

/-- **Isotopies that carry a standard form to another one.** -/
theorem IsBuiltFrom.exists_isIsotopic_of_isCarriedTo {W : Handlebody s t} (h : W.IsBuiltFrom m k S)
    (htr : W.trace = (W.region.outside : Set Space) ∩
      (lowerLegs s m k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t W.height ε))
    (hF : IsFaceIsotopy s t W.height W.height F)
    (hfeet : W.toOneHandlebody.IsCarriedTo W.toOneHandlebody (F 1))
    (hlow : F 1 '' lowerLegs s m k ε = lowerLegs s m k' ε)
    (hup : ∀ p ∈ upperLegs t W.height ε, F 1 p = p) (hS' : IsPlaced s t m k' S')
    (hh : S'.height = S.height) (hthin : IsThin ε S')
    (himage : F 1 '' (raise 1 '' ribbon ε S) = raise 1 '' ribbon ε S') :
    ∃ W' : Handlebody s t, W.IsIsotopic W' ∧ W'.IsBuiltFrom m k' S' ∧
      W'.trace = (W'.region.outside : Set Space) ∩
        (lowerLegs s m k' ε ∪ raise 1 '' ribbon ε S' ∪ upperLegs t W'.height ε) := by
  have htr' : (W.carryTo _ hF hfeet).trace = (W.region.outside : Set Space) ∩
      (lowerLegs s m k' ε ∪ raise 1 '' ribbon ε S' ∪ upperLegs t W.height ε) := by
    rw [trace_carryTo, htr, image_inter (hF.bijective 1).1, image_outside_eq hF hfeet, image_union,
      image_union, himage, hlow,
      (show EqOn (F 1) id (upperLegs t W.height ε) from hup).image_eq, image_id]
  exact ⟨W.carryTo _ hF hfeet, W.isIsotopic_carryTo _ hF hfeet,
    ⟨hS', h.height_eq.trans (by rw [hh]), h.handles_eq, ε, hthin, htr'⟩, htr'⟩

/-- **Isotopies that keep the feet and the legs of a standard form.** -/
theorem IsBuiltFrom.exists_isIsotopic {W : Handlebody s t} (h : W.IsBuiltFrom m k S)
    (htr : W.trace = (W.region.outside : Set Space) ∩
      (lowerLegs s m k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t W.height ε))
    (hF : IsFaceIsotopy s t W.height W.height F)
    (hfeet : ∀ φ ∈ W.handles, ∀ b, ∀ v ∈ closedBall (0 : Space) 2, F 1 (φ b v) = φ b v)
    (hlow : ∀ p ∈ lowerLegs s m k ε, F 1 p = p)
    (hup : ∀ p ∈ upperLegs t W.height ε, F 1 p = p) (hS' : IsPlaced s t m k S')
    (hh : S'.height = S.height) (hthin : IsThin ε S')
    (himage : F 1 '' (raise 1 '' ribbon ε S) = raise 1 '' ribbon ε S') :
    ∃ W' : Handlebody s t, W.IsIsotopic W' ∧ W'.IsBuiltFrom m k S' ∧
      W'.trace = (W'.region.outside : Set Space) ∩
        (lowerLegs s m k ε ∪ raise 1 '' ribbon ε S' ∪ upperLegs t W'.height ε) :=
  h.exists_isIsotopic_of_isCarriedTo htr hF
    ⟨fun φ hφ => ⟨φ, hφ, fun b v hv => (hfeet φ hφ b v hv).symm⟩,
      fun φ hφ => ⟨φ, hφ, fun b v hv => (hfeet φ hφ b v hv).symm⟩⟩
    ((show EqOn (F 1) id (lowerLegs s m k ε) from hlow).image_eq.trans (image_id _)) hup hS' hh
    hthin himage

end Handlebody

end FurtherNotions.RelativeHandlebody

end
