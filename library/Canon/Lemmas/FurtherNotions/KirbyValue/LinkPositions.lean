/-
Isotopies of relative 2-handlebodies as isotopies of band germs.
-/
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.GermBridge
import Canon.Lemmas.FurtherNotions.KirbyValue.Positions

/-!
# Isotopic relative 2-handlebodies

An isotopy of the attaching maps of a relative 2-handlebody carries every family of bands that
sweeps out its framed link to one that sweeps out the framed link of the other handlebody.  So an
invariant of band germs has the same values for isotopic handlebodies.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.exists_position_of_eqvGen`.
-/

open Set Function Metric Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

open KirbyIsotopy

variable {s t n : ℕ} {W W' : Handlebody s t}

/-- The family `g` of bands sweeps out the framed link of `W`. -/
structure Handlebody.IsSweptBy (W : Handlebody s t) (g : Fin n → ℝ × ℝ → W.region.Front) :
    Prop where
  isBandFamily : IsBandFamily (𝓡 3) g
  link_eq : (W.link : Set W.region.Front) = bandSet g

/-- The position given by a family of bands that sweeps out the framed link. -/
def Handlebody.IsSweptBy.position {g : Fin n → ℝ × ℝ → W.region.Front} (h : W.IsSweptBy g) :
    Position s t n :=
  ⟨W.toOneHandlebody, g, h.isBandFamily.isBandGerm⟩

namespace Handlebody

/-- The framed link of a relative 2-handlebody is swept out by a family of bands. -/
theorem exists_isSweptBy (W : Handlebody s t) :
    ∃ (n : ℕ) (g : Fin n → ℝ × ℝ → W.region.Front), W.IsSweptBy g := by
  obtain ⟨n, g, hg, h⟩ := W.link.exists_bands
  exact ⟨n, g, hg, h⟩

/-- Isotopy of relative 2-handlebodies is symmetric. -/
theorem IsIsotopic.symm (h : W.IsIsotopic W') : W'.IsIsotopic W := by
  obtain ⟨F, hF, h1, h2, h3⟩ | ⟨L, hL, rfl⟩ := h
  · obtain ⟨G, hG, hl, -⟩ := hF.exists_symm
    refine Or.inl ⟨G, hG, fun φ hφ => ?_, fun φ hφ => ?_, ?_⟩
    · obtain ⟨ψ, hψ, e⟩ := h2 φ hφ
      refine ⟨ψ, hψ, fun b v hv => ?_⟩
      rw [comp_apply, e b hv]
      exact (hl _).symm
    · obtain ⟨ψ, hψ, e⟩ := h1 φ hφ
      refine ⟨ψ, hψ, fun b v hv => ?_⟩
      rw [comp_apply, e b hv]
      exact (hl _).symm
    · rw [h3, ← image_comp, hl.comp_eq_id, image_id]
  · exact Or.inr ⟨W.link, hL.symm, rfl⟩

/-- An isotopy of the attaching maps carries bands that sweep out the framed link to such bands. -/
theorem IsIsotopic.exists_position (h : W.IsIsotopic W') {g : Fin n → ℝ × ℝ → W.region.Front}
    (hg : W.IsSweptBy g) : ∃ (g' : Fin n → ℝ × ℝ → W'.region.Front) (hg' : W'.IsSweptBy g'),
      Relation.EqvGen Position.Move hg.position hg'.position := by
  obtain ⟨F, hF, h1, h2, h3⟩ | ⟨L, hL, rfl⟩ := h
  · have e := OneHandlebody.IsCarriedTo.isEmbedding (V := W.toOneHandlebody)
      (V' := W'.toOneHandlebody) ⟨h1, h2⟩ hF
    refine ⟨fun i q => e.map (g i q), ⟨hg.isBandFamily.comp_of_injOn e.contMDiff_map
      e.injective_map.injOn (fun x _ => e.injective_mfderiv_map x) fun _ _ =>
        BoundarylessManifold.isInteriorPoint, ?_⟩,
      .rel _ _ (.face (.of_isFaceIsotopy hF ⟨h1, h2⟩ g))⟩
    rw [bandSet_comp, ← hg.link_eq]
    exact W'.region.trace_injective (h3.trans (e.trace_image _).symm)
  · obtain ⟨g', hg', hL', h⟩ := exists_germs_of_isotopicB hL hg.isBandFamily hg.link_eq
    exact ⟨g', ⟨hg', hL'⟩, .rel _ _ (.germ hg.isBandFamily.isBandGerm hg'.isBandGerm
      (germIsotopic_of_eqvGen hg.isBandFamily.isBandGerm h))⟩

/-- **Isotopic relative 2-handlebodies**: every family of bands that sweeps out the framed link of
the first one is joined by isotopies of the attaching maps to one that sweeps out the framed link of
the second one. -/
theorem exists_position_of_eqvGen (h : Relation.EqvGen IsIsotopic W W')
    {g : Fin n → ℝ × ℝ → W.region.Front} (hg : W.IsSweptBy g) :
    ∃ (g' : Fin n → ℝ × ℝ → W'.region.Front) (hg' : W'.IsSweptBy g'),
      Relation.EqvGen Position.Move hg.position hg'.position := by
  suffices key : ∀ W W' : Handlebody s t, Relation.EqvGen IsIsotopic W W' →
      (∀ (g : Fin n → ℝ × ℝ → W.region.Front) (hg : W.IsSweptBy g), ∃ (g' : Fin n → ℝ × ℝ → _)
        (hg' : W'.IsSweptBy g'), Relation.EqvGen Position.Move hg.position hg'.position) ∧
      ∀ (g : Fin n → ℝ × ℝ → W'.region.Front) (hg : W'.IsSweptBy g), ∃ (g' : Fin n → ℝ × ℝ → _)
        (hg' : W.IsSweptBy g'), Relation.EqvGen Position.Move hg.position hg'.position from
    (key W W' h).1 g hg
  clear hg g h
  intro W W' h
  induction h with
  | rel W W' h => exact ⟨fun g hg => h.exists_position hg, fun g hg => h.symm.exists_position hg⟩
  | refl W => exact ⟨fun g hg => ⟨g, hg, .refl _⟩, fun g hg => ⟨g, hg, .refl _⟩⟩
  | symm W W' _ ih => exact ih.symm
  | trans W W' W'' _ _ ih ih' =>
    refine ⟨fun g hg => ?_, fun g hg => ?_⟩
    · obtain ⟨g', hg', h⟩ := ih.1 g hg
      obtain ⟨g'', hg'', h'⟩ := ih'.1 g' hg'
      exact ⟨g'', hg'', h.trans _ _ _ h'⟩
    · obtain ⟨g', hg', h⟩ := ih'.2 g hg
      obtain ⟨g'', hg'', h'⟩ := ih.2 g' hg'
      exact ⟨g'', hg'', h.trans _ _ _ h'⟩

end Handlebody

end FurtherNotions.RelativeHandlebody

end
