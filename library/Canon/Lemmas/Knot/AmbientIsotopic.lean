/-
Elementary properties of ambient isotopy of subsets.
-/
import Canon.Knot.Ambient
import Mathlib.Data.Set.Card

/-!
# Ambient isotopy is an equivalence relation

Lemmas on `Knot.AmbientIsotopic`: it is reflexive, symmetric and transitive, it is carried along
homeomorphisms of the ambient space, and ambient isotopic sets are homeomorphic images of each
other, so they share every topological property of a subset.
-/

namespace Knot

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

namespace AmbientIsotopic

/-- The final homeomorphism of an ambient isotopy carries the first set onto the second. -/
theorem exists_homeomorph {K K' : Set M} (h : AmbientIsotopic K K') : ∃ f : M ≃ₜ M, f '' K = K' := by
  obtain ⟨h, -, -, h1⟩ := h
  exact ⟨h 1, h1⟩

/-- Ambient isotopic sets are coarsely equivalent. -/
theorem coarseEquivalent {K K' : Set M} (h : AmbientIsotopic K K') : CoarseEquivalent K K' :=
  h.exists_homeomorph

/-- Every set is ambient isotopic to itself, by the constant isotopy. -/
theorem refl (K : Set M) : AmbientIsotopic K K :=
  ⟨fun _ => Homeomorph.refl M, continuous_snd, rfl, by simp⟩

/-- Ambient isotopy is symmetric: run the isotopy backwards after undoing its last stage. -/
theorem symm {K K' : Set M} (h : AmbientIsotopic K K') : AmbientIsotopic K' K := by
  obtain ⟨h, hc, h0, h1⟩ := h
  refine ⟨fun t => (h 1).symm.trans (h (unitInterval.symm t)), ?_, ?_, ?_⟩
  · have : Continuous fun p : unitInterval × M => (unitInterval.symm p.1, (h 1).symm p.2) :=
      (unitInterval.continuous_symm.comp continuous_fst).prodMk
        ((h 1).symm.continuous.comp continuous_snd)
    exact hc.comp this
  · ext x
    simp
  · rw [← h1]
    ext x
    simp [h0]

/-- Ambient isotopy is transitive: compose the two isotopies stage by stage. -/
theorem trans {K K' K'' : Set M} (h : AmbientIsotopic K K') (h' : AmbientIsotopic K' K'') :
    AmbientIsotopic K K'' := by
  obtain ⟨h, hc, h0, h1⟩ := h
  obtain ⟨k, kc, k0, k1⟩ := h'
  refine ⟨fun t => (h t).trans (k t), ?_, ?_, ?_⟩
  · have : Continuous fun p : unitInterval × M => (p.1, h p.1 p.2) := continuous_fst.prodMk hc
    exact kc.comp this
  · ext x
    simp [h0, k0]
  · rw [← k1, ← h1]
    ext x
    simp

/-- Ambient isotopy is an equivalence relation on the subsets of a space. -/
theorem equivalence : Equivalence (AmbientIsotopic (M := M)) :=
  ⟨refl, symm, trans⟩

/-- A homeomorphism of ambient spaces carries ambient isotopic sets to ambient isotopic sets. -/
theorem image {K K' : Set M} (h : AmbientIsotopic K K') (e : M ≃ₜ N) :
    AmbientIsotopic (e '' K) (e '' K') := by
  obtain ⟨h, hc, h0, h1⟩ := h
  refine ⟨fun t => (e.symm.trans (h t)).trans e, ?_, ?_, ?_⟩
  · have : Continuous fun p : unitInterval × N => (p.1, e.symm p.2) :=
      continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)
    exact e.continuous.comp (hc.comp this)
  · ext x
    simp [h0]
  · rw [← h1]
    ext x
    simp

/-- Only the empty set is ambient isotopic to the empty set. -/
theorem empty_left_iff {K : Set M} : AmbientIsotopic ∅ K ↔ K = ∅ := by
  constructor
  · rintro ⟨h, -, -, h1⟩
    simpa using h1.symm
  · rintro rfl
    exact refl ∅

/-- Only the empty set is ambient isotopic to the empty set. -/
theorem empty_right_iff {K : Set M} : AmbientIsotopic K ∅ ↔ K = ∅ :=
  ⟨fun h => empty_left_iff.1 h.symm, fun h => by subst h; exact refl ∅⟩

/-- Ambient isotopic sets have the same number of points. -/
theorem encard_eq {K K' : Set M} (h : AmbientIsotopic K K') : K.encard = K'.encard := by
  obtain ⟨f, rfl⟩ := h.exists_homeomorph
  exact (f.injective.encard_image K).symm

/-- Ambient isotopy preserves compactness. -/
theorem isCompact {K K' : Set M} (h : AmbientIsotopic K K') (hK : IsCompact K) : IsCompact K' := by
  obtain ⟨f, rfl⟩ := h.exists_homeomorph
  exact hK.image f.continuous

/-- Ambient isotopy preserves closedness. -/
theorem isClosed {K K' : Set M} (h : AmbientIsotopic K K') (hK : IsClosed K) : IsClosed K' := by
  obtain ⟨f, rfl⟩ := h.exists_homeomorph
  exact f.isClosed_image.2 hK

/-- Ambient isotopic sets are homeomorphic. -/
theorem nonempty_homeomorph {K K' : Set M} (h : AmbientIsotopic K K') : Nonempty (K ≃ₜ K') := by
  obtain ⟨f, rfl⟩ := h.exists_homeomorph
  exact ⟨f.image K⟩

/-- A jointly continuous family of homeomorphisms starting at the identity moves each set to an
ambient isotopic one. -/
theorem of_family (h : unitInterval → M ≃ₜ M)
    (hc : Continuous fun p : unitInterval × M => h p.1 p.2) (h0 : h 0 = Homeomorph.refl M)
    (K : Set M) : AmbientIsotopic K (h 1 '' K) :=
  ⟨h, hc, h0, rfl⟩

end AmbientIsotopic

end Knot
