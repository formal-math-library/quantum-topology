/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FillClass
import Canon.Lemmas.FurtherTheorems.SLnInjective.FilledExists
import Canon.Lemmas.FurtherTheorems.SLnInjective.HighestRows

/-!
# Webs with the highest states as filled webs

A web all of whose states are highest and which is isotopic to a web in standard position has the
class of a web with given tangles over the faces.

## Main results

* `FurtherTheorems.SLnInjective.exists_fillValue_eq`: the tangles.
-/

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}
  {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool} {v : F → List Bool}
  {W W' : FramedWeb (𝓡∂ 2) S n}

/-- Webs with the same oriented framed points have the same end points. -/
theorem iUnion_states_eq (h : W'.frames = W.frames) (k : Fin n) :
    W'.states k ⊆ ⋃ l, W.states l := by
  intro p hp
  obtain ⟨nC, nE, c, e, s, hpar, hf, -, hs⟩ := W.exists_param
  have h1 : p ∈ W.carrier := by
    rw [FramedWeb.carrier, ← h]
    exact W'.states_subset_carrier k hp
  obtain ⟨y, rfl⟩ := FramedWeb.exists_endFrame_eq hpar hf h1 (W'.states_subset hp).2
  rw [hs]
  exact mem_iUnion.2 ⟨s y.1 y.2, (W'.states_subset hp).2, y, rfl, rfl⟩

/-- A picture without ends does not depend on the states. -/
theorem hasPicture_of_frames_eq {P : Type*} {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {J : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace P]
    [ChartedSpace H₁ P] {φ : P → S × ℝ} {B V : Set P} {A : Set (TangentPair J P)}
    (h : W.HasPicture φ B A V fun _ => ∅) (hf : W'.frames = W.frames)
    (hv : W'.vertices = W.vertices) : W'.HasPicture φ B A V fun _ => ∅ := by
  refine ⟨hf ▸ h.1, hv ▸ h.2.1, fun k => ?_⟩
  rw [empty_inter, image_empty, eq_empty_iff_forall_notMem]
  rintro p ⟨hp, hpB⟩
  obtain ⟨l, hl⟩ := mem_iUnion.1 (iUnion_states_eq hf k hp)
  have h1 := h.2.2 l
  rw [empty_inter, image_empty, eq_empty_iff_forall_notMem] at h1
  exact h1 p ⟨hl, hpB⟩

/-- Standard position does not depend on the states. -/
theorem IsPlaced.of_frames_eq (h : IsPlaced lam κ ε w v W) (hf : W'.frames = W.frames)
    (hv : W'.vertices = W.vertices) : IsPlaced lam κ ε w v W' := by
  have hc : W'.carrier = W.carrier := congrArg (fun A => Sigma.fst '' A) hf
  exact ⟨⟨fun f k hb => hf ▸ h.boundary.picture f k hb, fun p hp => h.boundary.ends p (hc ▸ hp)⟩,
    ⟨fun f k hb => hasPicture_of_frames_eq (h.interior.picture f k hb) hf hv,
      fun p hp => h.interior.crossings p (hc ▸ hp)⟩,
    fun f => hasPicture_of_frames_eq (h.bottom f) hf hv,
    fun f p hp => hv ▸ h.vertices f p hp, fun f p hp hpW => h.region f p hp (hc ▸ hpW)⟩

variable {R : Type*} [CommRing R]

/-- **A web with the highest states that is isotopic to one in standard position** has the class of
a web with given tangles over the faces. -/
theorem exists_fillValue_eq [Finite F] [T2Space S] (hn : 2 ≤ n) (r : Rˣ)
    (hk : IsFaceCharts o lam κ) (hW : HasHighestStates W) (hi : W.Isotopic W')
    (h : IsPlaced lam κ ε w v W') (hb : ∀ f, W'.HasPicture (thickChart (κ f) (ε f))
      {p | p 0 ∈ Ioo (0 : ℝ) (1 / 4)} (bottomPicture n (w f) (v f)) (bottomVertices (v f))
        fun _ => ∅) : ∃ x, fillValue o r lam κ ε w x = StatedSLnSkein.mk o R r W := by
  obtain ⟨U, hU, hs, hf, hv⟩ := hW.exists_of_isotopic hn hi
  obtain ⟨x, W₁, h1, hx⟩ := (h.of_frames_eq hf hv).exists_isFilled hk
    (fun f => hasPicture_of_frames_eq (hb f) hf hv) hs
  refine ⟨x, ?_⟩
  rw [hx.fillValue_eq r hk, StatedSLnSkein.mk_eq_of_isotopic hU,
    StatedSLnSkein.mk_eq_of_isotopic h1]

end FurtherTheorems.SLnInjective
