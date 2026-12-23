/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionExists
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionFilled
import Canon.Lemmas.FurtherTheorems.SLnInjective.ReversalPorts
import Canon.Lemmas.FurtherTheorems.SLnInjective.StandardWebs
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallDirections
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallSort

/-!
# Webs with the highest states are spanned by those with standard tangles

If the tangles over one face may be replaced by finitely many standard ones, up to webs with fewer
points on the edges, then the class of every web with the highest states is in the span of the
classes of webs with standard tangles over all faces, up to webs with fewer points on the edges.

## Main results

* `FurtherTheorems.SLnInjective.fillValue_mem_sup`: standard tangles over one face.
* `FurtherTheorems.SLnInjective.IsPlaced.mk_mem_sup`: webs isotopic to one in standard position.
* `FurtherTheorems.SLnInjective.mk_mem_sup_of_sorted`: all webs, with sorted directions on every side.
* `FurtherTheorems.SLnInjective.mk_mem_sup_of_directed`: for `n = 2`, one direction on every side.
-/

open scoped Manifold ContDiff
open Set Function Skein Surface

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} [Fintype F] {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {R : Type*} [CommRing R] {r : Rˣ} {lam : IdealTriangulation S F E}
  {κ : F → EuclideanSpace ℝ (Fin 2) → S} {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool}
  {v : F → List Bool} {W W' : FramedWeb (𝓡∂ 2) S n} {A : Set (F → Fin 3 → List Bool)}
  {𝒟 : (Fin 3 → List Bool) → Type*} {std : ∀ c, 𝒟 c → FaceTangle n (portWord c)}

/-- Standard tangles over one face, from their classes modulo webs with fewer points. -/
theorem fillValue_mem_sup [DecidableEq F] {x : ∀ f, FaceTangle n (portWord (w f))} {f : F}
    {D : Type*} {d : D → FaceTangle n (portWord (w f))}
    (h : faceClass o r lam κ ε w x f (x f) ∈
      Submodule.span R (range fun i => faceClass o r lam κ ε w x f (d i))) :
    fillValue o r lam κ ε w x ∈
      Submodule.span R (range fun i => fillValue o r lam κ ε w (update x f (d i))) ⊔
        fewerPoints n o r lam (strandNumber w) := by
  have h1 : ∀ y, faceClass o r lam κ ε w x f y = (fewerPoints n o r lam (strandNumber w)).mkQ
      (fillValue o r lam κ ε w (update x f y)) := fun y => by
    rw [faceClass, Submodule.mkQ_apply]
    congr!
  simp only [h1, update_eq_self] at h
  rw [range_comp' (fewerPoints n o r lam (strandNumber w)).mkQ] at h
  rwa [Submodule.span_image, ← Submodule.mem_comap, Submodule.comap_map_eq,
    Submodule.ker_mkQ] at h

/-- The class of a web with the highest states that is isotopic to one in standard position. -/
theorem IsPlaced.mk_mem_sup [T2Space S] (hn : 2 ≤ n) (hk : IsFaceCharts o lam κ)
    (hstd : ∀ w ∈ A, (∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l →
      w g l = ((w f k).map not).reverse) → ∀ x f, faceClass o r lam κ ε w x f (x f) ∈
        Submodule.span R (range fun d => faceClass o r lam κ ε w x f (std (w f) d)))
    (h : IsPlaced lam κ ε w v W') (hb : ∀ f, W'.HasPicture (thickChart (κ f) (ε f))
      {p | p 0 ∈ Ioo (0 : ℝ) (1 / 4)} (bottomPicture n (w f) (v f)) (bottomVertices (v f))
        fun _ => ∅) (hw : w ∈ A)
    (hw' : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l →
      w g l = ((w f k).map not).reverse) (hW : HasHighestStates W) (hi : W.Isotopic W') :
    StatedSLnSkein.mk o R r W ∈
      Submodule.span R (standardValues o r lam κ ε A std (sidePoints lam W')) ⊔
        fewerPoints n o r lam (sidePoints lam W') := by
  classical
  obtain ⟨x, hx⟩ := exists_fillValue_eq hn r hk hW hi h hb
  rw [← hx, h.sidePoints_eq hk]
  refine SetLike.le_def.1 (sup_le_sup_right (Submodule.span_mono ?_) _) (mem_span_standardValues
    (A := {w ∈ A | ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l →
      w g l = ((w f k).map not).reverse})
    (fun w hw x f => fillValue_mem_sup (hstd w hw.1 hw.2 x f)) ⟨hw, hw'⟩ x)
  rintro _ ⟨w, hw, h⟩
  exact ⟨w, hw.1, h⟩

/-- **Webs with the highest states are spanned by those with standard tangles** and with sorted
directions on every side of a face. -/
theorem mk_mem_sup_of_sorted (hn : 2 ≤ n) (hlam : lam.IsSmooth (𝓡∂ 2) o)
    (hk : IsFaceCharts o lam κ)
    (hε : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l → ε f k = -ε g l)
    (hε' : ∀ f k, ε f k = 1 ∨ ε f k = -1)
    (hA : ∀ w, (∀ f k, ∃ a b, w f k = List.replicate a true ++ List.replicate b false) → w ∈ A)
    (hstd : ∀ w ∈ A, (∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l →
      w g l = ((w f k).map not).reverse) → ∀ x f, faceClass o r lam κ ε w x f (x f) ∈
        Submodule.span R (range fun d => faceClass o r lam κ ε w x f (std (w f) d)))
    (hW : W.IsTransverse lam.interiorEdgeSet) (hhigh : HasHighestStates W) :
    StatedSLnSkein.mk o R r W ∈
      Submodule.span R (standardValues o r lam κ ε A std (sidePoints lam W)) ⊔
        fewerPoints n o r lam (sidePoints lam W) := by
  have := lam.t2Space
  obtain ⟨u, W₁, hu, hW₁, hhigh₁, hs₁, hsort⟩ :=
    exists_sortedPorts (R := R) (v := r) hk hn (fun f k _ => hε' f k) hW hhigh
  obtain ⟨w, v, W₂, hi, hp, hb, hs₂, hgl, hint⟩ := exists_isPlaced hn hlam hk hε hε' W₁ hW₁
  have hw : w ∈ A := hA w fun f k => by
    by_cases hfk : lam.IsBoundaryEdge (lam.side f k)
    · exact hsort W₂ w _ hi hp.boundary (by norm_num) f k hfk
    · exact hint f k hfk
  rw [hu, ← hs₁, ← hs₂]
  exact Submodule.smul_mem _ _ (hp.mk_mem_sup hn hk hstd hb hw hgl hhigh₁ hi)

/-- **For `n = 2` webs with the highest states are spanned by those with standard tangles** and with
given directions on the sides of the faces. -/
theorem mk_mem_sup_of_directed {W : FramedWeb (𝓡∂ 2) S 2}
    {std : ∀ c, 𝒟 c → FaceTangle 2 (portWord c)} (hlam : lam.IsSmooth (𝓡∂ 2) o)
    (hk : IsFaceCharts o lam κ)
    (hε : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l → ε f k = -ε g l)
    (hε' : ∀ f k, ε f k = 1 ∨ ε f k = -1) {b : F → Fin 3 → Bool}
    (hb : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l → b g l = !b f k)
    (hA : ∀ w, (∀ f k, ∃ a, w f k = List.replicate a (b f k)) → w ∈ A)
    (hstd : ∀ w ∈ A, (∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l →
      w g l = ((w f k).map not).reverse) → ∀ x f, faceClass o r lam κ ε w x f (x f) ∈
        Submodule.span R (range fun d => faceClass o r lam κ ε w x f (std (w f) d)))
    (hW : W.IsTransverse lam.interiorEdgeSet) (hhigh : HasHighestStates W) :
    StatedSLnSkein.mk o R r W ∈
      Submodule.span R (standardValues o r lam κ ε A std (sidePoints lam W)) ⊔
        fewerPoints 2 o r lam (sidePoints lam W) := by
  have := lam.t2Space
  obtain ⟨u, W₁, hu, hW₁, hhigh₁, hs₁, hdir⟩ :=
    exists_directedPorts (R := R) (v := r) (ε := ε) hk b hW hhigh
  obtain ⟨w, v, W₂, hi, hp, -, hs₂, hgl, -⟩ := exists_isPlaced le_rfl hlam hk hε hε' W₁ hW₁
  have hbd := hdir W₂ w _ hi hp.boundary (by norm_num)
  obtain ⟨U, hU, hUh, hUf, hUv⟩ := hhigh₁.exists_of_isotopic le_rfl hi
  have hpU := hp.of_frames_eq hUf hUv
  obtain ⟨W₃, w', δ', hδ', hδ'', hmk, hst, hB, hI, hwb, hwi⟩ := exists_directedInterior hk hε r hb
    (by norm_num) (by norm_num) hpU.boundary hpU.interior
  have hhigh₃ : HasHighestStates W₃ := fun k hk => (congrFun hst k).trans (hUh k hk)
  have hw' : ∀ f k, w' f k = List.replicate (w f k).length (b f k) := fun f k => by
    by_cases hfk : lam.IsBoundaryEdge (lam.side f k)
    · rw [hwb f k hfk, ← hbd f k hfk]
    · exact hwi f k hfk
  have hgl' : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l →
      w' g l = ((w' f k).map not).reverse := fun f k g l hne hs => by
    rw [hw', hw', List.map_replicate, List.reverse_replicate, hb f k g l hne hs,
      hgl f k g l hne hs, List.length_reverse, List.length_map]
  obtain ⟨v', W₄, hi₄, hp₄, hb₄⟩ := exists_isPlaced_of_ports hk hε hgl' hδ' hδ'' hB hI
  have hsp : sidePoints lam W₄ = sidePoints lam W := by
    rw [hp₄.sidePoints_eq hk, ← hs₁, ← hs₂, hp.sidePoints_eq hk]
    simp [strandNumber, hw']
  rw [hu, StatedSLnSkein.mk_eq_of_isotopic hU, hmk, ← hsp]
  exact Submodule.smul_mem _ _
    (hp₄.mk_mem_sup le_rfl hk hstd hb₄ (hA w' fun f k => ⟨_, hw' f k⟩) hgl' hhigh₃ hi₄)

end FurtherTheorems.SLnInjective
