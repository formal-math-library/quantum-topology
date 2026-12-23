/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceChartLifts
import Canon.Lemmas.FurtherTheorems.SLnInjective.FilledLift
import Canon.Lemmas.FurtherTheorems.SLnInjective.Filtration
import Canon.Lemmas.FurtherTheorems.SLnInjective.HighestLift
import Canon.Lemmas.FurtherTheorems.SLnInjective.HighestRows
import Canon.Lemmas.FurtherTheorems.SLnInjective.StandardWebs
import Canon.Lemmas.FurtherTheorems.SLnNaturality.StateSum

/-!
# The quantum trace on the webs with the highest states

The quantum trace is injective on the span of the webs all of whose states are highest.

## Main results

* `FurtherTheorems.SLnInjective.eq_zero_of_standard`: a cut trace is injective on these webs.
-/

open scoped Manifold ContDiff
open Set Function Skein Surface SLnTriangle

universe u

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {n : ℕ} {F : Type*} [Fintype F] {R : Type*} [CommRing R] {w : Rˣ}
  {S D : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o' : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)} {E : Type*}
  {lam : IdealTriangulation S F E} {χ : F → D → S}
  {φ₀ : StatedSLnSkein n o' R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n}
  {Φ : StatedSLnSkein n o R (w ^ n) →ₐ[R] QuantumTorus R w (faceForm n F)}
  {𝒟 : (Fin 3 → List Bool) → Type*} {std : ∀ c, 𝒟 c → FaceTangle n (portWord c)}
  {κ : F → EuclideanSpace ℝ (Fin 2) → S} {κ' : F → EuclideanSpace ℝ (Fin 2) → D}
  {ε : F → Fin 3 → ℝ} {C : F → Set (Fin 3 → List Bool)}

/-- **A cut trace is injective on the webs with the highest states**, if these webs are spanned by
those with standard tangles over the faces, on the surface and on the triangle. -/
theorem eq_zero_of_standard [∀ c, Finite (𝒟 c)] (hn : 2 ≤ n) (hφ : IsTriangleHomogeneous φ₀)
    (hτ : τ.IsSmooth (𝓡∂ 2) o') (hlam : lam.IsSmooth (𝓡∂ 2) o) (hχ : lam.IsFaceMapFamily τ χ)
    (hΦ : IsCutTrace φ₀ lam χ Φ) (hκ : IsFaceCharts o lam κ)
    (hκ' : ∀ f, IsFaceCharts o' τ fun _ => κ' f)
    (hκκ : ∀ f p, (0 < p 0 ∨ p 0 = 0 ∧ ∃ k, |p 1 - portPlace k| < 1 / 2) → χ f (κ' f p) = κ f p)
    (hε : ∀ f k, ε f k ≠ 0)
    (hspan : ∀ W : FramedWeb (𝓡∂ 2) S n, W.IsTransverse lam.interiorEdgeSet →
      HasHighestStates W → StatedSLnSkein.mk o R (w ^ n) W ∈
        Submodule.span R (standardValues o (w ^ n) lam κ ε {c | ∀ f, c f ∈ C f} std
          (sidePoints lam W)) ⊔ fewerPoints n o (w ^ n) lam (sidePoints lam W))
    (hspan' : ∀ f, ∀ U : FramedWeb (𝓡∂ 2) D n, HasHighestStates U →
      StatedSLnSkein.mk o' R (w ^ n) U ∈ Submodule.span R
          (standardValues o' (w ^ n) τ (fun _ => κ' f) (fun _ => ε f) {c | c () ∈ C f} std
            (sidePoints τ U)) ⊔
        fewerPoints n o' (w ^ n) τ (sidePoints τ U))
    (hind : ∀ f, ∃ s : (Σ c : C f, 𝒟 c) → StatedSLnSkein n o' R (w ^ n),
      (∀ p, s p ∈ Submodule.span R (StatedSLnSkein.mk o' R (w ^ n) ''
        {U | HasHighestStates U ∧ endNumber U = ∑ k, (p.1.1 k).length})) ∧
      LinearIndependent R fun p => φ₀ (s p))
    {x : StatedSLnSkein n o R (w ^ n)}
    (hx : x ∈ Submodule.span R (StatedSLnSkein.mk o R (w ^ n) '' {W | HasHighestStates W}))
    (h0 : Φ x = 0) : x = 0 := by
  have := lam.t2Space
  have := τ.t2Space
  let A : Set (F → Fin 3 → List Bool) := {c | ∀ f, c f ∈ C f}
  let P : F → Type _ := fun f => {p : Σ c : C f, 𝒟 c // ∃ U : FramedWeb (𝓡∂ 2) D n,
    IsFilled τ (fun _ => κ' f) (fun _ => ε f) (fun _ => p.1.1) (fun _ => std p.1 p.2) U}
  let z : ∀ f, P f → FramedWeb (𝓡∂ 2) D n := fun f p => p.2.choose
  have hz : ∀ f p, IsFilled τ (fun _ => κ' f) (fun _ => ε f) (fun _ => p.1.1.1)
      (fun _ => std p.1.1 p.1.2) (z f p) := fun f p => p.2.choose_spec
  have hindep : ∀ f, LinearIndependent R fun p =>
      φ₀ (StatedSLnSkein.mk o' R (w ^ n) (z f p)) := fun f =>
    linearIndependent_standard hn hφ hτ (hκ' f) (hspan' f) (hind f) (hz f)
  have hfill : ∀ {c x} {W : FramedWeb (𝓡∂ 2) S n}, IsFilled lam κ ε c x W →
      W.IsTransverse lam.interiorEdgeSet ∧ sidePoints lam W = strandNumber c := fun h =>
    ⟨h.placed.isTransverse hκ hε, h.placed.sidePoints_eq hκ⟩
  let J : ℕ → Type _ := fun k => {q : Σ c : A, ∀ f, 𝒟 (c.1 f) //
    (∃ W : FramedWeb (𝓡∂ 2) S n, IsFilled lam κ ε q.1.1 (fun f => std (q.1.1 f) (q.2 f)) W) ∧
      strandNumber q.1.1 = k}
  let g : ∀ k, J k → FramedWeb (𝓡∂ 2) S n := fun k q => q.2.1.choose
  have hg : ∀ k (q : J k), IsFilled lam κ ε q.1.1.1 (fun f => std (q.1.1.1 f) (q.1.2 f)) (g k q) :=
    fun k q => q.2.1.choose_spec
  have hL := fun k (q : J k) => exists_mem_faceLifts_hasHighestStates (by omega) hτ hlam hχ
    (hfill (hg k q)).1 (hg k q).highest
  choose L hL hhigh using hL
  let i : ∀ k, J k → ∀ f, P f := fun k q f =>
    ⟨⟨⟨q.1.1.1 f, q.1.1.2 f⟩, q.1.2 f⟩, L k q f,
      (hg k q).lift hτ hlam hχ hκ hκ' hκκ (hL k q) (hhigh k q) f⟩
  refine eq_zero_of_span hn hφ hτ hlam hχ hΦ (𝒲 := {W | W.IsTransverse lam.interiorEdgeSet ∧
    HasHighestStates W}) (fun W hW => hW.1) hindep (J := J) (g := g) (fun k q => ⟨⟨(hfill
      (hg k q)).1, (hg k q).highest⟩, (hfill (hg k q)).2.trans q.2.2⟩) (i := i) ?_ ?_ ?_ ?_ h0
  · rintro k ⟨⟨⟨c, hc⟩, d⟩, hq⟩ ⟨⟨⟨c', hc'⟩, d'⟩, hq'⟩ h
    obtain rfl : c = c' := funext fun f => congrArg (fun p => p.1.1.1) (congrFun h f)
    obtain rfl : d = d' := funext fun f => by
      have h1 := congrArg Subtype.val (congrFun h f)
      exact eq_of_heq (Sigma.mk.inj h1).2
    rfl
  · exact fun k q => ⟨L k q, hL k q, hhigh k q, fun f => congrArg φ₀
      (StatedSLnSkein.mk_eq_of_isotopic (((hg k q).lift hτ hlam hχ hκ hκ' hκκ (hL k q) (hhigh k q)
        f).isotopic (hκ' f) (hz f (i k q f))))⟩
  · rintro W ⟨hW, hW'⟩
    refine SetLike.le_def.1 (sup_le_sup (Submodule.span_le.2 ?_) (Submodule.span_mono
      (image_mono ?_))) (hspan W hW hW')
    swap
    · exact fun U hU => ⟨⟨hU.1, hU.2.1⟩, hU.2.2⟩
    rintro _ ⟨c, hc, hk, d, rfl⟩
    by_cases h : ∃ W, IsFilled lam κ ε c (fun f => std (c f) (d f)) W
    · exact Submodule.subset_span ⟨⟨⟨⟨c, hc⟩, d⟩, h, hk⟩,
        (IsFilled.fillValue_eq (w ^ n) hκ (hg _ ⟨⟨⟨c, hc⟩, d⟩, h, hk⟩)).symm⟩
    · rw [fillValue, dif_neg h]
      exact zero_mem _
  · refine Submodule.span_le.2 ?_ hx
    rintro _ ⟨W, hW, rfl⟩
    obtain ⟨W', hi, hT⟩ := hlam.exists_isotopic_isTransverse W
    obtain ⟨U, hU, hh, hf, hv⟩ := HasHighestStates.exists_of_isotopic hn hW hi
    obtain ⟨nC, nE, c, e, s, hp, hf', hv', -, hd⟩ := hT
    obtain ⟨t, ht⟩ := exists_webStates_eq hp s (hf.trans hf')
    rw [StatedSLnSkein.mk_eq_of_isotopic hU]
    exact Submodule.subset_span ⟨U, ⟨⟨nC, nE, c, e, t, hp, hf.trans hf', hv.trans hv', ht, hd⟩, hh⟩,
      rfl⟩

section Trace

universe v t

variable {F : Type v} [Fintype F] {E : Type t} {lam : IdealTriangulation S F E}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n)}
  {ε : F → Fin 3 → ℝ} {C : F → Set (Fin 3 → List Bool)}

/-- **The quantum trace is injective on the webs with the highest states**, if these webs are
spanned by those with standard tangles over the faces, on the surface and on the triangle, and if
the triangle has as many webs with independent values. -/
theorem eq_zero_of_trace_of_standard [∀ c, Finite (𝒟 c)] (hn : 2 ≤ n)
    (hTr : IsSLnQuantumTrace n w Tr) (hlam : lam.IsSmooth (𝓡∂ 2) o) (hε : ∀ f k, ε f k ≠ 0)
    (hspan : ∀ κ, IsFaceCharts o lam κ → ∀ W : FramedWeb (𝓡∂ 2) S n,
      W.IsTransverse lam.interiorEdgeSet → HasHighestStates W → StatedSLnSkein.mk o R (w ^ n) W ∈
        Submodule.span R (standardValues o (w ^ n) lam κ ε {c | ∀ f, c f ∈ C f} std
          (sidePoints lam W)) ⊔ fewerPoints n o (w ^ n) lam (sidePoints lam W))
    (hspan' : ∀ f κ, IsFaceCharts ModelTriangle.orientation.{u} ModelTriangle.triangulation.{u}
      (fun _ => κ) → ∀ U, HasHighestStates U →
        StatedSLnSkein.mk ModelTriangle.orientation.{u} R (w ^ n) U ∈ Submodule.span R
          (standardValues ModelTriangle.orientation.{u} (w ^ n) ModelTriangle.triangulation.{u}
            (fun _ => κ) (fun _ => ε f) {c | c () ∈ C f} std
              (sidePoints ModelTriangle.triangulation.{u} U)) ⊔
          fewerPoints n ModelTriangle.orientation.{u} (w ^ n) ModelTriangle.triangulation.{u}
            (sidePoints ModelTriangle.triangulation.{u} U))
    (hind : ∀ φ₀ : StatedSLnSkein n ModelTriangle.orientation.{u} R (w ^ n) →ₐ[R]
        FockGoncharovTorus R w ModelTriangle.triangulation.{u} n,
      IsSLnTriangleMap w ModelTriangle.triangulation.{u} () φ₀ → ∀ f,
        ∃ s : (Σ c : C f, 𝒟 c) → StatedSLnSkein n ModelTriangle.orientation.{u} R (w ^ n),
          (∀ p, s p ∈ Submodule.span R (StatedSLnSkein.mk ModelTriangle.orientation.{u} R (w ^ n) ''
            {U | HasHighestStates U ∧ endNumber U = ∑ k, (p.1.1 k).length})) ∧
          LinearIndependent R fun p => φ₀ (s p))
    {x : StatedSLnSkein n o R (w ^ n)}
    (hx : x ∈ Submodule.span R (StatedSLnSkein.mk o R (w ^ n) '' {W | HasHighestStates W}))
    (h0 : Tr S o F E lam hlam x = 0) : x = 0 := by
  obtain ⟨φ₀, hφ, hhom, h⟩ := SLnNaturality.exists_isCutTrace hn hTr
  obtain ⟨χ, hχ, hcut⟩ := h S o F E lam hlam
  have hτ := ModelTriangle.isSmooth_triangulation.{u}
  obtain ⟨κ, κ', hκ, hκ', hκκ⟩ := exists_isFaceCharts_lift hτ hlam hχ
  refine eq_zero_of_standard hn hhom hτ hlam hχ hcut hκ hκ' hκκ hε (hspan κ hκ)
    (fun f => hspan' f (κ' f) (hκ' f)) (hind φ₀ hφ) hx ?_
  rw [AlgHom.comp_apply, h0, map_zero]

end Trace

end FurtherTheorems.SLnInjective
