/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MovedEnds
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CutStrips
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.EndTiles
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Same
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.TileChange

/-!
# Composites that end in given tiles

The surfaces of a composite can be identified with the ends in other ways, such that the boxes of
the arcs end in the tiles of given frames.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.IsCut.exists_fits`: these composites.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre}
  {φ : FundamentalGroup.Concat X x ≃* G} {L M N : ColouredSurface S φ} {P : ColouredCobordism L M}
  {R : ColouredCobordism M N} {Q : ColouredCobordism L N}

/-- **Identifications of the ends for other tiles**: they are preceded by one map of the surface. -/
theorem Tiles.exists_isMoved {M : ColouredSurface S φ} (T : Tiles M.toMarkedSurface) (a : Frame M) :
    ∃ h : M.M → M.M, ∀ {P : ColouredXGraph S φ} {o : Bool} (r : M.EndIso P o), r.FitsTiles T →
      ∃ (t : M.EndIso P o) (f : P.Iso P), r.IsMoved t h ∧ t.Fits a ∧
        (r.Carries t (.refl M rfl) f.toDiffeomorph
          fun _ _ _ _ τ τ' g => ∃ hr h, g = f.colourIso hr τ τ' h) ∧
        ∀ {N : ColouredSurface S φ} (s : N.EndIso P (!o)), s.Carries s (.refl N rfl) f.toDiffeomorph
          fun _ _ _ _ τ τ' g => ∃ hr h, g = f.colourIso hr τ τ' h := by
  obtain ⟨h, hT, H⟩ := a.toTiles.exists_diffeomorph T
  refine ⟨h, fun {P o} r hr => ?_⟩
  obtain ⟨f, t, ht, -, -, hf, hf', hrt, hs⟩ := H r
  have hm : r.IsMoved t h := .of_carries (fun m => by rw [ht]; rfl) hf hf' hrt
  refine ⟨t, f, hm, fun m => ?_, hrt, hs⟩
  filter_upwards [hT m, hr m] with q h₁ h₂
  rw [hm.tip_eq, hm.toFun_eq, h₁, h₂]

/-- **A composite that ends in the tiles of given frames.** -/
theorem ColouredCobordism.Composite.IsCut.exists_fits {K : P.Composite R Q} {A A' B}
    (hK : K.IsCut A A' B) (hA : ∀ m, ∀ ζ ∈ Icc (-1 : ℝ) 1, A.map (P.tip m) (1, ζ) = (1, ζ))
    (hA' : ∀ m, ∀ ζ ∈ Icc (-1 : ℝ) 1, A'.map (R.tip m) (1, ζ) = (1, ζ))
    (hB : ∀ m, ∀ ζ ∈ Icc (-1 : ℝ) 1, B.map (Q.tip m) (1, ζ) = (1, ζ)) {T : Tiles L.toMarkedSurface}
    {T' : Tiles M.toMarkedSurface} {T'' : Tiles N.toMarkedSurface} (h₁ : P.source.FitsTiles T)
    (h₂ : P.target.FitsTiles T') (h₃ : R.source.FitsTiles T') (h₄ : R.target.FitsTiles T'')
    (h₅ : Q.source.FitsTiles T) (h₆ : Q.target.FitsTiles T'') (a : Frame L) (b : Frame M)
    (c : Frame N) :
    ∃ (P₁ : ColouredCobordism L M) (R₁ : ColouredCobordism M N) (Q₁ : ColouredCobordism L N)
      (K₁ : P₁.Composite R₁ Q₁) (A : P₁.graph.StripMap) (A' : R₁.graph.StripMap)
      (B : Q₁.graph.StripMap), P.Same P₁ ∧ R.Same R₁ ∧ Q.Same Q₁ ∧
        P₁.source.Fits a ∧ P₁.target.Fits b ∧ R₁.source.Fits b ∧ R₁.target.Fits c ∧
        Q₁.source.Fits a ∧ Q₁.target.Fits c ∧
        (∀ m, ∀ ζ ∈ Icc (-1 : ℝ) 1, A.map (P₁.tip m) (1, ζ) = (1, ζ)) ∧
        (∀ m, ∀ ζ ∈ Icc (-1 : ℝ) 1, A'.map (R₁.tip m) (1, ζ) = (1, ζ)) ∧
        (∀ m, ∀ ζ ∈ Icc (-1 : ℝ) 1, B.map (Q₁.tip m) (1, ζ) = (1, ζ)) ∧ K₁.IsCut A A' B := by
  obtain ⟨hL, HL⟩ := T.exists_isMoved a
  obtain ⟨hM, HM⟩ := T'.exists_isMoved b
  obtain ⟨hN, HN⟩ := T''.exists_isMoved c
  obtain ⟨s, f, hs, hsa, hf, hf'⟩ := HL P.source h₁
  obtain ⟨t, g, ht, htb, hg, hg'⟩ := HM P.target h₂
  obtain ⟨s₁, f₁, hs₁, hsb, hf₁, hf₁'⟩ := HM R.source h₃
  obtain ⟨t₁, g₁, ht₁, htc, hg₁, hg₁'⟩ := HN R.target h₄
  obtain ⟨s', f₂, hs', hsa', hf₂, hf₂'⟩ := HL Q.source h₅
  obtain ⟨t', g₂, ht', htc', hg₂, hg₂'⟩ := HN Q.target h₆
  refine ⟨⟨P.toColouredXGraph, s, t⟩, ⟨R.toColouredXGraph, s₁, t₁⟩, ⟨Q.toColouredXGraph, s', t'⟩,
    K.moveEnds hs ht hs₁ ht₁ hs' ht', A, A', B,
    .trans (Q := ⟨P.toColouredXGraph, s, P.target⟩) ⟨f, hf, hf' P.target⟩ ⟨g, hg' s, hg⟩,
    .trans (Q := ⟨R.toColouredXGraph, s₁, R.target⟩) ⟨f₁, hf₁, hf₁' R.target⟩ ⟨g₁, hg₁' s₁, hg₁⟩,
    .trans (Q := ⟨Q.toColouredXGraph, s', Q.target⟩) ⟨f₂, hf₂, hf₂' Q.target⟩ ⟨g₂, hg₂' s', hg₂⟩,
    hsa, htb, hsb, htc, hsa', htc', ?_, ?_, ?_, hK.left, hK.right⟩
  · rintro (m | m) ζ hζ
    exacts [(congrArg (A.map · (1, ζ)) (hs.tip_eq m)).trans (hA (.inl m) ζ hζ),
      (congrArg (A.map · (1, ζ)) (ht.tip_eq m)).trans (hA (.inr m) ζ hζ)]
  · rintro (m | m) ζ hζ
    exacts [(congrArg (A'.map · (1, ζ)) (hs₁.tip_eq m)).trans (hA' (.inl m) ζ hζ),
      (congrArg (A'.map · (1, ζ)) (ht₁.tip_eq m)).trans (hA' (.inr m) ζ hζ)]
  · rintro (m | m) ζ hζ
    exacts [(congrArg (B.map · (1, ζ)) (hs'.tip_eq m)).trans (hB (.inl m) ζ hζ),
      (congrArg (B.map · (1, ζ)) (ht'.tip_eq m)).trans (hB (.inr m) ζ hζ)]

end FurtherTheory.GraphHQFT

end
