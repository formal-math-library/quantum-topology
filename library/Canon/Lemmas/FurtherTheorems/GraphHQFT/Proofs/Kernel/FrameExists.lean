/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.SplitExists
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Frame
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.Existence

/-!
# Coloured surfaces have frames

## Main results

* `FurtherTheorems.GraphHQFT.nonempty_frame`: frames exist.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace TiledSurface

variable (M : TiledSurface X x)

/-- The ends of the slits of the tiles are different. -/
theorem corner_injective : Injective fun i : Fin M.marks × Bool => M.corner i.1 i.2 := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h₀ : ∀ b, slitEnd b ∈ unitTile := fun b =>
    ⟨(endBox_mem b).1, (endBox_mem b).2.2⟩
  have h' : M.tile a (slitEnd b) = M.tile a' (slitEnd b') := congrArg Subtype.val h
  obtain rfl : a = a' := by
    by_contra ha
    exact (M.tile_disjoint a a' ha).ne_of_mem (mem_image_of_mem _ (h₀ b))
      (mem_image_of_mem _ (h₀ b')) h'
  have e := congrArg Prod.fst (M.injOn_tile a (h₀ b) (h₀ b') h')
  cases b <;> cases b' <;> simp [slitEnd, FieldTheoryResults.CutExterior.endBox] at e ⊢

/-- A marked surface less its tiles has a pattern of triangles. -/
theorem exists_isTilePattern : ∃ (T : Type) (_ : Finite T) (tri : T → C(stdSimplex ℝ (Fin 3), M.M))
    (positive : T → Bool) (mate : T × Fin 3 → Option (T × Fin 3))
    (side : Fin M.marks × Bool → T × Fin 3),
    IsTilePattern M.tile M.sign tri positive mate side := by
  choose U hU hUt hs hi ho using M.isTile
  have hc : ∀ a, ((1 / 2, 0) : ℝ × ℝ) ∈ U a := fun a => hUt a ⟨by norm_num, by norm_num⟩
  refine exists_isTilePattern_of_tiles (-M.orientation.toOrientation) hU hUt
    (fun a => (hs a).continuousOn) hi (fun a b hab => M.tile_disjoint a b hab) (fun a => ?_) fun a => ?_
  · exact (ho a _ (hc a)).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
      (Filter.eventually_of_mem ((hU a).mem_nhds (hc a)) fun q hq => (hs a).contMDiffAt
        ((hU a).mem_nhds hq))
  · have h : Manifold.WhitneyPlane.oPlane.PreservesAt (bif M.sign a then
      -M.orientation.toOrientation else M.orientation.toOrientation) (M.tile a) (1 / 2, 0) :=
      ho a _ (hc a)
    cases e : M.sign a <;> simpa [e, Manifold.Orientation.neg_neg] using h

end TiledSurface

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {hγ : γ.IsGFusion k} [IsIdempotentComplete C]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **Coloured surfaces have frames.** -/
theorem nonempty_frame [IsAlgClosed k] [PathConnectedSpace X]
    (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (M : LabelledSurface (Crossing.structure' hγ.anchor cr) φ) : Nonempty (Frame M R) := by
  obtain ⟨T, hT, tri, positive, mate, side, h⟩ := M.exists_isTilePattern
  have hpath : ∀ q : M.Off, ∃ p : Path (M.charMap.1 q) x, ∀ a b (h : M.corner a b = q),
      Path.Homotopic.Quotient.mk p =
        (((Path.Homotopic.Quotient.mk (M.cornerCurve a b)).map M.charMap.1).trans
          (TiledSurface.image (M.track a).2).symm).cast (congrArg M.charMap.1 h.symm) rfl := by
    intro q
    by_cases hq : ∃ i : Fin M.marks × Bool, M.corner i.1 i.2 = q
    · obtain ⟨i, rfl⟩ := hq
      obtain ⟨p, hp⟩ := Quotient.exists_rep (((Path.Homotopic.Quotient.mk
        (M.cornerCurve i.1 i.2)).map M.charMap.1).trans (TiledSurface.image (M.track i.1).2).symm)
      refine ⟨p, fun a b h => ?_⟩
      obtain rfl := M.corner_injective (a₁ := (a, b)) h
      exact hp.trans (Path.Homotopic.Quotient.cast_rfl_rfl _).symm
    · exact ⟨PathConnectedSpace.somePath _ _, fun a b h => absurd ⟨(a, b), h⟩ hq⟩
  choose η hη using hpath
  exact ⟨⟨T, hT, tri, positive, mate, side, h, η, fun a b =>
    (hη _ a b rfl).trans (Path.Homotopic.Quotient.cast_rfl_rfl _), fun a =>
    (nonempty_colourSplit _ hγ hdim _ _ (M.colour_mem a)).some⟩⟩

end FurtherTheorems.GraphHQFT

end
