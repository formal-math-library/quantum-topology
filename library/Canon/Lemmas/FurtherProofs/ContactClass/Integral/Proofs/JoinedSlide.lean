/-
Lemmas only: thin slides off a guard join the windows of vertices.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.NearCrossings
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.CarriedMoves
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.CarriedTriple
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.GenericStage
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.StageSlideTriple

/-!
# Thin slides and windows

Let the lower circles of a vertex keep windows off a set, and let a guarded system beside them that
avoids the set slide off the guard.  Then moves over the integers join the windows at the vertices
over the system and over one thin slid family.

## Main results

* `FurtherProofs.ContactClass.exists_leadsTo_thinFamily`: thin slides.
-/

open Set Function Filter Topology Canon HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Isotopy FloerTheory
open FarFloer.Signs (SlideFrame IsThinParam thinFamily thinCorners thinFamilyAt_spec)
open FurtherProofs.FloerNaturality
open Manifold3 (circleSet)
open RefinedNotions (KeepsWindows)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {X : BasedThreeManifold} {s : X.SpinClass}
  {n : FloerVertex X Flavour.hat s} {hg : 0 < n.diagram.genus} {κ ι : Type*} [Preorder ι]
  {K C L Q : Set (n.stage hg).diagram.Surface} {W : κ → Set (n.stage hg).diagram.Surface}
  {r : ι →o (Set κ)ᵒᵈ}
  {a : Fin (n.stage hg).diagram.d → Circle → (n.stage hg).diagram.Surface}

/-- **Thin slides off a guard** lead from the circles before the slide to one thin family. -/
theorem exists_leadsTo_thinFamily (hW : KeepsWindows a n.diagram.basepoint K C W r)
    (B : SlideFrame (n.stage hg).diagram.Surface (n.stage hg).diagram.d L)
    (g : (n.stage hg).IsSystemPair a B.coreCurve) (hKL : K ⊆ L) (hQ : Q.Finite)
    (hQL : Q ⊆ L) (hguard : IsGuard X.orientation Flavour.hat s (n.stage hg) a B.coreCurve Q)
    (harc : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a))
    (hcor : Disjoint (thinCorners B) (circleSet a))
    (hthin : ∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
      (IsSystem (range (n.stage hg).diagram.w) (thinFamily B' ν η) ∧
        (n.stage hg).BoundsIn (n.stage hg).sideᶜ (thinFamily B' ν η)) ∧
        IsGuard X.orientation Flavour.hat s (n.stage hg) a (thinFamily B' ν η) Q) :
    ∃ (B' : SlideFrame (n.stage hg).diagram.Surface (n.stage hg).diagram.d L)
      (_ : HasSamePants B B') (ν η : ℝ), IsThinParam B' ν η ∧ Crosses a (thinFamily B' ν η) ∧
        LeadsTo (n.stage hg) (JoinsSets (A := n.stage hg) (s := s) W r)
          a B.coreCurve a (thinFamily B' ν η) := by
  have := SmoothEmbedding.isManifold_real (n.stage hg).diagram.Surface
  have hside := (n.isOver_stage hg).isSide
  have ha := isCurveFamily_of_isSystem g.lower
  have hcl : IsClosed (circleSet a) := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (g.lower.isSmoothEmbedding i).contMDiff.continuous).isClosed
  have hcL := hW.subset.trans hKL
  have hcore : Disjoint L (circleSet B.coreCurve) := by
    refine disjoint_left.2 fun p hp h => ?_
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    rw [B.range_coreCurve] at hl
    obtain ⟨t, rfl⟩ := hl
    exact B.isBandFamily_shell.notMem l _ (by simp) hp
  have hoff : ∀ {B' : SlideFrame (n.stage hg).diagram.Surface (n.stage hg).diagram.d L} {ν η : ℝ},
      IsThinParam B' ν η → Disjoint L (circleSet (thinFamily B' ν η)) := fun P =>
    disjoint_iUnion_right.2 fun l =>
      ((thinFamilyAt_spec P (right_mem_Icc.2 zero_le_one)).1 l).2.symm
  have hguard' : ∀ {b}, IsGuard X.orientation Flavour.hat s (n.stage hg) a b Q →
      Disjoint L (circleSet b) →
      IsGuard X.orientation Flavour.hat s (n.stage hg) a b (Q ∪ C) := fun h hb =>
    isGuard_union h hW.disjoint (hb.mono_left hcL)
  obtain ⟨S, _, _, _, _, ψ, hψ, U, hU, hPU, hsph⟩ := exists_generic_surface (n.stage hg) hside
    (fun i => (g.lower.isSmoothEmbedding i).contMDiff.continuous) g.lower.disjoint
    (finite_curves_inter ha (isCurveFamily_of_isSystem g.upper) g.crosses)
  have : CompactSpace S := ψ.toHomeomorph.compactSpace
  have hK : ∀ x, ψ x ∈ ψ '' L → x ∈ L := fun x => ψ.injective.mem_set_image.1
  have hψ' := isOrientationPreservingOn_symm hψ
  have hK' : ∀ x, ψ.symm x ∈ L → x ∈ ψ '' L := fun x h => ⟨_, h, ψ.apply_symm_apply x⟩
  have e : ∀ (B' : SlideFrame S (n.stage hg).diagram.d (ψ '' L)) ν η,
      (fun i => ψ ∘ thinFamily (carriedFrame hψ' hK' B') ν η i) = thinFamily B' ν η :=
    fun B' ν η => funext fun i => by
      rw [thinFamily_carriedFrame]
      exact funext fun z => ψ.apply_symm_apply _
  obtain ⟨B', hB', ν, η, P, hR, g', hbc, h3, hΔ⟩ := exists_isSignedTriple_slide
    (A := carriedStage (n.stage hg) hψ) (s := s) (Q := ψ '' (Q ∪ C)) hside
    (carriedFrame hψ hK B) (isSystemPair_carried g) (by
      rintro _ ⟨i, rfl⟩
      exact ⟨_, hKL hW.basepoint_mem, rfl⟩)
    ((hQ.union hW.finite).image ψ) (image_mono (union_subset hQL hcL)) (by
      rw [Manifold3.circleSet_comp]
      exact (image_comp ψ B.chart _).symm ▸ disjoint_image_of_injective ψ.injective harc) (by
      rw [Manifold3.circleSet_comp, thinCorners_carriedFrame]
      exact disjoint_image_of_injective ψ.injective hcor)
    (isGuard_carried (hguard' hguard hcore)) (fun B' hB' ν η P => by
      have P' := IsThinParam.carriedFrame (hψ := hψ') (hK := hK') P
      obtain ⟨⟨h1, h2⟩, h3⟩ := hthin _ (hasSamePants_carriedFrame hB') ν η P'
      rw [← e B' ν η]
      refine ⟨?_, boundsIn_carried h2, isGuard_carried (hguard' h3 (hoff P'))⟩
      have := h1.map ψ
      rwa [← range_comp] at this) (0 : Fin 1)
    (fun B' ν η => ψ '' circleSet a ∩ circleSet (thinFamily B' ν η) ⊆ ψ '' U)
    (fun B' hB' => by
      refine eventually_inter_thinFamily_subset B' (ψ.toHomeomorph.isClosedMap _ hcl) ?_
        (ψ.toHomeomorph.isOpenMap _ hU) ?_
      · rw [hB'.chart, hB'.shape]
        exact (image_comp ψ B.chart _).symm ▸ disjoint_image_of_injective ψ.injective harc
      · rw [hB'.coreCurve]
        show _ ∩ circleSet (fun l => ψ ∘ B.coreCurve l) ⊆ _
        rw [Manifold3.circleSet_comp]
        exact (image_inter (f := ⇑ψ) ψ.injective).symm.trans_subset (image_mono hPU))
  have P' := IsThinParam.carriedFrame (hψ := hψ') (hK := hK') P
  refine ⟨carriedFrame hψ' hK' B', hasSamePants_carriedFrame hB', ν, η, P', ?_⟩
  have hc := e B' ν η
  generalize thinFamily B' ν η = c at hR g' hbc h3 hΔ hc
  subst hc
  rw [Manifold3.circleSet_comp, ← image_inter (f := ⇑ψ) ψ.injective,
    image_subset_image_iff (f := ⇑ψ) ψ.injective] at hR
  refine ⟨?_, leadsTo_of_isSignedTriple (ψ := ψ) hW (hcore.mono_left hKL)
    ((hoff P').mono_left hKL) hψ (hsph _ fun i j => (inter_subset_inter
      (subset_iUnion (fun i => range (a i)) i)
      (subset_iUnion (fun i => range (B.coreCurve i)) j)).trans hPU)
    (hsph _ fun i j => (inter_subset_inter (subset_iUnion (fun i => range (a i)) i)
      (subset_iUnion (fun i => range (thinFamily _ ν η i)) j)).trans hR) hguard fun g₁ g₂ => ?_⟩
  · have hs : ∀ c : Fin (n.stage hg).diagram.d → Circle → (n.stage hg).diagram.Surface,
        (fun i => ψ.symm ∘ (ψ ∘ c i)) = c := fun c => by
      funext i z
      exact ψ.symm_apply_apply _
    have := crosses_comp ψ.symm (fun i => (g'.lower.isSmoothEmbedding i).contMDiff)
      (fun i => (g'.upper.isSmoothEmbedding i).contMDiff) g'.crosses
    rwa [hs, hs] at this
  · obtain ⟨Δ⟩ := (stageTriple g₁ g₂ hbc h3).nonempty_multiAnalyticData
    exact ⟨hbc, h3, Δ, hΔ Δ⟩

end FurtherProofs.ContactClass

end
