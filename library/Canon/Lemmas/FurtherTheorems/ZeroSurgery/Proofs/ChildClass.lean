/-
Classes of a piece that vanish on a child of a sheet.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FilledChildren
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LayerSutures
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.PartClass

/-!
# Classes that vanish on a child

A class that vanishes on a child of a sheet vanishes on each compact connected set off the sheet
that meets the child.  If the sheet is moved to one with a straight cap whose children are onto in
the filling, such a class vanishes on a child of the moved sheet; so its extension to the filling
vanishes on a child of the cap, hence everywhere.

## Main results

* `FurtherTheorems.ZeroSurgery.hasLiftOn_of_meets_child`
* `FurtherTheorems.ZeroSurgery.hasLiftOn_side_of_child`
-/

noncomputable section

open Set Function Topology Canon Canon.Sutured
open FarFloer.FibredDetection
open scoped Manifold ContDiff unitInterval

namespace FurtherTheorems.ZeroSurgery

variable {N M : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {ι : N → M} {γ : ℝ → M} {P P₁ P' : Piece N} {Q : Piece M} {ψ ψ₁ : N → ℂ} {χ : M → ℂ} {ε : ℝ}

/-- A class that vanishes on a child vanishes on each compact connected set off the sheet that
meets the child. -/
theorem hasLiftOn_of_meets_child (hψ : P.IsSheet ψ) (hP' : P.IsChildOfWidth ψ ε P')
    {g : N → Circle} (hg : ContinuousOn g P.side) (hg' : HasLiftOn g P'.side) {A : Set N}
    (hA : IsCompact A) (hAc : IsPreconnected A) (hAs : A ⊆ {x | 0 < P.height x} \ P.sheet ψ)
    (hAP : (A ∩ P'.side).Nonempty) : HasLiftOn g A := by
  obtain ⟨x, hxA, hx⟩ := hAP
  set u : N → ℝ := fun z => Piece.cutGauge ψ z * P.height z
  have hu : Continuous u := ((Complex.continuous_normSq.comp
    (hψ.contMDiff.continuous.sub continuous_const)).mul P.continuous_height)
  obtain ⟨c, hc, hcA⟩ := hA.exists_forall_le' hu.continuousOn (a := 0) fun y hy =>
    mul_pos (Complex.normSq_pos.2 (sub_ne_zero.2 fun h => (hAs hy).2 ⟨(hAs hy).1.le, h⟩))
      (hAs hy).1
  have hε := hP'.1.1
  have hδ : min c (ε / 2) ∈ Ioo 0 ε :=
    ⟨lt_min hc (half_pos hε), (min_le_right _ _).trans_lt (half_lt_self hε)⟩
  obtain ⟨K, hK, hK0, hK1, hKm⟩ := exists_cut_deformation hP'.1 hψ hδ
  have hcA' (y) (hy : y ∈ A) : 0 ≤ P.cutHeight ψ (min c (ε / 2)) y :=
    sub_nonneg.2 ((min_le_left _ _).trans (hcA y hy))
  have hmaps : MapsTo (fun y => K (1, y)) A P'.side := by
    obtain ⟨x₀, -, hx₀⟩ := hP'.2.1
    have hxs := hx
    rw [hx₀] at hxs ⊢
    rw [connectedComponentIn_eq hxs]
    refine fun y hy => (hAc.image (fun y => K (1, y)) (by fun_prop)).subset_connectedComponentIn
      ⟨x, hxA, hK1 x (hP'.cutHeight_nonneg hx)⟩ ?_ (mem_image_of_mem _ hy)
    rintro _ ⟨z, hz, rfl⟩
    exact (hKm z (hcA' z hz)).2.1
  have h := hasLiftOn_of_homotopy (S := A) (H := fun p => g (K (1 - p.1, p.2)))
    (hg.comp (by fun_prop) fun p hp => ?_)
    (by simpa using hg'.comp_mapsTo (by fun_prop) hmaps)
  · simpa [hK0] using h
  · have h : 0 < P.height (K (1 - p.1, p.2)) := (P.cutHeight_nonneg_subset hδ.1
      ((hKm _ (hcA' _ hp.2)).1 (1 - p.1) ⟨sub_nonneg.2 hp.1.2, sub_le_self 1 hp.1.1⟩)).1
    exact h.le

/-- **Classes that vanish on a child**: if the children of a straight cap of the moved sheet are
onto in the filling, a class that vanishes on the filled suture and on a child of the sheet
vanishes. -/
theorem hasLiftOn_side_of_child (hψ : P.IsSheet ψ) (hmv : P.IsMovedSheet ψ P₁ ψ₁)
    (hcap : IsStraightCap ι γ P₁ ψ₁ Q χ) (hf : IsConnected P.filled)
    (honto : ∀ Q', Q.IsChild χ Q' → IsGroupoidOnto {x | 0 < Q'.height x} {x | 0 < Q.height x})
    (hP' : P.IsChildOfWidth ψ ε P') {g : N → Circle} (hg : ContinuousOn g P.side)
    (hgf : HasLiftOn g P.filled) (hg' : HasLiftOn g P'.side) : HasLiftOn g P.side := by
  obtain ⟨e, he, hes⟩ := hmv.exists_motion
  have hs := hmv.hasSameSets
  have heside : MapsTo e P₁.side P.side := fun x hx => he.side_eq.ge (hs.side_eq.le hx)
  have hge : ContinuousOn (g ∘ e) P₁.side := hg.comp e.continuous.continuousOn heside
  -- a child of the moved sheet on which the class vanishes
  obtain ⟨ε₁, hε₁, -, hfill⟩ := exists_isFilling_children hcap (hs.filled_eq ▸ hf)
  obtain ⟨a, ha⟩ := P'.isConnected.nonempty
  have hU (z) : z ∈ {x | 0 < P₁.height x} \ P₁.sheet ψ₁ ↔
      e z ∈ {x | 0 < P.height x} \ P.sheet ψ :=
    and_congr ((hs.height_pos_iff z).trans (he.height_pos_iff z).symm) (not_congr
      (Set.ext_iff.1 hes z).symm)
  have hea : e (e.symm a) = a := e.apply_symm_apply a
  obtain ⟨ha0, haψ⟩ := (hU (e.symm a)).2 (hea.symm ▸ hP'.side_subset ha)
  have hδ : min ε₁ (Piece.cutGauge ψ₁ (e.symm a) * P₁.height (e.symm a)) ∈ Ioc 0 ε₁ :=
    ⟨lt_min hε₁.1 (mul_pos (Complex.normSq_pos.2 (sub_ne_zero.2 fun h =>
      haψ ⟨le_of_lt ha0, h⟩)) ha0), min_le_left _ _⟩
  have hcut : 0 ≤ P₁.cutHeight ψ₁ (min ε₁ (Piece.cutGauge ψ₁ (e.symm a) * P₁.height (e.symm a)))
      (e.symm a) := sub_nonneg.2 (min_le_right _ _)
  obtain ⟨P₁', hP₁', hside⟩ := hcap.isSheet_piece.exists_isChildOfWidth (hε₁.mono hδ) hcut
  obtain ⟨Q', hQ', hfillQ⟩ := (hfill _ hδ).2 P₁' hP₁'
  have hl : HasLiftOn (g ∘ e) P₁'.side :=
    (hasLiftOn_of_meets_child hψ hP' hg hg' (P₁'.isCompact_side.image e.continuous)
      (P₁'.isConnected.isPreconnected.image _ e.continuous.continuousOn)
      (by
        rintro _ ⟨z, hz, rfl⟩
        exact (hU z).1 (hP₁'.side_subset hz))
      ⟨a, ⟨e.symm a, hside.ge (mem_connectedComponentIn hcut), hea⟩, ha⟩).comp_mapsTo
        e.continuous.continuousOn (mapsTo_image _ _)
  -- its extension to the filling
  obtain ⟨G, hG, hGg⟩ := hcap.isFilling.exists_extension hge
    (hgf.comp_mapsTo e.continuous.continuousOn fun x hx => he.filled_eq.ge (hs.filled_eq.le hx))
  have : Nonempty N := ⟨a⟩
  have hlG : HasLiftOn G (ι '' P₁'.side) := by
    obtain ⟨U, -, hPU, hιe, hιs, -⟩ := hfillQ.exists_nhds
    have hιi : InjOn ι P₁'.side := (injOn_iff_injective.2 hιe.injective).mono hPU
    obtain ⟨θ, hθ, hθg⟩ := hl
    refine ⟨θ ∘ invFunOn ι P₁'.side, hθ.comp (Jordan.continuousOn_invFunOn P₁'.isCompact_side
      (hιs.continuousOn.mono hPU) hιi) fun y hy => invFunOn_mem hy, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [comp_apply, hιi.leftInvOn_invFunOn hz, hθg z hz]
    exact (hGg z (le_of_lt (show 0 < P₁.height z from (hP₁'.side_subset hz).1))).symm
  have hGQ' : HasLiftOn G Q'.side := hfillQ.hasLiftOn
    (hG.mono fun y hy => le_of_lt (show 0 < Q.height y from (hQ'.side_subset hy).1)) hlG
  obtain ⟨Φ, hΦ, hΦ0, hΦB, hΦA, hΦ1, -⟩ := exists_push_side Q one_pos
  have hGQ : HasLiftOn G Q.side := hasLiftOn_side_of_isGroupoidOnto
    ((honto Q' ⟨_, hQ'⟩).trans (IsGroupoidEquiv.of_push (fun x (hx : 0 < Q.height x) => hx.le) Φ hΦ
      hΦ0 hΦB hΦA hΦ1).toIsGroupoidOnto) hG (hGQ'.mono fun y (hy : 0 < Q'.height y) => hy.le)
  obtain ⟨U, -, hPU, -, hιs, -⟩ := hcap.isFilling.exists_nhds
  have hlP : HasLiftOn (g ∘ e) P₁.side := (hGQ.comp_mapsTo (hιs.continuousOn.mono hPU) fun x hx =>
    hcap.isFilling.subset (mem_image_of_mem ι hx)).congr hGg
  refine (hlP.comp_mapsTo (A := P.side) e.symm.continuous.continuousOn fun x hx =>
    hs.side_eq.ge (he.side_eq.le ?_)).congr fun x _ => congrArg g (e.apply_symm_apply x)
  show e (e.symm x) ∈ P.side
  rwa [e.apply_symm_apply]

end FurtherTheorems.ZeroSurgery
