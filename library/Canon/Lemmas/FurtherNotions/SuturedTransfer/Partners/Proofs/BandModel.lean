/-
Lemmas only: a small translate of a band model keeps the groups of twisted systems.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.BandTopCycle
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.TranslateStep
import Canon.Lemmas.FloerTheory.SuturedRefined.SelectedPart
import Canon.Lemmas.FloerTheory.SuturedRefined.Translate.Proofs.Shift
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.LowerRule

/-!
# Twisted groups of a band model

The signed hat maps of the triangles of a small translate have units from each generator to the one
moved along the short shift and no cycle among their other entries, for every two systems that have
such maps.  So closed sets of generators that correspond under the shift have the same twisted
groups, for the rules of degrees on the lower circles.

## Main definitions

* `FurtherNotions.SuturedTransfer.ShiftKeepsGroups`: a shift that keeps the twisted groups.

## Main results

* `FurtherNotions.SuturedTransfer.eventually_shiftKeepsGroups_bandModel`: the translates of a model.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis
open FarFloer.Based FarFloer.Based.Isotopy FarFloer.Sutured
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open FarFloer.Signs (IsTranslateBy)
open scoped Manifold ContDiff Real ENNReal

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {D : BasedDiagram} {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface} {Λ : Type*}

/-- The shift `T` of the crossings *keeps the twisted groups* of two families of upper circles:
closed sets of generators that correspond under it have the same groups of twisted systems, for the
rules of degrees on the lower circles. -/
def ShiftKeepsGroups (Λ : Type*) (b c : Fin D.d → Circle → D.Surface) (T : D.Surface → D.Surface) :
    Prop :=
  ∀ (hb : IsDiagramFamily D b) (xb : CurveFamily.Crosses D.lower b) (hc : IsDiagramFamily D c)
    (xc : CurveFamily.Crosses D.lower c)
    (S : Set (withCircles (isDiagramFamily_lower D) hb xb).Generator)
    (S' : Set (withCircles (isDiagramFamily_lower D) hc xc).Generator),
    IsClassClosed S → IsClassClosed S' →
    (∀ x v, IsTranslateBy D.lower T x.1 v.1 → (x ∈ S ↔ v ∈ S')) →
    ∀ (n : Λ → Fin D.d → ℤ) (H : Λ → ModuleCat.{0} ℤ),
      HasTwistedGroups
          (fun l => lowerRule (withCircles (isDiagramFamily_lower D) hb xb) (n l)) S H ↔
        HasTwistedGroups
          (fun l => lowerRule (withCircles (isDiagramFamily_lower D) hc xc) (n l)) S' H

/-- **Twisted groups of a band model.**  For all small waves some shift of the crossings into given
neighbourhoods keeps the twisted groups of the cores and of the wave. -/
theorem eventually_shiftKeepsGroups_bandModel {r φ η₀ : ℝ} (hη₀ : 0 < η₀)
    (h : ∀ η ∈ Ioo 0 η₀, IsBandModel D ((∅ : Finset D.Surface) : Set D.Surface) Q G
      ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))])
    {U : D.Surface → Set D.Surface}
    (hU : ∀ p ∈ circleSet D.lower ∩ circleSet (bandCurve G 0), U p ∈ 𝓝 p) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀, ∃ T : D.Surface → D.Surface,
      (∀ p ∈ circleSet D.lower ∩ circleSet (bandCurve G 0), T p ∈ U p) ∧
      (∀ x : (bandQuadruple (h η hη)).Generator 0 1,
        ∃ v : (bandQuadruple (h η hη)).Generator 0 3, IsTranslateBy D.lower T x.1 v.1) ∧
      ShiftKeepsGroups Λ ((bandQuadruple (h η hη)).curve 1) ((bandQuadruple (h η hη)).curve 3)
        T := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  filter_upwards [eventually_translateShiftCounts hη₀ h hU] with η hη' hη
  set M := h η hη
  set N := bandQuadruple M
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData N
  obtain ⟨O, hO, T, e, hTU, -, he, htr, hcount⟩ := hη' hη Δ
  refine ⟨T, hTU, fun x => ⟨e x, he x⟩, fun _ _ _ _ S S' hS hS' hcompat n H => ?_⟩
  have hadm : N.IsAdmissible := isAdmissible_bandQuadruple M
  have hG : IsBandFamily (range D.w) G := ⟨M.bands.isBand, M.bands.eq_of_apply_eq,
    fun i p hp hm => M.bands.notMem i p hp (Or.inl (Or.inl hm))⟩
  -- the top is a cycle of some system of the cores and the wave
  obtain ⟨o, hθ⟩ : ∃ o, HasNearCycle Δ (show (1 : Fin 4) ≠ 3 by decide) o (bandTop M 0 2) := by
    obtain ⟨o, ho⟩ := exists_system_topCycle (D := N.pair 1 3 (by decide)) hG (M.small 0)
      (M.small 2) (M.wave_ne (by decide)) (fun _ => rfl) (fun _ => rfl)
      (Δ.pairData 1 3 (by decide)) ⟨bandTop M 0 2, mem_univ _⟩ rfl
    refine ⟨o, fun O hO => ?_⟩
    obtain ⟨J, hJ, -, hgood, hc⟩ := ho _ (Δ.holdsForGenericPath_isGoodPath (p := 4)
      (by norm_num) (by norm_num) (show (1 : Fin 4) ≠ 3 by decide) (hadm.pair (by decide))) O hO
    exact ⟨J, hJ, hgood, hc⟩
  have hjoined : ∀ y y' : N.Generator 1 3, Nonempty (WhitneyClass (torus (range ∘ N.curve 1))
      (torus (range ∘ N.curve 3)) (y : SymmetricProductSpace D.Surface D.d) y') := fun y y' =>
    FarFloer.Signs.nonempty_whitneyClass_bandCurve hG (M.small 0) (M.small 2) y.2.1 y.2.2 y'.2.1
      y'.2.2
  have hcurve := fun (m : Fin 4) k => (N.curve_isSmoothEmbedding m k).isEmbedding.continuous
  refine hasTwistedGroups_iff_of_maps (Δ := Δ) (i := 0) (j := 1) (l := 3) (hij := by decide)
    (hjl := by decide) (hil := by decide) (θ := bandTop M 0 2) hadm (S := S) (S' := S') hS hS'
    (haveTripleSigns_lowerRule (N.isCurveFamily_curve 0) (N.isCurveFamily_curve 1)
      (N.isCurveFamily_curve 3) (N.transverse 0 1 (by decide)) (N.transverse 0 3 (by decide)) n)
    (fun l => isTotalOn_lowerRule (N.pair 0 1 (by decide)) (n l) S)
    (fun l => isTotalOn_lowerRule (N.pair 0 3 (by decide)) (n l) S')
    (exists_third_haveTwistedMaps hadm hjoined hθ
      (Or.inr (FarFloer.Signs.hasLoopsIn_bandCurve hG (M.small 0) (M.small 2)))
      fun m => FarFloer.Signs.exists_sum_degree_bandCurve hG (hcurve 1) (hcurve 3) m)
    (exists_first_haveTwistedMaps hadm hjoined hθ
      (Or.inr (FarFloer.Signs.hasLoopsIn_bandCurve hG (M.small 2) (M.small 0)))
      fun m => FarFloer.Signs.exists_sum_degree_bandCurve hG (hcurve 3) (hcurve 1) m)
    (fun o₁ o₃ hm Good Good' hG hG' => ?_) H
  -- the map is triangular along the shift
  obtain ⟨J₁, hJ₁, J₂, hJ₂, J₃, hJ₃, p₁, p₂, p₃, hg₁, hg₃, Pr, hPr, hF⟩ := hm _ _ hG hG' O hO
  obtain ⟨K, ⟨hK, W, hW⟩, hone⟩ := hcount J₁ hJ₁ J₂ hJ₂ J₃ hJ₃ p₁ p₂ p₃
    (fun K => Pr K ∧ ∃ W, IsTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1)
      (range ∘ N.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ W K) fun W hW => by
    obtain ⟨hne, V, hV, hd, hVP⟩ := hPr W hW
    exact ⟨hne, V, hV, hd, fun K hK => ⟨hVP K hK, W, K.2⟩⟩
  obtain ⟨F, hFne, hFunit, hcomm⟩ := hF K hK
  refine ⟨J₃, J₁, hg₃, hg₁, nonempty_hatGroupOn_equiv_of_triangular hcomm
    ((Equiv.Set.univ _).trans (e.trans (Equiv.Set.univ _).symm))
    (fun x => hFunit x _ (hone x.1)) (fun x hx => ?_) hS' hS
    fun x => hcompat x.1 (e x.1) (he x.1)⟩
  refine htr.acyclic x.1 (Relation.TransGen.lift Subtype.val (fun a b hab => ?_) _ _ hx)
  obtain ⟨hne, hab⟩ := hab
  obtain ⟨u, ψ, hψ, -, hu⟩ := hFne a _ hab
  obtain ⟨f, hf, hfw, hnn, -⟩ := HS.exists_nonneg_domain_of_mem_moduli Δ (i := 0) (j := 1)
    (l := 3) hW hψ hu
  exact ⟨fun hh => hne (Subtype.ext hh), f, hf, hfw, hnn⟩

end FurtherNotions.SuturedTransfer

end
