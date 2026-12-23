/-
The short orbits of a flow with small boxes have the least integrals.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.FatLinesJoin
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.SaddleLines
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.Weighted
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.Proofs.ReebField

/-!
# The areas and actions of a flow with small boxes

The Reeb field of a contact form with small discs whose orbits return late is changed in thin boxes.
Then a one-form near the contact form and a weight give non-negative areas and the least integrals
along the short orbits in one direction.

## Main results

* `FurtherProofs.TautFoliation.exists_hasShortActions`
-/

noncomputable section

open Set
open Canon Canon.MorseDynamics
open GaugeAnalysis.ContactExistence (isContactForm_iff)
open FurtherProofs.TautFoliation.RimField
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {e : M.carrier → E}

/-- **The short orbits of a flow with small boxes have the least integrals.** -/
theorem exists_hasShortActions (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hei : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x)) {k K L : ℝ}
    (hk : 0 < k) (hK : 0 < K) (hL : 0 < L) :
    ∃ C₀ > 0, ∀ {N : ℕ} (D : FlowDiscs M.carrier N) {r C : ℝ}, 0 < r → r ≤ 1 → D.halfHeight ≤ r →
      C₀ ≤ C →
      (∀ i, ∀ x ∈ (D.chart i).source, ∀ v : Space, ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖ ≤
        L * (r * ‖differential (𝓡 3) (𝓡 3) (D.chart i) x v‖ +
          |differential (𝓡 3) (𝓡 3) (D.chart i) x v 2|)) →
      D.HasLongReturns e (C * r) → D.HasHits →
      ∀ (b : Bool) {o : Manifold.Orientation (𝓡 3) M.carrier}
      {l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}, IsReebField o e k K D.field l →
      (∀ i, ∀ x ∈ (D.chart i).source, ∀ v w : Space,
        differential (𝓡 3) (𝓡 3) (D.chart i) x v = EuclideanSpace.single 0 1 →
        differential (𝓡 3) (𝓡 3) (D.chart i) x w = EuclideanSpace.single 1 1 →
        0 < Manifold.extDeriv (𝓡 3) (fun x => side b • l x) x ![v, w]) →
      ∃ s > 0, ∀ B : FlowBoxes M.carrier N, B.toFlowDiscs = D → 4 * B.thickness ≤ s →
        ∀ (h : B.Settles) (h' : B.reverse.Settles), B.HasLines → B.reverse.HasLines →
          ∃ l₁ g, B.HasShortActions o h h' b l₁ g := by
  obtain ⟨C₀, hC₀, H⟩ := exists_forall_flattened he hei hk hK hL
  refine ⟨C₀, hC₀, fun {N} D {r C} hr hr1 hDr hC hchart hlong hhits b {o l} hR hpos => ?_⟩
  have hc := isContactForm_iff.1 hR.isContactForm
  obtain ⟨s, hs, H⟩ := H D hr hr1 hDr hC hchart hlong hhits b hc.1 hR.extDeriv_eq_zero
    (fun i x hx v w hv hw => (hpos i x hx v w hv hw).trans_eq
      (congrArg (fun η : Space [⋀^Fin 2]→L[ℝ] ℝ => η ![v, w])
        (congrFun (Manifold.extDeriv_smul (side b) l) x))) hR.abs_apply_le hR.le_apply
  refine ⟨s, hs.1, fun B hBD hBs h h' hlow hhigh => ?_⟩
  obtain ⟨l₁, hf, hz, hlines, hgap⟩ := H B hBD hBs h h'
  subst hBD
  obtain ⟨g, hw, hsign, hlast⟩ := hf.exists_isWeight hs.2.le hBs h h' hlow hhigh
    hR.extDeriv_eq_zero hz hR.pos hc.2
  have hzeros : ∀ k, ∀ q ∈ (FlowBoxes.toLinearZeroFlow h h').zeros k, q ∈ B.zerosOf k :=
    fun k q hq => (B.finite_zerosOf k).mem_toFinset.1 hq
  exact ⟨l₁, g, hw, fun p hp q hq x hx hx' => hf.eventually_of_saddles hs.2.le hBs
    hR.extDeriv_eq_zero (FlowBoxes.toLinearZeroFlow h h').isFlow (hzeros 1 p hp) (hzeros 2 q hq)
    hx hx', hsign, hf.isJoinedIn hs.2.le hBs h h' hhits hlines hlast, hgap⟩

end FurtherProofs.TautFoliation

end
