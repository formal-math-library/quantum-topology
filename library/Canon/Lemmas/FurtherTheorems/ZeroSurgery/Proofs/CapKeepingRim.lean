/-
A sheet of a piece with one filled suture is capped without moving its rim off a narrow band.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.TurnedCap

/-!
# Capping a sheet with control of its rim

A normal sheet with good children climbs in a narrow band about the filled suture and is minus one
on the rest of the annulus that a filling covers.  Then the filling has a taut cut that is the sheet
turned, not at all on the edge off the band, and minus one on the two discs that the filling adds to
the edge.

## Main results

* `FurtherTheorems.ZeroSurgery.isTautCut_of_hasSameSets`
* `FurtherTheorems.ZeroSurgery.exists_capKeepingRim`
-/

noncomputable section

open Set Filter Function Topology Metric Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [SigmaCompactSpace M] {Q : Piece M}

/-- A taut cut of a piece is one of every piece with the same sets. -/
theorem isTautCut_of_hasSameSets {Q₁ : Piece M} {ψ : M → ℂ} (h : Q₁.IsTautCut ψ)
    (hQ : Q₁.HasSameSets Q) : Q.IsTautCut ψ := by
  have hmv : Q₁.IsMovedSheet ψ Q ψ := .of_path hQ (.const h.isSheet) (F := 0) continuousOn_const
    fun y _ => by simp
  refine ⟨?_, hQ.rPlus_eq ▸ h.rPlus_nonempty, hQ.rMinus_eq ▸ h.rMinus_nonempty, hmv.isSheet,
    hQ.sheet_eq ψ ▸ h.sphereFree, ?_, fun L hL => ?_, ?_⟩
  · simpa only [hQ.height_pos_iff] using h.spheresBoundBalls
  · rw [hQ.sheet_eq, hQ.edge_eq]
    exact h.isConnected_compl
  · obtain ⟨x, hx, hd, hne⟩ := hL
    rw [hQ.rPlus_eq, hQ.rMinus_eq, hQ.rim_eq] at hx
    rw [hQ.rim_eq] at hne
    rw [Piece.IsIncoherent, hQ.rim_eq]
    exact h.hasNoBadLeaf L ⟨x, hx, hQ.sutures_eq ▸ hd, hne⟩
  · obtain ⟨ε, -, hε⟩ := h.isSheet.exists_isAdmissibleWidth one_pos
    obtain ⟨δ, ht, hδ⟩ := (h.eventually_taut.and (Ioc_mem_nhdsGT hε.1)).exists
    refine Eventually.of_forall fun δ' Q' hQ' => ?_
    obtain ⟨e, R, hR, hsets⟩ := hmv.exists_child Q' ⟨δ', hQ'⟩ δ (hε.mono hδ)
    have := (hsets.symm.isTaut (ht R hR)).comap e.symm
    rwa [Piece.comap_comap_symm] at this

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {ι : N → M} {γ : ℝ → M}
  {P : Piece N}

/-- A straight cap of a moved normal sheet with good children is a taut cut. -/
private theorem isTautCut_of_isStraightCap [ConnectedSpace M] (hN : IsOrientableManifold 3 N)
    (hM : Chartwise.SpheresBoundBalls (univ : Set M)) {P₁ : Piece N} {φ φ₁ : N → ℂ} {ψ : M → ℂ}
    (hcap : IsStraightCap ι γ P₁ φ₁ Q ψ) (hI : Q.HasClassOutside) (hf : P₁.filled.Nonempty)
    (hmv : P.IsMovedSheet φ P₁ φ₁) (hm : P.MeetsEdge φ) (hn : P₁.IsNormal φ₁) {ε : ℝ}
    (hε : P.IsAdmissibleWidth φ ε) (h : ∀ P', P.IsChildOfWidth φ ε P' → Claim γ P') :
    Q.IsTautCut ψ := by
  have hcap' := hcap.isCappedSheet
  have hm₁ := hmv.meetsEdge hm
  refine ⟨hI.spheresBoundBalls hM, hcap.isFilling.rPlus_nonempty hf,
    hcap.isFilling.rMinus_nonempty hf, hcap.isSheet, hcap'.sphereFree hM hm₁,
    fun _ => hcap'.isConnected_compl hm₁, hcap'.hasNoBadLeaf hN hmv.isSheet hn, ?_⟩
  obtain ⟨ε₁, hε₁, hch⟩ := hcap.exists_children
  filter_upwards [Ioc_mem_nhdsGT hε₁.1] with δ hδ Q' hQ'
  obtain ⟨P'', hP'', hfill⟩ := hch δ hδ Q' hQ'
  obtain ⟨d, P', hP', hsets⟩ := hmv.exists_child P'' ⟨δ, hP''⟩ ε hε
  exact h P' hP' (ι ∘ d) Q' ((hfill.comap d).hasSameSets hsets)
    (hcap'.hasClassOutside_child hm₁ hI ⟨δ, hQ'⟩)

/-- A normal sheet that climbs in a narrow band about the filled suture and is minus one on the rest
of the annulus that a filling covers is capped by a taut cut of the filling.  The cut is the sheet
turned, not at all on the edge off the band, and minus one on the new part of the edge. -/
theorem exists_capKeepingRim [ConnectedSpace M] (hN : IsOrientableManifold 3 N)
    (hM : Chartwise.SpheresBoundBalls (univ : Set M)) (hQ : IsFilling ι γ P Q)
    (hf : IsConnected P.filled) (hI : Q.HasClassOutside) :
    ∃ r₀ ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Ioc 0 r₀, ∀ (φ : N → ℂ) (θ : ℝ → ℝ) (k : ℕ) (ε : ℝ), 0 < k →
      P.IsSheet φ → P.MeetsEdge φ → P.IsNormal φ → P.IsAdmissibleWidth φ ε →
      (∀ P', P.IsChildOfWidth φ ε P' → Claim γ P') →
      MonotoneOn θ (Icc (-r) r) → ContinuousOn θ (Icc (-r) r) → θ (-r) = π → θ r = π + 2 * π * k →
      (∀ y ∈ P.filledBand r, φ y = Circle.exp (θ (P.sign y))) →
      (∀ y, P.IsParallelToFilled φ y → y ∈ P.filledBand r) → ∀ O : Set N, IsOpen O →
      closure {y ∈ P.edge | ι y ∉ Q.edge} ⊆ O →
      (∀ y ∈ O, y ∈ P.edge → y ∉ P.filledBand r → φ y = -1) →
      ∃ (ψ : M → ℂ) (D : N → ℝ), Q.IsTautCut ψ ∧ ContinuousOn D P.side ∧
        (∀ y ∈ P.side, ψ (ι y) = φ y * (Circle.exp (D y) : ℂ)) ∧
        (∀ y ∈ P.edge, y ∉ P.filledBand r → D y = 0) ∧
        (∀ y ∈ Q.edge, y ∉ ι '' P.side → ψ y = -1) ∧
        eulerCharacteristic ↥(Q.sheet ψ) = eulerCharacteristic ↥(P.sheet φ) + k := by
  obtain ⟨r₀, hr₀, hturn⟩ := exists_turnedCap hN hQ hf
  refine ⟨r₀, hr₀, fun r hr φ θ k ε hk hφ hm hn hε hch hmono hcont hθl hθr hband hpar O hO hAO
    hout => ?_⟩
  obtain ⟨P₁, φ₁, Q₁, ψ, D, hmv, -, hn₁, hcap, hQQ, hk', hD, hφ₁, hD0, hnew⟩ :=
    hturn r hr φ θ k hk hφ hmono hcont hθl hθr hband hpar O hO hAO hout
  have hI₁ : Q₁.HasClassOutside := by
    have : {x | Q₁.height x ≤ 0} = {x | Q.height x ≤ 0} := Set.ext fun x => by
      show Q₁.height x ≤ 0 ↔ Q.height x ≤ 0
      rw [← not_lt, ← not_lt, hQQ.height_pos_iff]
    intro y hy
    rw [this]
    exact hI y (this.le hy)
  have hf₁ : P₁.filled.Nonempty := hmv.hasSameSets.filled_eq ▸ hf.nonempty
  have htaut := isTautCut_of_isStraightCap hN hM hcap hI₁ hf₁ hmv hm (hn₁ hn) hε hch
  refine ⟨ψ, D, isTautCut_of_hasSameSets htaut hQQ.symm, hD, fun y hy => ?_, hD0, hnew, ?_⟩
  · rw [← hφ₁ y hy]
    exact hcap.apply_image y (hmv.hasSameSets.side_eq ▸ hy)
  · obtain ⟨d, -, hd⟩ := hmv.exists_motion
    rw [← hQQ.sheet_eq, hk', ← hd, eulerCharacteristic_eq_of_homotopyEquiv
      (d.toHomeomorph.subtype (p := (· ∈ d ⁻¹' P.sheet φ)) (q := (· ∈ P.sheet φ))
        fun _ => Iff.rfl).toHomotopyEquiv]

end FurtherTheorems.ZeroSurgery

end
