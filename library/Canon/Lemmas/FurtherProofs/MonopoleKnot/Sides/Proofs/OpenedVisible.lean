/-
Visible fibres pass over a closure that is cut open along its surface.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.Opened
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.OuterPiece
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.ShellFlip
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.ShellInner
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.ShellRim
import Canon.Lemmas.FurtherProofs.PropertyP.Flipped.Proofs.SheetStep

/-!
# Visible fibres outside a closure cut open

A closure of a taut sutured manifold with planar auxiliary surface is cut open along its surface,
and its sutures are flipped in annuli.  The annuli between the sutured manifold and the product
piece are a sheet in it, and the children are taut.  So visible fibres pass over it.

## Main results

* `MonopoleKnot.Sides.IsSide.exists_passesOver`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff Real
open Sutured (SuturedManifold)
open Canon.Sutured (Piece)
open GaugeAnalysis.Closure

noncomputable section

namespace FurtherProofs

namespace PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {E : N → ℂ}
  {R : Type} [TopologicalSpace R] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) R] {J : R × ℝ → N}
  {ρ r : ℝ} {P : Piece N} {q q' : R → ℝ}

/-- Both copies of the surface have sutures. -/
theorem IsCutPiece.hasEdgeSutures [ConnectedSpace R] (hP : IsCutPiece P E J r q q')
    (hJ : IsCollar E J ρ) (hρ : ρ < π) (hE1 : ∀ x, ‖E x‖ = 1) (hr : r ∈ Ioo 0 ρ)
    (hq : ∃ s, q s = 0) (hq' : ∃ s, q' s = 0) : P.HasEdgeSutures ∧ P.sutures.Nonempty := by
  have hend : ∀ a, |a| = r → ∀ s, J (s, a) ∈ P.edge := fun a ha s => by
    change P.height _ = 0
    rw [hP.height_eq, hJ.apply_eq s a (abs_lt.1 (ha.trans_lt hr.2)), Complex.exp_ofReal_mul_I_re,
      ← Real.cos_abs a, ha, sub_self]
  have hsut : ∀ a, |a| = r → ∃ s, J (s, a) ∈ P.sutures := fun a ha => by
    rcases eq_or_eq_neg_of_abs_eq ha with h1 | h1
    · obtain ⟨s, hs⟩ := hq'
      exact ⟨s, hend a ha s, h1 ▸ (hP.sign_right s).2.2 hs⟩
    · obtain ⟨s, hs⟩ := hq
      exact ⟨s, hend a ha s, h1 ▸ (hP.sign_left s).2.2 hs⟩
  refine ⟨fun x hx => ?_, (hsut r (abs_of_pos hr.1)).elim fun s hs => ⟨_, hs⟩⟩
  have h1 : |Complex.arg (E x)| = r := by
    refine Real.injOn_cos ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩
      ⟨hr.1.le, (hr.2.trans hρ).le⟩ ?_
    have h2 : P.height x = 0 := hx
    rw [hP.height_eq, sub_eq_zero] at h2
    rw [Real.cos_abs, Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hE1]; exact one_ne_zero)), hE1,
      div_one, h2]
  obtain ⟨s, hs⟩ := hJ.exists_eq x (h1.trans_lt hr.2)
  obtain ⟨s', hs'⟩ := hsut _ h1
  refine ⟨_, ?_, hs'⟩
  have h2 := isPreconnected_range (f := fun s => J (s, Complex.arg (E x)))
    (hJ.contMDiff.continuous.comp (by fun_prop))
  exact h2.subset_connectedComponentIn ⟨s, hs⟩ (range_subset_iff.2 (hend _ h1)) ⟨s', rfl⟩

end PropertyP

namespace MonopoleKnot.Sides

open PropertyP

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {d : Discs 0 γ.numAnnuli} {K : BoundaryCollar M} {B : Bulk K γ d}
  {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d}
  {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S} {S : Seam B E E' h} {k : S.Y → ℝ} {F : S.Y → ℂ} {δ : ℝ}
  {R : Type} [TopologicalSpace R] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) R] {J : R × ℝ → S.Y}
  {ρ : ℝ}

/-- **Visible fibres pass over a closure cut open along its surface**, with flipped annuli. -/
theorem IsSide.exists_passesOver [CompactSpace S.Y] [ConnectedSpace S.Y] [ConnectedSpace R]
    (H : IsSide S k F δ) (ht : γ.IsTaut) (hb : γ.IsBalanced) (hn : 2 ≤ γ.numAnnuli)
    (hD : ∀ x ∈ γ.rPlus,
      ¬ Nonempty (connectedComponentIn γ.rPlus x ≃ₜ Metric.closedBall (0 : ℂ) 1))
    (hJ : IsCollar F J ρ) : ∃ r ∈ Ioo 0 ρ, ∃ (q q' : R → ℝ) (P : Piece S.Y),
      IsFlip q ∧ IsFlip q' ∧ IsCutPiece P F J r q q' ∧
      ∀ {V : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N],
        (N → ℂ) → (N → ℂ) → (N → ℂ) → Prop}, IsVisibility V → PassesOver V ⟨S.Y, P⟩ := by
  have hπ := Real.pi_pos
  have hT := tori_eq_empty_of_meets_annuli hb.2.2
  obtain ⟨ρ', hρ', hρρ', hρπ⟩ : ∃ ρ' > 0, ρ' ≤ ρ ∧ ρ' < π :=
    ⟨min ρ (π / 2), lt_min hJ.pos (by positivity), min_le_left _ _,
      (min_le_right _ _).trans_lt (half_lt_self hπ)⟩
  replace hJ' := hJ.mono hρ' hρρ'
  obtain ⟨r, hr, hr'⟩ : ∃ r ∈ Ioo 0 ρ', r < π / 2 :=
    ⟨ρ' / 2, ⟨half_pos hρ', half_lt_self hρ'⟩, by linarith⟩
  obtain ⟨η, κ, A⟩ := H.exists_isShell hT ⟨hr.1, hr.2.trans hρπ⟩
  obtain ⟨P, C, hP⟩ := A.exists_isOpened H hT hr' hJ' hρπ hr.2
  have hC := hP.isCutPiece hJ' hr
  have hq : IsFlip fun s => Real.sin r + Real.sin (π * κ (J (s, -r))) := by
    simpa using A.isFlip H hT (by omega) hJ' hr.2 hr' (.inl rfl)
  have hq' : IsFlip fun s => Real.sin r - Real.sin (π * κ (J (s, r))) := by
    simpa [sub_eq_add_neg] using A.isFlip H hT (by omega) hJ' hr.2 hr' (.inr rfl)
  obtain ⟨hE, hs⟩ := hC.hasEdgeSutures hJ' hρπ H.norm_eq_one hr hq.exists_eq_zero hq'.exists_eq_zero
  refine ⟨r, ⟨hr.1, hr.2.trans_le hρρ'⟩, _, _, P, hq, hq', hC, fun {V} hV => ?_⟩
  obtain ⟨ε, hε, hout⟩ := hP.passesOver_outer A H hT hn hr' hV
  obtain ⟨ε', hε', hin⟩ := hP.passesOver_inner A H ht hb hD hr' hV
  have hφ := hP.isSheet A H hT
  obtain ⟨w, hwε, hw⟩ := hφ.exists_isAdmissibleWidth (half_pos (lt_min hε hε'))
  replace hwε : w < min ε ε' := hwε.trans_lt (half_lt_self (lt_min hε hε'))
  refine hV.isInductive.passesOver_of_sheet (P := ⟨S.Y, P⟩) hE hs hφ (hP.hasReachingRim A H hT hr')
    (θ := fun y => π * κ y) (continuous_const.mul A.contMDiff.continuous) (fun _ => rfl) hw
    fun Q hQ => ?_
  -- the depth has one sign on a child
  have hne : ∀ y ∈ Q.side, κ y ≠ 0 := fun y hy h0 => by
    obtain ⟨-, ⟨x₀, -, h1⟩, -⟩ := hQ
    rw [h1] at hy
    have h2 := connectedComponentIn_subset _ _ hy
    rw [mem_ofPred_eq, Piece.cutHeight, Piece.cutGauge, A.sheetMap_eq_one_iff.2 h0, sub_self,
      map_zero, zero_mul, zero_sub] at h2
    linarith [hw.1]
  by_cases h1 : ∀ y ∈ Q.side, κ y < 0
  · exact hout w ⟨hw.1, hwε.trans_le (min_le_left _ _)⟩ Q hQ h1
  push Not at h1
  obtain ⟨b, hb1, hb2⟩ := h1
  refine hin w ⟨hw.1, hwε.trans_le (min_le_right _ _)⟩ Q hQ fun y hy => not_le.1 fun h2 => ?_
  obtain ⟨x, hx, h3⟩ := Q.isConnected.isPreconnected.intermediate_value hy hb1
    A.contMDiff.continuous.continuousOn ⟨h2, hb2⟩
  exact hne x hx h3

end MonopoleKnot.Sides

end FurtherProofs
