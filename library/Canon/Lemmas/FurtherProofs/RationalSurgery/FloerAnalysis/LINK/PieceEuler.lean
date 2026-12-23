/-
The Euler characteristic of a piece of a pointed family with a plane model.
-/
import Canon.Lemmas.FloerAnalysis.INV.PieceSides
import Canon.Lemmas.FurtherProofs.RationalSurgery.Surface.EulerType
import Canon.Lemmas.FurtherProofs.RationalSurgery.Surface.PuncturedPlaneSphere
import Canon.Lemmas.Surface.Puncture
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Order.CompletePartialOrder

/-!
# The Euler characteristic of a piece

A piece with a model on the plane without `N + 1` points is a sphere without `N + 1` points: the
basepoint is the point at infinity.  So its Euler characteristic is `1 - N`.

## Main results

* `FloerAnalysis.Link.eulerCharacteristic_piece`: the Euler characteristic.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Link

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℝ, ℂ) ∞ X] {k d : ℕ} {w : Fin k → X} {γ : Fin d → Circle → X} {j : Fin k}
  {N : ℕ} {f : ℂ → X} {idx : ℕ → Fin d}

/-- The points of the axis are pairwise different. -/
theorem injective_axisPoint : Injective axisPoint := fun l l' h => by
  by_contra hne
  have := INV.one_le_norm_axisPoint_sub hne
  simp [h] at this
  linarith

/-- **The Euler characteristic of a piece** with a plane model with punctures at the first
`N + 1` points of the axis. -/
theorem eulerCharacteristic_piece (h : INV.IsPieceModel w γ j N f idx)
    (hγ : INV.IsPointedFamily w γ) :
    AlgebraicTopology.eulerCharacteristic
      ↥(connectedComponentIn (⋃ i, range (γ i))ᶜ (w j)) = 1 - N := by
  classical
  set T := connectedComponentIn (⋃ i, range (γ i))ᶜ (w j) with hT
  set P : Set ℂ := axisPoint '' Iic N with hP
  let V : Finset (OnePoint ℂ) := (Finset.range (N + 1)).image fun l => (axisPoint l : OnePoint ℂ)
  have hmemV : ∀ z : ℂ, ((z : OnePoint ℂ) ∈ V ↔ z ∈ P) := fun z => by
    simp [V, hP]
  have hinf : OnePoint.infty ∉ V := by simp [V]
  let G : OnePoint ℂ → X := fun x => OnePoint.rec (w j) f x
  have hGz : ∀ z : ℂ, G z = f z := fun _ => rfl
  have hfc : ContinuousOn f Pᶜ := h.contMDiffOn.continuousOn
  have hPo : IsOpen Pᶜ := ((finite_Iic N).image _).isClosed.isOpen_compl
  obtain ⟨ψ, O, R₀, hψ, hR₀, hO, hψ0, hR⟩ := h.exists_disc_ge
  have hball : ∀ {R : ℝ}, R₀ ≤ R → ball (0 : ℂ) R⁻¹ ⊆ O := fun hRR =>
    (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (inv_anti₀ ((nestedRadius_pos N).trans hR₀) hRR))).trans hO
  have hcont : ∀ x ∉ V, ContinuousAt G x := by
    intro x hx
    induction x using OnePoint.rec with
    | infty =>
      refine OnePoint.continuousAt_infty.2 fun s hs => ?_
      have hψc : ContinuousAt ψ 0 :=
        (hψ.contMDiffOn.continuousOn).continuousAt (hψ.isOpen.mem_nhds (hO (by
          simp only [mem_closedBall, dist_self]
          exact inv_nonneg.2 (by linarith [nestedRadius_pos N]))))
      obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1
        (hψc.preimage_mem_nhds (show s ∈ 𝓝 (ψ 0) by rw [hψ0]; exact hs))
      set R := max R₀ (2 / ε)
      have hR0 : 0 < R := (div_pos two_pos hε).trans_le (le_max_right _ _)
      refine ⟨closedBall 0 R, isClosed_closedBall, isCompact_closedBall _ _, fun z hz => ?_⟩
      have hzR : R < ‖z‖ := not_le.1 fun h' => hz (mem_closedBall_zero_iff.2 h')
      obtain ⟨-, -, hopen⟩ := hR R (le_max_left _ _)
      obtain ⟨y, hy, hye⟩ : f z ∈ ψ '' ball 0 R⁻¹ := by
        rw [hopen]
        exact mem_insert_of_mem _ ⟨z, hzR, rfl⟩
      show f z ∈ s
      rw [← hye]
      refine hεs (mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hy).trans_le ?_))
      rw [inv_le_comm₀ hR0 hε, ← one_div]
      exact ((div_le_div_iff_of_pos_right hε).2 one_le_two).trans (le_max_right _ _)
    | coe z =>
      rw [OnePoint.continuousAt_coe]
      exact hfc.continuousAt (hPo.mem_nhds fun hz => hx ((hmemV z).2 hz))
  have hGT : ∀ x ∉ V, G x ∈ T := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact mem_connectedComponentIn (hγ.notMem j)
    | coe z => exact (h.image_eq.subset ⟨z, fun hz => hx ((hmemV z).2 hz), rfl⟩).1
  let F : {x : OnePoint ℂ // x ∉ V} → T := fun x => ⟨G x.1, hGT x.1 x.2⟩
  have hFc : Continuous F := Continuous.subtype_mk
    (continuous_iff_continuousAt.2 fun x => (hcont x.1 x.2).comp
      continuous_subtype_val.continuousAt)
    _
  have hFi : Injective F := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have e : G x = G y := congrArg Subtype.val hxy
    induction x using OnePoint.rec with
    | infty =>
      induction y using OnePoint.rec with
      | infty => rfl
      | coe z => exact absurd e.symm (h.ne_basepoint hγ (fun hz => hy ((hmemV z).2 hz)) j)
    | coe z =>
      induction y using OnePoint.rec with
      | infty => exact absurd e (h.ne_basepoint hγ (fun hz => hx ((hmemV z).2 hz)) j)
      | coe z' =>
        obtain rfl := h.injOn (fun hz => hx ((hmemV z).2 hz)) (fun hz => hy ((hmemV z').2 hz)) e
        rfl
  have hFs : Surjective F := by
    rintro ⟨p, hp⟩
    rcases eq_or_ne p (w j) with rfl | hne
    · exact ⟨⟨OnePoint.infty, hinf⟩, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := h.image_eq.symm.subset ⟨hp, hne⟩
      exact ⟨⟨z, fun hzV => hz ((hmemV z).1 hzV)⟩, rfl⟩
  have hFo : IsOpenMap F := by
    intro U hU
    obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨⟨x, hx⟩, hxU, rfl⟩
    refine mem_nhds_subtype _ _ _ |>.2 ?_
    induction x using OnePoint.rec with
    | infty =>
      obtain ⟨hcl, t, ht, htU⟩ : IsClosed U'ᶜ ∧ ∃ R : ℝ, R₀ ≤ R ∧
          ∀ z : ℂ, R < ‖z‖ → (z : OnePoint ℂ) ∈ U' := by
        refine ⟨hU'.isClosed_compl, ?_⟩
        obtain ⟨b, hb⟩ := ((OnePoint.isOpen_iff_of_mem' hxU).1 hU').1.isBounded.subset_closedBall 0
        exact ⟨max R₀ b, le_max_left _ _, fun z hz => by_contra fun hzU =>
          absurd (mem_closedBall_zero_iff.1 (hb hzU)) (not_le.2 ((le_max_right _ _).trans_lt hz))⟩
      have ht0 : 0 < t := by linarith [nestedRadius_pos N, ht]
      obtain ⟨-, -, hopen⟩ := hR t ht
      refine ⟨ψ '' ball 0 t⁻¹, (hψ.isOpen_image isOpen_ball (hball ht)).mem_nhds
        ⟨0, mem_ball_self (inv_pos.2 ht0), hψ0⟩, ?_⟩
      rintro ⟨p, hp⟩ (hpψ : p ∈ ψ '' ball 0 t⁻¹)
      rw [hopen] at hpψ
      rcases hpψ with rfl | ⟨z, hz, rfl⟩
      · exact ⟨⟨OnePoint.infty, hinf⟩, hxU, rfl⟩
      · have hzP : z ∉ P := INV.IsPieceModel.notMem_axisPoint_of_lt
          ((show nestedRadius N < t by linarith).trans hz)
        exact ⟨⟨z, fun hzV => hzP ((hmemV z).1 hzV)⟩, htU z hz, rfl⟩
    | coe z =>
      have hzP : z ∈ Pᶜ := fun hz => hx ((hmemV z).2 hz)
      set W : Set ℂ := Pᶜ ∩ ((↑) : ℂ → OnePoint ℂ) ⁻¹' U'
      have hW : IsOpen W := hPo.inter (hU'.preimage OnePoint.continuous_coe)
      refine ⟨f '' W, (INV.isOpen_image_of_injective_mfderiv hPo h.contMDiffOn
        h.injective_mfderiv hW inter_subset_left).mem_nhds ⟨z, ⟨hzP, hxU⟩, rfl⟩, ?_⟩
      rintro ⟨p, hp⟩ ⟨y, hy, rfl⟩
      exact ⟨⟨y, fun hyV => hy.1 ((hmemV y).1 hyV)⟩, hy.2, rfl⟩
  let e : {x : OnePoint ℂ // x ∉ V} ≃ₜ T :=
    (Equiv.ofBijective F ⟨hFi, hFs⟩).toHomeomorphOfContinuousOpen hFc hFo
  have hcard : V.card = N + 1 := by
    rw [Finset.card_image_of_injective _ fun l l' hl => injective_axisPoint
      (OnePoint.coe_injective hl), Finset.card_range]
  rw [((Surface.isOfType_onePoint_complex.compl_finset_of_closed V).of_homeomorph e
    ).eulerCharacteristic_eq_of_punctured, hcard]
  push_cast
  ring

end FurtherProofs.RationalSurgery.FloerAnalysis.Link
