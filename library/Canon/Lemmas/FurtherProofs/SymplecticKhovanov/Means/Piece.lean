/-
The piece of a regular disc with as many functionals as its index.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberGlue
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedBall
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GluingCuts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.RegularDisc
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Functional

/-!
# The piece of a disc with conditions

If the linearised equation at a regular disc of index `n` is onto together with `n` functionals, it
is bijective with them, and if they see a window in time they normalise the disc for gluing.

## Main results

* `SeidelSmith.exists_piece`: the piece.
* `SeidelSmith.MeanCondition.IsStraightenedAlong.value_eq`: the means near the disc.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)

noncomputable section

namespace SeidelSmith

/-- A map that is onto together with as many functionals as the dimension of its kernel is bijective
with them. -/
theorem bijective_prod_of_finrank_ker_eq {V L F : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup L] [Module ℝ L] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    {A : V →ₗ[ℝ] L} {f : V →ₗ[ℝ] F} [FiniteDimensional ℝ A.ker]
    (hdim : Module.finrank ℝ A.ker = Module.finrank ℝ F) (hs : Function.Surjective (A.prod f)) :
    Function.Bijective (A.prod f) := by
  have hf : Function.Surjective (f.domRestrict A.ker) := fun w => by
    obtain ⟨v, hv⟩ := hs (0, w)
    exact ⟨⟨v, congrArg Prod.fst hv⟩, congrArg Prod.snd hv⟩
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hf
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, hs⟩
  have hv' : v ∈ A.ker := congrArg Prod.fst hv
  exact congrArg Subtype.val ((injective_iff_map_eq_zero _).1 hi ⟨v, hv'⟩ (congrArg Prod.snd hv))

variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {x y : X} {u : C(closedBall (0 : ℂ) 1, X)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r K : ℝ}

/-- **The piece of a regular disc** whose linearised equation is onto together with as many
functionals as its index: it is bijective with them. -/
theorem exists_piece (hp : 2 < p) (hp' : p ≠ ⊤) (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hidx : IsRegularOfIndex p Tα Tβ J x y u n)
    (hu : IsDiscBetween Tα Tβ J x y u)
    (hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip K)
    (hD : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u)
    (hb : ∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4) {Λ : StripSections d p →L[ℝ] Fin n → ℝ} (hΛ : IsWindowForm Λ)
    (hs : Function.Surjective fun v => (linearisation Φ J ξ v, Λ v)) :
    ∃ P : GLUA.Piece hW, GLUB.IsClampedChart P.coeff Φ J R (ρ / 2) ∧ P.sol = ξ ∧
      (∀ δ > 0, ∃ R', ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
        R' ≤ |q.2| → ‖CR.jet P.sol q‖ ≤ δ) ∧
      (∀ v, P.functional v = 0 ↔ Λ v = 0) ∧
      Function.Bijective fun v => (P.coeff.deriv hW.jets P.inBall v, Λ v) := by
  have hρ := hD.radius_pos
  have hr := half_lt_self hρ
  have hnear := fun q hq => Continuation.mem_and_norm_le_of_isSectionOf hD hξ hb (q := q) hq
  obtain ⟨hsm, hends⟩ := hT.smooth_of_isDiscBetween hJ hu
  obtain ⟨a, ha⟩ := GLUB.exists_isClampedChart hD hJ.1 p (half_pos hρ) hr
  have hrad := ha.radius_eq
  have hbA : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v ∈ closedBall (0 : Fin d → ℂ) a.radius,
      a.a q v = GLUB.chartA Φ J (q, v) := fun q hq v hv => (ha.eq_chart hD hr q hq v hv).1
  have hbB : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v ∈ closedBall (0 : Fin d → ℂ) a.radius,
      a.b q v = GLUB.chartB Φ J (q, v) := fun q hq v hv => (ha.eq_chart hD hr q hq v hv).2
  obtain ⟨sol, -, hball, hjet, hhalf, hM, hsmall, hop, -⟩ :=
    GLUB.exists_zero_and_kernel_of_disc hD hJ.1 hu.isWhitneyDisk hu.isHolomorphicDisk hsm hends hW a
      (hrad ▸ hr) hbA hbB fun q hq => hrad.symm ▸ hnear q hq
  obtain rfl : sol = ξ := Orientation.eq_of_rep_eqOn fun q hq =>
    (GLUB.rep_eqOn_chart hD (fun a ha => (hnear a ha).1) sol
      (hjet.mono fun a ha => congrArg Prod.fst ha) q hq).1.trans (hξ.eq_inverse hD hq).2
  obtain ⟨-, hfin, hrank⟩ := hidx _ _ _ _ _ _ hD sol hξ
  have hbij : Function.Bijective fun v => (linearisation Φ J sol v, Λ v) :=
    bijective_prod_of_finrank_ker_eq (A := (linearisation Φ J sol).toLinearMap)
      (f := Λ.toLinearMap) (hrank.trans (Module.finrank_fin_fun ℝ).symm) hs
  rw [← GLUA.deriv_eq_linearisation hp hp'
    (hT.isStripCoeff_const hJ hD (EuclideanSpace ℝ (Fin 0))) hW a (hrad ▸ hr) hbA hbB hball
    (hrad.symm ▸ half_lt_self (half_pos hρ)) fun q => (hb q).trans (by linarith)] at hbij
  obtain ⟨w, hw⟩ := hΛ.exists_window
  have : CompleteSpace (StripSections d p) := completeSpace_stripBoundarySpace hp hp' _ _
  exact ⟨{
    coeff := a
    sol := sol
    ae_norm_sol_le := hhalf
    exists_jet_bound := hM
    inBall := hball
    op_sol := hop
    rank := n
    functional := Λ
    window := w
    functional_eq_zero := hw
    exists_equiv := ⟨ContinuousLinearEquiv.ofBijective ((a.deriv hW.jets hball).prod Λ)
      (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2), fun _ => rfl⟩ }, ha, rfl,
    hsmall, fun _ => Iff.rfl, hbij⟩

namespace MeanCondition.IsStraightenedAlong

variable {k : ℕ} {h : MeanCondition d X k}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The section of the disc vanishes where the mean is taken. -/
theorem inverse_eq_zero (hL : h.IsStraightenedAlong Φ ρ (stripForm u))
    (hD : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {q : ℝ × ℝ} (hq : q ∈ h.support) :
    Ψ (q, stripForm u q) = 0 := by
  rw [← (hL q hq).1]
  exact (hD.left_inv (q, 0) (hD.subset_source ⟨TR.openStrip_subset_strip (h.support_subset hq),
    mem_ball_self hD.radius_pos⟩)).2

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The means near the disc** are an affine function of the section. -/
theorem value_eq (hL : h.IsStraightenedAlong Φ ρ (stripForm u))
    (hD : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hdef : h.IsDefinedAt (stripForm u))
    {w : C(closedBall (0 : ℂ) 1, X)} (hw : ∀ q ∈ h.support, (q, stripForm w q) ∈ W ∧
      ‖Ψ (q, stripForm w q)‖ < ρ) :
    h.IsDefinedAt (stripForm w) ∧ h.value (stripForm w) = h.value (stripForm u) +
      h.slope (stripForm u) fun q => GLUB.fibreDeriv Φ (q, 0) (Ψ (q, stripForm w q)) := by
  have hs : h.support ⊆ strip := h.support_subset.trans TR.openStrip_subset_strip
  have : IsFiniteMeasure h.weight := ⟨h.weight_univ_lt_top⟩
  have hmem : ∀ᵐ q ∂h.weight, q ∈ h.support := h.weight_compl_support
  have haff : ∀ q ∈ h.support, (q, stripForm w q) ∈ h.source ∧ h.toFun (q, stripForm w q) =
      h.toFun (q, stripForm u q) + h.form q (stripForm u q)
        (GLUB.fibreDeriv Φ (q, 0) (Ψ (q, stripForm w q))) := fun q hq => by
    have h1 := (hL q hq).2 _ (mem_ball_zero_iff.2 (hw q hq).2)
    rwa [(hD.right_inv _ (hw q hq).1).2] at h1
  have hdef' : h.IsDefinedAt (stripForm w) := fun q hq => (haff q hq).1
  have hint : ∀ v : C(closedBall (0 : ℂ) 1, X), h.IsDefinedAt (stripForm v) →
      Integrable (fun q => h.coeff q (h.toFun (q, stripForm v q))) h.weight := fun v hv => by
    have h1 := ContinuousOn.integrableOn_compact (μ := h.weight) h.isCompact_support
      (h.continuous_coeff.continuousOn.clm_apply (h.contMDiffOn_toFun.continuousOn.comp
        (continuousOn_id.prodMk ((StripDisc.continuousOn_stripForm v).mono hs)) hv))
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] at h1
  refine ⟨hdef', eq_add_of_sub_eq' ?_⟩
  rw [value, value, ← integral_sub (hint w hdef') (hint u hdef)]
  exact integral_congr_ae (hmem.mono fun q hq => by
    simp only [(haff q hq).2, map_add, add_sub_cancel_left])

end MeanCondition.IsStraightenedAlong

end SeidelSmith
