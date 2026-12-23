/-
The piece of a disc with a condition on its centre.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.SplicedRep
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.SectionRealisation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.RegularDisc
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Borders
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.MemberCharts
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Sign

/-!
# The piece of a disc with a condition

A disc is regular of index two, satisfies a condition of codimension two at its centre, and the
condition is cut out transversally.  In a chart family in which the function of the condition is
affine over the centre the linearised equation is completed to a bijection by the linear part of
the function at the centre, so the disc is a piece for gluing that is normalised by the condition.

## Main results

* `SeidelSmith.PointCondition.IsRegularAt.bijective_linearisation`: the bijection.
* `SeidelSmith.PointCondition.IsRegularAt.exists_piece`: the piece.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath evalForm)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)

noncomputable section

namespace SeidelSmith.PointCondition

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {x y : X} {u : C(closedBall (0 : ℂ) 1, X)} {h : PointCondition d X} {c : ℂ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r K : ℝ}
  {L : (Fin d → ℂ) →L[ℝ] ℂ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The linearised equation with the condition.**  At a regular disc of index two the linear part
of the function at the centre completes the linearised equation to a bijection. -/
theorem IsRegularAt.bijective_linearisation (hreg : h.IsRegularAt p Tα Tβ J x y u)
    (hidx : IsRegularOfIndex p Tα Tβ J x y u 2) (hD : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hL : h.IsStraightenedAt c Φ ρ centre L) {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u) :
    Function.Bijective fun v : StripSections d p =>
      (linearisation Φ J ξ v, L (CR.rep v centre)) := by
  have hs : Function.Surjective fun v : StripSections d p =>
      (linearisation Φ J ξ v, L (CR.rep v centre)) := by
    have h1 := hreg _ _ _ _ _ _ hD ξ hξ
    rw [hξ.2 _ centre_mem_strip] at h1
    rw [← hL.form_comp_eq hD centre_mem_strip (hξ.mem_ball _)]
    exact h1
  refine ⟨?_, hs⟩
  obtain ⟨-, hfin, hrank⟩ := hidx _ _ _ _ _ _ hD ξ hξ
  let f : StripSections d p →ₗ[ℝ] ℂ := L.toLinearMap.comp ((LinearMap.proj centre).comp CR.rep)
  obtain ⟨hfin', hk⟩ := finrank_ker_prod_add_two (linearisation Φ J ξ).toLinearMap f hs
  exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (Nat.add_right_cancel (hk.trans
    (hrank.trans (zero_add 2).symm))))

/-- **The piece of a disc with the condition.**  Its functionals vanish where the linear part of the
function at the centre does. -/
theorem IsRegularAt.exists_piece (hp : 2 < p) (hp' : p ≠ ⊤) (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hreg : h.IsRegularAt p Tα Tβ J x y u)
    (hidx : IsRegularOfIndex p Tα Tβ J x y u 2) (hu : IsDiscBetween Tα Tβ J x y u)
    (hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip K)
    (hD : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hL : h.IsStraightenedAt c Φ ρ centre L)
    (hr0 : 0 < r) (hr : r < ρ)
    (hnear : ∀ q ∈ HeegaardFloer.strip, (q, stripForm u q) ∈ W ∧
      ‖Ψ (q, stripForm u q)‖ ≤ r / 2) :
    ∃ P : GLUA.Piece hW, GLUB.IsClampedChart P.coeff Φ J R r ∧
      EqOn (CR.rep P.sol) (fun q => Ψ (q, stripForm u q)) HeegaardFloer.strip ∧
      (∀ δ > 0, ∃ R', ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
        R' ≤ |q.2| → ‖CR.jet P.sol q‖ ≤ δ) ∧
      ∀ η, P.functional η = 0 ↔ L (CR.rep η centre) = 0 := by
  obtain ⟨hsm, hends⟩ :=
    hT.smooth_disc hJ hu.left_mem hu.right_mem hu.isWhitneyDisk hu.isHolomorphicDisk
  obtain ⟨a, ha⟩ := GLUB.exists_isClampedChart hD hJ.1 p hr0 hr
  have hrad := ha.radius_eq
  have hbA : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v ∈ closedBall (0 : Fin d → ℂ) a.radius,
      a.a q v = GLUB.chartA Φ J (q, v) := fun q hq v hv => (ha.eq_chart hD hr q hq v hv).1
  have hbB : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v ∈ closedBall (0 : Fin d → ℂ) a.radius,
      a.b q v = GLUB.chartB Φ J (q, v) := fun q hq v hv => (ha.eq_chart hD hr q hq v hv).2
  obtain ⟨sol, -, hball, hjet, hhalf, hM, hsmall, hop, -⟩ :=
    GLUB.exists_zero_and_kernel_of_disc hD hJ.1 hu.isWhitneyDisk hu.isHolomorphicDisk hsm hends hW a
      (hrad ▸ hr) hbA hbB fun q hq => hrad.symm ▸ hnear q hq
  have hrep : EqOn (CR.rep sol) (fun q => Ψ (q, stripForm u q)) HeegaardFloer.strip :=
    fun q hq => (GLUB.rep_eqOn_chart hD (fun a ha => (hnear a ha).1) sol
      (hjet.mono fun a ha => congrArg Prod.fst ha) q hq).1
  have hbound : ∀ q, ‖CR.rep sol q‖ ≤ r / 2 := fun q => by
    by_cases hq : q ∈ HeegaardFloer.strip
    · rw [hrep hq]
      exact (hnear q hq).2
    · rw [CR.rep_of_notMem sol hq, norm_zero]
      linarith
  have hsec : IsSectionOf Φ ρ sol u := ⟨⟨_, by linarith, hbound⟩, fun q hq => by
    rw [hrep hq]
    exact (hD.right_inv _ (hnear q hq).1).2.symm⟩
  have hbij := hreg.bijective_linearisation hidx hD hL hsec
  rw [← GLUA.deriv_eq_linearisation hp hp'
    (hT.isStripCoeff_const hJ hD (EuclideanSpace ℝ (Fin 0))) hW a (hrad ▸ hr) hbA hbB hball
    (hrad.symm ▸ half_lt_self hr0) hbound] at hbij
  let ev : StripSections d p →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi
    ![evalForm hp hp' ⟨centre, centre_mem_strip⟩ (Complex.reCLM.comp L),
      evalForm hp hp' ⟨centre, centre_mem_strip⟩ (Complex.imCLM.comp L)]
  have hev : ∀ η, ev η = ![(L (CR.rep η centre)).re, (L (CR.rep η centre)).im] := fun η =>
    funext fun i => by fin_cases i <;> rfl
  have hev0 : ∀ η, ev η = 0 ↔ L (CR.rep η centre) = 0 := fun η => by
    rw [hev, Complex.ext_iff]
    simp [funext_iff, Fin.forall_fin_two]
  have : CompleteSpace (StripSections d p) := completeSpace_stripBoundarySpace hp hp' _ _
  have hb : Function.Bijective ((a.deriv hW.jets hball).prod ev) := by
    refine ⟨fun v w hvw => hbij.1 (Prod.ext (congrArg Prod.fst hvw :) ?_), fun b => ?_⟩
    · have h1 : ev v = ev w := congrArg Prod.snd hvw
      rw [hev, hev] at h1
      exact Complex.ext (congrFun h1 0) (congrFun h1 1)
    · obtain ⟨v, hv⟩ := hbij.2 (b.1, ⟨b.2 0, b.2 1⟩)
      refine ⟨v, Prod.ext (congrArg Prod.fst hv :) ?_⟩
      have h1 : L (CR.rep v centre) = ⟨b.2 0, b.2 1⟩ := congrArg Prod.snd hv
      show ev v = b.2
      rw [hev, h1]
      funext i
      fin_cases i <;> rfl
  refine ⟨{
    coeff := a
    sol := sol
    ae_norm_sol_le := hhalf
    exists_jet_bound := hM
    inBall := hball
    op_sol := hop
    rank := 2
    functional := ev
    window := 1
    functional_eq_zero := fun ξ hξ => (hev0 ξ).2 ?_
    exists_equiv := ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hb.1)
      (LinearMap.range_eq_top.2 hb.2), fun _ => rfl⟩ }, ha, hrep, hsmall, hev0⟩
  have h0 : ‖CR.rep ξ centre‖ ≤ 0 :=
    GLUB.norm_rep_le_of_ae ξ (O := {q | |q.2| < 1}) (isOpen_lt continuous_snd.abs continuous_const)
      (hξ.mono fun q hq hq' => by rw [hq (le_of_lt hq')]; simp) centre
      centre_mem_strip (by simp [centre])
  rw [norm_le_zero_iff.1 h0, map_zero]

end SeidelSmith.PointCondition
