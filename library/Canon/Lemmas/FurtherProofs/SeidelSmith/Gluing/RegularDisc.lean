/-
Regular discs of a given index in chart families.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.PairPieces
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Velocity

/-!
# Regular discs of a given index

A disc is regular of index `n` when in every chart family in which it is a section the linearised
equation is onto with kernel of dimension `n`.  Then so is the derivative of any coefficients that
are the equation of a chart family on a ball in which the disc lies well inside.

## Main definitions and results

* `SeidelSmith.IsRegularOfIndex p Tα Tβ J x y u n`: regular discs.
* `SeidelSmith.IsStraightPair.surjective_and_finrank_ker_deriv`: in clamped coefficients.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis FloerAnalysis.GLUA
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- In every chart family in which the disc `u` from `x` to `y` is a section the linearised
equation is onto, with kernel of dimension `n`. -/
def IsRegularOfIndex (p : ℝ≥0∞) [Fact (1 ≤ p)] (Tα Tβ : Set X)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (x y : X) (u : C(closedBall (0 : ℂ) 1, X))
    (n : ℕ) : Prop :=
  ∀ Φ Ψ V W ρ R, IsDiscChart Tα Tβ x y Φ Ψ V W ρ R → ∀ ξ : StripSections d p, IsSectionOf Φ ρ ξ u →
    Function.Surjective (linearisation Φ J ξ) ∧ FiniteDimensional ℝ (linearisation Φ J ξ).ker ∧
      Module.finrank ℝ (linearisation Φ J ξ).ker = n

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : X} {u : C(closedBall (0 : ℂ) 1, X)} {n : ℕ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r K : ℝ}

/-- At a regular disc of index `n` the derivative of the clamped coefficients of any chart family
in which the disc lies well inside is onto with kernel of dimension `n`. -/
theorem IsStraightPair.surjective_and_finrank_ker_deriv (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hreg : IsRegularOfIndex p Tα Tβ J x y u n) (hD : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hW : IsJetSpace (StripSections d p) isTimeInvariant_strip K) (hr : r < ρ)
    (hnear : ∀ q ∈ strip, (q, stripForm u q) ∈ W ∧ ‖Ψ (q, stripForm u q)‖ ≤ r / 2)
    (c : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ))
    (hc : GLUB.IsClampedChart c Φ J R r) (w : StripSections d p) (h : c.InBall hW.jets w)
    (hw : ⇑(hW.jets.val w) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
      fun q => Ψ (q, stripForm u q)) :
    Function.Surjective (c.deriv hW.jets h) ∧ Module.finrank ℝ (c.deriv hW.jets h).ker = n := by
  have hcr := hc.radius_eq
  have hpos : 0 < r := hcr ▸ c.radius_pos
  have hread : EqOn (CR.rep w) (fun q => Ψ (q, stripForm u q))
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
    refine CR.repFun_eqOn w (hD.contMDiffOn_inverse.continuousOn.comp
      (continuousOn_id.prodMk (StripDisc.continuousOn_stripForm u)) fun q hq => (hnear q hq).1) ?_
    filter_upwards [hW.coeFn_jets w, hw] with q hq hq'
    exact hq.1.symm.trans hq'
  have hbound : ∀ q, ‖CR.rep w q‖ ≤ r / 2 := fun q => by
    by_cases hq : q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
    · rw [hread hq]
      exact (hnear q hq).2
    · rw [CR.rep_of_notMem w hq, norm_zero]
      linarith
  have hsec : IsSectionOf Φ ρ w u := ⟨⟨_, by linarith, hbound⟩, fun q hq => by
    rw [hread hq]
    exact (hD.right_inv _ (hnear q hq).1).2.symm⟩
  rw [deriv_eq_linearisation hp hp' (hT.isStripCoeff_const hJ hD (EuclideanSpace ℝ (Fin 0))) hW c
    (hcr ▸ hr) (fun q hq v hv => (hc.eq_chart hD hr q hq v hv).1)
    (fun q hq v hv => (hc.eq_chart hD hr q hq v hv).2) h (hcr.symm ▸ half_lt_self hpos) hbound]
  exact ⟨(hreg _ _ _ _ _ _ hD w hsec).1, (hreg _ _ _ _ _ _ hD w hsec).2.2⟩

end SeidelSmith
