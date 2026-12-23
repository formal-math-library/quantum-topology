/-
The sign of an isolated disc with a condition on its centre.
-/
import Canon.Lemmas.FloerApplications.Signs.PointReading
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Charts
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.CrossedSections
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.MemberCharts

/-!
# Isolated discs with a condition

A disc of index two at which the condition on the centre is cut out transversally is isolated, and
it counts with the sign one or minus one.

## Main results

* `SeidelSmith.PointCondition.IsRegularAt.dotSign_eq_one_or`
-/

open EmbeddedKahler FloerAnalysis FloerAnalysis.Orientation HeegaardFloer Metric Set
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace SeidelSmith.PointCondition

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {h : PointCondition d X} {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y} {u : C(closedBall (0 : ℂ) 1, X)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [T2Space X]

/-- **An isolated disc** with a condition on its centre counts with the sign one or minus one. -/
theorem IsRegularAt.dotSign_eq_one_or (hr : h.IsRegularAt p Tα Tβ J (x : X) y u) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (o : CoherentOrientation 𝒥 Tα Tβ) (hm : J ∈ 𝒥)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) (hc : IsCutOutWithIndex J φ u 2) :
    h.dotSign o J φ u = 1 ∨ h.dotSign o J φ u = -1 := by
  have : CompleteSpace (TR.StripSections d p) := completeSpace_stripBoundarySpace hp hp' _ _
  obtain ⟨-, hw, rfl, hh⟩ := hu
  have hD : IsDiscBetween Tα Tβ J (x : X) y u := ⟨x.2, y.2, hw, hh⟩
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ⟩ := hT.exists_sectionChart hJ p x.2 y.2 hw hh
  obtain ⟨hr', hlin⟩ := hT.linearisation_eq hJ hp hp' hD hΦ hξ
  obtain ⟨-, hl'⟩ := hT.isLinearization_section hJ hp hp' hD hΦ hξ
  obtain ⟨-, hn⟩ := (hT.isCutOutWithIndex_iff hJ hI hp hp' hD hΦ hξ 2).1 hc
  obtain ⟨hR, hF⟩ := hT.realises_isFredholm hJ hI hp hp' hr' x.2 y.2
  have key := hr Φ Ψ V W ρ R hΦ ξ hξ
  set r := Transverse.chartRep Φ J (CR.rep ξ)
  set L : (Fin d → ℂ) →L[ℝ] ℂ := (h.form (r.map centre)).comp (r.frame centre)
  let f : TR.StripSections d p →ₗ[ℝ] ℂ :=
    L.toLinearMap ∘ₗ LinearMap.proj (φ := fun _ => Fin d → ℂ) centre ∘ₗ CR.rep
  have hbij : Function.Bijective fun v : TR.StripSections d p =>
      (TR.linOperator (lead r J) r.potential v, L (CR.rep v centre)) := by
    have h1 : Function.Surjective ((TR.linearisation Φ J ξ).toLinearMap.prod f) := by
      rw [hξ.2 centre centre_mem_strip] at key
      exact key
    have : FiniteDimensional ℝ (TR.linearisation Φ J ξ).toLinearMap.ker :=
      Module.finite_of_finrank_pos (hn.symm ▸ two_pos)
    obtain ⟨h2, h3⟩ := finrank_ker_prod_add_two _ f h1
    rw [← hlin]
    have h4 := h3.trans hn
    have h5 : Function.Injective ((TR.linearisation Φ J ξ).toLinearMap.prod f) :=
      LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by omega))
    exact ⟨h5, h1⟩
  let ℓ : Fin 2 → TR.StripSections d p →L[ℝ] ℝ :=
    ![evalForm hp hp' ⟨centre, centre_mem_strip⟩ (Complex.reCLM.comp L),
      evalForm hp hp' ⟨centre, centre_mem_strip⟩ (Complex.imCLM.comp L)]
  have h2 : Function.Bijective fun v : TR.StripSections d p =>
      (TR.linOperator (lead r J) r.potential v, fun i => ℓ i v) := by
    refine ⟨fun v w hvw => hbij.1 ?_, fun z => ?_⟩
    · obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hvw
      exact Prod.ext h3 (Complex.ext (congrFun h4 0) (congrFun h4 1))
    · obtain ⟨v, hv⟩ := hbij.2 (z.1, ⟨z.2 0, z.2 1⟩)
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hv
      refine ⟨v, Prod.ext h3 (funext fun i => ?_)⟩
      fin_cases i
      exacts [congrArg Complex.re h4, congrArg Complex.im h4]
  have hb : (h.border r centre).IsFraming (r.operator J) (stripSections d) (stripTargets d)
      (stripForms d) := by
    refine ((stripRealisation hp hp').isFraming_iff hR hF (h.border r centre) (fun j => j.elim0)
      (fun i => ?_) ℓ fun i u => ?_).2 ((FarFloer.Signs.bijective_bordered_iff _ _ _).2 ?_)
    · fin_cases i
      exacts [⟨centre, Complex.reCLM.comp L, centre_mem_strip, rfl⟩,
        ⟨centre, Complex.imCLM.comp L, centre_mem_strip, rfl⟩]
    · have h3 : L (u.1 centre) = L (CR.rep (sectionEmb hp' u) centre) := by rw [rep_sectionEmb]
      fin_cases i
      exacts [congrArg Complex.re h3, congrArg Complex.im h3]
    · exact h2
  rw [dotSign_eq_ite (u := u) o hm hJ.1 hr' (fun q hq => (hξ.2 q hq).symm) hl', if_pos hb]
  exact o.sign_eq_one_or _ J r _ hm hr' hb

end SeidelSmith.PointCondition
