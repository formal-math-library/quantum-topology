/-
The one-parameter groups of gauge transformations of a surface bundle.
-/
import Canon.Lemmas.ChernSimons.GaugeEquivariant
import Canon.Lemmas.LieGroup.Exponential
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.MomentLift

/-!
# Exponentials of sections of the adjoint bundle

For a compact group every section `ζ` of the adjoint bundle is the velocity at the start of a path
of gauge transformations, `q ↦ q · exp (t ζ(q))`.

## Main results

* `FurtherTheorems.ChernSimonsMomentMap.exists_isGaugePath`.
-/

open Bundle MulOpposite Set Manifold ChernSimons
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.ChernSimonsMomentMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {P : SurfaceBundle I G}

/-- **Exponentials of infinitesimal gauge transformations**: every section `ζ` of the adjoint bundle
is the velocity at the start of the path `q ↦ q · exp (t ζ(q))` of gauge transformations, which
moves every connection along a path. -/
theorem exists_isGaugePath (ζ : infinitesimalGauge P) (A : P.Connection) :
    ∃ (Φ : ℝ → P.Gauge) (γ : ℝ → P.Connection), γ 0 = A ∧ IsGaugePath P ζ Φ γ := by
  obtain ⟨e, hes, he0, -, hed, heh⟩ := LieGroup.exists_oneParameterSubgroups I G
  choose Φ hΦ using fun t => SurfaceBundle.exists_gauge_of_equivariantMap
    (g := fun q => e (t, ζ.1 q)) (hes.comp (contMDiff_const.prodMk_space ζ.2.1)) fun h q => by
      rw [ζ.2.2]
      simpa using (heh h⁻¹ t (ζ.1 q)).symm
  choose γ hγ using fun t => SurfaceBundle.exists_isPullback (Φ t) A
  have h0 : ∀ q, (Φ 0).toDiffeomorph q = q := fun q =>
    ((hΦ 0 q).trans (congrArg (fun g : G => op g • q) (he0 (ζ.1 q)))).trans (one_smul _ q)
  have hγ0 : γ 0 = A := Subtype.ext (Eq.trans (SurfaceBundle.IsPullback.trans (φ := Φ 0)
    (ψ := SurfaceBundle.gaugeRefl P) (χ := SurfaceBundle.gaugeRefl P) (fun q => (h0 q).symm) (hγ 0)
      (SurfaceBundle.IsPullback.refl (γ 0))) (Eq.symm (SurfaceBundle.IsPullback.refl A)))
  refine ⟨Φ, γ, hγ0, ?_, h0, fun q => ?_, fun t => by rw [hγ0]; exact hγ t⟩
  · exact (P.isSmooth.contMDiff_smul.comp (contMDiff_snd.prodMk
      (hes.comp (contMDiff_fst.prodMk_space (ζ.2.1.comp contMDiff_snd))))).congr fun z => hΦ z.1 z.2
  · have hd : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t => e (t, ζ.1 q) :=
      hes.comp (contMDiff_id.prodMk_space contMDiff_const)
    have h := mfderiv_comp_apply_of_eq (g := fun g : G => op g • q) (f := fun t => e (t, ζ.1 q)) 0
      ((P.isSmooth.contMDiff_smul.comp
        (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp)) (he0 (ζ.1 q)) (1 : ℝ)
    rw [show (fun t => (Φ t).toDiffeomorph q) = (fun g : G => op g • q) ∘ fun t => e (t, ζ.1 q) from
      funext fun t => hΦ t q]
    exact h.trans (congrArg (fun v : E => (mfderiv I P.IQ (fun g : G => op g • q) 1 v : P.EQ))
      (hed (ζ.1 q)))

end FurtherTheorems.ChernSimonsMomentMap

end
