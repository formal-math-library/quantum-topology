/-
Functions with moved critical values on the curves of a chart.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Atlas
import Canon.Lemmas.GromovWitten.LocalDegree.MovedValues

/-!
# Moved critical values in a chart

A simple cover of the sphere by the curve at the centre of a chart, if this curve is smooth, belongs
to a family of simple covers by curves of the chart with free critical values.  The parameter in the
chart depends holomorphically on the critical values, and the functions are continuous at the test
points.

## Main results

* `GromovWitten.CurveChart.exists_moved`.
-/

open Set Filter Topology StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten

variable {g n d k : ℕ} {c : OrbifoldChart d (StableNodalCurve.Moduli g n)}

/-- **Moved critical values in a chart.** -/
theorem CurveChart.exists_moved (K : CurveChart c) (hg : 2 < 2 * g + n) (hk : 0 < k)
    {a₀ : Fin K.discs.paramDim → ℂ} (ha₀ : a₀ = 0)
    (hC : (K.discs.curveFamily K.normalises a₀).nodes = 0) {μ : Fin n → ℕ}
    {f : (K.discs.curveFamily K.normalises a₀).carrier → ℂ}
    {x : Fin k → (K.discs.curveFamily K.normalises a₀).carrier}
    (h : IsSimpleCover (K.discs.curveFamily K.normalises a₀).mark μ f x) :
    ∃ (ε : ℂ) (ψ : (Fin k → ℂ) → Fin d → ℂ)
      (Φ : ∀ b, (K.discs.curveFamily K.normalises (K.param (ψ b))).carrier → ℂ),
      ε ≠ 0 ∧ ψ 0 = 0 ∧
      (∀ᶠ b in 𝓝 0, DifferentiableAt ℂ ψ b ∧ ψ b ∈ c.source ∧
        (K.discs.curveFamily K.normalises (K.param (ψ b))).nodes = 0 ∧ ∃ x' : Fin k → _,
        IsSimpleCover (K.discs.curveFamily K.normalises (K.param (ψ b))).mark μ (Φ b) x' ∧
          ∀ j, Φ b (x' j) = f (x j) + ε * b j) ∧
      ∀ y ∈ K.discs.testSet (3 / 2), Tendsto (fun q : (Fin k → ℂ) × K.centre.carrier =>
          Φ q.1 (K.discs.corePoint (K.discs.familyParam (K.param (ψ q.1)))
            (K.discs.norm_familyParam_lt _) q.2)) (𝓝 (0, y))
        (𝓝 (f (K.discs.corePoint (K.discs.familyParam a₀) (K.discs.norm_familyParam_lt _) y))) := by
  subst ha₀
  obtain ⟨ε, B, G, x', e₀, hε, he₀, hG, hGc, hB⟩ := h.exists_family hC hg hk
  obtain ⟨ψ, i, hψ0, hψ, hi⟩ := K.exists_lift B e₀ he₀
  refine ⟨ε, ψ, fun b y => G (i b y), hε, hψ0, ?_, fun y hy => ?_⟩
  · filter_upwards [hψ] with b ⟨h₁, h₂, hb, e, he, hei⟩
    have hcomp : ∀ y, G (i b ((biholSymm e).toEquiv y)) = G (B.incl ⟨b, hb⟩ y) := fun y => by
      rw [hei]
      exact congrArg (fun z => G (B.incl ⟨b, hb⟩ z)) (e.toEquiv.apply_symm_apply y)
    have hnodes : (K.discs.curveFamily K.normalises (K.param (ψ b))).nodes = 0 := by
      obtain ⟨σ, -⟩ := he.exists_equiv
      rw [← B.nodes_eq ⟨b, hb⟩]
      exact Fin.equiv_iff_eq.1 ⟨σ⟩
    refine ⟨h₁, h₂, hnodes, fun j => (biholSymm e).toEquiv (x' ⟨b, hb⟩ j),
      IsSimpleCover.of_comp (biholSymm e) (m := (B.curve ⟨b, hb⟩).mark) ?_ he.symm.2,
      fun j => (hcomp _).trans ((hB ⟨b, hb⟩).2 j)⟩
    convert (hB ⟨b, hb⟩).1 using 1
    exact funext hcomp
  · have hmark : ∀ j, (K.discs.curveFamily K.normalises 0).mark j ≠
        K.discs.corePoint (K.discs.familyParam 0) (K.discs.norm_familyParam_lt 0) y := fun j hj =>
      corePoint_notMem_special K.discs K.normalises 0 hy (Or.inr ⟨j, hj⟩)
    exact ((hGc _ hmark).tendsto.comp (hi y hy)).mono_right (congrArg 𝓝 (hG _)).le

end GromovWitten
