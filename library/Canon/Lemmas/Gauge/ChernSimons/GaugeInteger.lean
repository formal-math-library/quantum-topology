/-
The change of the Chern–Simons functional of a flat connection under a gauge transformation.
-/
import Canon.Gauge.ChernSimons
import Canon.Lemmas.Gauge.CheegerChernSimons.CubicIntegralChain
import Canon.Lemmas.Gauge.CheegerChernSimons.PeriodLattice
import Canon.Lemmas.Gauge.ChernSimons.MaurerCartanInteger
import Canon.Lemmas.Gauge.ChernSimons.Pair
import Canon.Lemmas.Gauge.Inclusion
import Canon.Lemmas.Manifold.Integral.SmoothFundamentalCycle

/-!
# Gauge transformations of flat connections on closed three-manifolds

For flat `A` the form `trace (A ∧ dA + (2/3) A³)` is `-1/3` times `trace A³`.  Under a gauge
transformation `g` the latter changes by `trace (g⁻¹ dg)³` and an exact form, and the periods of
`trace (g⁻¹ dg)³` lie in `24 π² ℤ`; so the functional changes by an integer.

## Main results

* `Gauge.exists_int_chernSimons_of_carries`: the functional changes by an integer.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- For a flat connection the functional is `-1/(24 π²)` times the integral of the cubic form. -/
theorem Connection.IsFlat.chernSimons_eq_cubic {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    (o : Manifold.Orientation (𝓡 3) M) {A : Connection (𝓡 3) M G} (hA : A.IsFlat) :
    chernSimons o A = -(1 / (24 * (π : ℂ) ^ 2)) *
      Manifold.integral (𝓡 3) o (A.cubicFormOf (traceCLM n)) := by
  have hf : chernSimons.form A = fun x => (2 / 3 - 1 : ℝ) • A.cubicFormOf (traceCLM n) x :=
    funext fun x => hA.csFormOf_eq (traceCLM n) (2 / 3) x
  rw [chernSimons, hf, Manifold.integral_const_smul, Complex.real_smul]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- **Flat connections related by a gauge transformation.**  Their functionals differ by an
integer, for every group of matrices of determinant one. -/
theorem exists_int_chernSimons_of_carries {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    (hG : G ≤ specialLinearMker n) (o : Manifold.Orientation (𝓡 3) M)
    {A A' : Connection (𝓡 3) M G} (hA : A.IsFlat) (hA' : A'.IsFlat)
    (g : GaugeTransformation (𝓡 3) M G) (hg : g.Carries A A') :
    ∃ d : ℤ, chernSimons o A' = chernSimons o A + d := by
  set B := A.ofLE hG with hB
  set u := g.ofLE hG with hu
  have hBf : B.IsFlat := (Connection.isFlat_ofLE_iff hG A).2 hA
  have h3 : 3 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := finrank_euclideanSpace_fin.symm
  have hcarry : u.Carries B (A'.ofLE hG) := hg
  have hto : A'.toFun = (u.act B).toFun := GaugeTransformation.act_eq_of_carries hcarry
  have hcub : A'.cubicFormOf (traceCLM n) = (u.act B).cubicFormOf (traceCLM n) := by
    funext x
    unfold Connection.cubicFormOf
    rw [hto]
  set η := B.pairForm u.invSL.maurerCartan
  have hη : Manifold.IsSmoothForm (𝓡 3) η := B.isSmoothForm_pairForm _
  have h0 : Manifold.integral (𝓡 3) o (Manifold.extDeriv (𝓡 3) η) = 0 :=
    Manifold.integral_extDeriv_eq_zero o h3 hη
  obtain ⟨k, hk⟩ := exists_int_integral_cubicFormOf_maurerCartan o u
  refine ⟨-k, ?_⟩
  rw [hA.chernSimons_eq_cubic, hA'.chernSimons_eq_cubic, hcub, hBf.cubicFormOf_act u]
  have hsum : Manifold.integral (𝓡 3) o (B.cubicFormOf (traceCLM n) +
      u.maurerCartan.cubicFormOf (traceCLM n) + (3 : ℝ) • Manifold.extDeriv (𝓡 3) η) =
      Manifold.integral (𝓡 3) o (A.cubicFormOf (traceCLM n)) + k * (24 * (π : ℂ) ^ 2) := by
    show Manifold.integral (𝓡 3) o (fun x => (B.cubicFormOf (traceCLM n) +
      u.maurerCartan.cubicFormOf (traceCLM n)) x +
        ((3 : ℝ) • Manifold.extDeriv (𝓡 3) η) x) = _
    rw [Manifold.integral_add_of_continuousInCharts (𝓡 3) o
        (B.isSmoothForm_cubicFormOf.add u.maurerCartan.isSmoothForm_cubicFormOf).continuousInCharts
        (hη.extDeriv.const_smul (c := (3 : ℝ))).continuousInCharts h3,
      show Manifold.integral (𝓡 3) o ((3 : ℝ) • Manifold.extDeriv (𝓡 3) η) = 0 from
        (Manifold.integral_const_smul o 3 _).trans (by rw [h0, smul_zero]), add_zero, ← hk]
    exact Manifold.integral_add_of_continuousInCharts (𝓡 3) o
      B.isSmoothForm_cubicFormOf.continuousInCharts
      u.maurerCartan.isSmoothForm_cubicFormOf.continuousInCharts h3
  rw [hsum]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp
  ring

end Gauge

end
