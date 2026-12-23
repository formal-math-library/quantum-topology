/-
An angular coordinate about a knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Fields
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The angle about a knot

The parameter of a knot, as an angle, extends to a neighbourhood of the knot.  So periodic functions
of the parameter extend to space, by one formula for all of them.

## Main result

* `KnotContact.exists_knotAngle`: the angle, with a cut-off function.
-/

open Set Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space}

/-- **The parameter of a knot as an angle** extends to space: where the cut-off function `χ` does
not vanish, `θ` is up to periods a smooth function. -/
theorem exists_knotAngle (hp : ∀ s, K 0 s ≠ p) : ∃ χ θ : Space → ℝ, ContDiff ℝ ∞ χ ∧
    HasCompactSupport χ ∧ p ∉ tsupport χ ∧ (∀ s, χ (K 0 s) = 1 ∧ (θ (K 0 s) : Real.Angle) = s) ∧
    ∀ q, ∃ U, IsOpen U ∧ q ∈ U ∧ ∃ σ : Space → ℝ, ContDiffOn ℝ ∞ σ U ∧
      ∀ x ∈ U, χ x = 0 ∨ (θ x : Real.Angle) = σ x := by
  obtain ⟨F, hF, -, hFK, -⟩ := exists_field hp
    (f := fun s => WithLp.toLp 2 ![Real.cos s, Real.sin s, 0]) ((PiLp.contDiff_toLp).comp
      (contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop)) fun s t h => by
    obtain ⟨k, hk⟩ := (K.injective h).2
    have h1 : s = t + k * (2 * Real.pi) := by linarith
    simp [h1, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  set Θ : Space → ℂ := fun q => Complex.equivRealProdCLM.symm (F q 0, F q 1)
  have hi (i : Fin 3) : ContDiff ℝ ∞ fun q => F q i :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hF
  have hΘ : ContDiff ℝ ∞ Θ := Complex.equivRealProdCLM.symm.contDiff.comp ((hi 0).prodMk (hi 1))
  have hΘK (s : ℝ) : Θ (K 0 s) = Complex.cos s + Complex.sin s * Complex.I := by
    simp [Θ, hFK, Complex.equivRealProdCLM_symm_apply]
  have hc : IsCompact (range (K 0)) :=
    (K.periodic 0).compact_of_continuous (by positivity) (K.contDiff 0).continuous
  obtain ⟨L, hL, hL1, hL2⟩ := exists_compact_between hc
    ((isOpen_ne_fun hΘ.continuous continuous_const).inter isOpen_compl_singleton)
    (U := {q | Θ q ≠ 0} ∩ {p}ᶜ) (by
      rintro _ ⟨s, rfl⟩
      exact ⟨by simp [hΘK, ← Complex.exp_mul_I], hp s⟩)
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, Space) (n := ⊤)
    isOpen_interior.isClosed_compl hc.isClosed (disjoint_compl_left_iff_subset.2 hL1)
  have h2 : tsupport χ ⊆ L := closure_minimal (fun q hq => by_contra fun h => hq
    (h0 fun h' => h (interior_subset h'))) hL.isClosed
  refine ⟨χ, fun q => (Θ q).arg, χ.contMDiff.contDiff, hL.of_isClosed_subset isClosed_closure h2,
    fun h => (hL2 (h2 h)).2 rfl, fun s => ⟨h1 ⟨s, rfl⟩, ?_⟩, fun q => ?_⟩
  · show ((Θ (K 0 s)).arg : Real.Angle) = s
    rw [hΘK, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    exact Complex.arg_cos_add_sin_mul_I_coe_angle s
  · by_cases hq : Θ q = 0
    · exact ⟨Lᶜ, hL.isClosed.isOpen_compl, fun h => (hL2 h).1 hq, 0, contDiffOn_const, fun x hx =>
        .inl (h0 fun h => hx (interior_subset h))⟩
    · have hd : ContDiff ℝ ∞ fun x => Θ x / Θ q := hΘ.div_const _
      refine ⟨{x | Θ x / Θ q ∈ Complex.slitPlane},
        Complex.isOpen_slitPlane.preimage hd.continuous, by simp [div_self hq],
        fun x => (Complex.log (Θ x / Θ q)).im + (Θ q).arg, fun x hx => ?_, fun x hx => .inr ?_⟩
      · have h2 : ContDiffAt ℝ ∞ Complex.log (Θ x / Θ q) :=
          (Complex.contDiffAt_log hx).restrict_scalars ℝ
        exact ((Complex.imCLM.contDiff.contDiffAt.comp x (h2.comp x hd.contDiffAt)).add
          contDiffAt_const).contDiffWithinAt
      · rw [Real.Angle.coe_add, Complex.log_im, ← Complex.arg_mul_coe_angle
          (Complex.slitPlane_ne_zero hx) hq, div_mul_cancel₀ _ hq]

end KnotContact

end
