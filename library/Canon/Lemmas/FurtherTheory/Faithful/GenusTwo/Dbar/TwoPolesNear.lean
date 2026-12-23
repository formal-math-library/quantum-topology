/-
Automorphic functions with two poles, one of them near the zero.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.DifferenceQuotient
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.TwoPoles

/-!
# Automorphic functions with two poles near their zero

The automorphic function with poles at `w` and `q` that vanishes at `p` does not exist for `w = p`.
If `w` approaches `p`, then its constant term at `w` becomes infinite, but only by a multiple of the
unit.

## Main result

* `FurtherTheory.Faithful.IsTwistFamily.exists_isTwoPoleForm_left`
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge
open scoped ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℂ A] [FiniteDimensional ℂ A] {R : Set E} {x₀ : E}
  {ι : E → Γ →* SL(2, ℝ)} {m : Γ → E → ℂ → ℂ} {j : Γ → E → ℂ → A} {p q : ℂ}

/-- **The automorphic functions with two poles near their zero**: the constant term at the pole `w`
without the multiple `(w - p)⁻¹` of the unit is smooth. -/
theorem IsTwistFamily.exists_isTwoPoleForm_left (h : IsTwistFamily R x₀ ι m j p q) :
    ∃ (U : E × ℂ → ℂ → A) (c F : E × ℂ → A), IsSmoothWithin F (R ×ˢ univ) (x₀, p) ∧
      ∀ᶠ y in 𝓝[R ×ˢ univ] (x₀, p),
        (IsTwoPoleForm (ι y.1) (fun γ => j γ y.1) q (c y) y.2 (U y) ∧ U y p = 0) ∧
          (y.2 ≠ p → Tendsto (fun z => U y z - (z - y.2)⁻¹ • (1 : A)) (𝓝[≠] y.2)
            (𝓝 (F y + (y.2 - p)⁻¹ • (1 : A)))) := by
  have := FiniteDimensional.complete ℂ A
  have hf := h.isFactorFamily
  have hp := h.left_mem
  have hq := h.right_mem
  obtain ⟨V, b, h₀, h₁⟩ := h.exists_data
  obtain ⟨M, r, -, hM, hMr⟩ := hf.exists_isPoleForm hp hq h.moebius_ne
    (fun γ => h.eq_one_of_fixed γ q hq) h.eq_zero_of_apply h₀ h₁
  obtain ⟨K, c, -, -, ⟨B, hB, hKB⟩, hK⟩ := hf.exists_isTwoPoleForm hq hp h.moebius_ne
    h.eq_one_of_fixed h.eq_zero_of_apply
  have hMp := hM p hp h.moebius_ne
  have t1 : Tendsto Prod.fst (𝓝[R ×ˢ (univ : Set ℂ)] (x₀, p)) (𝓝[R] x₀) := by
    rw [nhdsWithin_prod_eq]; exact tendsto_fst
  have t2 : Tendsto (fun y : E × ℂ => ((y.1, q), y.2)) (𝓝[R ×ˢ univ] (x₀, p))
      (𝓝[(R ×ˢ univ) ×ˢ univ] ((x₀, q), p)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Continuous.tendsto (by fun_prop) (x₀, p)).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun y hy => ⟨⟨hy.1, mem_univ _⟩, mem_univ _⟩)
  have hU : ∀ᶠ y : E × ℂ in 𝓝[R ×ˢ univ] (x₀, p), y.2 ∈ upperHalfPlaneSet :=
    nhdsWithin_le_nhds (continuousAt_snd.eventually (isOpen_upperHalfPlaneSet.eventually_mem hp))
  have hne := t2.eventually (hf.eventually_forall_moebius_ne hq hp h.moebius_ne)
  have hMd : ∀ᶠ y in 𝓝[R ×ˢ univ] (x₀, p), DifferentiableAt ℂ (M y.1) y.2 := by
    filter_upwards [t1.eventually hMr, hU, hne] with y hy hyU hyq
    exact hy.1.differentiableAt y.2 hyU hyq
  refine ⟨fun y z => K y z - M y.1 z * K y p, fun y => c y - r y.1 * K y p,
    fun y => B (y, y.2) - (M y.1 y.2 * B (y, p) - dslope (M y.1) p y.2), ?_, ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fun y : E × ℂ => B (y, y.2)) (x₀, p) :=
      ContDiffAt.comp (x₀, p) (f := fun y : E × ℂ => (y, y.2)) hB (by fun_prop)
    have h2 : ContDiffAt ℝ ∞ (fun y : E × ℂ => B (y, p)) (x₀, p) :=
      ContDiffAt.comp (x₀, p) (f := fun y : E × ℂ => (y, p)) hB (by fun_prop)
    exact h1.isSmoothWithin.sub ((hMp.mul h2.isSmoothWithin).sub (hMp.dslope hMd))
  · obtain ⟨N, -, -, hN⟩ := hf.exists_isCompact
    have h2 := hKB.and ((((hB.of_le (m := 1) (by simp)).eventually (by simp)).mono fun Y hY =>
      hY.continuousAt).filter_mono nhdsWithin_le_nhds)
    rw [nhdsWithin_prod_eq, nhdsWithin_univ] at h2
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 h2
    have hQ' : ∀ᶠ y : E × ℂ in 𝓝 (x₀, p), ∀ᶠ z in 𝓝 y.2, Q z :=
      Tendsto.eventually (f := Prod.snd) (continuousAt_snd (p := (x₀, p))) hQ.eventually_nhds
    filter_upwards [t1.eventually hMr, hU, hne, hMd, hK, hP, hQ'.filter_mono nhdsWithin_le_nhds,
      t1.eventually hN] with y hy hyU hyq hyd hyK hyP hyQ hyN
    refine ⟨⟨hyK.1.sub_mul hy.1 hyN.1 hq hyU hyq _, by rw [hy.2.1, one_mul, sub_self]⟩,
      fun hyp => ?_⟩
    have hKp : K y p = (p - y.2)⁻¹ • (1 : A) + B (y, p) := by
      rw [← sub_eq_iff_eq_add']
      exact (hPQ hyP hQ.self_of_nhds).1
    have h1 : Tendsto (fun z => B (y, z) - M y.1 z * K y p) (𝓝[≠] y.2)
        (𝓝 (B (y, y.2) - M y.1 y.2 * K y p)) := by
      have h3 : ContinuousAt (fun z => B (y, z)) y.2 :=
        ContinuousAt.comp (x := y.2) (f := fun z : ℂ => (y, z)) (hPQ hyP hyQ.self_of_nhds).2
          (by fun_prop)
      exact (h3.sub (hyd.continuousAt.mul continuousAt_const)).tendsto.mono_left
        nhdsWithin_le_nhds
    have h4 : B (y, y.2) - (M y.1 y.2 * B (y, p) - dslope (M y.1) p y.2) +
        (y.2 - p)⁻¹ • (1 : A) = B (y, y.2) - M y.1 y.2 * K y p := by
      rw [dslope_of_ne _ hyp, slope_def_module, hy.2.1, hKp, mul_add, mul_smul_comm, mul_one,
        ← neg_sub y.2 p, inv_neg, neg_smul, smul_sub]
      abel
    rw [h4]
    refine h1.congr' ?_
    filter_upwards [hyQ.filter_mono nhdsWithin_le_nhds] with z hz
    rw [← (hPQ hyP hz).1]
    exact sub_right_comm _ _ _

end FurtherTheory.Faithful

end
