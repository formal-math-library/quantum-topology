/-
Most tuples of points have phases that no point of a given countable set has.
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Phases of tuples of points

A holomorphic function `Ω` on the upper half-plane has the phase `exp (Ω z - conj (Ω z))` at the
point `z`.  For a family of such functions, not all of them constant, the products of the phases at
the members of a tuple of points are, for most tuples, not the phases at a point of a given
countable set.

## Main result

* `FurtherTheory.Faithful.dense_forall_prod_phase_ne`
-/

open Filter Function Set UpperHalfPlane
open scoped ComplexConjugate Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- The phase of the holomorphic function `f` at `z`. -/
def phaseAt (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (f z - conj (f z))

theorem phaseAt_ne_zero (f : ℂ → ℂ) (z : ℂ) : phaseAt f z ≠ 0 :=
  Complex.exp_ne_zero _

/-- Where its phase is locally constant a holomorphic function has derivative zero. -/
theorem deriv_eq_zero_of_phaseAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (h : ∀ᶠ w in 𝓝 z, phaseAt f w = phaseAt f z) : deriv f z = 0 := by
  have key : ∀ v : ℂ, deriv f z * v = conj (deriv f z * v) := fun v => by
    have h1 : HasDerivAt (fun t : ℝ => f (z + t * v)) (deriv f z * v) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => z + t * v) v 0 := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v).const_add z
      refine HasDerivAt.comp_of_eq (h₂ := f) (𝕜' := ℂ) (0 : ℝ) hf.hasDerivAt h2 (by simp)
    have h3 : HasDerivAt (fun t : ℝ => phaseAt f (z + t * v))
        (phaseAt f (z + (0 : ℝ) * v) * (deriv f z * v - conj (deriv f z * v))) 0 :=
      (h1.sub (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h1)).cexp
    have h4 : HasDerivAt (fun t : ℝ => phaseAt f (z + t * v)) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (phaseAt f z)).congr_of_eventuallyEq ?_
      have h5 : Tendsto (fun t : ℝ => z + t * v) (𝓝 0) (𝓝 z) := by
        have : ContinuousAt (fun t : ℝ => z + t * v) 0 := by fun_prop
        simpa [ContinuousAt] using this
      exact h5.eventually h
    have h6 := h3.unique h4
    exact sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left (phaseAt_ne_zero _ _))
  have h1 := key 1
  have h2 := key Complex.I
  rw [mul_one] at h1
  rw [map_mul, ← h1, Complex.conj_I] at h2
  have h3 : deriv f z * (2 * Complex.I) = 0 := by linear_combination h2
  exact (mul_eq_zero.1 h3).resolve_right (by simp)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {κ : Type*} {Ω : κ → V → ℂ → ℂ}

section Derivative

variable (hd : ∀ i v, ∀ z : ℍ, DifferentiableAt ℂ (Ω i v) z)
  (hl : ∀ i, ∀ z : ℍ, IsLinearMap ℝ fun v => Ω i v z)

include hd hl

/-- The derivatives of a linear family of holomorphic functions vanish if those of a spanning set
do. -/
theorem deriv_eq_zero_of_span {Λ : Set V} (hΛ : Submodule.span ℝ Λ = ⊤) {i : κ} {z : ℍ}
    (h : ∀ v ∈ Λ, deriv (Ω i v) z = 0) (v : V) : deriv (Ω i v) z = 0 := by
  have hH : ∀ᶠ y in 𝓝 (z : ℂ), ∃ y' : ℍ, (y' : ℂ) = y := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.2] with y hy using ⟨⟨y, hy⟩, rfl⟩
  induction (hΛ ▸ Submodule.mem_top : v ∈ Submodule.span ℝ Λ) using Submodule.span_induction with
  | mem v hv => exact h v hv
  | zero =>
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => 0), deriv_const]
    filter_upwards [hH] with _ ⟨y, hy⟩
    rw [← hy]
    exact (hl i y).map_zero
  | add v w _ _ hv hw =>
    rw [Filter.EventuallyEq.deriv_eq (f := Ω i v + Ω i w), deriv_add (hd i v z) (hd i w z), hv, hw,
      add_zero]
    filter_upwards [hH] with _ ⟨y, hy⟩
    rw [← hy]
    exact (hl i y).map_add v w
  | smul c v _ hv =>
    rw [Filter.EventuallyEq.deriv_eq (f := c • Ω i v), deriv_const_smul c (hd i v z), hv, smul_zero]
    filter_upwards [hH] with _ ⟨y, hy⟩
    rw [← hy]
    exact (hl i y).map_smul c v

end Derivative

variable {Λ : Type*} {b : Λ → V} {phase : ℍ × κ → Λ → ℂ} {c : κ → Λ → ℂ}

/-- The tuples whose phases are not given ones are dense. -/
theorem dense_prod_phase_ne [TopologicalSpace κ] (hd : ∀ i v, ∀ z : ℍ, DifferentiableAt ℂ (Ω i v) z)
    (hl : ∀ i, ∀ z : ℍ, IsLinearMap ℝ fun v => Ω i v z) (hΛ : Submodule.span ℝ (range b) = ⊤)
    (hΩ : ∀ i (z : ℍ), ∃ᶠ w : ℍ in 𝓝 z, ∃ v, deriv (Ω i v) w ≠ 0) (hc : ∀ i s, c i s ≠ 0)
    (hphase : ∀ z i s, phase (z, i) s = phaseAt (Ω i (b s)) z * c i s) (l : ℕ) (ψ : Λ → ℂ) :
    Dense {x : Fin (l + 1) → ℍ × κ | ∃ s, ∏ m, phase (x m) s ≠ ψ s} := by
  refine fun x => mem_closure_iff_frequently.2 fun h => ?_
  have h1 : ContinuousAt (fun w : ℍ => update x 0 (w, (x 0).2)) (x 0).1 := by
    fun_prop
  have h2 : ∀ᶠ w in 𝓝 (x 0).1, ∀ s, ∏ m, phase (update x 0 (w, (x 0).2) m) s = ψ s := by
    have h3 : update x 0 ((x 0).1, (x 0).2) = x := update_eq_self 0 x
    have h4 := h1.eventually (h3.symm ▸ h)
    filter_upwards [h4] with w hw s
    by_contra hne
    exact hw ⟨s, hne⟩
  obtain ⟨w, ⟨v, hv⟩, hw⟩ := ((hΩ (x 0).2 (x 0).1).and_eventually h2.eventually_nhds).exists
  refine hv (deriv_eq_zero_of_span hd hl hΛ ?_ v)
  rintro _ ⟨s, rfl⟩
  refine deriv_eq_zero_of_phaseAt (hd _ _ _) ?_
  have h4 : ∀ᶠ w' : ℍ in 𝓝 w,
      phaseAt (Ω (x 0).2 (b s)) w' = phaseAt (Ω (x 0).2 (b s)) w := by
    filter_upwards [hw] with w' hw'
    have h5 := (hw' s).trans (hw.self_of_nhds s).symm
    simp only [Fin.prod_univ_succ, update_self, update_of_ne (Fin.succ_ne_zero _), hphase] at h5
    exact mul_right_cancel₀ (hc (x 0).2 s)
      (mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun m _ =>
        mul_ne_zero (phaseAt_ne_zero _ _) (hc _ _)) h5)
  exact isOpenEmbedding_coe.map_nhds_eq w ▸ h4

/-- **Most tuples have no phase of a countable set.**  Here the `Ω i v` are holomorphic functions on
the upper half-plane, linear in `v`, and the `b s` span the space of the `v`. -/
theorem dense_forall_prod_phase_ne [TopologicalSpace κ] [Countable κ] [DiscreteTopology κ]
    (hd : ∀ i v, ∀ z : ℍ, DifferentiableAt ℂ (Ω i v) z)
    (hl : ∀ i, ∀ z : ℍ, IsLinearMap ℝ fun v => Ω i v z) (hΛ : Submodule.span ℝ (range b) = ⊤)
    (hΩ : ∀ i (z : ℍ), ∃ᶠ w : ℍ in 𝓝 z, ∃ v, deriv (Ω i v) w ≠ 0) (hc : ∀ i s, c i s ≠ 0)
    (hphase : ∀ z i s, phase (z, i) s = phaseAt (Ω i (b s)) z * c i s) {B : Set ℍ}
    (hB : B.Countable) (l : ℕ) :
    Dense {x : Fin (l + 1) → ℍ × κ | ∀ y ∈ B, ∀ i, ∃ s, ∏ m, phase (x m) s ≠ phase (y, i) s} := by
  have hcont : ∀ s, Continuous fun q => phase q s := fun s => by
    refine continuous_prod_of_discrete_right.2 fun i => ?_
    simp only [hphase]
    refine (continuous_iff_continuousAt.2 fun z => ?_).mul_const _
    have h1 : ContinuousAt (fun z : ℍ => Ω i (b s) z) z :=
      (hd i (b s) z).continuousAt.comp continuous_coe.continuousAt
    exact (h1.sub (Complex.continuous_conj.continuousAt.comp h1)).cexp
  have h := dense_biInter_of_isOpen (S := B ×ˢ (univ : Set κ))
    (f := fun q => {x : Fin (l + 1) → ℍ × κ | ∃ s, ∏ m, phase (x m) s ≠ phase q s})
    (fun q _ => ?_) (hB.prod countable_univ) fun q _ =>
      dense_prod_phase_ne hd hl hΛ hΩ hc hphase l _
  · exact h.mono fun x hx y hy i => mem_iInter₂.1 hx (y, i) ⟨hy, trivial⟩
  · simp only [ofPred_exists]
    exact isOpen_iUnion fun s => isOpen_ne_fun
      (continuous_finsetProd _ fun m _ => (hcont s).comp (continuous_apply m)) continuous_const

end FurtherTheory.Faithful
