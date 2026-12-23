/-
Arcs of an embedded circle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue

/-!
# Arcs of an embedded circle

An injective path on an embedded circle between two points of a short arc stays in that arc once
it misses a point outside it.  A function along a circle with one zero does not change sign.

## Main results

* `FloerTheory.Slide.subset_shortArc_of_notMem`: the path stays in the arc.
* `FloerTheory.Slide.mul_pos_of_unique_zero`: no change of sign.
-/

open Set Function Filter Topology
open scoped Real

noncomputable section

namespace FloerTheory.Slide

variable {S : Type*} [TopologicalSpace S] [T2Space S] {e : Circle → S}

/-- **The path stays in the short arc.** -/
theorem subset_shortArc_of_notMem (he : Continuous e) (hinj : Injective e) {σ : ℝ → S}
    (hσ : ContinuousOn σ (Icc 0 1)) (hσi : InjOn σ (Icc 0 1))
    (hσe : MapsTo σ (Icc 0 1) (range e)) {θ ε : ℝ}
    (h₀ : σ 0 ∈ (fun s => e (Circle.exp s)) '' Ioo (θ - ε) (θ + ε))
    (h₁ : σ 1 ∈ (fun s => e (Circle.exp s)) '' Ioo (θ - ε) (θ + ε)) {x₀ : Circle}
    (hx : x₀ ∉ Circle.exp '' Ioo (θ - ε) (θ + ε)) (hxσ : e x₀ ∉ σ '' Icc 0 1) :
    σ '' Icc 0 1 ⊆ (fun s => e (Circle.exp s)) '' Ioo (θ - ε) (θ + ε) := by
  have : Nonempty Circle := ⟨x₀⟩
  obtain ⟨t₀, rfl⟩ := Circle.exp_surjective x₀
  set s₀ := toIcoMod Real.two_pi_pos (θ + ε - 2 * π) t₀ with hs₀
  have hexp : Circle.exp s₀ = Circle.exp t₀ := by
    rw [hs₀, toIcoMod, zsmul_eq_mul]
    exact Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos (θ + ε - 2 * π) t₀, by push_cast; ring⟩
  have hs : s₀ ∈ Ico (θ + ε - 2 * π) (θ + ε - 2 * π + 2 * π) := toIcoMod_mem_Ico _ _ _
  have hsε : s₀ ≤ θ - ε := by
    by_contra! h
    exact hx ⟨s₀, ⟨h, by linarith [hs.2]⟩, hexp⟩
  -- the angle of a point of the circle other than the missed one
  set ang : Circle → ℝ := fun u =>
    s₀ + π + Complex.arg ((u * Circle.exp (-(s₀ + π)) : Circle) : ℂ) with hang
  have hangexp : ∀ u, Circle.exp (ang u) = u := fun u => by
    rw [hang]
    simp only [Circle.exp_add, Circle.exp_arg]
    rw [← Circle.exp_add, mul_comm, mul_assoc, ← Circle.exp_add]
    simp
  have hne : ∀ u, u ≠ Circle.exp s₀ →
      Complex.arg ((u * Circle.exp (-(s₀ + π)) : Circle) : ℂ) ≠ π := fun u hu h => hu <| by
    rw [← hangexp u, hang]
    exact Circle.exp_eq_exp.2 ⟨1, by simp only [h]; push_cast; ring⟩
  have hangI : ∀ u, u ≠ Circle.exp s₀ → ang u ∈ Ioo s₀ (s₀ + 2 * π) := fun u hu => by
    set w : ℂ := ((u * Circle.exp (-(s₀ + π)) : Circle) : ℂ) with hw
    have h1 := Complex.neg_pi_lt_arg w
    have h2 := (Complex.arg_le_pi w).lt_of_ne (hne u hu)
    simp only [hang, ← hw]
    constructor <;> linarith
  have hangc : ∀ u, u ≠ Circle.exp s₀ → ContinuousAt ang u := fun u hu =>
    continuousAt_const.add (ContinuousAt.comp
      (f := fun u : Circle => ((u * Circle.exp (-(s₀ + π)) : Circle) : ℂ))
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2 ⟨hne u hu, Circle.coe_ne_zero _⟩))
      (by fun_prop))
  have hangeq : ∀ s ∈ Ioo (θ - ε) (θ + ε), ang (Circle.exp s) = s := fun s hs' => by
    have hI := hangI (Circle.exp s) fun h => hx ⟨s, hs', h.trans hexp⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hangexp (Circle.exp s))
    obtain rfl : m = 0 := by
      have h1 : (m : ℝ) < 1 := by nlinarith [hI.2, hs'.1, Real.pi_pos]
      have h2 : (-1 : ℝ) < m := by nlinarith [hI.1, hs.1, hs'.2, Real.pi_pos]
      have : m < 1 ∧ -1 < m := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      omega
    simpa using hm
  -- the lift of the path
  set u : ℝ → Circle := fun t => invFun e (σ t)
  have hu : ∀ t ∈ Icc (0 : ℝ) 1, e (u t) = σ t := fun t ht => invFun_eq (hσe ht)
  have huc : ContinuousOn u (Icc 0 1) := by
    rw [(he.isClosedEmbedding hinj).isInducing.continuousOn_iff]
    exact hσ.congr hu
  have hu₀ : ∀ t ∈ Icc (0 : ℝ) 1, u t ≠ Circle.exp s₀ := fun t ht h =>
    hxσ ⟨t, ht, by rw [← hu t ht, h, hexp]⟩
  have hf : ContinuousOn (ang ∘ u) (Icc 0 1) := fun t ht =>
    (hangc _ (hu₀ t ht)).comp_continuousWithinAt (huc t ht)
  have hfi : InjOn (ang ∘ u) (Icc 0 1) := fun t ht t' ht' h => hσi ht ht' (by
    rw [← hu t ht, ← hu t' ht', ← hangexp (u t), show ang (u t) = ang (u t') from h, hangexp])
  have hend : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ (fun s => e (Circle.exp s)) '' Ioo (θ - ε) (θ + ε) →
      ang (u t) ∈ Ioo (θ - ε) (θ + ε) := by
    rintro t ht ⟨s, hs', h⟩
    rwa [show u t = Circle.exp s from hinj ((hu t ht).trans h.symm), hangeq s hs']
  have a₀ := hend 0 (left_mem_Icc.2 zero_le_one) h₀
  have a₁ := hend 1 (right_mem_Icc.2 zero_le_one) h₁
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨ang (u t), ?_, by simp only [hangexp]; exact hu t ht⟩
  rcases hf.strictMonoOn_of_injOn_Icc' zero_le_one hfi with h | h
  · exact ⟨a₀.1.trans_le (h.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1),
      (h.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2).trans_lt a₁.2⟩
  · exact ⟨a₁.1.trans_le (h.antitoneOn ht (right_mem_Icc.2 zero_le_one) ht.2),
      (h.antitoneOn (left_mem_Icc.2 zero_le_one) ht ht.1).trans_lt a₀.2⟩

/-- **One zero on a circle is no change of sign.** -/
theorem mul_pos_of_unique_zero {F : Circle → ℝ} (hF : Continuous F) {u₀ u v : Circle}
    (hz : ∀ w, F w = 0 → w = u₀) (hu : u ≠ u₀) (hv : v ≠ u₀) : 0 < F u * F v := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u₀
  set f : ℝ → ℝ := fun t => F (Circle.exp t)
  have hf : Continuous f := hF.comp Circle.exp.continuous
  have hne : ∀ t ∈ Ioo θ (θ + 2 * π), f t ≠ 0 := fun t ht h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hz _ h)
    have h1 : (m : ℝ) < 1 := by nlinarith [ht.2, Real.pi_pos]
    have h2 : (0 : ℝ) < m := by nlinarith [ht.1, Real.pi_pos]
    have : m < 1 ∧ 0 < m := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    omega
  have hlift : ∀ w, w ≠ Circle.exp θ → ∃ t ∈ Ioo θ (θ + 2 * π), Circle.exp t = w := by
    intro w hw
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    set t' := toIcoMod Real.two_pi_pos θ t with ht'
    have he : Circle.exp t' = Circle.exp t := by
      rw [ht', toIcoMod, zsmul_eq_mul]
      exact Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos θ t, by push_cast; ring⟩
    have hI : t' ∈ Ico θ (θ + 2 * π) := toIcoMod_mem_Ico _ _ _
    exact ⟨t', ⟨hI.1.lt_of_ne fun h => hw (by rw [← he, h]), hI.2⟩, he⟩
  obtain ⟨s, hs, rfl⟩ := hlift u hu
  obtain ⟨t, ht, rfl⟩ := hlift v hv
  by_contra! h
  obtain ⟨r, hr, hr0⟩ : (0 : ℝ) ∈ f '' uIcc s t := by
    refine intermediate_value_uIcc hf.continuousOn ?_
    rcases mul_nonpos_iff.1 h with ⟨a, b⟩ | ⟨a, b⟩
    · exact mem_uIcc.2 (Or.inr ⟨b, a⟩)
    · exact mem_uIcc.2 (Or.inl ⟨a, b⟩)
  exact hne r (ordConnected_Ioo.uIcc_subset hs ht hr) hr0

end FloerTheory.Slide

end
