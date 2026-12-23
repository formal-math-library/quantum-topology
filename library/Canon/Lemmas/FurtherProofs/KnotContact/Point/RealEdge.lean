/-
Holomorphic functions on the half plane that are real on its edge without finitely many points.
-/
import Canon.KnotContact.PuncturedDisc
import Canon.Lemmas.Analysis.Complex.HalfPlaneReflection
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Functions on the half plane that are real on its edge

If such a function has a bounded imaginary part, then it is constant, even if finitely many points
of the edge are left out: its reflection has removable singularities there.

## Main results

* `KnotContact.exists_eq_of_bounded`: bounded holomorphic functions off a finite set.
* `KnotContact.exists_eq_ofReal_of_puncturedHalf`: functions that are real on the edge.
-/

open Set Filter Topology
open scoped ComplexConjugate

namespace KnotContact

/-- A bounded function that is holomorphic off a finite set is constant there. -/
theorem exists_eq_of_bounded (Z : Finset ℂ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Z : Set ℂ)ᶜ)
    {C : ℝ} (hC : ∀ z ∉ Z, ‖f z‖ ≤ C) : ∃ c, ∀ z ∉ Z, f z = c := by
  induction Z using Finset.induction_on generalizing f C with
  | empty =>
    have hf' : Differentiable ℂ f := by simpa [differentiableOn_univ] using hf
    exact ⟨f 0, fun z _ => hf'.apply_eq_apply_of_bounded
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := C)).subset (by
        rintro _ ⟨z, rfl⟩
        simpa using hC z (Finset.notMem_empty z))) z 0⟩
  | insert x Z hx ih =>
    have hs : (Z : Set ℂ)ᶜ ∈ 𝓝 x := Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hx
    have he : ((insert x Z : Finset ℂ) : Set ℂ)ᶜ = (Z : Set ℂ)ᶜ \ {x} := by
      ext z
      simp [and_comm]
    rw [he] at hf
    have h1 := Complex.differentiableOn_update_limUnder_of_bddAbove hs hf ⟨C, by
      rintro _ ⟨z, hz, rfl⟩
      exact hC z (by simpa [and_comm] using hz)⟩
    set g := Function.update f x (limUnder (𝓝[≠] x) f)
    have h2 {z : ℂ} (hz : z ≠ x) : g z = f z := Function.update_of_ne hz _ _
    obtain ⟨c, hc⟩ := ih h1 (C := max C ‖g x‖) fun z hz => by
      rcases eq_or_ne z x with rfl | hzx
      · exact le_max_right _ _
      · rw [h2 hzx]
        exact (hC z (by simp [hzx, hz])).trans (le_max_left _ _)
    exact ⟨c, fun z hz => by
      rw [Finset.mem_insert, not_or] at hz
      rw [← h2 hz.1, hc z hz.2]⟩

/-- **Functions that are real on the edge.**  If a function on the half plane without finitely many
real points is holomorphic, real on the edge and of bounded imaginary part, then it is constant. -/
theorem exists_eq_ofReal_of_puncturedHalf {n : ℕ} {x : Fin n → ℝ} {F : ℂ → ℂ}
    (hd : DifferentiableOn ℂ F {z | 0 < z.im}) (hc : ContinuousOn F (puncturedHalf x))
    (h0 : ∀ t : ℝ, (∀ i, t ≠ x i) → (F t).im = 0) {C : ℝ}
    (hC : ∀ z ∈ puncturedHalf x, |(F z).im| ≤ C) : ∃ c : ℝ, ∀ z ∈ puncturedHalf x, F z = c := by
  classical
  set U : Set ℂ := {z | ∀ i, z ≠ x i}
  have hU : IsOpen U := by
    simpa only [U, ofPred_forall] using isOpen_iInter_of_finite fun i => isOpen_ne
  have hsymm : ∀ z ∈ U, conj z ∈ U := fun z hz i hi => hz i (by
    rw [← Complex.conj_conj z, hi, Complex.conj_ofReal])
  have hsub : {z : ℂ | 0 < z.im} ⊆ puncturedHalf x := fun z hz =>
    ⟨le_of_lt hz, fun i hi => by simp [hi] at hz⟩
  obtain ⟨g, hg, hgF, hgc⟩ := Complex.exists_differentiableOn_eqOn_conj_symm hU hsymm
    (hc.mono fun z hz => ⟨hz.2, hz.1⟩) (hd.mono inter_subset_right) fun z hz hz0 => by
      have h1 : z = (z.re : ℂ) := Complex.ext rfl hz0
      rw [h1]
      exact h0 _ fun i hi => hz i (h1.trans (congrArg _ hi))
  have hg1 {z : ℂ} (hz : z ∈ U) (hz' : 0 ≤ z.im) : |(g z).im| ≤ C := by
    rw [hgF ⟨hz, hz'⟩]
    exact hC z ⟨hz', hz⟩
  have hg2 {z : ℂ} (hz : z ∈ U) : |(g z).im| ≤ C := by
    rcases le_total 0 z.im with h | h
    · exact hg1 hz h
    · have := hg1 (hsymm z hz) (by simpa using h)
      rwa [hgc z hz, Complex.conj_im, abs_neg] at this
  have hZ {z : ℂ} : z ∉ Finset.univ.image (fun i => (x i : ℂ)) ↔ z ∈ U := by
    simp [U, eq_comm]
  obtain ⟨c, hc'⟩ := exists_eq_of_bounded (Finset.univ.image fun i => (x i : ℂ))
    (f := fun z => Complex.exp (Complex.I * g z)) (C := Real.exp C)
    ((hg.const_mul _).cexp.mono fun z hz => hZ.1 hz) fun z hz => by
      rw [Complex.norm_exp, Real.exp_le_exp]
      simpa using (neg_le_abs _).trans (hg2 (hZ.1 hz))
  have hH : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h1 : ∀ z ∈ {z : ℂ | 0 < z.im}, F z = F Complex.I := fun z hz => by
    refine hH.is_const_of_deriv_eq_zero (convex_halfSpace_im_gt 0).isPreconnected hd
      (fun z hz => ?_) hz (by simp)
    have h2 := ((hd.differentiableAt (hH.mem_nhds hz)).hasDerivAt.const_mul Complex.I).cexp
    have h3 : (fun z => Complex.exp (Complex.I * F z)) =ᶠ[𝓝 z] fun _ => c := by
      filter_upwards [hH.mem_nhds hz] with y hy
      rw [← hgF ⟨(hsub hy).2, (hsub hy).1⟩]
      exact hc' y (hZ.2 (hsub hy).2)
    have h4 := h2.unique ((hasDerivAt_const z c).congr_of_eventuallyEq h3)
    simpa [Complex.exp_ne_zero] using h4
  have h2 : EqOn F (fun _ => F Complex.I) (puncturedHalf x) :=
    EqOn.of_subset_closure h1 hc continuousOn_const hsub fun z hz => by
      rw [Complex.closure_setOfPred_lt_im]
      exact hz.1
  obtain ⟨t, ht⟩ := (finite_range x).exists_notMem
  have ht' : ∀ i, t ≠ x i := fun i hi => ht ⟨i, hi.symm⟩
  have h3 := h0 t ht'
  rw [h2 ⟨by simp, fun i hi => ht' i (Complex.ofReal_injective hi)⟩] at h3
  exact ⟨(F Complex.I).re, fun z hz => (h2 hz).trans (Complex.ext rfl h3)⟩

end KnotContact
