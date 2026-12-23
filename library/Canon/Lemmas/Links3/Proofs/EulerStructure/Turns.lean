import Canon.Lemmas.BraidGroup.LoopDegree
import Canon.Lemmas.EulerStructure.Turns
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Turns of periodic paths and degrees of loops in the punctured plane

The proofs about Euler structures count the turns about the origin of a path `f : ℝ → ℂ` of period
one (`SmoothEulerStructure.HasTurns`). This number is the official degree `BraidGroup.loopDegree` of
the loop `f` on the unit interval.

## Main results

* `hasTurns_iff_loopDegree`: `f` makes `n` turns exactly when it is continuous and periodic and its
  restriction to the unit interval is a loop of degree `n`.
* `loopDegree_eq_iff_hasTurns`: the degree of every loop is the number of turns of its periodic
  extension.
-/

open unitInterval SmoothEulerStructure BraidGroup

namespace Published3.Links.Turns

/-- The restriction to the unit interval of a path that makes `n` turns is a loop of degree `n`. -/
theorem loopDegree_of_hasTurns {f : ℝ → ℂ} {n : ℤ} (h : HasTurns f n) {w : {z : ℂ // z ≠ 0}}
    (γ : Path w w) (hγ : ∀ s : I, (γ s : ℂ) = f s) :
    loopDegree w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd n := by
  obtain ⟨ℓ, hc, hℓ, hp⟩ := h
  refine loopDegree_eq_ofAdd_of_exp_lift γ ⟨fun s => ℓ s, by fun_prop⟩
    (fun s => (hℓ s).trans (hγ s).symm) n ?_
  have := hp 0
  rw [zero_add] at this
  simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, this]
  ring

/-- **Turns are degrees.** A path `f : ℝ → ℂ` makes `n` turns about the origin exactly when it is
continuous of period one and a loop of degree `n` in the punctured plane on the unit interval. -/
theorem hasTurns_iff_loopDegree {f : ℝ → ℂ} {n : ℤ} : HasTurns f n ↔
    Continuous f ∧ (∀ t, f (t + 1) = f t) ∧ ∃ (w : {z : ℂ // z ≠ 0}) (γ : Path w w),
      (∀ s : I, (γ s : ℂ) = f s) ∧
        loopDegree w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
          Multiplicative.ofAdd n := by
  constructor
  · intro h
    obtain ⟨ℓ, hc, hℓ, hp⟩ := id h
    have hf : Continuous f := (Complex.continuous_exp.comp hc).congr hℓ
    have hp' (t : ℝ) : f (t + 1) = f t := by
      rw [← hℓ, hp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hℓ]
    let γ : Path (⟨f 0, h.ne_zero 0⟩ : {z : ℂ // z ≠ 0}) ⟨f 0, h.ne_zero 0⟩ :=
      ⟨⟨fun s => ⟨f s, h.ne_zero s⟩, by fun_prop⟩, by simp, by simpa using hp' 0⟩
    exact ⟨hf, hp', _, γ, fun _ => rfl, loopDegree_of_hasTurns h γ fun _ => rfl⟩
  · rintro ⟨hf, hp, w, γ, hγ, hdeg⟩
    have h0 (t : ℝ) : f t ≠ 0 := by
      have h1 : f (Int.fract t) = f t := by
        rw [Int.fract, ← mul_one (⌊t⌋ : ℝ)]
        exact Function.Periodic.sub_int_mul_eq hp ⌊t⌋
      rw [← h1]
      exact hγ ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ ▸ (γ _).2
    obtain ⟨m, hm⟩ := exists_hasTurns hf h0 hp
    obtain rfl : m = n := Multiplicative.ofAdd.injective
      ((loopDegree_of_hasTurns hm γ hγ).symm.trans hdeg)
    exact hm

/-- **Degrees are turns.** The degree of a loop in the punctured plane is the number of turns of
its extension to a path of period one. -/
theorem loopDegree_eq_iff_hasTurns {w : {z : ℂ // z ≠ 0}} (γ : Path w w) {n : ℤ} :
    loopDegree w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        Multiplicative.ofAdd n ↔
      HasTurns (fun t => γ.extend (Int.fract t)) n := by
  have hγ (s : I) : (γ s : ℂ) = γ.extend (Int.fract s) := by
    rcases eq_or_ne s 1 with rfl | hs
    · simp
    · rw [Int.fract_eq_self.2 ⟨s.2.1, lt_of_le_of_ne s.2.2 fun h => hs (Subtype.ext h)⟩,
        Path.extend_apply _ s.2]
  rw [hasTurns_iff_loopDegree]
  refine ⟨fun h => ⟨?_, fun t => by rw [Int.fract_add_one], w, γ, hγ, h⟩, fun h => ?_⟩
  · exact continuous_subtype_val.comp
      (γ.continuous_extend.continuousOn.comp_fract'' (by simp))
  · exact (loopDegree_of_hasTurns (hasTurns_iff_loopDegree.2 h) γ hγ)

end Published3.Links.Turns
