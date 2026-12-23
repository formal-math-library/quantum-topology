import Canon.Lemmas.FurtherTheorems.FiniteIndexHyperfinite.Exhaustion
import Canon.Lemmas.FurtherTheorems.FiniteIndexHyperfinite.LocalApproximation
import Canon.Lemmas.Subfactor.Transport.Image

/-!
# Subfactors of finite index of a hyperfinite factor

A subfactor of finite index of a hyperfinite factor of type II₁ is hyperfinite. This is a special
case of a theorem of Connes; the proof is the one of Popa by local quantization, which is elementary
for finite index, because a Pimsner–Popa basis carries the matrix algebras of the factor into the
subfactor.

## Main results

* `FurtherTheorems.FiniteIndex.isHyperfiniteB_of_jonesIndex_ne_top`
-/

open VonNeumannAlgebra Subfactor

universe u

namespace FurtherTheorems.FiniteIndex

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- **A subfactor of finite index of a hyperfinite factor** of type II₁ is hyperfinite. -/
theorem isHyperfiniteB_of_jonesIndex_ne_top (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hfin : jonesIndex N M ≠ ⊤) (hyp : M.IsHyperfiniteB) : N.IsHyperfiniteB := by
  obtain ⟨τ, hτ⟩ := hM.2.2
  obtain ⟨Ξ, hΞ, -⟩ := hτ.exists_isTraceVector
  have hE := hΞ.isTrace.isExpectation_traceExpectation hNM
  obtain ⟨A, -, hAfin, hAM, hAd⟩ := hyp.exists_chain_dense Ξ
  obtain ⟨d, hd, hspan⟩ := exists_seq_span_of_finiteDimensional A hAfin
  have hdM : ∀ i, d i ∈ M := fun i => (hd i).elim fun n hn => hAM n _ hn
  refine isHyperfiniteB_of_forall_local hN ⟨hΞ.norm_eq,
    fun a ha b hb => hΞ.mul_comm a (hNM ha) b (hNM hb), fun a ha => hΞ.faithful a (hNM ha)⟩
    (fun i => traceExpectation N (vecSum Ξ) (d i)) (fun i => hE.map_mem (hdM i))
    (fun x hx ε hε => ?_) fun p hp hpp hp0 m x hx ε hε =>
      exists_matrixUnits_near hN hM hNM hfin hyp hΞ hp hpp hp0 x hx hε
  obtain ⟨n, a, ha, hlt⟩ := hAd x (hNM hx) (ε / 2) (half_pos hε)
  have haM := hAM n a ha
  refine ⟨traceExpectation N (vecSum Ξ) a, ?_, ?_⟩
  · have h1 : a ∈ M ∧ traceExpectation N (vecSum Ξ) a ∈
        Submodule.span ℂ (Set.range fun i => traceExpectation N (vecSum Ξ) (d i)) := by
      have h2 := hspan n a ha
      clear ha hlt haM
      induction h2 using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨i, rfl⟩ := ha
        exact ⟨hdM i, Submodule.subset_span ⟨i, rfl⟩⟩
      | zero => exact ⟨zero_mem _, by rw [hE.map_zero]; exact zero_mem _⟩
      | add a b _ _ ha hb =>
        exact ⟨add_mem ha.1 hb.1, by rw [hE.map_add ha.1 hb.1]; exact add_mem ha.2 hb.2⟩
      | smul c a _ ha =>
        exact ⟨M.smul_mem c ha.1, by rw [hE.map_smul c ha.1]; exact Submodule.smul_mem _ c ha.2⟩
    exact h1.2
  · have h1 := hΞ.isTrace.norm_ampApply_sub_traceExpectation_le hNM (fun _ _ => rfl) haM hx
    rw [show x - traceExpectation N (vecSum Ξ) a = (x - a) + (a - traceExpectation N (vecSum Ξ) a)
      by abel, ampApply_add]
    rw [ampApply_sub _ a x, norm_sub_rev, ← ampApply_sub] at h1
    exact (norm_add_le _ _).trans_lt (by linarith)

end FurtherTheorems.FiniteIndex
