/-
The index of Kosaki of the expectation that preserves the trace is the index of Jones.
-/
import Canon.Lemmas.FurtherNotions.KosakiIndex.Value
import Canon.Lemmas.Subfactor.BridgeTransfer
import Canon.Lemmas.Subfactor.IndexMultiplicative
import Canon.Lemmas.Subfactor.TraceExpectationNormal
import Canon.Lemmas.VonNeumann.DirectedSup

/-!
# The indices of Kosaki and Jones

## Main results

* `FurtherNotions.kosakiIndex_eq_jonesIndex`: the index of Kosaki of the conditional expectation that
  preserves the trace is the index of Jones.
-/

open VonNeumannAlgebra

namespace FurtherNotions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {τ : (H →L[ℂ] H) → ℂ}

/-- **Kosaki's index extends the Jones index**: for a factor `M` with a trace `τ`, a subfactor `N`
and the conditional expectation `E` of `M` onto `N` that preserves `τ` it is `[M : N]`. -/
theorem kosakiIndex_eq_jonesIndex (hN : N.IsFactorB) (hM : M.IsFactorB) (hτ : M.IsTrace τ)
    (hE : Subfactor.IsExpectation N M E) (hτE : ∀ x ∈ M, τ (E x) = τ x) :
    kosakiIndex N M E = jonesIndex N M := by
  have := Subfactor.nontrivial_of_isTrace hτ
  have h {x} (hx : x ∈ M) : E x = traceExpectation N τ x := hτ.eq_traceExpectation hE hτE hx
  have hf : Subfactor.IsFaithfulOn M E := fun x hx h0 =>
    hτ.isFaithfulOn_traceExpectation hE.1 x hx (h (mul_mem (star_mem hx) hx) ▸ h0)
  have hn : Subfactor.IsNormalOn M E := fun s hs h0 hd x hx => by
    have hxM : x ∈ M := M.mem_of_isLUB hs h0 hd hx
    rw [h hxM, Set.image_congr fun y hy => h (hs hy)]
    exact hτ.isNormalOn_traceExpectation hE.1 s hs h0 hd x hx
  rw [kosakiIndex_eq_kosakiIndex hN hM hE hn hf, Subfactor.kosakiIndex_eq_quasiBasisIndex hN hM hE]
  by_contra hi
  by_cases hq : Subfactor.quasiBasisIndex M E = ⊤
  · obtain ⟨n, b, hb⟩ := exists_isQuasiBasis_of_jonesIndex_ne_top hM hE.1 hτ
      fun h' => hi (hq.trans h'.symm)
    have hb' : Subfactor.IsQuasiBasis M E b := ⟨hb.1, fun x hx => by
      simp_rw [h (mul_mem (star_mem (hb.1 _)) hx)]
      exact hb.2 x hx⟩
    exact hb'.quasiBasisIndex_ne_top hM hE hq
  · exact hi (Subfactor.jonesIndex_eq_quasiBasisIndex hN hE hτ hτE hq).symm

end FurtherNotions
