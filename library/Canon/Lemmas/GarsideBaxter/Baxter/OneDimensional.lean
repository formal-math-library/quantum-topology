import Canon.GarsideBaxter.CategoryO
import Canon.Lemmas.GarsideBaxter.Borel.Action
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# One-dimensional modules over the Borel algebra

A one-dimensional module is simple, and if its ℓ-weight is `Ψ` its q-character is `[Ψ]`.

## Main statements

* `GarsideBaxter.Baxter.isSimpleModule_of_finrank_eq_one`
* `GarsideBaxter.Baxter.qCharacter_of_finrank_eq_one`
-/

open Module QuantumGroup QuantumGroup.QuantumAffine

namespace GarsideBaxter.Baxter

open GarsideBaxter.Borel (lClass)

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]

/-- A one-dimensional module is simple. -/
theorem isSimpleModule_of_finrank_eq_one (h : finrank ℂ V = 1) : IsSimpleModule (borel C q) V := by
  have := Module.nontrivial_of_finrank_eq_succ h
  refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨this, fun v hv w => ?_⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' v hv).1 h w
  exact ⟨algebraMap ℂ (borel C q) c, by simp [hc]⟩

/-- The q-character of a one-dimensional module of highest ℓ-weight `Ψ` is `[Ψ]`. -/
theorem qCharacter_of_finrank_eq_one (h : finrank ℂ V = 1) {Ψ : I → PowerSeries ℂ}
    (hV : QuantumAffine.Borel.IsHighestLWeight C q V Ψ) :
    Borel.qCharacter C q V = lClass Ψ := by
  classical
  have := Module.nontrivial_of_finrank_eq_succ h
  obtain ⟨v, hv, -, -, hphi⟩ := Borel.exists_generator hV
  have hsmul : ∀ (i : I) (m : ℕ) (h' : toLoop C q (phi C q 1 i m) ∈ borel C q) (w : V),
      (⟨_, h'⟩ : borel C q) • w = PowerSeries.coeff m (Ψ i) • w := by
    intro i m h' w
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv).1 h w
    obtain ⟨_, hm⟩ := hphi i m
    rw [smul_comm, hm, smul_comm]
  funext Φ
  rw [Borel.qCharacter, Borel.lClass]
  split_ifs with hΦ
  · subst hΦ
    suffices Borel.lWeightSpace C q V Φ = ⊤ by rw [this, finrank_top, h, Nat.cast_one]
    refine eq_top_iff.2 fun w _ => Submodule.mem_iSup_of_mem 1 ?_
    simp only [Submodule.mem_iInf]
    intro i m
    obtain ⟨h', -⟩ := hphi i m
    rw [iSup_pos h', End.mem_genEigenspace_nat, pow_one, LinearMap.mem_ker, LinearMap.sub_apply,
      sub_eq_zero]
    exact hsmul i m h' w
  · suffices Borel.lWeightSpace C q V Φ = ⊥ by rw [this, finrank_bot, Nat.cast_zero]
    refine eq_bot_iff.2 (iSup_le fun p => ?_)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hΦ
    obtain ⟨m, hm⟩ : ∃ m, PowerSeries.coeff m (Φ i) ≠ PowerSeries.coeff m (Ψ i) := by
      by_contra hne
      push Not at hne
      exact hi (PowerSeries.ext hne)
    obtain ⟨h', -⟩ := hphi i m
    refine (iInf_le_of_le i (iInf_le_of_le m le_rfl)).trans ?_
    rw [iSup_pos h']
    intro w hw
    have hop : Algebra.lsmul ℂ ℂ V (⟨_, h'⟩ : borel C q) - PowerSeries.coeff m (Φ i) • 1 =
        (PowerSeries.coeff m (Ψ i) - PowerSeries.coeff m (Φ i)) • (1 : End ℂ V) :=
      LinearMap.ext fun u => by simp [hsmul i m h' u, sub_smul]
    rw [End.mem_genEigenspace_nat, LinearMap.mem_ker, hop, smul_pow, one_pow,
      LinearMap.smul_apply, End.one_apply, smul_eq_zero] at hw
    exact hw.resolve_left (pow_ne_zero _ (sub_ne_zero.2 (Ne.symm hm)))

end GarsideBaxter.Baxter
