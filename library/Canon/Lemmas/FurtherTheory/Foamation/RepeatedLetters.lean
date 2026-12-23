/-
Words of `U̇_q(gl_m)` with one letter repeated are multiples of divided powers.
-/
import Canon.FoamCategories.Foamation
import Canon.Lemmas.QuantumGroup.GenericParameter

/-!
# Repeated letters

* `FurtherTheory.Foamation.glUdotWord_replicate`: a letter repeated `r` times is `[r]!` times the
  divided power.
-/

open PresentedBicategory KacMoody FoamCat QuantumGroup

noncomputable section

namespace FurtherTheory.Foamation

variable {m : ℕ}

/-- The weight reached by a letter repeated `r` times. -/
theorem wordAct_replicate (r : ℕ) (e : ℤˣ) (i : Fin (m - 1)) {lam mu : Fin m → ℤ}
    (h : lam + ((r : ℤ) * (e : ℤ)) • (ReductiveDatum.gl m).root i = mu) :
    wordAct (act (glRoot m)) (List.replicate r (e, i)) lam = mu := by
  subst h
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, wordAct_cons, ih, act]
    push_cast
    rw [add_one_mul, add_smul, add_assoc]

/-- In `U̇_q(gl_m)` a letter repeated `r` times is `[r]!` times the divided power. -/
theorem glUdotWord_replicate (r : ℕ) (e : ℤˣ) (i : Fin (m - 1)) {lam mu : Fin m → ℤ}
    (h : lam + ((r : ℤ) * (e : ℤ)) • (ReductiveDatum.gl m).root i = mu)
    (hw : wordAct (act (glRoot m)) (List.replicate r (e, i)) lam = mu) :
    glUdotWord (List.replicate r (e, i)) lam mu hw =
      qFactorial Udot.indeterminate r • glPower r e i lam mu h := by
  have hd : Udot.indeterminate ^ (glCartan m).d i = Udot.indeterminate := pow_one _
  have h0 : qFactorial Udot.indeterminate r ≠ 0 :=
    qFactorial_ne_zero _ (fun n hn => ratFuncX_zpow_eq_one n hn) r
  have h1 : qFactorial Udot.indeterminate 1 = 1 := by simp [qFactorial, qInt_one]
  refine Subtype.ext (Eq.trans (congrArg (UdotOver.mkFrom _ _ _ _ _ lam) ?_)
    (LinearMap.map_smul_of_tower _ _ _))
  simp [UdotOver.divWordFree, dividedPowerB, hd, h1, smul_smul, h0]

end FurtherTheory.Foamation
