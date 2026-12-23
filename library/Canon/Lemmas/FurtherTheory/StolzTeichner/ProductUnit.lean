import Canon.Lemmas.FurtherTheory.StolzTeichner.Comparison
import Canon.Lemmas.FurtherTheory.StolzTeichner.ProductZero
import Canon.Lemmas.FurtherNotions.GradedCommutativity

/-!
# Products with the unit of an orthogonal ring spectrum

The unit map `S¹ → R_1` of an orthogonal ring spectrum is central. Its product with a loop from the
left is therefore the suspension of the loop, up to a sign on classes.

## Main results

* `FurtherTheory.naiveClass_mulLoop_assoc`: products of loops are associative on classes.
* `FurtherTheory.naiveClass_unit_mulLoop`: the product with the unit map from the left.
-/

open CategoryTheory FurtherNotions FurtherNotions.StableSign
open scoped unitInterval

noncomputable section

namespace FurtherTheory

open StableConjugation

variable (R : OrthogonalRing) {d e f n m j : ℕ} {k l : ℤ}

/-- Products of loops are associative on classes. -/
theorem naiveClass_mulLoop_assoc (hk : ((d + e + f : ℕ) : ℤ) = k + (n + m + j : ℕ))
    (hj : (-k).toNat + 2 ≤ n + m + j) (p : GenLoop (Fin d) (R.X n) (R.base n))
    (q : GenLoop (Fin e) (R.X m) (R.base m)) (r : GenLoop (Fin f) (R.X j) (R.base j)) :
    OrthogonalSpectrum.naiveClass R.toMatrixGroupSpectrum k hk hj
        ⟦R.mulLoop (R.mulLoop p q) r⟧ =
      OrthogonalSpectrum.naiveClass R.toMatrixGroupSpectrum k (by omega) (by omega)
        ⟦R.mulLoop p (R.mulLoop q r)⟧ := by
  refine naiveClass_congr (X := R.toMatrixGroupSpectrum) (Nat.add_assoc d e f)
    (Nat.add_assoc n m j) _ _ fun t => ?_
  refine (heq_of_eq (R.μ_assoc n m j (n + m) (n + m + j) rfl rfl _ _ _)).trans ?_
  refine (mul_heq R (Nat.add_assoc n m j) _ rfl _ _).trans (heq_of_eq ?_)
  refine congrArg (fun z => R.μ n (m + j) (n + (m + j)) rfl _ (R.μ m j (m + j) rfl _ (r z))) ?_
  exact funext fun i => congrArg t (Fin.ext (Nat.add_assoc d e i))

/-- The unit of an orthogonal ring spectrum as a loop `I⁰ → R_0`. -/
def unitLoop : GenLoop (Fin 0) (R.X 0) (R.base 0) :=
  ⟨.const _ R.ι, fun _ ⟨i, _⟩ => i.elim0⟩

/-- The product with the unit map `S¹ → R_1` from the left is the suspension, up to the sign
`(-1)ˡ` on classes of degree `l`. -/
theorem naiveClass_unit_mulLoop (hl : (e : ℤ) = l + m) (hm : (-l).toNat + 2 ≤ m)
    (q : GenLoop (Fin e) (R.X m) (R.base m)) :
    OrthogonalSpectrum.naiveClass R.toMatrixGroupSpectrum l (by omega) (by omega)
        ⟦R.mulLoop (stabilize R.toMatrixGroupSpectrum (unitLoop R)) q⟧ =
      l.negOnePow • OrthogonalSpectrum.naiveClass R.toMatrixGroupSpectrum l hl hm ⟦q⟧ := by
  let X : OrthogonalSpectrum.{0} := R.toMatrixGroupSpectrum
  let u : GenLoop (Fin 1) (R.X 1) (R.base 1) := stabilize X (unitLoop R)
  let r : GenLoop (Fin (e + 1)) (X.X (m + 1)) (X.base (m + 1)) :=
    ⟨⟨fun t => R.μ 1 m (m + 1) (Nat.add_comm 1 m) (u fun _ => t (Fin.last e)) (q (Fin.init t)),
      R.continuous_mul _ (u.1.continuous.comp (continuous_pi fun _ => continuous_apply _))
        (q.1.continuous.comp (continuous_pi fun i => continuous_apply i.castSucc))⟩,
      fun t ⟨i, hi⟩ => by
        induction i using Fin.lastCases with
        | last =>
          exact (congrArg (R.μ 1 m _ _ · _) (u.2 _ ⟨0, hi⟩)).trans
            (R.μ_base 1 m _ _ (R.base 1) _).1
        | cast i =>
          exact (congrArg (R.μ 1 m _ _ _ ·) (q.2 _ ⟨i, hi⟩)).trans
            (R.μ_base 1 m _ _ _ (R.base m)).2⟩
  let r' : GenLoop (Fin (e + 1)) (X.X (m + 1)) (X.base (m + 1)) :=
    ⟨⟨fun t => r (t ∘ finRotate (e + 1)), r.1.continuous.comp (continuous_pi fun k =>
      continuous_apply (finRotate (e + 1) k))⟩, fun t ⟨k, hk⟩ =>
        r.2 _ ⟨(finRotate (e + 1)).symm k, by simpa using hk⟩⟩
  let C : Matrix.orthogonalGroup (Fin (m + 1)) ℝ :=
    ⟨(finRotate (m + 1)).permMatrix ℝ, permMatrix_mem_orthogonalGroup _⟩
  have h1 : X.naiveClass l (by omega) (by omega) ⟦stabilize X q⟧ =
      Equiv.Perm.sign (finRotate (m + 1)) • X.naiveClass l (by omega) (by omega) ⟦r⟧ :=
    naiveClass_act_perm X l (by omega) (by omega) (finRotate (m + 1)) C rfl r (stabilize X q)
      fun t => (R.σ_eq_μ m 1 (m + 1) rfl _ _).trans (R.central m C rfl _ _)
  have h2 : X.naiveClass l (by omega) (by omega) ⟦r'⟧ =
      Equiv.Perm.sign (finRotate (e + 1)) • X.naiveClass l (by omega) (by omega) ⟦r⟧ :=
    naiveClass_comp_perm X l (by omega) (by omega) (finRotate (e + 1)) r r' fun _ => rfl
  have h3 : X.naiveClass l (by omega) (by omega) ⟦R.mulLoop u q⟧ =
      X.naiveClass l (by omega) (by omega) ⟦r'⟧ := by
    refine naiveClass_congr (X := X) (Nat.add_comm 1 e) (Nat.add_comm 1 m) _ r' fun t => ?_
    refine (mul_heq R (Nat.add_comm 1 m) rfl (Nat.add_comm 1 m) _ _).trans (heq_of_eq ?_)
    refine congrArg₂ (R.μ 1 m (m + 1) _) (congrArg u (funext fun i => ?_))
      (congrArg q (funext fun i => ?_))
    · exact congrArg t ((Fin.ext (by simp)).trans finRotate_last.symm)
    · exact congrArg t ((Fin.ext (by simp)).trans (finRotate_of_lt i.2).symm)
  refine h3.trans (h2.trans ?_)
  rw [← naiveClass_stabilize X l hl hm q, h1, sign_finRotate, sign_finRotate, smul_smul]
  refine congrArg (· • _) ((zpow_natCast (-1 : ℤˣ) e).symm.trans ?_)
  rw [hl, zpow_add, zpow_natCast]
  rfl

end FurtherTheory
