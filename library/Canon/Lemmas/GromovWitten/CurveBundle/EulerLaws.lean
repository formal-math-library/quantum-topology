/-
The laws of the Euler classes of curve bundles.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Conjugate
import Canon.Lemmas.GromovWitten.CurveBundle.EulerCoeff
import Canon.Lemmas.GromovWitten.CurveBundle.EulerSum
import Canon.Lemmas.GromovWitten.Mumford.EvenRing
import Canon.Lemmas.GromovWitten.Orbibundle.Stretch

/-!
# The laws of Euler classes

When the weights of a curve bundle are multiplied by `k`, the parameter in its equivariant Euler
class is multiplied by `k`, and for the dual bundle the signs change.  The Euler class of a sum of
several bundles is the product.

## Main results

* `GromovWitten.CurveBundle.coeff_eulerPolynomial_power`.
* `GromovWitten.CurveBundle.coeff_eulerPolynomial_dual`.
* `GromovWitten.CurveBundle.eulerPolynomial_pi_succ`.
* `GromovWitten.CurveBundle.euler_sum`, `GromovWitten.CurveBundle.euler_trivial`,
  `GromovWitten.CurveBundle.euler_pi`, `GromovWitten.CurveBundle.euler_power`: the values at one.
-/

open Set Topology StableMappingClass StableMappingClass.Moduli Polynomial

noncomputable section

namespace GromovWitten.CurveBundle

open StableNodalCurve (Moduli)

variable {g n : ℕ} {ι ι' : Type} [Fintype ι] [Fintype ι'] {w : ι → ℕ} {w' : ι' → ℕ}
  (V : CurveBundle g n w) (V' : CurveBundle g n w') (hg : 2 < 2 * g + n)

omit [Fintype ι] [Fintype ι'] in
variable {V V'} in
/-- A map of total spaces that changes the action, between the small copies. -/
private theorem exists_map_small {m : ℕ} (e : Fin m ≃ ι) (e' : Fin m ≃ ι')
    (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i) {φ : C(V.Total, V'.Total)} {θ : ℂ → ℂ}
    (hp : ∀ x, Total.proj (φ x) = Total.proj x) (hs : ∀ (t : ℂ) x, φ (t • x) = θ t • φ x)
    (h0 : ∀ x, φ x ∈ range V'.zeroSection → x ∈ range V.zeroSection) :
    let E := (V.reindex e).smallOrbibundle (fun _ => hw _) hg
    let E' := (V'.reindex e').smallOrbibundle (fun _ => hw' _) hg
    ∃ φ' : C(E.Total, E'.Total), (∀ x, E'.proj (φ' x) = E.proj x) ∧
      (∀ t x, φ' (E.scale t x) = E'.scale (θ t) (φ' x)) ∧
      ∀ x, φ' x ∈ range E'.zero → x ∈ range E.zero := by
  obtain ⟨i, hi, his, hi0⟩ := V.exists_homeomorph_small e hw hg
  obtain ⟨i', hi', his', hi0'⟩ := V'.exists_homeomorph_small e' hw' hg
  exact ⟨((i' : C(V'.Total, _)).comp φ).comp (i.symm : C(_, V.Total)),
    i.surjective.forall.2 fun x => by simp [hi, hi', hp],
    fun t => i.surjective.forall.2 fun x => by simp [his, his', hs],
    i.surjective.forall.2 fun x => by simpa [hi0, hi0'] using h0 x⟩

/-- **The Euler class after passing to powers.** -/
theorem coeff_eulerPolynomial_power (hw : ∀ i, 0 < w i) {k : ℕ} (hk : 0 < k)
    (h : ∀ i, 0 < k * w i) (j : ℕ) : ((V.power k).eulerPolynomial h hg).coeff j =
      (k : ℂ) ^ j • (V.eulerPolynomial hw hg).coeff j := by
  have := nonempty_moduli hg
  have : Nonempty (SmallModuli g n) := (toSmallModuli g n).symm.nonempty
  match hm : Fintype.card ι with
  | 0 =>
    have := Fintype.card_eq_zero_iff.1 hm
    rw [eulerPolynomial_of_isEmpty, eulerPolynomial_of_isEmpty, coeff_one]
    split_ifs with hj <;> simp [hj]
  | m + 1 =>
    let e := (Fintype.equivFinOfCardEq hm).symm
    obtain ⟨φ, hp, hs, h0⟩ := exists_map_small (V := V.power k) (V' := V) hg e e h hw
      (φ := .id V.Total) (θ := (· ^ k)) (fun _ => rfl) (fun _ _ => rfl) (fun _ => id)
    rw [eulerPolynomial_eq e, eulerPolynomial_eq e, Orbibundle.eulerPolynomial_of_pow _ _ hk φ hp hs
      h0 (by simp [Finset.prod_mul_distrib]), coeff_map, coeff_map, coeff_stretch]
    exact map_smul (cohomologyRingTransport ℂ _) _ _

/-- **The Euler class of the dual bundle.** -/
theorem coeff_eulerPolynomial_dual (hw : ∀ i, 0 < w i) (j : ℕ) :
    (V.dual.eulerPolynomial hw hg).coeff j =
      (-1 : ℂ) ^ (Fintype.card ι + j) • (V.eulerPolynomial hw hg).coeff j := by
  classical
  have := nonempty_moduli hg
  have : Nonempty (SmallModuli g n) := (toSmallModuli g n).symm.nonempty
  match hm : Fintype.card ι with
  | 0 =>
    have := Fintype.card_eq_zero_iff.1 hm
    rw [eulerPolynomial_of_isEmpty, eulerPolynomial_of_isEmpty, coeff_one]
    split_ifs with hj <;> simp [hj]
  | m + 1 =>
    let e := (Fintype.equivFinOfCardEq hm).symm
    obtain ⟨c, hcp, hcs, hc0⟩ := V.exists_conj_dual
    obtain ⟨φ, hp, hs, h0⟩ := exists_map_small hg e e hw hw hcp hcs fun x ⟨b, hb⟩ =>
      ⟨x.proj, (hc0 x (by rw [← hcp, ← hb]; obtain ⟨C⟩ := b; rfl)).symm⟩
    rw [eulerPolynomial_eq e, eulerPolynomial_eq (V := V) e, Orbibundle.eulerPolynomial_of_conj _ _
      φ hp hs h0 rfl, coeff_map, coeff_map, coeff_C_mul, coeff_stretch]
    rcases Nat.even_or_odd (m + 1) with h | h <;> rcases Nat.even_or_odd j with h' | h' <;>
      simp [pow_add, h.neg_one_pow, h'.neg_one_pow]

variable {N : ℕ} {θ : Fin (N + 1) → Type} [∀ k, Fintype (θ k)] {u : ∀ k, θ k → ℕ}
  (W : ∀ k, CurveBundle g n (u k))

/-- The vector without its first component. -/
def Total.tail : (pi W).Total → (pi fun k : Fin N => W k.succ).Total :=
  map (fun _ v k => v k.succ) fun _ _ _ _ _ => rfl

omit [∀ k, Fintype (θ k)] in
/-- The vector without its first component depends continuously on the vector. -/
theorem Total.continuous_tail : Continuous (tail W) :=
  continuous_map (fun F hN => iInter_mono' fun k => ⟨k.succ, Subset.rfl⟩) fun F hN =>
    (by fun_prop : Continuous fun q : (Fin F.paramDim → ℂ) × ((Σ k, θ k) → ℂ) =>
      fun i : Σ k : Fin N, θ k.succ => q.2 ⟨i.1.succ, i.2⟩).continuousOn.congr fun q _ =>
        funext fun i => congrFun (((pi W).frame F hN q.1).apply_symm_apply q.2) ⟨i.1.succ, i.2⟩

/-- **The Euler class of a sum of several bundles** is the product. -/
theorem eulerPolynomial_pi_succ (hw : ∀ i : Σ k, θ k, 0 < u i.1 i.2) :
    (pi W).eulerPolynomial hw hg = (W 0).eulerPolynomial (fun i => hw ⟨0, i⟩) hg *
      (pi fun k : Fin N => W k.succ).eulerPolynomial (fun i => hw ⟨i.1.succ, i.2⟩) hg := by
  refine (eulerPolynomial_mul hw hg _ _ ⟨Total.eval 0, Total.continuous_eval 0⟩
    ⟨Total.tail W, Total.continuous_tail W⟩ (fun x => Quotient.inductionOn x fun _ => rfl)
    (fun x => Quotient.inductionOn x fun _ => rfl) (fun t x => Quotient.inductionOn x fun _ => rfl)
    (fun t x => Quotient.inductionOn x fun _ => rfl) (fun x h₁ h₂ => ?_) ?_ ?_).symm
  · obtain ⟨C, v, rfl⟩ := Total.exists_mk x
    exact Total.mk_mem_range_zeroSection.2 (funext (Fin.cases (Total.mk_mem_range_zeroSection.1 h₁)
      (congrFun (Total.mk_mem_range_zeroSection.1 h₂))))
  · rw [Fintype.card_sigma, Fintype.card_sigma, Fin.sum_univ_succ]
  · rw [Fintype.prod_sigma, Fintype.prod_sigma, Fin.prod_univ_succ]

/-! ### The values at one -/

/-- The value at one is multiplicative. -/
private theorem eval_one_mul {R : Type*} [Semiring R] (p q : R[X]) :
    (p * q).eval 1 = p.eval 1 * q.eval 1 :=
  eval₂_mul_noncomm _ _ fun _ => Commute.one_right _

/-- The Euler class of a direct sum. -/
theorem euler_sum (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i) (h : ∀ i, 0 < Sum.elim w w' i) :
    (V.sum V').euler h hg = V.euler hw hg * V'.euler hw' hg := by
  rw [euler, V.eulerPolynomial_sum V' hw hw', eval_one_mul]
  rfl

/-- The Euler class does not depend on the names of the coordinates. -/
theorem euler_reindex (hw : ∀ i, 0 < w i) (e : ι' ≃ ι) :
    (V.reindex e).euler (fun _ => hw _) hg = V.euler hw hg :=
  congrArg (eval 1) (V.eulerPolynomial_reindex hw hg e)

/-- The Euler class of a trivial bundle. -/
theorem euler_trivial (hw : ∀ i, 0 < w i) :
    (trivial g n w).euler hw hg = algebraMap ℂ _ (∏ i, (w i : ℂ)) := by
  rw [euler, eulerPolynomial_trivial, C_mul_X_pow_eq_monomial, eval_monomial, one_pow, mul_one,
    Algebra.algebraMap_eq_smul_one]

/-- The Euler class of a sum of several bundles with even Euler classes. -/
theorem euler_pi {N : ℕ} {θ : Fin N → Type} [∀ k, Fintype (θ k)] {u : ∀ k, θ k → ℕ}
    (W : ∀ k, CurveBundle g n (u k)) (hw : ∀ i : Σ k, θ k, 0 < u i.1 i.2)
    {a : Fin N → evenRing (Moduli g n)} (h : ∀ k, (W k).euler (fun i => hw ⟨k, i⟩) hg = a k) :
    (pi W).euler hw hg = (∏ k, a k : evenRing (Moduli g n)) := by
  induction N with
  | zero =>
    rw [euler, eulerPolynomial_of_isEmpty, eval_one]
    rfl
  | succ N ih =>
    rw [euler, eulerPolynomial_pi_succ, eval_one_mul, Fin.prod_univ_succ]
    exact congrArg₂ (· * ·) (h 0) (ih (fun k => W k.succ) (fun i => hw ⟨i.1.succ, i.2⟩)
      fun k => h k.succ)

/-- The Euler class after passing to powers. -/
theorem euler_power (hw : ∀ i, 0 < w i) {k : ℕ} (hk : 0 < k) (h : ∀ i, 0 < k * w i) :
    (V.power k).euler h hg = ∑ j ∈ Finset.range (Fintype.card ι + 1),
      (k : ℂ) ^ j • (V.eulerPolynomial hw hg).coeff j := by
  rw [euler, eval_eq_sum_range' (Nat.lt_succ_of_le ((V.power k).natDegree_eulerPolynomial_le h hg))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_eulerPolynomial_power _ hg hw hk, one_pow, mul_one]

end GromovWitten.CurveBundle
