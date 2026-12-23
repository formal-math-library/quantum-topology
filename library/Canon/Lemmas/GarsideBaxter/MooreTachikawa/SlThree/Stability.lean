/-
The ideal of the trinion of SL₃ is stable under the bracket.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.CurveTangent
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Equivariance
import Canon.Lemmas.InvariantTheory.Comodule.Reduction
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# The Poisson bracket on the functions on the trinion of `SL₃`

The field of every coordinate is tangent to the translates of the plane.  For an off-diagonal
moment it is the velocity of a transvection, and brackets of two such give the diagonal ones.
For a tensor equivariance reduces to the plane, where its field is the velocity of a line in the
plane, up to the field of a moment.  Two tensors bracket to a cotensor.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.pantsPoisson`: the bracket on the functions.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.bracket_mem_pantsIdeal`: every field preserves the ideal.
* `GarsideBaxter.MooreTachikawa.SlThree.pantsPoisson_coord`: the brackets of the coordinates.
-/

noncomputable section

open MvPolynomial Function Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- Constants are central for the bracket. -/
theorem varPoisson_bracket_C (q : VarPolynomial) (a : ℂ) : varPoisson.bracket q (C a) = 0 := by
  have h : varPoisson.bracket q 1 = 0 := by simpa using varPoisson.leibniz q 1 1
  rw [← mul_one (C a), ← smul_eq_C_mul, map_smul, h, smul_zero]

/-- The field of `q` kills at a point what vanishes along a curve with its velocity there. -/
theorem aeval_bracket_eq_zero_of_curve {x : Var → ℂ} (q : VarPolynomial)
    (γ : Var → Polynomial ℂ) (h0 : ∀ y, (γ y).eval 0 = x y)
    (h1 : ∀ y, (Polynomial.derivative (γ y)).eval 0 = aeval x (varPoisson.bracket q (X y)))
    {f : VarPolynomial} (hf : ∀ c, aeval (fun y ↦ (γ y).eval c) f = 0) :
    aeval x (varPoisson.bracket q f) = 0 := by
  have hv := isTangentAt_bracket (P := varPoisson) (aeval x : VarPolynomial →ₐ[ℂ] ℂ) q
  refine (hv.eq_sum_mul_pderiv f).trans ?_
  simpa [h1] using sum_mul_pderiv_eq_zero_of_curve (x := x) γ 1 Polynomial.eval_one h0 (f := f)
    fun c _ ↦ by simpa using hf c

/-- The polynomials whose fields preserve the ideal of the trinion. -/
def stableSubalgebra : Subalgebra ℂ VarPolynomial where
  carrier := {q | ∀ f ∈ pantsIdeal, varPoisson.bracket q f ∈ pantsIdeal}
  mul_mem' {a b} ha hb f hf := by
    rw [varPoisson.bracket_skew_and_leibniz.2]
    exact add_mem (Ideal.mul_mem_left _ _ (hb f hf)) (Ideal.mul_mem_left _ _ (ha f hf))
  add_mem' {a b} ha hb f hf := by
    rw [map_add, LinearMap.add_apply]
    exact add_mem (ha f hf) (hb f hf)
  algebraMap_mem' a f hf := by
    rw [varPoisson.bracket_swap, algebraMap_eq, varPoisson_bracket_C, neg_zero]
    exact zero_mem _

/-- A field preserves the ideal if it kills it at all translates of the plane. -/
theorem mem_stableSubalgebra {q : VarPolynomial} :
    q ∈ stableSubalgebra ↔ ∀ f ∈ pantsIdeal, ∀ g s, ∑ m, s m = 0 →
      aeval (orbitPoint g s) (varPoisson.bracket q f) = 0 :=
  forall₂_congr fun _ _ ↦ mem_pantsIdeal

/-- The stable polynomials are closed under the bracket. -/
theorem bracket_mem_stableSubalgebra {a b : VarPolynomial} (ha : a ∈ stableSubalgebra)
    (hb : b ∈ stableSubalgebra) : varPoisson.bracket a b ∈ stableSubalgebra := fun f hf ↦ by
  rw [eq_sub_of_add_eq (varPoisson.jacobi a b f).symm]
  exact sub_mem (ha _ (hb f hf)) (hb _ (ha f hf))

/-- An off-diagonal entry of a moment preserves the ideal: its field moves along a transvection. -/
theorem moment_mem_stableSubalgebra_of_ne (l : Fin 3) {i j : Fin 3} (hij : i ≠ j) :
    X (.moment l i j) ∈ stableSubalgebra := by
  refine mem_stableSubalgebra.2 fun f hf g s hs ↦ ?_
  have hadj : (transvection j i (Polynomial.X : Polynomial ℂ)).adjugate =
      transvection j i (-Polynomial.X) := by
    refine (left_inv_eq_right_inv (a := transvection j i (Polynomial.X : Polynomial ℂ)) ?_ ?_).symm
    · rw [transvection_mul_transvection_same (h := hij.symm), neg_add_cancel, transvection_zero]
    · rw [mul_adjugate, det_transvection_of_ne _ _ hij.symm, one_smul]
  have ht : ∀ {T : Type} [CommRing T] (t : T) a b, transvection j i t a b =
      (if a = b then 1 else 0) + if a = j then (if b = i then t else 0) else 0 := fun {T} _ t a b ↦
    by
    rw [transvection, Matrix.add_apply, one_apply, single_apply, ← ite_and]
    simp only [eq_comm]
  have hE : ∀ (t : Polynomial ℂ) a b, (transvection j i t a b).eval 0 =
      kronecker a b + kronecker a j * kronecker b i * t.eval 0 := fun t a b ↦ by
    simp only [ht, kronecker]
    split_ifs <;> simp
  have hD : ∀ (t : Polynomial ℂ) a b, (Polynomial.derivative (transvection j i t a b)).eval 0 =
      kronecker a j * kronecker b i * (Polynomial.derivative t).eval 0 := fun t a b ↦ by
    simp only [ht, kronecker]
    split_ifs <;> simp
  have hval : ∀ c y, (legVar l (transvection j i Polynomial.X)
      (fun z ↦ Polynomial.C (orbitPoint g s z)) y).eval c =
        legVar l (transvection j i c) (orbitPoint g s) y := fun c y ↦ by
    rw [← Polynomial.coe_evalRingHom, map_legVar]
    congr 2
    · ext a b
      simp only [Matrix.map_apply, ht]
      split_ifs <;> simp
    · funext z
      simp
  refine aeval_bracket_eq_zero_of_curve _
    (legVar l (transvection j i Polynomial.X) fun z ↦ Polynomial.C (orbitPoint g s z))
    (fun y ↦ ?_) (fun y ↦ ?_) fun c ↦ ?_
  · rw [hval, transvection_zero, legVar_one]
  · rw [varPoisson_X]
    rcases y with ⟨l', a, b⟩ | u | u
    · rcases eq_or_ne l' l with rfl | hl
      · rw [bracketTable_moment_moment, kronecker_comm i b]
        simp [legVar, hadj, momentMatrix, Matrix.mul_apply,
          Polynomial.derivative_mul, Polynomial.eval_finsetSum, hE, hD, kronecker,
          Finset.sum_add_distrib, Finset.sum_mul, neg_add_eq_sub]
        split_ifs <;> simp
      · simp [legVar, bracketTable_moment_of_ne hl.symm, hl]
    · rw [(bracketTable_moment_tensor _ _ _ _).1]
      simp [legVar, hadj, Polynomial.eval_finsetSum, hD, kronecker, hij]
      split_ifs <;> simp
    · rw [(bracketTable_moment_cotensor _ _ _ _).1]
      simp [legVar, Polynomial.eval_finsetSum, hD, kronecker, hij]
      split_ifs <;> simp
  · have h := legVar_orbitPoint l (⟨transvection j i c,
      det_transvection_of_ne _ _ hij.symm c⟩ : SpecialLinearGroup (Fin 3) ℂ) g s
    rw [funext (hval c)]
    refine (congrArg (fun x ↦ aeval x f) h).trans ?_
    exact mem_pantsIdeal.1 hf _ s hs

/-- Every entry of a moment preserves the ideal. -/
theorem moment_mem_stableSubalgebra (l i j : Fin 3) : X (.moment l i j) ∈ stableSubalgebra := by
  by_cases hij : i = j
  swap
  · exact moment_mem_stableSubalgebra_of_ne l hij
  subst hij
  have hd : ∀ k, (X (.moment l i i) - X (.moment l k k) : VarPolynomial) ∈ stableSubalgebra :=
    fun k ↦ by
      rcases eq_or_ne k i with rfl | hk
      · rw [sub_self]
        exact zero_mem _
      have h := bracket_mem_stableSubalgebra (moment_mem_stableSubalgebra_of_ne l hk)
        (moment_mem_stableSubalgebra_of_ne l hk.symm)
      rwa [varPoisson_X, bracketTable_moment_moment, kronecker, if_pos rfl, kronecker, if_pos rfl,
        one_smul, one_smul] at h
  have h1 : ∀ y, varPoisson.bracket (∑ k, X (.moment l k k)) (X y) = 0 := fun y ↦ by
    simp only [map_sum, LinearMap.sum_apply, varPoisson_X]
    rcases y with ⟨l', a, b⟩ | u | u
    · rcases eq_or_ne l l' with rfl | hl
      · simp only [bracketTable_moment_moment, Finset.sum_sub_distrib]
        rw [sub_eq_zero]
        simp [kronecker, ite_smul]
      · simp [bracketTable_moment_of_ne hl]
    · simp [(bracketTable_moment_tensor _ _ _ _).1, kronecker, Finset.sum_sub_distrib, ite_smul,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, -nsmul_eq_mul]
    · simp [(bracketTable_moment_cotensor _ _ _ _).1, kronecker, Finset.sum_sub_distrib, ite_smul,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, -nsmul_eq_mul]
  have h2 : ∀ f, varPoisson.bracket (∑ k, X (.moment l k k)) f = 0 := fun f ↦ by
    induction f using MvPolynomial.induction_on with
    | C a => exact varPoisson_bracket_C _ a
    | add p p' hp hp' => rw [map_add, hp, hp', add_zero]
    | mul_X p y hp => rw [varPoisson.leibniz, hp, h1, zero_mul, mul_zero, add_zero]
  have ht : (∑ k, X (.moment l k k) : VarPolynomial) ∈ stableSubalgebra := fun f _ ↦ by
    rw [h2]
    exact zero_mem _
  have h3 : (X (.moment l i i) : VarPolynomial) =
      (3⁻¹ : ℂ) • (∑ k, X (.moment l k k) +
        ∑ k, (X (.moment l i i) - X (.moment l k k))) := by
    simp [Finset.sum_sub_distrib, smul_smul, ← Nat.cast_smul_eq_nsmul ℂ, -nsmul_eq_mul]
  rw [h3]
  exact Subalgebra.smul_mem _ (add_mem ht (Subalgebra.sum_mem _ fun k _ ↦ hd k)) _

/-- The values of the moments at a point of the plane. -/
theorem orbitPoint_one_moment (s : Fin 3 → ℂ) (l a b : Fin 3) :
    orbitPoint 1 s (.moment l a b) = if a = b then s a else 0 := by
  simp [orbitPoint, one_apply]
  split_ifs <;> simp_all

/-- The values of the tensor and the cotensor at a point of the plane. -/
theorem orbitPoint_one_tensor (s : Fin 3 → ℂ) (v : Fin 3 → Fin 3) :
    (orbitPoint 1 s (.tensor v) = ∑ k, if v = (fun _ ↦ k) then s (k + 1) - s k else 0) ∧
      orbitPoint 1 s (.cotensor v) = ∑ k, if v = (fun _ ↦ k) then s k - s (k + 2) else 0 := by
  constructor <;>
    simp [orbitPoint, one_apply, Finset.prod_boole, _root_.funext_iff, eq_comm]

/-- The values at a constant family of indices. -/
theorem orbitPoint_one_const (s : Fin 3 → ℂ) (k : Fin 3) :
    orbitPoint 1 s (.tensor fun _ ↦ k) = s (k + 1) - s k ∧
      orbitPoint 1 s (.cotensor fun _ ↦ k) = s k - s (k + 2) := by
  simp [(orbitPoint_one_tensor s _).1, (orbitPoint_one_tensor s _).2, _root_.funext_iff]

/-- The values at a family of indices that is not constant. -/
theorem orbitPoint_one_of_ne (s : Fin 3 → ℂ) {v : Fin 3 → Fin 3} (h : ∀ k, v ≠ fun _ ↦ k) :
    orbitPoint 1 s (.tensor v) = 0 ∧ orbitPoint 1 s (.cotensor v) = 0 := by
  simp [(orbitPoint_one_tensor s _).1, (orbitPoint_one_tensor s _).2, h]

/-- The points of the plane depend linearly on the eigenvalues. -/
theorem orbitPoint_one_add_smul (s d : Fin 3 → ℂ) (c : ℂ) (y : Var) :
    orbitPoint 1 (s + c • d) y = orbitPoint 1 s y + c * orbitPoint 1 d y := by
  cases y <;>
    simp [orbitPoint, Finset.mul_sum, ← Finset.sum_add_distrib] <;>
    exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- The curve of a line in the plane. -/
def planeLine (s d : Fin 3 → ℂ) (y : Var) : Polynomial ℂ :=
  Polynomial.C (orbitPoint 1 s y) + Polynomial.C (orbitPoint 1 d y) * Polynomial.X

/-- The values on the line are points of the plane. -/
theorem eval_planeLine (s d : Fin 3 → ℂ) (c : ℂ) (y : Var) :
    (planeLine s d y).eval c = orbitPoint 1 (s + c • d) y := by
  rw [orbitPoint_one_add_smul, mul_comm c]
  simp [planeLine]

/-- A field that is the velocity of a line in the plane kills the ideal there. -/
theorem aeval_bracket_eq_zero_of_line (q : VarPolynomial) {s d : Fin 3 → ℂ} (hs : ∑ m, s m = 0)
    (hd : ∑ m, d m = 0)
    (h : ∀ y, aeval (orbitPoint 1 s) (varPoisson.bracket q (X y)) = orbitPoint 1 d y)
    {f : VarPolynomial} (hf : f ∈ pantsIdeal) :
    aeval (orbitPoint 1 s) (varPoisson.bracket q f) = 0 := by
  refine aeval_bracket_eq_zero_of_curve q (planeLine s d) (fun y ↦ ?_) (fun y ↦ ?_) fun c ↦ ?_
  · simp [eval_planeLine]
  · rw [h]
    simp [planeLine]
  · rw [funext (eval_planeLine s d c)]
    exact mem_pantsIdeal.1 hf 1 _ (by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hs, hd])

/-- Three indices with nonzero symbol are distinct. -/
theorem eq_of_sign_ne_zero {a b c : Fin 3} (h : sign a b c ≠ 0) :
    a ≠ c ∧ b = -a - c := by
  revert h
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [sign_eq, kronecker] <;> decide

/-- The indices of a product of symbols that is not zero. -/
theorem eq_of_legSign_ne_zero {u v w : Fin 3 → Fin 3} (h : legSign u v w ≠ 0) (l : Fin 3) :
    u l ≠ w l ∧ v l = -u l - w l :=
  eq_of_sign_ne_zero (Finset.prod_ne_zero_iff.1 h l (Finset.mem_univ l))

/-- The field of a moment at a point of the plane. -/
theorem aeval_bracketTable_moment (s : Fin 3 → ℂ) (l i j : Fin 3) :
    (∀ l' a b, aeval (orbitPoint 1 s) (bracketTable (.moment l i j) (.moment l' a b)) =
      if l = l' ∧ i = b ∧ a = j then s a - s i else 0) ∧
    (∀ v, aeval (orbitPoint 1 s) (bracketTable (.moment l i j) (.tensor v)) =
      kronecker i j * 3⁻¹ * orbitPoint 1 s (.tensor v) -
        kronecker (v l) j * orbitPoint 1 s (.tensor (update v l i))) ∧
    ∀ v, aeval (orbitPoint 1 s) (bracketTable (.moment l i j) (.cotensor v)) =
      kronecker (v l) i * orbitPoint 1 s (.cotensor (update v l j)) -
        kronecker i j * 3⁻¹ * orbitPoint 1 s (.cotensor v) := by
  refine ⟨fun l' a b ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · rcases eq_or_ne l l' with rfl | hl
    · simp only [bracketTable_moment_moment, map_sub, map_smul, aeval_X, orbitPoint_one_moment,
        kronecker, smul_eq_mul]
      split_ifs <;> simp_all
    · simp [bracketTable_moment_of_ne hl, hl]
  · simp [(bracketTable_moment_tensor _ _ _ _).1]
  · simp [(bracketTable_moment_cotensor _ _ _ _).1]

/-- The field of a tensor at a point of the plane. -/
theorem aeval_plane_bracketTable_tensor (s : Fin 3 → ℂ) (hs : ∑ m, s m = 0) (u : Fin 3 → Fin 3) :
    (∀ l a b, aeval (orbitPoint 1 s) (bracketTable (.tensor u) (.moment l a b)) =
      kronecker (u l) b * orbitPoint 1 s (.tensor (update u l a)) -
        kronecker a b * 3⁻¹ * orbitPoint 1 s (.tensor u)) ∧
    (∀ v, aeval (orbitPoint 1 s) (bracketTable (.tensor u) (.tensor v)) =
      -∑ k, legSign u v (fun _ ↦ k) * (s k - s (k + 2))) ∧
    ∀ v, aeval (orbitPoint 1 s) (bracketTable (.tensor u) (.cotensor v)) =
      if u = v then -∑ l, s (u l) else 0 := by
  refine ⟨fun l a b ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · simp [(bracketTable_moment_tensor _ _ _ _).2]
  · simp only [bracketTable, map_neg, map_sum, map_smul, aeval_X, (orbitPoint_one_tensor s _).2,
      smul_eq_mul, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp
  · have he : ∀ l a b, aeval (orbitPoint 1 s) (momentEntry l a b) = if a = b then s a else 0 :=
      fun l a b ↦ by
        simp only [momentEntry_eq, map_sub, map_smul, map_sum, aeval_X, orbitPoint_one_moment,
          if_true, hs, smul_zero, sub_zero]
    simp only [bracketTable, map_neg, map_sum, apply_ite (aeval (orbitPoint 1 s)), map_zero, he]
    split_ifs with h
    · subst h
      simp
    · refine neg_eq_zero.2 (Finset.sum_eq_zero fun l _ ↦ ?_)
      rw [← ite_and, if_neg]
      exact fun h' ↦ h (funext fun x ↦ by
        rcases eq_or_ne x l with rfl | hx
        · exact h'.2
        · simpa [hx] using congrFun h'.1 x)

/-- Against the Kronecker symbol of its own index an update does nothing. -/
theorem kronecker_mul_update (F : (Fin 3 → Fin 3) → ℂ) (v : Fin 3 → Fin 3) (l i : Fin 3) :
    kronecker (v l) i * F (update v l i) = kronecker (v l) i * F v := by
  rcases eq_or_ne (v l) i with rfl | h
  · rw [update_eq_self]
  · simp [kronecker, h]

/-- An update of a family with two indices is constant in one case only. -/
theorem update_update_eq_const : ∀ m j l l' a k : Fin 3, j ≠ m →
    update (update (fun _ ↦ m) l j) l' a = (fun _ ↦ k) → l' = l ∧ a = m := by
  decide +kernel

/-- An update of a constant family is constant in one case only. -/
theorem update_const_eq_const : ∀ m l a k : Fin 3,
    update (fun _ ↦ m) l a = (fun _ ↦ k) → a = m := by
  decide

/-- An update of a family that is constant off one leg. -/
theorem eq_update_of_update_eq {v : Fin 3 → Fin 3} {l b k : Fin 3}
    (h : update v l b = fun _ ↦ k) : v = update (fun _ ↦ b) l (v l) := by
  have hk : k = b := by simpa using (congrFun h l).symm
  funext x
  rcases eq_or_ne x l with rfl | hx
  · simp
  · simpa [hx, hk] using congrFun h x

/-- The field of a tensor with three distinct indices vanishes on the plane. -/
theorem aeval_bracket_tensor_of_injective {u : Fin 3 → Fin 3} (hu : Injective u)
    {s : Fin 3 → ℂ} (hs : ∑ m, s m = 0) {f : VarPolynomial} (hf : f ∈ pantsIdeal) :
    aeval (orbitPoint 1 s) (varPoisson.bracket (X (.tensor u)) f) = 0 := by
  obtain ⟨hm, hq, hp⟩ := aeval_plane_bracketTable_tensor s hs u
  refine aeval_bracket_eq_zero_of_line _ hs (d := 0) (by simp) (fun y ↦ ?_) hf
  rw [varPoisson_X, show orbitPoint 1 (0 : Fin 3 → ℂ) y = 0 by cases y <;> simp [orbitPoint]]
  have hb : Bijective u := hu.bijective_of_finite
  rcases y with ⟨l, a, b⟩ | v | v
  · have h0 : ∀ l a k, update u l a ≠ fun _ ↦ k := fun l a k h ↦ by
      have hl : ∀ l : Fin 3, l + 1 ≠ l ∧ l + 2 ≠ l ∧ l + 1 ≠ l + 2 := by decide
      obtain ⟨h1, h2, h3⟩ := hl l
      have e1 := congrFun h (l + 1)
      have e2 := congrFun h (l + 2)
      rw [update_of_ne h1] at e1
      rw [update_of_ne h2] at e2
      exact h3 (hu (e1.trans e2.symm))
    have h1 : ∀ k, u ≠ fun _ ↦ k := fun k ↦ by simpa using h0 l (u l) k
    simp [hm, (orbitPoint_one_of_ne s (h0 l a)).1, (orbitPoint_one_of_ne s h1).1]
  · rw [hq, neg_eq_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_contra h
    obtain ⟨l, hl⟩ := hb.2 k
    exact (eq_of_legSign_ne_zero (left_ne_zero_of_mul h) l).1 hl
  · rw [hp, hb.sum_comp s, hs, neg_zero, ite_self]

/-- The field of a tensor with equal indices is a velocity of the plane, up to moments. -/
theorem aeval_bracket_tensor_const (m : Fin 3) {s : Fin 3 → ℂ} (hs : ∑ k, s k = 0)
    {f : VarPolynomial} (hf : f ∈ pantsIdeal) :
    aeval (orbitPoint 1 s) (varPoisson.bracket (X (.tensor fun _ ↦ m)) f) = 0 := by
  have hμ : ∀ i, aeval (orbitPoint 1 s) (varPoisson.bracket (X (.moment 0 i i)) f) = 0 :=
    fun i ↦ mem_stableSubalgebra.1 (moment_mem_stableSubalgebra 0 i i) f hf 1 s hs
  have hd : ∑ i, (s (m + 1) - s m) * (kronecker i m - 3⁻¹) = 0 := by
    simp [← Finset.mul_sum, Finset.sum_sub_distrib, kronecker]
  have key := aeval_bracket_eq_zero_of_line
    (X (.tensor fun _ ↦ m) + X (.moment 0 m m) - X (.moment 0 (m + 1) (m + 1))) hs hd
    (fun y ↦ ?_) hf
  · simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, hμ, add_zero,
      sub_zero] at key
    exact key
  obtain ⟨hm, hq, hp⟩ := aeval_plane_bracketTable_tensor s hs fun _ ↦ m
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, varPoisson_X]
  rcases y with ⟨l, a, b⟩ | v | v
  · have h0 : ∀ i, aeval (orbitPoint 1 s) (bracketTable (.moment 0 i i) (.moment l a b)) = 0 :=
      fun i ↦ by
        rw [(aeval_bracketTable_moment s _ _ _).1]
        split_ifs with h
        · rw [h.2.2, sub_self]
        · rfl
    rw [hm, h0, h0, orbitPoint_one_moment, (orbitPoint_one_const s m).1]
    rcases eq_or_ne a m with rfl | ha
    · rw [update_eq_self_iff.2 rfl, (orbitPoint_one_const s a).1]
      simp only [kronecker]
      split_ifs <;> ring
    · rw [(orbitPoint_one_of_ne s fun k h ↦ ha (update_const_eq_const m l a k h)).1]
      simp only [kronecker, if_neg ha]
      split_ifs <;> ring
  · rw [hq, (aeval_bracketTable_moment s _ _ _).2.1, (aeval_bracketTable_moment s _ _ _).2.1]
    simp only [kronecker_mul_update fun z ↦ orbitPoint 1 s (.tensor z)]
    by_cases h : ∀ k, v ≠ fun _ ↦ k
    · have hl : ∀ k, legSign (fun _ ↦ m) v (fun _ ↦ k) = 0 := fun k ↦ by
        by_contra hk
        exact h (-m - k) (funext fun x ↦ (eq_of_legSign_ne_zero hk x).2)
      simp [hl, (orbitPoint_one_of_ne _ h).1]
    · obtain ⟨j, rfl⟩ : ∃ j, v = fun _ ↦ j := by simpa using h
      simp only [(orbitPoint_one_const _ j).1]
      fin_cases m <;> fin_cases j <;>
        simp [Fin.sum_univ_three, legSign_eq, sign_eq, kronecker] at hs ⊢ <;>
        linear_combination (0 : ℂ) * hs
  · rw [hp, (aeval_bracketTable_moment s _ _ _).2.2, (aeval_bracketTable_moment s _ _ _).2.2]
    simp only [kronecker_mul_update fun z ↦ orbitPoint 1 s (.cotensor z)]
    by_cases h : ∀ k, v ≠ fun _ ↦ k
    · simp [(h m).symm, (orbitPoint_one_of_ne _ h).2]
    · obtain ⟨j, rfl⟩ : ∃ j, v = fun _ ↦ j := by simpa using h
      simp only [(orbitPoint_one_const _ j).2]
      fin_cases m <;> fin_cases j <;>
        simp [Fin.sum_univ_three, _root_.funext_iff, kronecker] at hs ⊢ <;>
        first | linear_combination (0 : ℂ) * hs | linear_combination -hs

/-- The field of a tensor with two distinct indices is that of a moment, where the eigenvalues
are distinct. -/
theorem aeval_bracket_tensor_update {m l j : Fin 3} (hj : j ≠ m) {s : Fin 3 → ℂ}
    (hs : ∑ k, s k = 0) {f : VarPolynomial} (hf : f ∈ pantsIdeal) :
    (s m - s j) *
      aeval (orbitPoint 1 s) (varPoisson.bracket (X (.tensor (update (fun _ ↦ m) l j))) f) = 0 := by
  have hμ : aeval (orbitPoint 1 s) (varPoisson.bracket (X (.moment l j m)) f) = 0 :=
    mem_stableSubalgebra.1 (moment_mem_stableSubalgebra l j m) f hf 1 s hs
  have key := aeval_bracket_eq_zero_of_line ((s m - s j) • X (.tensor (update (fun _ ↦ m) l j)) -
    (s (m + 1) - s m) • X (.moment l j m)) hs (d := 0) (by simp) (fun y ↦ ?_) hf
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hμ, smul_eq_mul,
      mul_zero, sub_zero] at key
    exact key
  obtain ⟨hm, hq, hp⟩ := aeval_plane_bracketTable_tensor s hs (update (fun _ ↦ m) l j)
  rw [show orbitPoint 1 (0 : Fin 3 → ℂ) y = 0 by cases y <;> simp [orbitPoint]]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, varPoisson_X,
    smul_eq_mul]
  have hk : kronecker j m = 0 := if_neg hj
  rcases y with ⟨l', a, b⟩ | v | v
  · have h1 : ∀ k, update (fun _ ↦ m) l j ≠ fun _ ↦ k := fun k h ↦
      hj (update_const_eq_const m l j k h)
    rw [hm, (aeval_bracketTable_moment s _ _ _).1, (orbitPoint_one_of_ne s h1).1]
    by_cases h : l' = l ∧ a = m
    · obtain ⟨rfl, rfl⟩ := h
      rw [update_idem, update_eq_self_iff.2 rfl, (orbitPoint_one_const s a).1, update_self]
      simp only [kronecker, true_and, and_true]
      split_ifs <;> ring
    · rw [(orbitPoint_one_of_ne s fun k h' ↦ h (update_update_eq_const _ _ _ _ _ k hj h')).1,
        if_neg fun h' ↦ h ⟨h'.1.symm, h'.2.2⟩]
      simp
  · rw [hq, (aeval_bracketTable_moment s _ _ _).2.1, hk]
    by_cases h : v = update (fun _ ↦ j) l m
    · subst h
      rw [update_idem, update_eq_self_iff.2 rfl, (orbitPoint_one_const s j).1]
      fin_cases l <;> fin_cases m <;> fin_cases j <;>
        simp [Fin.sum_univ_three, legSign_eq, sign_eq, kronecker] at hs hj ⊢ <;>
        linear_combination (0 : ℂ) * hs
    · have hl : ∀ k, legSign (update (fun _ ↦ m) l j) v (fun _ ↦ k) = 0 := fun k ↦ by
        by_contra hk'
        have hx := eq_of_legSign_ne_zero hk'
        have hl : l + 1 ≠ l := by simp
        have h3 : ∀ m j k : Fin 3, j ≠ m → m ≠ k → j ≠ k → -j - k = m ∧ -m - k = j := by decide
        obtain ⟨ej, em⟩ := h3 m j k hj (by simpa [update_of_ne hl] using (hx (l + 1)).1)
          (by simpa using (hx l).1)
        refine h (funext fun x ↦ ?_)
        rcases eq_or_ne x l with rfl | hxl
        · simpa [ej] using (hx x).2
        · simpa [hxl, em] using (hx x).2
      have hT : kronecker (v l) m * orbitPoint 1 s (.tensor (update v l j)) = 0 := by
        by_cases hvl : v l = m
        · rw [(orbitPoint_one_of_ne s fun k h' ↦
            h (by simpa [hvl] using eq_update_of_update_eq h')).1, mul_zero]
        · simp [kronecker, hvl]
      simp [hl, hT]
  · rw [hp, (aeval_bracketTable_moment s _ _ _).2.2, hk]
    by_cases h : v = update (fun _ ↦ m) l j
    · subst h
      rw [update_idem, update_eq_self_iff.2 rfl, (orbitPoint_one_const s m).2, if_pos rfl]
      fin_cases l <;> fin_cases m <;> fin_cases j <;>
        simp [Fin.sum_univ_three, kronecker] at hs hj ⊢ <;>
        first
          | linear_combination (s 1 - s 0) * hs
          | linear_combination (s 0 - s 1) * hs
          | linear_combination (s 2 - s 0) * hs
          | linear_combination (s 0 - s 2) * hs
          | linear_combination (s 2 - s 1) * hs
          | linear_combination (s 1 - s 2) * hs
    · have hT : kronecker (v l) j * orbitPoint 1 s (.cotensor (update v l m)) = 0 := by
        by_cases hvl : v l = j
        · rw [(orbitPoint_one_of_ne s fun k h' ↦
            h (by simpa [hvl] using eq_update_of_update_eq h')).2, mul_zero]
        · simp [kronecker, hvl]
      simp [Ne.symm h, hT]

/-- A family of indices has three, one or two values. -/
theorem injective_or_eq_update : ∀ u : Fin 3 → Fin 3,
    Injective u ∨ (∃ m, u = fun _ ↦ m) ∨ ∃ m l j, j ≠ m ∧ u = update (fun _ ↦ m) l j := by
  unfold Injective
  decide +kernel

/-- The field of every tensor kills the ideal on the plane. -/
theorem aeval_bracket_tensor (u : Fin 3 → Fin 3) {s : Fin 3 → ℂ} (hs : ∑ m, s m = 0)
    {f : VarPolynomial} (hf : f ∈ pantsIdeal) :
    aeval (orbitPoint 1 s) (varPoisson.bracket (X (.tensor u)) f) = 0 := by
  rcases injective_or_eq_update u with hu | ⟨m, rfl⟩ | ⟨m, l, j, hj, rfl⟩
  · exact aeval_bracket_tensor_of_injective hu hs hf
  · exact aeval_bracket_tensor_const m hs hf
  rcases ne_or_eq (s m) (s j) with hne | heq
  · exact (mul_eq_zero.1 (aeval_bracket_tensor_update hj hs hf)).resolve_left (sub_ne_zero.2 hne)
  let d : Fin 3 → ℂ := Pi.single m 1 - Pi.single j 1
  have hd : ∑ k, d k = 0 := by simp [d, Finset.sum_sub_distrib]
  set B := varPoisson.bracket (X (.tensor (update (fun _ ↦ m) l j))) f
  have he : ∀ c, (aeval (planeLine s d) B).eval c = aeval (orbitPoint 1 (s + c • d)) B := fun c ↦ by
    rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
    simp only [Polynomial.coe_aeval_eq_eval, eval_planeLine]
  have hz : aeval (planeLine s d) B = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _
      (((Set.finite_singleton (0 : ℂ)).infinite_compl).mono fun c hc ↦ ?_)
    refine (he c).trans ((mul_eq_zero.1 (aeval_bracket_tensor_update (m := m) (l := l) hj
      (by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hs, hd]) hf)).resolve_left fun h ↦ hc ?_)
    change c = 0
    simpa [d, hj, hj.symm, heq] using h
  simpa [hz] using (he 0).symm

/-- The group keeps the span of the tensors. -/
theorem legAct_mem_span_tensor (r : Fin 3) (h : SpecialLinearGroup (Fin 3) ℂ) {p : VarPolynomial}
    (hp : p ∈ Submodule.span ℂ (Set.range fun u ↦ (X (.tensor u) : VarPolynomial))) :
    legAct r h p ∈ Submodule.span ℂ (Set.range fun u ↦ (X (.tensor u) : VarPolynomial)) := by
  refine (Submodule.span_le (p := (Submodule.span ℂ (Set.range fun u ↦
    (X (.tensor u) : VarPolynomial))).comap (legAct r h).toLinearMap)).2 ?_ hp
  rintro _ ⟨u, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, legAct_X, legVar]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [show (h.1.map (algebraMap ℂ VarPolynomial)).adjugate =
    h.1.adjugate.map (algebraMap ℂ VarPolynomial) from
      ((algebraMap ℂ VarPolynomial).map_adjugate h.1).symm, map_apply, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- Every tensor coordinate preserves the ideal. -/
theorem tensor_mem_stableSubalgebra (u : Fin 3 → Fin 3) :
    X (.tensor u) ∈ stableSubalgebra := by
  refine mem_stableSubalgebra.2 fun f hf g s hs ↦ ?_
  have hg : update (update (update (1 : Fin 3 → SpecialLinearGroup (Fin 3) ℂ) 0 (g 0)) 1 (g 1)) 2
      (g 2) = g := funext fun x ↦ by fin_cases x <;> simp
  have hT : ∀ p, aeval (orbitPoint g s) p = aeval (orbitPoint 1 s)
      (legAct 0 (g 0)⁻¹ (legAct 1 (g 1)⁻¹ (legAct 2 (g 2)⁻¹ p))) := fun p ↦ by
    rw [aeval_orbitPoint_legAct, aeval_orbitPoint_legAct, aeval_orbitPoint_legAct]
    refine congrArg (fun h ↦ aeval (orbitPoint h s) p) (hg.symm.trans ?_)
    simp
  rw [hT, legAct_bracket, legAct_bracket, legAct_bracket]
  have hf' : legAct 0 (g 0)⁻¹ (legAct 1 (g 1)⁻¹ (legAct 2 (g 2)⁻¹ f)) ∈ pantsIdeal :=
    legAct_mem_pantsIdeal _ _ (legAct_mem_pantsIdeal _ _ (legAct_mem_pantsIdeal _ _ hf))
  suffices h : ∀ p ∈ Submodule.span ℂ (Set.range fun u ↦ (X (.tensor u) : VarPolynomial)),
      aeval (orbitPoint 1 s) (varPoisson.bracket p
        (legAct 0 (g 0)⁻¹ (legAct 1 (g 1)⁻¹ (legAct 2 (g 2)⁻¹ f)))) = 0 from
    h _ (legAct_mem_span_tensor 0 (g 0)⁻¹ (legAct_mem_span_tensor 1 (g 1)⁻¹
    (legAct_mem_span_tensor 2 (g 2)⁻¹ (Submodule.subset_span ⟨u, rfl⟩))))
  intro p hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    exact aeval_bracket_tensor v hs hf'
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, LinearMap.smul_apply, map_smul, hx, smul_zero]

/-- **The bracket preserves the ideal of the trinion.** -/
theorem bracket_mem_pantsIdeal (q : VarPolynomial) {f : VarPolynomial} (hf : f ∈ pantsIdeal) :
    varPoisson.bracket q f ∈ pantsIdeal := by
  suffices h : stableSubalgebra = ⊤ from (h.symm ▸ Algebra.mem_top : q ∈ stableSubalgebra) f hf
  rw [eq_top_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
  rintro _ ⟨⟨l, i, j⟩ | u | w, rfl⟩
  · exact moment_mem_stableSubalgebra l i j
  · exact tensor_mem_stableSubalgebra u
  have hw : ∀ z, legSign (fun l ↦ w l + 1) (fun l ↦ w l + 2) z = if z = w then 1 else 0 := by
    intro z
    split_ifs with h
    · subst h
      refine Finset.prod_eq_one fun l _ ↦ ?_
      change sign (z l + 1) (z l + 2) (z l) = 1
      generalize z l = a
      fin_cases a <;> simp [sign_eq, kronecker]
    · by_contra hz
      refine h (funext fun l ↦ ?_)
      have h3 : ∀ a c : Fin 3, a + 2 = -(a + 1) - c → c = a := by decide
      exact h3 _ _ (eq_of_legSign_ne_zero hz l).2
  have h := bracket_mem_stableSubalgebra (tensor_mem_stableSubalgebra fun l ↦ w l + 1)
    (tensor_mem_stableSubalgebra fun l ↦ w l + 2)
  rw [varPoisson_X] at h
  simpa [bracketTable, hw] using neg_mem h

/-- The bracket descends to the functions on the trinion. -/
theorem exists_pantsPoisson : ∃ P : PoissonAlgebra ℂ PantsFunctions, ∀ p q,
    P.bracket (Ideal.Quotient.mk pantsIdeal p) (Ideal.Quotient.mk pantsIdeal q) =
      Ideal.Quotient.mk pantsIdeal (varPoisson.bracket p q) := by
  obtain ⟨P, hP⟩ := varPoisson.exists_mapOfSurjective ⊤ (fun _ _ _ _ ↦ Algebra.mem_top)
    ((Ideal.Quotient.mkₐ ℂ pantsIdeal).comp (⊤ : Subalgebra ℂ VarPolynomial).val)
    (fun f ↦ (Ideal.Quotient.mk_surjective f).elim fun p hp ↦ ⟨⟨p, Algebra.mem_top⟩, hp⟩)
    fun a b hb ↦ Ideal.Quotient.eq_zero_iff_mem.2
      (bracket_mem_pantsIdeal _ (Ideal.Quotient.eq_zero_iff_mem.1 hb))
  exact ⟨P, fun p q ↦ hP ⟨p, Algebra.mem_top⟩ ⟨q, Algebra.mem_top⟩⟩

/-- The Poisson bracket on the functions on the trinion. -/
def pantsPoisson : PoissonAlgebra ℂ PantsFunctions :=
  exists_pantsPoisson.choose

/-- The bracket of the classes of two polynomials. -/
theorem pantsPoisson_mk (p q : VarPolynomial) :
    pantsPoisson.bracket (Ideal.Quotient.mk pantsIdeal p) (Ideal.Quotient.mk pantsIdeal q) =
      Ideal.Quotient.mk pantsIdeal (varPoisson.bracket p q) :=
  exists_pantsPoisson.choose_spec p q

/-- The brackets of the coordinates. -/
theorem pantsPoisson_coord (x y : Var) :
    pantsPoisson.bracket (coord x) (coord y) = Ideal.Quotient.mk pantsIdeal (bracketTable x y) := by
  rw [coord, coord, pantsPoisson_mk, varPoisson_X]

end GarsideBaxter.MooreTachikawa.SlThree
