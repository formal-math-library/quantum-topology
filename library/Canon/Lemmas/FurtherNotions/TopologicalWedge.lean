import Canon.Manifold.Dolbeault
import Mathlib.GroupTheory.Perm.Fin

/-!
# The algebra of the wedge product with values in a topological algebra

The values of the forms lie in any ring with a topology and an action of the real numbers for which
the ring operations are continuous; it need neither be normed nor commute.  The product is a
normalised signed sum over permutations.  A form is itself such a sum, and may be substituted into
it, whence associativity.

## Main results

* `FurtherNotions.TopologicalWedge.wedgeAt_apply`: the value as a signed sum.
* `FurtherNotions.TopologicalWedge.wedgeAt_assoc`: the product is associative.
* `FurtherNotions.TopologicalWedge.wedgeAt_comm`: it is graded commutative where the values commute.
* `FurtherNotions.TopologicalWedge.map_wedgeAt`: continuous homomorphisms of algebras preserve it.
-/

open Equiv Finset Manifold

namespace FurtherNotions.TopologicalWedge

variable {α : Type*} {m n p q r : ℕ}

section Sum

variable {A : Type*}

/-- The sum of the values of `G` at the permuted arguments, with the signs. -/
def signedSum [AddCommGroup A] (G : (Fin n → α) → A) (v : Fin n → α) : A :=
  ∑ σ : Perm (Fin n), Perm.sign σ • G (v ∘ ⇑σ)

/-- A signed sum changes by the sign when the arguments are permuted. -/
theorem signedSum_comp_perm [AddCommGroup A] (G : (Fin n → α) → A) (v : Fin n → α)
    (τ : Perm (Fin n)) :
    signedSum (fun u => G (u ∘ ⇑τ)) v = Perm.sign τ • signedSum G v := by
  rw [signedSum, signedSum, smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
  rw [Equiv.coe_mulRight, Perm.sign_mul, smul_smul, mul_left_comm, Int.units_mul_self, mul_one,
    Perm.coe_mul, Function.comp_assoc]

/-- The permutation that moves `p` letters past `q` letters has the sign `(-1) ^ (p q)`. -/
theorem sign_finAddFlip (p q : ℕ) :
    Perm.sign ((finAddFlip (m := p) (n := q)).trans (finCongr (Nat.add_comm q p))) =
      (-1) ^ (p * q) := by
  have hpow (N j : ℕ) (i : Fin N) : ((finRotate N ^ j) i : ℕ) = (i + j) % N := by
    induction j with
    | zero => simp [Nat.mod_eq_of_lt i.isLt]
    | succ j ih =>
      obtain _ | N := N
      · exact i.elim0
      rw [pow_succ', Perm.mul_apply, finRotate_apply, Fin.val_add, ih, Fin.val_one',
        Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  have hrot : (finAddFlip (m := p) (n := q)).trans (finCongr (Nat.add_comm q p)) =
      finRotate (p + q) ^ q := by
    ext k
    rw [hpow]
    induction k using Fin.addCases with
    | left i => simp [Nat.mod_eq_of_lt (show (i : ℕ) + q < p + q by omega)]
    | right j =>
      simp [show p + (j : ℕ) + q = (j : ℕ) + (p + q) by omega,
        Nat.mod_eq_of_lt (show (j : ℕ) < p + q by omega)]
  rw [hrot, map_pow, sign_finRotate, ← pow_mul]
  obtain _ | q := q
  · simp
  refine neg_one_pow_congr ?_
  have := Nat.even_mul_succ_self q
  rw [show p + (q + 1) - 1 = p + q by omega, add_mul, Nat.even_add]
  tauto

/-- A signed sum over the permutations of an index set, moved along a bijection of index sets. -/
theorem signedSum_comp_equiv [AddCommGroup A] (e : Fin m ≃ Fin n) (G : (Fin m → α) → A)
    (v : Fin n → α) :
    signedSum G (v ∘ ⇑e) = signedSum (fun u => G (u ∘ ⇑e)) v := by
  refine Fintype.sum_equiv e.permCongr _ _ fun σ => ?_
  rw [Perm.sign_permCongr]
  congr 2
  funext i
  simp

/-- The product of a signed sum in the first block of arguments and one in the second, summed
with signs, counts the product of the terms once for each pair of permutations. -/
theorem signedSum_signedSum_mul_signedSum [Ring A] (F : (Fin p → α) → A) (G : (Fin q → α) → A)
    (v : Fin (p + q) → α) :
    signedSum (fun u => signedSum F (u ∘ Fin.castAdd q) * signedSum G (u ∘ Fin.natAdd p)) v =
      (p.factorial * q.factorial) •
        signedSum (fun u => F (u ∘ Fin.castAdd q) * G (u ∘ Fin.natAdd p)) v := by
  have key (π : Perm (Fin p)) (ρ : Perm (Fin q)) :
      signedSum (fun u => (Perm.sign π • F ((u ∘ Fin.castAdd q) ∘ ⇑π)) *
        (Perm.sign ρ • G ((u ∘ Fin.natAdd p) ∘ ⇑ρ))) v =
      signedSum (fun u => F (u ∘ Fin.castAdd q) * G (u ∘ Fin.natAdd p)) v := by
    have h := signedSum_comp_perm
      (fun u : Fin (p + q) → α => F (u ∘ Fin.castAdd q) * G (u ∘ Fin.natAdd p)) v
      (finSumFinEquiv.permCongr (sumCongr π ρ))
    have hL (u : Fin (p + q) → α) :
        (u ∘ ⇑(finSumFinEquiv.permCongr (sumCongr π ρ))) ∘ Fin.castAdd q =
          (u ∘ Fin.castAdd q) ∘ ⇑π := by funext i; simp
    have hR (u : Fin (p + q) → α) :
        (u ∘ ⇑(finSumFinEquiv.permCongr (sumCongr π ρ))) ∘ Fin.natAdd p =
          (u ∘ Fin.natAdd p) ∘ ⇑ρ := by funext i; simp
    simp only [hL, hR, Perm.sign_permCongr, Perm.sign_sumCongr] at h
    calc _ = (Perm.sign π * Perm.sign ρ) •
          signedSum (fun u => F ((u ∘ Fin.castAdd q) ∘ ⇑π) * G ((u ∘ Fin.natAdd p) ∘ ⇑ρ)) v := by
            rw [signedSum, signedSum, smul_sum]
            refine sum_congr rfl fun σ _ => ?_
            simp only [Units.smul_def, smul_mul_smul_comm, Units.val_mul, smul_smul]
            rw [mul_comm]
      _ = _ := by rw [h, smul_smul, Int.units_mul_self, one_smul]
  conv_lhs => rw [signedSum]; simp only [signedSum, sum_mul, mul_sum, smul_sum]
  rw [sum_comm]
  refine (sum_congr rfl fun ρ _ => sum_comm).trans ?_
  refine (sum_congr rfl fun ρ _ => sum_congr rfl fun π _ => key π ρ).trans ?_
  simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_smul,
    mul_comm q.factorial]

end Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : Type*} [Ring A] [Algebra ℝ A] [TopologicalSpace A]

/-- The signed sum of an alternating map is a multiple of it. -/
theorem signedSum_map (a : E [⋀^Fin n]→L[ℝ] A) (v : Fin n → E) :
    signedSum a v = (n.factorial : ℝ) • a v := by
  have h (σ : Perm (Fin n)) : Perm.sign σ • a (v ∘ ⇑σ) = a v := by
    have h1 : a (v ∘ ⇑σ) = Perm.sign σ • a v := a.toAlternatingMap.map_perm v σ
    rw [h1, smul_smul, Int.units_mul_self, one_smul]
  simp [signedSum, h, Fintype.card_perm, Nat.cast_smul_eq_nsmul]

/-- An alternating map as a normalised signed sum of itself. -/
theorem eq_smul_signedSum (a : E [⋀^Fin p]→L[ℝ] A) (u : Fin p → E) :
    a u = (p.factorial : ℝ)⁻¹ • signedSum a u := by
  rw [signedSum_map, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 p.factorial_ne_zero), one_smul]

variable [IsTopologicalRing A]

/-- The value of the wedge product: a normalised signed sum over the permutations. -/
theorem wedgeAt_apply (a : E [⋀^Fin p]→L[ℝ] A) (b : E [⋀^Fin q]→L[ℝ] A) (v : Fin (p + q) → E) :
    wedgeAt a b v = ((p.factorial : ℝ) * q.factorial)⁻¹ •
      signedSum (fun u => a (u ∘ Fin.castAdd q) * b (u ∘ Fin.natAdd p)) v := by
  rw [wedgeAt, ContinuousAlternatingMap.smul_apply,
    ContinuousMultilinearMap.alternatization_apply_apply]
  rfl

/-- The wedge product of two signed sums is the signed sum of the products. -/
theorem wedgeAt_eq_signedSum {a : E [⋀^Fin p]→L[ℝ] A} {b : E [⋀^Fin q]→L[ℝ] A} {c d : ℝ}
    {G : (Fin p → E) → A} {K : (Fin q → E) → A} (ha : ∀ u, a u = c • signedSum G u)
    (hb : ∀ u, b u = d • signedSum K u) (v : Fin (p + q) → E) :
    wedgeAt a b v =
      (c * d) • signedSum (fun u => G (u ∘ Fin.castAdd q) * K (u ∘ Fin.natAdd p)) v := by
  have h : signedSum (fun u => a (u ∘ Fin.castAdd q) * b (u ∘ Fin.natAdd p)) v = (c * d) •
      signedSum (fun u => signedSum G (u ∘ Fin.castAdd q) * signedSum K (u ∘ Fin.natAdd p)) v := by
    rw [signedSum, signedSum, smul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [ha, hb, smul_mul_smul_comm, smul_comm]
  rw [wedgeAt_apply, h, signedSum_signedSum_mul_signedSum, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    smul_smul]
  congr 1
  push_cast
  field_simp

/-- The wedge product is associative, whether the values commute or not. -/
theorem wedgeAt_assoc (a : E [⋀^Fin p]→L[ℝ] A) (b : E [⋀^Fin q]→L[ℝ] A)
    (c : E [⋀^Fin r]→L[ℝ] A) (v : Fin (p + q + r) → E) :
    wedgeAt (wedgeAt a b) c v =
      wedgeAt a (wedgeAt b c) (v ∘ ⇑(finCongr (Nat.add_assoc p q r).symm)) := by
  rw [wedgeAt_eq_signedSum (fun u => wedgeAt_apply a b u) (eq_smul_signedSum c),
    wedgeAt_eq_signedSum (eq_smul_signedSum a) (fun u => wedgeAt_apply b c u),
    signedSum_comp_equiv]
  congr 1
  · simp only [mul_inv]; ring
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  beta_reduce
  rw [mul_assoc]
  congr 3
  funext i
  simp only [Function.comp_apply]
  congr 2
  ext
  simp [Nat.add_assoc]

/-- The wedge product is graded commutative where the values of the two forms commute. -/
theorem wedgeAt_comm (a : E [⋀^Fin p]→L[ℝ] A) (b : E [⋀^Fin q]→L[ℝ] A)
    (h : ∀ u w, a u * b w = b w * a u) (v : Fin (p + q) → E) :
    wedgeAt a b v = (-1 : ℝ) ^ (p * q) •
      wedgeAt b a (v ∘ ⇑(finCongr (Nat.add_comm q p))) := by
  have key := signedSum_comp_perm (fun u : Fin (p + q) → E =>
    a (u ∘ Fin.castAdd q) * b (u ∘ Fin.natAdd p)) v
      (finAddFlip.trans (finCongr (Nat.add_comm q p)))
  have hfun : (fun u : Fin (p + q) → E =>
      a ((u ∘ ⇑(finAddFlip.trans (finCongr (Nat.add_comm q p)))) ∘ Fin.castAdd q) *
        b ((u ∘ ⇑(finAddFlip.trans (finCongr (Nat.add_comm q p)))) ∘ Fin.natAdd p)) = fun u =>
      b ((u ∘ ⇑(finCongr (Nat.add_comm q p))) ∘ Fin.castAdd p) *
        a ((u ∘ ⇑(finCongr (Nat.add_comm q p))) ∘ Fin.natAdd q) := by
    funext u
    rw [h]
    congr 2 <;> funext i <;> simp
  rw [hfun, sign_finAddFlip] at key
  rw [wedgeAt_apply, wedgeAt_apply, signedSum_comp_equiv, key, smul_comm, mul_comm (q.factorial : ℝ)]
  congr 1
  rcases Nat.even_or_odd (p * q) with hpq | hpq <;> simp [hpq.neg_one_pow]

/-- The wedge product is additive in the first factor. -/
theorem wedgeAt_add_left (a a' : E [⋀^Fin p]→L[ℝ] A) (b : E [⋀^Fin q]→L[ℝ] A) :
    wedgeAt (a + a') b = wedgeAt a b + wedgeAt a' b := by
  ext v
  simp [wedgeAt_apply, signedSum, add_mul, sum_add_distrib, smul_add]

/-- The wedge product is additive in the second factor. -/
theorem wedgeAt_add_right (a : E [⋀^Fin p]→L[ℝ] A) (b b' : E [⋀^Fin q]→L[ℝ] A) :
    wedgeAt a (b + b') = wedgeAt a b + wedgeAt a b' := by
  ext v
  simp [wedgeAt_apply, signedSum, mul_add, sum_add_distrib, smul_add]

/-- The wedge product commutes with real multiples of the first factor. -/
theorem wedgeAt_smul_left (c : ℝ) (a : E [⋀^Fin p]→L[ℝ] A) (b : E [⋀^Fin q]→L[ℝ] A) :
    wedgeAt (c • a) b = c • wedgeAt a b := by
  ext v
  simp [wedgeAt_apply, signedSum, smul_sum, smul_comm c]

/-- The wedge product commutes with real multiples of the second factor. -/
theorem wedgeAt_smul_right (c : ℝ) (a : E [⋀^Fin p]→L[ℝ] A) (b : E [⋀^Fin q]→L[ℝ] A) :
    wedgeAt a (c • b) = c • wedgeAt a b := by
  ext v
  simp [wedgeAt_apply, signedSum, smul_sum, smul_comm c]

/-- The wedge product is natural in the linear maps of the arguments. -/
theorem wedgeAt_compContinuousLinearMap (a : E [⋀^Fin p]→L[ℝ] A) (b : E [⋀^Fin q]→L[ℝ] A)
    (L : F →L[ℝ] E) :
    wedgeAt (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) =
      (wedgeAt a b).compContinuousLinearMap L := by
  ext v
  simp [wedgeAt_apply, signedSum, Function.comp_def]

/-- A continuous homomorphism of the algebras of values carries wedge products to wedge
products. -/
theorem map_wedgeAt {B : Type*} [Ring B] [Algebra ℝ B] [TopologicalSpace B] [IsTopologicalRing B]
    (f : A →A[ℝ] B) (a : E [⋀^Fin p]→L[ℝ] A) (b : E [⋀^Fin q]→L[ℝ] A) :
    wedgeAt (f.toContinuousLinearMap.compContinuousAlternatingMap a)
      (f.toContinuousLinearMap.compContinuousAlternatingMap b) =
        f.toContinuousLinearMap.compContinuousAlternatingMap (wedgeAt a b) := by
  ext v
  simp [wedgeAt_apply, signedSum, map_sum, Units.smul_def]

/-- The wedge product of a form and a constant: the values are multiplied by it on the right. -/
theorem wedgeAt_const_right (a : E [⋀^Fin p]→L[ℝ] A) (c : A) (v : Fin p → E) :
    wedgeAt a (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) c) v = a v * c := by
  have h : signedSum (fun u : Fin p → E => a u * c) v = signedSum a v * c := by
    rw [signedSum, signedSum, sum_mul]
    exact sum_congr rfl fun σ _ => (smul_mul_assoc _ _ _).symm
  refine (wedgeAt_apply (q := 0) a _ v).trans ?_
  rw [eq_smul_signedSum a v, smul_mul_assoc, ← h, Nat.factorial_zero, Nat.cast_one, mul_one]
  rfl

/-- The wedge product of a constant and a form: the values are multiplied by it on the left. -/
theorem wedgeAt_const_left (c : A) (b : E [⋀^Fin q]→L[ℝ] A) (v : Fin (0 + q) → E) :
    wedgeAt (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) c) b v =
      c * b (v ∘ ⇑(finCongr (Nat.zero_add q).symm)) := by
  have h : signedSum (fun u : Fin q → E => c * b u) (v ∘ ⇑(finCongr (Nat.zero_add q).symm)) =
      c * signedSum b (v ∘ ⇑(finCongr (Nat.zero_add q).symm)) := by
    rw [signedSum, signedSum, mul_sum]
    exact sum_congr rfl fun σ _ => (mul_smul_comm _ _ _).symm
  rw [wedgeAt_apply, eq_smul_signedSum b, mul_smul_comm, ← h, signedSum_comp_equiv,
    Nat.factorial_zero, Nat.cast_one, one_mul]
  congr 2
  funext u
  refine congrArg (c * b ·) (funext fun i => congrArg u (Fin.ext ?_))
  simp

section Manifold

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [ChartedSpace H X]

/-- The wedge product of forms on a manifold is associative, whether the values commute or not. -/
theorem wedgeForms_assoc (α : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] A)
    (β : (x : X) → TangentSpace J x [⋀^Fin q]→L[ℝ] A)
    (γ : (x : X) → TangentSpace J x [⋀^Fin r]→L[ℝ] A) (x : X)
    (v : Fin (p + q + r) → TangentSpace J x) :
    wedgeForms (wedgeForms α β) γ x v =
      wedgeForms α (wedgeForms β γ) x (v ∘ ⇑(finCongr (Nat.add_assoc p q r).symm)) :=
  wedgeAt_assoc (E := E) (α x) (β x) (γ x) v

/-- The wedge product of forms on a manifold is graded commutative where their values commute. -/
theorem wedgeForms_comm (α : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] A)
    (β : (x : X) → TangentSpace J x [⋀^Fin q]→L[ℝ] A)
    (h : ∀ x u w, α x u * β x w = β x w * α x u) (x : X)
    (v : Fin (p + q) → TangentSpace J x) :
    wedgeForms α β x v = (-1 : ℝ) ^ (p * q) •
      wedgeForms β α x (v ∘ ⇑(finCongr (Nat.add_comm q p))) :=
  wedgeAt_comm (E := E) (α x) (β x) (h x) v

/-- The wedge product of forms on a manifold is additive in the first factor. -/
theorem wedgeForms_add_left (α α' : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] A)
    (β : (x : X) → TangentSpace J x [⋀^Fin q]→L[ℝ] A) :
    wedgeForms (α + α') β = wedgeForms α β + wedgeForms α' β :=
  funext fun x => wedgeAt_add_left (E := E) (α x) (α' x) (β x)

/-- The wedge product of forms on a manifold is additive in the second factor. -/
theorem wedgeForms_add_right (α : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] A)
    (β β' : (x : X) → TangentSpace J x [⋀^Fin q]→L[ℝ] A) :
    wedgeForms α (β + β') = wedgeForms α β + wedgeForms α β' :=
  funext fun x => wedgeAt_add_right (E := E) (α x) (β x) (β' x)

end Manifold

end FurtherNotions.TopologicalWedge
