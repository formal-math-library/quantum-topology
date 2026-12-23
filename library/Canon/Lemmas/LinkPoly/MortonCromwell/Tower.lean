import Canon.Lemmas.Hecke.ConditionalExpectation
import Canon.Lemmas.LinkPoly.MortonCromwell.Trace
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Closing the last strands of an element of the Hecke algebra

Summing the diagonal coefficients in the last letters of the action of an element of the Hecke
algebra, with the weights of the letters, gives the action of an element of a smaller Hecke
algebra, when the weights have the Markov property.
-/

namespace LinkPoly.MortonCromwell

open HeckeAlgebraB HeckeAlgebraB.TensorRep HeckeAlgebraB.Induced

variable {K : Type*} [Field K] {N : ℕ}

/-- The scaled representation of an element of the smaller algebra commutes with appending a
letter. -/
theorem scaledRep_incl_app (s : K) (hs : s ≠ 0) {n : ℕ}
    (x : HeckeAlgebraB K (s - s⁻¹) 1 n) (i : Fin N) (y : (Fin n → Fin N) →₀ K) :
    scaledRep N s hs (n + 1) (incl (s - s⁻¹) 1 (Nat.le_succ n) x) (app n i y) =
      app n i (scaledRep N s hs n x y) := by
  induction x using Induced.induction_left generalizing y with
  | h1 => simp
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | hmul j x hx =>
    rw [map_mul, map_mul, incl_T, scaledRep_T, map_mul, scaledRep_T, Module.End.mul_apply, hx,
      Module.End.mul_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    exact congrArg _ (op_app _ s _ i (posL j) (posR j) _)

/-- **Closing the last strand.** Let `d` be weights with `∑ i, d i * alpha a i = s * t` for every
letter `a`.  The weighted sum over the last letter of the coefficients of the action of an element
on one more strand is the action of an element. -/
theorem exists_close_last (s : K) (hs : s ≠ 0) (d : Fin N → K) (t : K)
    (ht : ∀ a, ∑ i, d i * alpha (s * s) (fun _ => s * s) a i = s * t) {m : ℕ}
    (u : HeckeAlgebraB K (s - s⁻¹) 1 (m + 1 + 1)) :
    ∃ v : HeckeAlgebraB K (s - s⁻¹) 1 (m + 1), ∀ f g : Fin (m + 1) → Fin N,
      ∑ i, d i * scaledRep N s hs (m + 1 + 1) u (bas (Fin.snoc g i : Fin (m + 1 + 1) → Fin N))
        (Fin.snoc f i) = scaledRep N s hs (m + 1) v (bas g) f := by
  classical
  induction u using Induced.induction_up with
  | hup x =>
    refine ⟨(∑ i, d i) • x, fun f g => ?_⟩
    rw [map_smul, LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [up, ← app_bas, scaledRep_incl_app, app_apply_snoc]
  | hmid x y =>
    refine ⟨t • (x * y), fun f g => ?_⟩
    have hgen : gen (m + 1) m =
        T (s - s⁻¹) 1 (n := m + 1 + 1) (Fin.last m : Fin (m + 1 + 1 - 1)) := by
      rw [gen_of_lt (Nat.lt_succ_self m)]
      rfl
    have hL : (posL (Fin.last m : Fin (m + 1 + 1 - 1)) : Fin (m + 1 + 1)) =
        (Fin.last m).castSucc := rfl
    have hR : (posR (Fin.last m : Fin (m + 1 + 1 - 1)) : Fin (m + 1 + 1)) = Fin.last (m + 1) :=
      rfl
    have hx : ∀ (h : Fin (m + 1) → Fin N) (i : Fin N),
        scaledRep N s hs (m + 1 + 1) (up m x * gen (m + 1) m)
          (bas (Fin.snoc h i : Fin (m + 1 + 1) → Fin N)) (Fin.snoc f i) =
        s⁻¹ * alpha (s * s) (fun _ => s * s) (h (Fin.last m)) i *
          scaledRep N s hs (m + 1) x (bas h) f := by
      intro h i
      rw [map_mul, hgen, scaledRep_T, Module.End.mul_apply, LinearMap.smul_apply, op_bas, hL, hR,
        Fin.snoc_castSucc, Fin.snoc_last, map_smul, map_add, map_smul, map_smul,
        Finsupp.smul_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, up, ← app_bas, scaledRep_incl_app, app_apply_snoc]
      suffices h0 : beta s (h (Fin.last m)) i *
          scaledRep N s hs (m + 1 + 1) (incl (s - s⁻¹) 1 (Nat.le_succ (m + 1)) x)
            (bas ((Fin.snoc h i : Fin (m + 1 + 1) → Fin N) ∘
              Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)))) (Fin.snoc f i) = 0 by
        rw [h0, add_zero, mul_assoc]
      by_cases hai : h (Fin.last m) = i
      · rw [hai, beta_self, zero_mul]
      · set g' : Fin (m + 1 + 1) → Fin N := (Fin.snoc h i : Fin (m + 1 + 1) → Fin N) ∘
          Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) with hg
        have hg1 : g' = Fin.snoc (Fin.init g') (g' (Fin.last (m + 1))) :=
          (Fin.snoc_init_self g').symm
        have hg2 : g' (Fin.last (m + 1)) = h (Fin.last m) := by
          rw [hg]
          simp
        rw [hg1, ← app_bas, scaledRep_incl_app, app_apply_of_ne, mul_zero]
        rw [Fin.snoc_last, hg2]
        exact fun e => hai e.symm
    have hy : ∀ i : Fin N,
        scaledRep N s hs (m + 1 + 1) (up m x * gen (m + 1) m * up m y)
            (bas (Fin.snoc g i : Fin (m + 1 + 1) → Fin N)) (Fin.snoc f i) =
          ∑ h : Fin (m + 1) → Fin N, scaledRep N s hs (m + 1) y (bas g) h *
            (s⁻¹ * alpha (s * s) (fun _ => s * s) (h (Fin.last m)) i *
              scaledRep N s hs (m + 1) x (bas h) f) := by
      intro i
      have e : scaledRep N s hs (m + 1 + 1) (up m y)
          (bas (Fin.snoc g i : Fin (m + 1 + 1) → Fin N)) =
            app (m + 1) i (scaledRep N s hs (m + 1) y (bas g)) := by
        rw [up, ← app_bas, scaledRep_incl_app]
      rw [map_mul, Module.End.mul_apply, e]
      generalize scaledRep N s hs (m + 1) y (bas g) = z
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z z' hz hz' =>
        simp only [map_add, Finsupp.add_apply, hz, hz', add_mul, Finset.sum_add_distrib]
      | single h r =>
        have h' : (Finsupp.single h r : (Fin (m + 1) → Fin N) →₀ K) = r • bas h := by simp [bas]
        rw [h', map_smul, map_smul, app_bas, Finsupp.smul_apply, smul_eq_mul, hx,
          Finset.sum_eq_single h]
        · simp [bas_apply]
        · intro b _ hb
          simp [bas_apply, Ne.symm hb]
        · simp
    simp only [hy, Finset.mul_sum]
    rw [Finset.sum_comm, map_smul, map_mul, LinearMap.smul_apply, Module.End.mul_apply,
      Finsupp.smul_apply, smul_eq_mul, apply_eq_sum,
      Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hst : ∑ i, d i * (s⁻¹ * alpha (s * s) (fun _ => s * s) (h (Fin.last m)) i) = t := by
      simp only [mul_left_comm (d _) s⁻¹]
      rw [← Finset.mul_sum, ht, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
    conv_rhs => rw [← hst, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  | hadd x y hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨v', hv'⟩ := hy
    refine ⟨v + v', fun f g => ?_⟩
    simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, mul_add, Finset.sum_add_distrib,
      hv, hv']

/-- **Closing several strands.** The weighted sum over the last `k` letters of the coefficients of
the action of an element is the action of an element on the first strands. -/
theorem exists_close (s : K) (hs : s ≠ 0) (d : Fin N → K) (t : K)
    (ht : ∀ a, ∑ i, d i * alpha (s * s) (fun _ => s * s) a i = s * t) (m : ℕ) :
    ∀ (k : ℕ) (u : HeckeAlgebraB K (s - s⁻¹) 1 (m + 1 + k)),
      ∃ v : HeckeAlgebraB K (s - s⁻¹) 1 (m + 1), ∀ f g : Fin (m + 1) → Fin N,
        ∑ r : Fin k → Fin N, (∏ j, d (r j)) *
          scaledRep N s hs (m + 1 + k) u (bas (Fin.append g r)) (Fin.append f r) =
            scaledRep N s hs (m + 1) v (bas g) f
  | 0, u => ⟨u, fun f g => by
      rw [Fintype.sum_unique]
      simp [Fin.append_right_nil]⟩
  | k + 1, u => by
    obtain ⟨m', hm'⟩ : ∃ m', m + 1 + k = m' + 1 := ⟨m + k, by omega⟩
    have step : ∀ (M : ℕ) (_ : M = m' + 1) (u : HeckeAlgebraB K (s - s⁻¹) 1 (M + 1)),
        ∃ v : HeckeAlgebraB K (s - s⁻¹) 1 M, ∀ f g : Fin M → Fin N,
          ∑ i, d i * scaledRep N s hs (M + 1) u (bas (Fin.snoc g i : Fin (M + 1) → Fin N))
            (Fin.snoc f i) = scaledRep N s hs M v (bas g) f := by
      intro M hM
      subst hM
      exact exists_close_last s hs d t ht
    obtain ⟨u', hu'⟩ := step (m + 1 + k) hm' u
    obtain ⟨v, hv⟩ := exists_close s hs d t ht m k u'
    refine ⟨v, fun f g => ?_⟩
    rw [← hv, ← (Fin.snocEquiv fun _ : Fin (k + 1) => Fin N).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← hu', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : (Fin.snocEquiv fun _ : Fin (k + 1) => Fin N) (i, r) =
        (Fin.snoc r i : Fin (k + 1) → Fin N) := rfl
    rw [h, Fin.append_snoc, Fin.append_snoc, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    ring_nf!

end LinkPoly.MortonCromwell
