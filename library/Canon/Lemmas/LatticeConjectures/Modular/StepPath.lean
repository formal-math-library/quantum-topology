import Canon.Lemmas.LatticeConjectures.Modular.OrderedProduct

/-!
# Paths of states through products of steps

An entry of an ordered product is a sum over the paths of intermediate indices. So a non-zero
entry has a path of non-zero steps, and two site products differ at an entry only when some path
of non-zero steps meets a step at which they differ.

## Main results

* `LatticeConjectures.Modular.sum_prod_path`: the sum over the paths with given ends.
* `LatticeConjectures.Modular.exists_path_of_siteProduct_ne_zero`.
* `LatticeConjectures.Modular.exists_path_of_siteProduct_ne`.
-/

namespace LatticeConjectures.Modular

variable {ι S J R : Type*}

section Sum

variable [Fintype J] [DecidableEq J] [CommSemiring R]

/-- The sum over the paths with given ends of the products of their steps is the entry of the
product, the first step on the right. -/
theorem sum_prod_path : ∀ {m : ℕ} (W : Fin m → Matrix J J R) (a z : J),
    (∑ w : Fin (m + 1) → J,
      if w 0 = a ∧ w (Fin.last m) = z then ∏ i, W i (w i.succ) (w i.castSucc) else 0) =
      (List.ofFn W).reverse.prod z a := by
  intro m
  induction m with
  | zero =>
    intro W a z
    rw [← (Equiv.funUnique (Fin 1) J).symm.sum_comp]
    simp [Matrix.one_apply, ite_and, eq_comm (a := z)]
  | succ m ih =>
    intro W a z
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton, Matrix.mul_apply,
      ← (Fin.consEquiv fun _ : Fin (m + 1 + 1) => J).sum_comp, Fintype.sum_prod_type]
    simp only [← ih, Finset.sum_mul, ← Fin.succ_last, Fin.consEquiv_apply, Fin.cons_zero,
      Fin.cons_succ, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.castSucc_succ]
    rw [Fintype.sum_eq_single a fun x hx => Finset.sum_eq_zero fun w _ =>
      if_neg fun h => hx h.1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fintype.sum_eq_single (w 0) fun x hx => by rw [if_neg fun h => hx h.1.symm, zero_mul]]
    by_cases h : w (Fin.last m) = z <;> simp [h, mul_comm]

/-- Steps that are a scalar off a given set come out of the product of a list. -/
theorem prod_map_eq_smul_filter {α : Type*} (q : α → Bool) (c : α → R) (W : α → Matrix J J R)
    (hW : ∀ i, q i = false → W i = c i • 1) : ∀ l : List α,
    (l.map W).reverse.prod =
      ((l.filter fun i => !q i).map c).prod • ((l.filter q).map W).reverse.prod := by
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, ih]
    cases hi : q i
    · simp [hi, hW i hi, smul_smul]
    · simp [hi, List.prod_append]

end Sum

section Site

variable [DecidableEq ι] [Fintype S] [DecidableEq S] [CommSemiring R]

/-- A non-zero entry of a site product has a path of non-zero steps, which stands still away from
the site. -/
theorem exists_path_of_siteProduct_ne_zero : ∀ {m : ℕ} (w : Fin m → ι)
    (A : Fin m → Matrix S S R) (u : ι) {y' y : S}, siteProduct w A u y' y ≠ 0 →
      ∃ Y : Fin (m + 1) → S, Y 0 = y ∧ Y (Fin.last m) = y' ∧
        ∀ i, (w i = u → A i (Y i.succ) (Y i.castSucc) ≠ 0) ∧
          (w i ≠ u → Y i.succ = Y i.castSucc) := by
  intro m
  induction m with
  | zero =>
    intro w A u y' y h
    refine ⟨fun _ => y, rfl, ?_, fun i => i.elim0⟩
    by_contra hne
    exact h (by simp [siteProduct, Ne.symm hne])
  | succ m ih =>
    intro w A u y' y h
    rw [siteProduct_succ, Matrix.mul_apply] at h
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨Y, h0, h1, h2⟩ := ih _ _ u (left_ne_zero_of_mul hz)
    refine ⟨Fin.cons y Y, Fin.cons_zero _ _, by rw [← Fin.succ_last, Fin.cons_succ, h1],
      fun i => ?_⟩
    cases i using Fin.cases with
    | zero =>
      have hz' := right_ne_zero_of_mul hz
      constructor
      · intro hw
        rw [if_pos hw] at hz'
        simpa [h0] using hz'
      · intro hw
        rw [if_neg hw] at hz'
        by_contra hne
        exact hz' (Matrix.one_apply_ne (by simpa [h0] using hne))
    | succ i => simpa using h2 i

/-- When a site product changes at an entry as some entries of its factors are replaced by zero,
a path of non-zero steps passes a replaced one. -/
theorem exists_path_of_siteProduct_ne : ∀ {m : ℕ} (w : Fin m → ι)
    (A A' : Fin m → Matrix S S R), (∀ i z' z, A' i z' z = 0 ∨ A' i z' z = A i z' z) →
    ∀ (u : ι) {y' y : S}, siteProduct w A u y' y ≠ siteProduct w A' u y' y →
      ∃ Y : Fin (m + 1) → S, Y 0 = y ∧ Y (Fin.last m) = y' ∧
        (∀ i, (w i = u → A i (Y i.succ) (Y i.castSucc) ≠ 0) ∧
          (w i ≠ u → Y i.succ = Y i.castSucc)) ∧
        ∃ i, w i = u ∧ A' i (Y i.succ) (Y i.castSucc) ≠ A i (Y i.succ) (Y i.castSucc) := by
  intro m
  induction m with
  | zero =>
    intro w A A' _ u y' y h
    exact absurd (by simp [siteProduct]) h
  | succ m ih =>
    intro w A A' hA u y' y h
    rw [siteProduct_succ, siteProduct_succ, Matrix.mul_apply, Matrix.mul_apply] at h
    obtain ⟨z, hz⟩ := not_forall.1 fun hall => h (Finset.sum_congr rfl fun z _ => hall z)
    by_cases hF : (if w 0 = u then A' 0 else 1) z y = (if w 0 = u then A 0 else 1) z y
    · rw [hF] at hz
      have hne : (if w 0 = u then A 0 else 1) z y ≠ 0 := fun e => hz (by rw [e, mul_zero, mul_zero])
      obtain ⟨Y, h0, h1, h2, i, hi, hi'⟩ := ih (fun i => w i.succ) (fun i => A i.succ)
        (fun i => A' i.succ) (fun i => hA i.succ) u fun e => hz (by rw [e])
      refine ⟨Fin.cons y Y, Fin.cons_zero _ _, by rw [← Fin.succ_last, Fin.cons_succ, h1],
        fun i => ?_, i.succ, hi, by simpa using hi'⟩
      cases i using Fin.cases with
      | zero =>
        constructor
        · intro hw
          rw [if_pos hw] at hne
          simpa [h0] using hne
        · intro hw
          rw [if_neg hw] at hne
          by_contra e
          exact hne (Matrix.one_apply_ne (by simpa [h0] using e))
      | succ i => simpa using h2 i
    · by_cases hw : w 0 = u
      · rw [if_pos hw, if_pos hw] at hF hz
        have h0' := (hA 0 z y).resolve_right hF
        rw [h0', mul_zero] at hz
        obtain ⟨Y, h0, h1, h2⟩ := exists_path_of_siteProduct_ne_zero (fun i => w i.succ)
          (fun i => A i.succ) u (left_ne_zero_of_mul hz)
        refine ⟨Fin.cons y Y, Fin.cons_zero _ _, by rw [← Fin.succ_last, Fin.cons_succ, h1],
          fun i => ?_, 0, hw, by simpa [h0] using hF⟩
        cases i using Fin.cases with
        | zero =>
          exact ⟨fun _ => by simpa [h0] using right_ne_zero_of_mul hz, fun e => absurd hw e⟩
        | succ i => simpa using h2 i
      · exact absurd (by rw [if_neg hw, if_neg hw]) hF

end Site

end LatticeConjectures.Modular
