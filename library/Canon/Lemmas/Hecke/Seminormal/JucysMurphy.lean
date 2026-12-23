import Canon.Lemmas.Hecke.Seminormal.Module

/-!
# Jucys–Murphy elements on the seminormal modules

The additive Jucys–Murphy elements of the Hecke algebra with the relation
`T ^ 2 = (q - 1) T + q` are `L_0 = 0` and `L_(j+1) = q⁻¹ (T_j L_j T_j + T_j)`
(`HeckeAlgebraB.Seminormal.jm`); at `q = 1` they are the sums of transpositions `(i, j)`, `i < j`,
of the symmetric group. On the seminormal module of a convex set of cells in which every
standard filling starts at a cell of content zero, for instance a Young diagram, the element
`L_j` multiplies a standard filling by the quantum integer of the content of its `j`-th cell
(`rep_jm_single`).

The file also gives the value of a generator on a standard filling, according to whether the
filling with the two entries exchanged is standard.
-/

namespace HeckeAlgebraB

namespace Seminormal

open TensorRep

variable {k : Type*} [Field k]

section Coefficients

variable {I : Type*}

/-- An identity between the seminormal coefficients at two letters of distinct weights, used for
the eigenvalues of the Jucys–Murphy elements: the diagonal part. -/
theorem wA_sq_mul_add (q : k) (w : I → k) {a b : I} (h : w a ≠ w b) :
    wA q w a b * wA q w a b * w a + wB q w a b * wB q w b a * w b + wA q w a b = q * w b := by
  have h₁ : w b - w a ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have h₂ : w a - w b ≠ 0 := sub_ne_zero.2 h
  unfold wB wA
  field_simp
  ring

/-- An identity between the seminormal coefficients at two letters of distinct weights, used for
the eigenvalues of the Jucys–Murphy elements: the off-diagonal part. -/
theorem wA_mul_wB_add (q : k) (w : I → k) {a b : I} (h : w a ≠ w b) :
    wA q w a b * wB q w a b * w a + wA q w b a * wB q w a b * w b + wB q w a b = 0 := by
  have h₁ : w b - w a ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have h₂ : w a - w b ≠ 0 := sub_ne_zero.2 h
  unfold wB wA
  field_simp
  ring

end Coefficients

section Action

variable {q : k} {D : Finset (ℕ × ℕ)} {m : ℕ}

/-- The value of a generator on a standard filling for which the filling with the two entries
exchanged is standard. -/
theorem sop_single_of_isStd (i : Fin (m - 1)) (t : Std D m)
    (h : IsStd D (t.1 ∘ Equiv.swap (posL i) (posR i))) :
    sop q D m i (Finsupp.single t 1) =
      wA q (wt q) (t.1 (posL i)) (t.1 (posR i)) • Finsupp.single t 1 +
        wB q (wt q) (t.1 (posL i)) (t.1 (posR i)) •
          Finsupp.single (⟨_, h⟩ : Std D m) 1 := by
  rw [sop_single]
  simp only [fop, xop_bas, map_add, map_smul, toStd_bas_of_isStd D m t.2,
    toStd_bas_of_isStd D m h]

/-- The value of a generator on a standard filling for which the filling with the two entries
exchanged is not standard. -/
theorem sop_single_of_not_isStd (i : Fin (m - 1)) (t : Std D m)
    (h : ¬ IsStd D (t.1 ∘ Equiv.swap (posL i) (posR i))) :
    sop q D m i (Finsupp.single t 1) =
      wA q (wt q) (t.1 (posL i)) (t.1 (posR i)) • Finsupp.single t 1 := by
  rw [sop_single]
  simp only [fop, xop_bas, map_add, map_smul, toStd_bas_of_isStd D m t.2,
    toStd_bas_of_not_isStd D m h, smul_zero, add_zero]

/-- If exchanging two consecutive entries of a standard filling of a convex set does not give a
standard filling, one of the two off-diagonal coefficients vanishes. -/
theorem wB_mul_wB_eq_zero (hq : IsGeneric q) (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    (i : Fin (m - 1)) (t : Std D m) (h : ¬ IsStd D (t.1 ∘ Equiv.swap (posL i) (posR i))) :
    wB q (wt q) (t.1 (posL i)) (t.1 (posR i)) * wB q (wt q) (t.1 (posR i)) (t.1 (posL i)) = 0 := by
  have hle : t.1 (posL i) ≤ t.1 (posR i) := by
    by_contra hcon
    exact h (t.2.comp_swap (posR_val_eq i) hcon)
  rcases t.2.content_of_le hD (posR_val_eq i) hle with h' | h'
  · rw [wB_wt_eq_zero hq (a := t.1 (posR i)) (b := t.1 (posL i)) h', mul_zero]
  · rw [wB_wt_eq_zero hq (a := t.1 (posL i)) (b := t.1 (posR i)) (by omega), zero_mul]

/-- If exchanging two consecutive entries of a standard filling gives a standard filling, the
off-diagonal coefficient does not vanish. -/
theorem wB_ne_zero_of_isStd (hq : IsGeneric q) (i : Fin (m - 1)) (t : Std D m)
    (h : IsStd D (t.1 ∘ Equiv.swap (posL i) (posR i))) :
    wB q (wt q) (t.1 (posL i)) (t.1 (posR i)) ≠ 0 := by
  have h1 : ¬ t.1 (posL i) ≤ t.1 (posR i) := h.not_le_of_comp_swap (posR_val_eq i)
  have h2 : ¬ t.1 (posR i) ≤ t.1 (posL i) := t.2.not_le (posR_val_eq i)
  have hc : content (t.1 (posL i)) ≠ content (t.1 (posR i)) ∧
      content (t.1 (posL i)) ≠ content (t.1 (posR i)) + 1 := by
    rw [Prod.le_def] at h1 h2
    simp only [content]
    constructor <;> omega
  have hw : wt q (t.1 (posL i)) ≠ wt q (t.1 (posR i)) := wt_ne_of_content_ne hq hc.1
  rw [wB_eq q (wt q) hw]
  refine div_ne_zero ?_ (sub_ne_zero.2 (Ne.symm hw))
  intro h0
  have h3 : wt q (t.1 (posL i)) = qInt q (content (t.1 (posR i)) + 1) := by
    rw [qInt_add_one hq.1]
    unfold wt at h0 ⊢
    linear_combination -h0
  exact hc.2 (hq.qInt_injective h3)

end Action

section JucysMurphy

/-- The `j`-th generator of the Hecke algebra on `m` strands as a function of a natural number
`j`: zero when there is no such generator. -/
noncomputable def tg (q : k) (m j : ℕ) : HeckeAlgebraB k (q - 1) q m :=
  if h : j < m - 1 then T (q - 1) q ⟨j, h⟩ else 0

/-- The additive Jucys–Murphy elements of the Hecke algebra on `m` strands: `L_0 = 0` and
`L_(j+1) = q⁻¹ (T_j L_j T_j + T_j)`. -/
noncomputable def jm (q : k) (m : ℕ) : ℕ → HeckeAlgebraB k (q - 1) q m
  | 0 => 0
  | j + 1 => q⁻¹ • (tg q m j * jm q m j * tg q m j + tg q m j)

/-- The first Jucys–Murphy element is zero. -/
theorem jm_zero (q : k) (m : ℕ) : jm q m 0 = 0 := rfl

/-- The recursion of the Jucys–Murphy elements. -/
theorem jm_succ (q : k) (m j : ℕ) :
    jm q m (j + 1) = q⁻¹ • (tg q m j * jm q m j * tg q m j + tg q m j) := rfl

variable {q : k} {D : Finset (ℕ × ℕ)} {m : ℕ}

/-- On the seminormal module of a convex set of cells all of whose standard fillings start at a
cell of content zero, the `j`-th Jucys–Murphy element multiplies a standard filling by the
weight of its `j`-th cell. -/
theorem rep_jm_single (hq : IsGeneric q) (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    (h0 : ∀ (t : Std D m) (i : Fin m), i.val = 0 → content (t.1 i) = 0) (j : ℕ) (hj : j < m)
    (t : Std D m) :
    rep hq hD m (jm q m j) (Finsupp.single t 1) = wt q (t.1 ⟨j, hj⟩) • Finsupp.single t 1 := by
  induction j generalizing t with
  | zero =>
    rw [jm_zero, map_zero, LinearMap.zero_apply, wt, h0 t ⟨0, hj⟩ rfl, qInt_zero, zero_smul]
  | succ j ih =>
    have hj' : j < m - 1 := by omega
    have htg : tg q m j = T (q - 1) q ⟨j, hj'⟩ := by simp [tg, hj']
    set i : Fin (m - 1) := ⟨j, hj'⟩ with hi
    have hL : (⟨j, by omega⟩ : Fin m) = posL i := rfl
    have hR : (⟨j + 1, hj⟩ : Fin m) = posR i := rfl
    have hw : wt q (t.1 (posL i)) ≠ wt q (t.1 (posR i)) := wt_ne hq hD t (posR_val_eq i)
    rw [jm_succ, htg, map_smul, map_add, map_mul, map_mul, rep_T, LinearMap.smul_apply,
      LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, hR]
    by_cases hs : IsStd D (t.1 ∘ Equiv.swap (posL i) (posR i))
    · have hs' : IsStd D ((t.1 ∘ Equiv.swap (posL i) (posR i)) ∘ Equiv.swap (posL i) (posR i)) := by
        rw [comp_swap_swap]
        exact t.2
      have ht'' : (⟨_, hs'⟩ : Std D m) = t := Subtype.ext (comp_swap_swap _ _ _)
      have e1 := sop_single_of_isStd (q := q) i t hs
      have e2 := sop_single_of_isStd (q := q) i (⟨_, hs⟩ : Std D m) hs'
      rw [ht''] at e2
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at e2
      have ih1 := ih (by omega) t
      have ih2 := ih (by omega) (⟨_, hs⟩ : Std D m)
      rw [hL] at ih1 ih2
      simp only [Function.comp_apply, Equiv.swap_apply_left] at ih2
      rw [e1, map_add, map_smul, map_smul, ih1, ih2, map_add, map_smul, map_smul, map_smul,
        map_smul, e1, e2]
      have J1 := wA_sq_mul_add q (wt q) hw
      have J2 := wA_mul_wB_add q (wt q) hw
      have hq0 : q ≠ 0 := hq.1
      rw [inv_smul_eq_iff₀ hq0]
      linear_combination (norm := module) J1 • Finsupp.single t (1 : k) +
        J2 • Finsupp.single (⟨_, hs⟩ : Std D m) (1 : k)
    · have e1 := sop_single_of_not_isStd (q := q) i t hs
      have ih1 := ih (by omega) t
      rw [hL] at ih1
      rw [e1, map_smul, ih1, map_smul, map_smul, e1]
      have J1 := wA_sq_mul_add q (wt q) hw
      rw [wB_mul_wB_eq_zero hq hD i t hs, zero_mul, add_zero] at J1
      have hq0 : q ≠ 0 := hq.1
      rw [inv_smul_eq_iff₀ hq0]
      linear_combination (norm := module) J1 • Finsupp.single t (1 : k)

end JucysMurphy

end Seminormal

end HeckeAlgebraB
