import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Schur.Basis
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Schur.Box

/-!
# From one bundle of Grassmannians to that of smaller rank

Pull a class on the bundle of Grassmannians of rank `n + 1` back to the flags with steps of ranks
`n` and `n + 1`, and integrate it over the lines in the quotient by the bundle of rank `n`. This
takes the Schur function of a partition whose first part is the largest possible one, `c - n - 1`,
to that of the partition without this part. It takes the other Schur functions to zero. So the
complex of these maps is exact, if the rank `c` of the whole bundle is positive.

## Main results

* `WebsterWilliamson.Schur.map_sum_jtDet_of_top`: the values of the map.
* `WebsterWilliamson.Schur.raise_exact`: the complex is exact.
-/

open Polynomial JacobiTrudi

namespace WebsterWilliamson.Schur

variable {n : ℕ}

section Determinant

variable {R : Type*} [CommRing R] (h : ℕ → R)

/-- The complete symmetric functions with one more variable `X`. -/
noncomputable def withVariable (k : ℕ) : R[X] :=
  ∑ j ∈ Finset.range (k + 1), X ^ j * C (h (k - j))

theorem withVariable_succ (k : ℕ) :
    withVariable h (k + 1) = C (h (k + 1)) + X * withVariable h k := by
  rw [withVariable, Finset.sum_range_succ', withVariable, Finset.mul_sum, add_comm]
  simp [pow_succ', mul_assoc]

theorem extend_withVariable_succ (p : ℤ) :
    extend (withVariable h) (p + 1) = C (extend h (p + 1)) + X * extend (withVariable h) p := by
  obtain hp | hp := lt_or_ge p 0
  · obtain hp' | rfl := lt_or_eq_of_le (show p ≤ -1 by omega)
    · simp [extend_of_neg _ hp, extend_of_neg _ (show p + 1 < 0 by omega)]
    · simp [extend, withVariable]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    have := withVariable_succ h k
    simpa [extend, show (0 : ℤ) ≤ k + 1 by omega] using this

theorem natDegree_extend_withVariable_le {p : ℤ} {d : ℕ} (hp : p ≤ d) :
    (extend (withVariable h) p).natDegree ≤ d ∧
      (extend (withVariable h) p).coeff d = if p = d then h 0 else 0 := by
  obtain hp' | hp' := lt_or_ge p 0
  · simp [extend_of_neg _ hp', show p ≠ d by omega]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hp'
    have hk : k ≤ d := by omega
    rw [extend_natCast, withVariable]
    refine ⟨natDegree_sum_le_of_forall_le _ _ fun j hj ↦ (natDegree_mul_C_le _ _).trans
      ((natDegree_X_pow_le j).trans (by have := Finset.mem_range.1 hj; omega)), ?_⟩
    rw [finsetSum_coeff]
    simp only [coeff_mul_C, coeff_X_pow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_range, Nat.cast_inj]
    obtain rfl | hk := hk.eq_or_lt
    · simp
    · rw [if_neg (by omega), if_neg (by omega)]

theorem jtDet_withVariable {d : ℕ} {b : Fin (n + 1) → ℕ} (hb : Antitone b) (hd : b 0 ≤ d) :
    (jtDet (withVariable h) b).natDegree ≤ d ∧ (jtDet (withVariable h) b).coeff d =
      if b 0 = d then h 0 * jtDet h fun j ↦ b j.succ else 0 := by
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R[X] := Matrix.of fun i ↦
    Fin.cons (extend (withVariable h) ((b i : ℤ) - i))
      fun j : Fin n ↦ C (extend h ((b i : ℤ) - i + j + 1))
  have hB : jtDet (withVariable h) b = B.det :=
    Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ ↦ X) (fun i ↦ by simp [B]) fun i j ↦ by
      simpa [B, add_assoc] using extend_withVariable_succ h ((b i : ℤ) - i + j)
  let m (i : Fin (n + 1)) : R :=
    (Matrix.of fun k j : Fin n ↦
      extend h ((b (i.succAbove k) : ℤ) - (i.succAbove k : ℕ) + j + 1)).det
  have hm (i : Fin (n + 1)) : (B.submatrix i.succAbove Fin.succ).det = C (m i) := by
    rw [RingHom.map_det]
    rfl
  have hi (i : Fin (n + 1)) : (b i : ℤ) - i ≤ d ∧ ((b i : ℤ) - i = d ↔ i = 0 ∧ b 0 = d) := by
    have h₁ := hb (Fin.zero_le i)
    have h₂ : i = 0 ↔ (i : ℕ) = 0 := Fin.ext_iff
    refine ⟨by omega, fun h ↦ by omega, ?_⟩
    rintro ⟨rfl, h⟩
    simp [h]
  have hw (i : Fin (n + 1)) := natDegree_extend_withVariable_le h (hi i).1
  have h₀ (i : Fin (n + 1)) : B i 0 = extend (withVariable h) ((b i : ℤ) - i) := by simp [B]
  rw [hB, Matrix.det_succ_column_zero]
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    rw [hm, h₀]
    refine (natDegree_mul_C_le _ _).trans ?_
    rw [← C_1, ← C_neg, ← C_pow]
    exact (natDegree_C_mul_le _ _).trans (hw i).1
  · rw [finsetSum_coeff, Finset.sum_eq_single 0 (fun i _ hi' ↦ ?_) (by simp)]
    · have h₁ : m 0 = jtDet h fun j ↦ b j.succ := congrArg Matrix.det <| Matrix.ext fun k j ↦
        congrArg (extend h) (by simp; ring)
      have h₂ : ((b 0 : ℤ) - ((0 : Fin (n + 1)) : ℕ) = d) ↔ b 0 = d := by simp
      rw [hm, h₀, Fin.val_zero, pow_zero, one_mul, coeff_mul_C, h₁]
      exact (congrArg (· * _) (hw 0).2).trans (by simp only [h₂, ite_mul, zero_mul])
    · rw [hm, h₀, coeff_mul_C, ← C_1, ← C_neg, ← C_pow, coeff_C_mul, (hw i).2,
        if_neg fun h ↦ hi' ((hi i).2.1 h).1, mul_zero, zero_mul]

end Determinant

section Box

variable {M₀ : Type*} [AddCommGroup M₀] {c : ℕ} (hc : n < c)

/-- Add a first part `c - n - 1`. -/
def consTop (b : Box n c) (hb : ∀ j, b.1 j ≠ Fin.last (c - n)) : Box (n + 1) c :=
  ⟨Fin.cons (Fin.last _) fun j ↦ ⟨b.1 j, by
    have : (b.1 j : ℕ) ≠ c - n := fun h ↦ hb j (Fin.ext h)
    omega⟩, by
    refine fun i j ↦ Fin.cases (fun _ ↦ Fin.le_last _) (fun i ↦ ?_) i
    refine Fin.cases (fun h ↦ absurd h (Fin.succ_pos i).not_ge) (fun j hij ↦ ?_) j
    exact Fin.le_def.1 (b.2 (Fin.succ_le_succ_iff.1 hij))⟩

open scoped Classical in
/-- The coordinates of the value of the map between two consecutive bundles of Grassmannians. -/
noncomputable def raise (f : Box (n + 1) c → M₀) (b : Box n c) : M₀ :=
  if hb : ∀ j, b.1 j ≠ Fin.last (c - n) then f (consTop hc b hb) else 0

/-- Leave out the first part. -/
def tail (b : Box (n + 1) c) : Box n c :=
  ⟨fun j ↦ ⟨b.1 j.succ, by omega⟩, fun _ _ hij ↦ Fin.le_def.1 (b.2 (Fin.succ_le_succ_iff.2 hij))⟩

theorem tail_ne_last (b : Box (n + 1) c) (j : Fin n) : (tail hc b).1 j ≠ Fin.last _ := fun h ↦ by
  have h₁ : (b.1 j.succ : ℕ) = c - n := congrArg Fin.val h
  omega

theorem consTop_tail {b : Box (n + 1) c} (hb : b.1 0 = Fin.last _) :
    consTop hc (tail hc b) (tail_ne_last hc b) = b :=
  Subtype.ext (funext fun j ↦ Fin.cases hb.symm (fun _ ↦ rfl) j)

theorem raise_eq_zero_iff {f : Box (n + 1) c → M₀} :
    raise hc f = 0 ↔ ∀ b : Box (n + 1) c, b.1 0 = Fin.last _ → f b = 0 := by
  refine ⟨fun h b hb ↦ ?_, fun h ↦ funext fun b ↦ ?_⟩
  · rw [← consTop_tail hc hb]
    exact (dif_pos _).symm.trans (congrFun h (tail hc b))
  · rw [raise]
    split_ifs with hb
    · exact h _ rfl
    · rfl

theorem exists_raise_eq_iff {f' : Box n c → M₀} :
    (∃ f, raise hc f = f') ↔ ∀ b : Box n c, ∀ j, b.1 j = Fin.last _ → f' b = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨f, rfl⟩ b j hj
    exact dif_neg fun h ↦ h j hj
  · refine ⟨fun b ↦ if b.1 0 = Fin.last _ then f' (tail hc b) else 0, funext fun b ↦ ?_⟩
    rw [raise]
    split_ifs with hb hb'
    · rfl
    · exact (hb' rfl).elim
    · obtain ⟨j, hj⟩ := not_forall_not.1 hb
      exact (h b j hj).symm

/-- The complex of the coordinates is exact at its first term. -/
theorem raise_injective (hc' : n + 1 = c) :
    Function.Injective (raise hc : (Box (n + 1) c → M₀) → _) := fun f f' h ↦ funext fun b ↦ by
  have h₁ := congrFun h (tail hc b)
  rwa [raise, raise, dif_pos (tail_ne_last hc b), dif_pos (tail_ne_last hc b),
    consTop_tail hc (Fin.ext (by rw [Fin.val_last]; omega))] at h₁

/-- The complex of the coordinates is exact at its last term. -/
theorem raise_surjective (hc : 0 < c) : Function.Surjective (raise hc : (Box 1 c → M₀) → _) :=
  fun _ ↦ (exists_raise_eq_iff hc).2 fun _ j ↦ j.elim0

/-- The complex of the coordinates is exact. -/
theorem raise_exact (hc' : n + 1 < c) (f' : Box (n + 1) c → M₀) :
    raise hc f' = 0 ↔ ∃ f, raise hc' f = f' := by
  rw [raise_eq_zero_iff, exists_raise_eq_iff]
  refine forall_congr' fun b ↦ ⟨fun h j hj ↦ h ?_, fun h ↦ h 0⟩
  exact Fin.last_le_iff.1 (hj.symm.trans_le (b.2 (Fin.zero_le j)))

end Box

section Modules

variable {C C' S M₀ M M' N : Type*} [CommRing C] [CommRing C'] [CommRing S] [AddCommGroup M₀]
  [AddCommGroup M] [AddCommGroup M'] [AddCommGroup N] [Module C M] [Module C' M'] [Module S N]
  {p : M₀ →+ M} {p' : M₀ →+ M'} {r : M →+ N} {r' : M' →+ N} {h : ℕ → C} {h' : ℕ → C'} {a : ℕ → S}
  {z : S} (hp : ∀ m, r (p m) = r' (p' m))
  (hr : ∀ k m, r (h k • m) = (a k - z * extend a (k - 1)) • r m)
  (hr' : ∀ k m, r' (h' k • m) = a k • r' m) (h₀ : ∀ m : M, h 0 • m = m)

include hp hr hr' h₀

/-- A Schur function in all variables, as a combination of powers of `z`. -/
theorem exists_map_jtDet_smul_of_le {d : ℕ} {b : Fin (n + 1) → ℕ} (hb : Antitone b) (hd : b 0 ≤ d)
    (m : M₀) : ∃ f : Fin (d + 1) → M,
      r' (jtDet h' b • p' m) = ∑ e : Fin (d + 1), z ^ (e : ℕ) • r (f e) ∧
        f (Fin.last d) = if b 0 = d then jtDet h (fun j ↦ b j.succ) • p m else 0 := by
  let P : (MvPolynomial ℕ ℤ)[X] := jtDet (withVariable MvPolynomial.X) b
  have hP := jtDet_withVariable (R := MvPolynomial ℕ ℤ) MvPolynomial.X hb hd
  let g (k : ℕ) : S := a k - z * extend a (k - 1)
  refine ⟨fun e ↦ MvPolynomial.aeval h (P.coeff e) • p m, ?_, ?_⟩
  · let φ := eval₂RingHom (MvPolynomial.aeval g : MvPolynomial ℕ ℤ →ₐ[ℤ] S).toRingHom z
    have h₁ := map_jtDet φ (withVariable MvPolynomial.X) b
    have h₂ : (fun k ↦ φ (withVariable MvPolynomial.X k)) = a := by
      funext k
      induction k with
      | zero => simp [φ, withVariable, g, extend]
      | succ k ih =>
        rw [withVariable_succ, map_add, map_mul, ih]
        simp [φ, g]
    rw [map_jtDet_smul hr', ← hp, ← h₂, ← h₁, coe_eval₂RingHom,
      eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hP.1), ← Fin.sum_univ_eq_sum_range, Finset.sum_smul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [map_aeval_smul hr, ← mul_smul, mul_comm]
    rfl
  · change MvPolynomial.aeval h (P.coeff d) • p m = _
    rw [hP.2]
    split_ifs
    · have h₁ := map_jtDet (MvPolynomial.aeval h : MvPolynomial ℕ ℤ →ₐ[ℤ] C).toRingHom
        MvPolynomial.X fun j ↦ b j.succ
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h₁
      rw [map_mul, MvPolynomial.aeval_X, h₁, mul_smul, h₀]
    · rw [map_zero, zero_smul]

variable {c d : ℕ} (hc : n + d + 1 = c) {T : M' →+ M}
  (hT : ∀ m (f : Fin (d + 1) → M), r' m = ∑ e : Fin (d + 1), z ^ (e : ℕ) • r (f e) →
    T m = f (Fin.last d))

include hT

/-- The top coefficient of a combination of Schur functions in all variables. -/
theorem map_sum_jtDet_of_top (f : Box (n + 1) c → M₀) :
    T (∑ b, jtDet h' (fun j ↦ b.1 j) • p' (f b)) =
      ∑ b : Box n c, jtDet h (fun j ↦ b.1 j) • p (raise (by omega) f b) := by
  have hc' : n < c := by omega
  have hF (b : Box (n + 1) c) (m : M₀) : T (jtDet h' (fun j ↦ b.1 j) • p' m) =
      if b.1 0 = Fin.last _ then jtDet h (fun j ↦ (tail hc' b).1 j) • p m else 0 := by
    obtain ⟨f, hf, hf'⟩ := exists_map_jtDet_smul_of_le hp hr hr' h₀ (d := d)
      (b := fun j ↦ b.1 j) b.2 (by omega) m
    have : (b.1 0 : ℕ) = d ↔ b.1 0 = Fin.last _ := by rw [Fin.ext_iff, Fin.val_last]; omega
    rw [hT _ f hf, hf']
    simp only [this]
    rfl
  rw [map_sum]
  simp only [hF, ← Finset.sum_filter]
  refine Finset.sum_of_injOn (tail hc') (fun b hb b' hb' h ↦ ?_) (fun _ _ ↦ by simp)
    (fun b _ hb ↦ ?_) fun b hb ↦ ?_
  · have h₁ := consTop_tail hc' (b := b) (by simpa using hb)
    have h₂ := consTop_tail hc' (b := b') (by simpa using hb')
    rw [← h₁, ← h₂]
    simp only [h]
  · rw [raise, dif_neg, map_zero, smul_zero]
    exact fun h ↦ hb ⟨consTop hc' b h, by simp [consTop], rfl⟩
  · rw [raise, dif_pos (tail_ne_last hc' b), consTop_tail hc' (by simpa using hb)]

end Modules

end WebsterWilliamson.Schur
