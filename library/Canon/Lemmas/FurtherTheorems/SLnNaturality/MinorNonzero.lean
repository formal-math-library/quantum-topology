/-
The minors of the arcs that cross the diagonal do not vanish.
-/
import Canon.Lemmas.FurtherTheorems.SLnNaturality.FrameValues
import Canon.Lemmas.Skein.QuantumTorusLeading

/-!
# Minors of arcs that cross the diagonal

The matrix of the arcs around an end of the diagonal is a product of two triangular arc matrices.
For the degree that adds up the exponents on the diagonal its minors of the last columns have as
leading term a product of two monomials, so they do not vanish.

## Main results

* `FurtherTheorems.SLnNaturality.flagMinor_crossing_ne_zero`: the minors do not vanish.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open Skein SLnTriangle Surface SLnSkein Matrix QuantumGroup

section Leading

open QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}
  {ℓ : Λ →+ ℤ}

/-- Two products of elements that agree up to terms of lower degree. -/
theorem prod_sub_prod_mem_degreeLE : ∀ {k : ℕ} {x y : Fin k → QuantumTorus R q ω} {δ : Fin k → ℤ},
    (∀ a, x a - y a ∈ degreeLE q ω ℓ (δ a - 1)) → (∀ a, y a ∈ degreeLE q ω ℓ (δ a)) →
      (List.ofFn x).prod - (List.ofFn y).prod ∈ degreeLE q ω ℓ (∑ a, δ a - 1) ∧
        (List.ofFn y).prod ∈ degreeLE q ω ℓ (∑ a, δ a)
  | 0, x, y, δ, _, _ => by
    rw [List.ofFn_zero, List.ofFn_zero, sub_self, Finset.univ_eq_empty, Finset.sum_empty,
      List.prod_nil, ← e_zero (q := q) (ω := ω)]
    exact ⟨zero_mem _, e_mem_degreeLE (map_zero ℓ).le⟩
  | k + 1, x, y, δ, h, h' => by
    obtain ⟨h1, h2⟩ := prod_sub_prod_mem_degreeLE (fun a => h a.succ) fun a => h' a.succ
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Fin.sum_univ_succ]
    refine ⟨?_, mul_mem_degreeLE (h' 0) h2⟩
    have e : x 0 * (List.ofFn fun a => x a.succ).prod - y 0 * (List.ofFn fun a => y a.succ).prod =
        (x 0 - y 0) * ((List.ofFn fun a => x a.succ).prod - (List.ofFn fun a => y a.succ).prod) +
        (x 0 - y 0) * (List.ofFn fun a => y a.succ).prod +
        y 0 * ((List.ofFn fun a => x a.succ).prod - (List.ofFn fun a => y a.succ).prod) := by
      noncomm_ring
    rw [e]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact degreeLE_mono (by omega) (mul_mem_degreeLE (h 0) h1)
    · exact degreeLE_mono (by omega) (mul_mem_degreeLE (h 0) h2)
    · exact degreeLE_mono (by omega) (mul_mem_degreeLE (h' 0) h1)

/-- Quantum determinants of two matrices that agree up to terms of lower degree. -/
theorem qdet_sub_qdet_mem_degreeLE {p : Rˣ} {k : ℕ} {X Y : Fin k → Fin k → QuantumTorus R q ω}
    {δ : Fin k → ℤ} (h : ∀ r c, X r c - Y r c ∈ degreeLE q ω ℓ (δ c - 1))
    (h' : ∀ r c, Y r c ∈ degreeLE q ω ℓ (δ c)) :
    qdet p X - qdet p Y ∈ degreeLE q ω ℓ (∑ c, δ c - 1) := by
  rw [qdet, qdet, ← Finset.sum_sub_distrib]
  refine sum_mem fun σ _ => ?_
  rw [← smul_sub]
  exact Submodule.smul_mem _ _ (prod_sub_prod_mem_degreeLE (fun a => h (σ a) a) fun a => h' _ a).1

/-- An element whose leading term is a monomial does not vanish. -/
theorem ne_zero_of_sub_mem_degreeLE [Nontrivial R] {x : QuantumTorus R q ω} {a : Λ}
    (h : x - e q ω a ∈ degreeLE q ω ℓ (ℓ a - 1)) : x ≠ 0 := by
  rintro rfl
  have h1 := repr_eq_zero_of_mem_degreeLE h (a := a) (by omega)
  rw [zero_sub, map_neg, repr_e, Finsupp.neg_apply, Finsupp.single_eq_same] at h1
  exact one_ne_zero (neg_eq_zero.1 h1)

end Leading

variable {n : ℕ} {R : Type*} [CommRing R] {F : Type*} [Fintype F]

/-- The sum of the exponents on a side of a face. -/
def sideDegree (f : F) (k : Fin 3) : (F × SmallVertex n → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun x => ∑ b : SmallVertex n with (b.1 (k + 2) : ℕ) = 0, x (f, b))
    fun x y => by simp only [Pi.add_apply, Finset.sum_add_distrib]

/-- The sum of the exponents on a side where an arc ends. -/
def headDegree (n : ℕ) (k : Fin 3) (u : ℕ) : ℤ :=
  ∑ b : SmallVertex n with (b.1 (k + 2) : ℕ) = 0, sideExponent n u (b.1 k)

/-- The degree increases with the state. -/
theorem headDegree_lt (k : Fin 3) {u t : ℕ} (h : u < t) (ht : t < n) :
    headDegree n k u < headDegree n k t := by
  obtain ⟨b, hb⟩ := exists_cornerPair (n := n) k (Nat.zero_le t) ht.le
    (by simp only [mem_corners, Prod.mk.injEq]; omega)
  simp only [cornerPair, Prod.mk.injEq] at hb
  have hs := SLnTriangle.coord_sum k b
  refine Finset.sum_lt_sum (fun b _ => ?_)
    ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb.2⟩, ?_⟩ <;>
    simp only [sideExponent] <;> split_ifs <;> omega

/-- **The minors of the arcs that cross the diagonal** do not vanish. -/
theorem flagMinor_crossing_ne_zero [Nontrivial R] (w : Rˣ) (hn : 0 < n) {f g : F} (hfg : f ≠ g)
    (k l : Fin 3) {i m : ℕ} (h : i + m ≤ n) :
    flagMinor (qParam n (w ^ n))⁻¹ (arcMatrix (faceFamily (R := R) n w f) (k + 2) k *
      arcMatrix (faceFamily n w g) l (l + 1)) h ≠ 0 := by
  set A := arcMatrix (faceFamily (R := R) n w f) (k + 2) k
  set C := arcMatrix (faceFamily (R := R) n w g) l (l + 1)
  obtain ⟨a1, a2, a3, a4⟩ := SLnTriangle.fin_three_add k
  obtain ⟨b1, b2, b3, b4⟩ := SLnTriangle.fin_three_add l
  have hsq := isSquare_faceFamily (n := n) (R := R) w f g hfg
  have hcol : ∀ c : Fin m, n - m + c < n := fun c => by omega
  -- the degrees of the entries
  have hA : ∀ s u : Fin n, A s u ∈ QuantumTorus.degreeLE w (faceForm n F) (sideDegree f k)
      (headDegree n k u) := fun s u => by
    refine Submodule.span_le.2 ?_ (arcMatrix_mem_span (R := R) (faceFamily n w f)
      (fin_three_ne k).1 s u)
    rintro _ ⟨a, ha, rfl⟩
    refine QuantumTorus.e_mem_degreeLE (le_of_eq (Finset.sum_congr rfl fun b hb => ?_))
    rw [singleFace_self, ha.head b (Finset.mem_filter.1 hb).2]
  have hC : ∀ u t : Fin n, C u t ∈ QuantumTorus.degreeLE w (faceForm n F) (sideDegree f k) 0 :=
    fun u t => by
    refine Submodule.span_le.2 ?_ (arcMatrix_mem_span (R := R) (faceFamily n w g)
      (by simp : l ≠ l + 1) u t)
    rintro _ ⟨a, ha, rfl⟩
    exact QuantumTorus.e_mem_degreeLE (le_of_eq (Finset.sum_eq_zero fun b _ =>
      singleFace_of_ne hfg _ _))
  have hC0 : ∀ s t : Fin n, t < s → C s t = 0 := fun _ _ => arcMatrix_succ_eq_zero _ _
  -- the leading terms of the entries
  let t : Fin m → Fin n := fun c => ⟨n - m + c, hcol c⟩
  let r' : Fin m → Fin n := fun r => ⟨i + r, by omega⟩
  have hlead : ∀ r c : Fin m, (A * C) (r' r) (t c) - A (r' r) (t c) * C (t c) (t c) ∈
      QuantumTorus.degreeLE w (faceForm n F) (sideDegree f k) (headDegree n k (t c) - 1) :=
    fun r c => by
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (t c)), add_sub_cancel_left]
    refine sum_mem fun u hu => ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hu) with h1 | h1
    · have h2 := headDegree_lt k h1 (t c).2
      exact QuantumTorus.degreeLE_mono (by omega) (QuantumTorus.mul_mem_degreeLE (hA _ u) (hC u _))
    · rw [hC0 _ _ h1, mul_zero]
      exact zero_mem _
  have hY : ∀ r c : Fin m, A (r' r) (t c) * C (t c) (t c) ∈
      QuantumTorus.degreeLE w (faceForm n F) (sideDegree f k) (headDegree n k (t c)) := by
    intro r c
    have := QuantumTorus.mul_mem_degreeLE (hA (r' r) (t c)) (hC (t c) (t c))
    rwa [add_zero] at this
  have key := qdet_sub_qdet_mem_degreeLE (p := (qParam n (w ^ n))⁻¹) hlead hY
  -- the leading term of the minor
  let x₀ : F × SmallVertex n → ℤ := singleFace f (cornerExponent (k + 1) i m) +
    singleFace g (cornerExponent (l + 2) (n - m) m)
  have hm : n - m + m ≤ n := by omega
  have hdet : (qdet (qParam n (w ^ n))⁻¹ fun r c : Fin m => A (r' r) (t c) * C (t c) (t c)) =
      QuantumTorus.e w (faceForm n F) x₀ := by
    have e1 := flagMinor_arcMatrix hsq.left hn (k + 1) h
    have e2 := flagMinor_arcMatrix hsq.right hn (l + 2) hm
    have e3 := isQMatrix_arcMatrix_succ hsq.left hn (k + 2)
    rw [a1, a2] at e1
    rw [b3, b4, flagMinor_last fun _ _ => hC0 _ _] at e2
    rw [a3] at e3
    have hcomm : ∀ r a u c : Fin m, Commute (A (r' r) (t a)) (if u = c then C (t c) (t c) else 0) :=
      fun r a u c => by
        split_ifs
        exacts [hsq.commute_arcMatrix _ _ _ _ _ _ _ _, Commute.zero_right _]
    have e4 := (e3.submatrix (f := r') (g := t) (fun _ _ hrs => Nat.add_lt_add_left hrs _)
      fun _ _ hrs => Nat.add_lt_add_left hrs _).qdet_mul_of_commute
      (fun u c => if u = c then C (t c) (t c) else 0) hcomm
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at e4
    rw [e4, qdet_of_triangular (.inl fun u c huc => if_neg huc.ne)]
    simp only [if_true]
    refine (congrArg₂ (· * ·) e1 e2).trans ?_
    simp only [faceFamily]
    rw [QuantumTorus.e_mul_e, faceForm_singleFace_of_ne hfg, zpow_zero, Units.val_one, one_smul]
  have hdeg : sideDegree f k x₀ = ∑ c, headDegree n k (t c) := by
    simp only [headDegree]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb0 := (Finset.mem_filter.1 hb).2
    simp only [x₀, Pi.add_apply, sideExponent, t, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e1 : ∑ c : Fin m, (if (b.1 k : ℕ) ≤ n - m + c then (n : ℤ) else 0) =
        n * ((m - ((b.1 k : ℕ) - (n - m)) : ℕ) : ℤ) := by
      rw [← sum_indicator_le_add, Finset.mul_sum]
      simp only [mul_ite, mul_one, mul_zero]
    rw [singleFace_self, singleFace_of_ne hfg, add_zero, e1, cornerExponent, a1, a2, hb0,
      Nat.sub_zero, max_eq_right (by omega)]
    ring
  rw [hdet, ← hdeg] at key
  exact ne_zero_of_sub_mem_degreeLE key

/-- **The frame after a quarter turn** does not vanish. -/
theorem frameValue_one_ne_zero [Nontrivial R] (w : Rˣ) (hn : 0 < n) {f₁ f₂ : F} (hf : f₁ ≠ f₂)
    (k₁ k₂ : Fin 3) (a : FrameIndex n f₁ f₂) : frameValue R w f₁ f₂ k₁ k₂ 1 a ≠ 0 := by
  obtain ⟨i, m, _, _, h⟩ | ⟨i, m, _, _, h⟩ | ⟨l, h0, hl⟩ | ⟨f, b, h₁, h₂⟩ := a
  · intro h'
    refine flagMinor_crossing_ne_zero (R := R) w hn hf k₁ k₂ h ?_
    exact (squareToFace_flagMinor w k₁ k₂ hf (show (1 : Fin 4) ≠ 2 by decide) h).symm.trans
      ((congrArg _ h').trans (map_zero _))
  · intro h'
    refine flagMinor_crossing_ne_zero (R := R) w hn hf.symm k₂ k₁ h ?_
    exact (squareToFace_flagMinor w k₁ k₂ hf (show (3 : Fin 4) ≠ 0 by decide) h).symm.trans
      ((congrArg _ h').trans (map_zero _))
  · have h' := frameValue_zero (R := R) w k₁ k₂ hn hf (.left (n - l) l h0 hl (by omega))
    exact h' ▸ QuantumTorus.e_ne_zero _
  · exact QuantumTorus.e_ne_zero _

end FurtherTheorems.SLnNaturality
