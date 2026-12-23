/-
The relations between the arc matrices of a triangle.
-/
import Canon.Lemmas.FurtherTheorems.SLnNaturality.FlipPairs
import Canon.Lemmas.QuantumTrace.SLn.Balanced
import Canon.Lemmas.QuantumTrace.SLn.CornerInstances
import Canon.Lemmas.QuantumTrace.SLn.SideExponent

/-!
# The arc matrices of a triangle

The matrices of the arcs between the sides of a triangle are triangular quantum matrices.  With the
antidiagonal matrix of the wall constants between them they multiply like transport matrices: an arc
and its reverse are inverse, and two arcs that meet at a side compose.  All monomials of an entry
have the same exponents on the sides.

## Main definitions

* `FurtherTheorems.SLnNaturality.wallMatrix`: the antidiagonal matrix of the wall constants.

## Main results

* `FurtherTheorems.SLnNaturality.arcMatrix_mul_reverse`: an arc and its reverse.
* `FurtherTheorems.SLnNaturality.arcMatrix_mul_succ`: two arcs that meet at a side.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open Skein SLnTriangle SLnSkein Surface Matrix

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B] {n : ℕ} {ω : Rˣ}
  {z : (SmallVertex n → ℤ) → B}

/-! ### The wall matrix -/

variable (B n) in
/-- The antidiagonal matrix of the wall constants. -/
def wallMatrix (v : Rˣ) : (Matrix (Fin n) (Fin n) B)ˣ where
  val := of fun i j => if i = j.rev then algebraMap R B (wallConst v j : Rˣ) else 0
  inv := of fun i j => if i = j.rev then algebraMap R B ((wallConst v i)⁻¹ : Rˣ) else 0
  val_inv := by
    ext i j
    rw [mul_apply, Finset.sum_eq_single i.rev (fun m _ hm => by
      rw [of_apply, if_neg fun h => hm (by rw [h, Fin.rev_rev]), zero_mul]) (by simp), of_apply,
      of_apply, if_pos (Fin.rev_rev i).symm, one_apply]
    by_cases h : i = j
    · rw [if_pos (congrArg Fin.rev h), if_pos h, ← map_mul, Units.mul_inv, map_one]
    · rw [if_neg fun h' => h (Fin.rev_injective h'), if_neg h, mul_zero]
  inv_val := by
    ext i j
    rw [mul_apply, Finset.sum_eq_single i.rev (fun m _ hm => by
      rw [of_apply, if_neg fun h => hm (by rw [h, Fin.rev_rev]), zero_mul]) (by simp), of_apply,
      of_apply, if_pos (Fin.rev_rev i).symm, one_apply]
    by_cases h : i = j
    · rw [if_pos (congrArg Fin.rev h), if_pos h, ← map_mul, h, Units.inv_mul, map_one]
    · rw [if_neg fun h' => h (Fin.rev_injective h'), if_neg h, mul_zero]

/-- The entries of the wall matrix. -/
theorem wallMatrix_apply (v : Rˣ) (i j : Fin n) :
    (wallMatrix B n v : Matrix (Fin n) (Fin n) B) i j =
      if i = j.rev then algebraMap R B (wallConst v j : Rˣ) else 0 := rfl

/-- The entries of the inverse of the wall matrix. -/
theorem wallMatrix_inv_apply (v : Rˣ) (i j : Fin n) :
    ((wallMatrix B n v)⁻¹ : (Matrix (Fin n) (Fin n) B)ˣ).val i j =
      if i = j.rev then algebraMap R B ((wallConst v i)⁻¹ : Rˣ) else 0 := rfl

/-- The product with the wall matrix on the right. -/
theorem mul_wallMatrix_apply (v : Rˣ) (A : Matrix (Fin n) (Fin n) B) (i j : Fin n) :
    (A * wallMatrix B n v) i j = ((wallConst v j : Rˣ) : R) • A i j.rev := by
  rw [mul_apply, Finset.sum_eq_single j.rev (fun m _ hm => by
    rw [wallMatrix_apply, if_neg hm, mul_zero]) (by simp), wallMatrix_apply, if_pos rfl,
    ← Algebra.commutes, Algebra.smul_def]

/-- The product with the inverse of the wall matrix on the left. -/
theorem wallMatrix_inv_mul_apply (v : Rˣ) (A : Matrix (Fin n) (Fin n) B) (i j : Fin n) :
    (((wallMatrix B n v)⁻¹ : (Matrix (Fin n) (Fin n) B)ˣ) * A) i j =
      (((wallConst v i)⁻¹ : Rˣ) : R) • A i.rev j := by
  rw [mul_apply, Finset.sum_eq_single i.rev (fun m _ hm => by
    rw [wallMatrix_inv_apply, if_neg fun h => hm (by rw [h, Fin.rev_rev]), zero_mul])
    (by simp), wallMatrix_inv_apply, if_pos (Fin.rev_rev i).symm, Algebra.smul_def]

/-- The product with the inverse of the wall matrix on the right. -/
theorem mul_wallMatrix_inv_apply (v : Rˣ) (A : Matrix (Fin n) (Fin n) B) (i j : Fin n) :
    (A * ((wallMatrix B n v)⁻¹ : (Matrix (Fin n) (Fin n) B)ˣ)) i j =
      (((wallConst v j.rev)⁻¹ : Rˣ) : R) • A i j.rev := by
  rw [mul_apply, Finset.sum_eq_single j.rev (fun m _ hm => by
    rw [wallMatrix_inv_apply, if_neg hm, mul_zero]) (by simp), wallMatrix_inv_apply, if_pos rfl,
    ← Algebra.commutes, Algebra.smul_def]

/-- The product with the wall matrix on the left. -/
theorem wallMatrix_mul_apply (v : Rˣ) (A : Matrix (Fin n) (Fin n) B) (i j : Fin n) :
    ((wallMatrix B n v : Matrix (Fin n) (Fin n) B) * A) i j =
      ((wallConst v i.rev : Rˣ) : R) • A i.rev j := by
  rw [mul_apply, Finset.sum_eq_single i.rev (fun m _ hm => by
    rw [wallMatrix_apply, if_neg fun h => hm (by rw [h, Fin.rev_rev]), zero_mul])
    (by simp), wallMatrix_apply, if_pos (Fin.rev_rev i).symm, Algebra.smul_def]

/-! ### The arc matrices -/

/-- The arcs to the next side. -/
theorem arcMatrix_succ (z : (SmallVertex n → ℤ) → B) (x : Fin 3) :
    arcMatrix z x (x + 1) = bottomMatrix n (cornerFamily z (x + 2)) := if_pos rfl

/-- The arcs to the previous side. -/
theorem arcMatrix_add_two (z : (SmallVertex n → ℤ) → B) (x : Fin 3) :
    arcMatrix z x (x + 2) = topMatrix n (cornerFamily z x) :=
  if_neg (fin_three_ne x).2

/-- Conjugation with the wall matrix is an involution. -/
theorem wallMatrix_conj (v : Rˣ) (A : Matrix (Fin n) (Fin n) B) :
    wallMatrix B n v * A * ((wallMatrix B n v)⁻¹ : (Matrix (Fin n) (Fin n) B)ˣ) =
      ((wallMatrix B n v)⁻¹ : (Matrix (Fin n) (Fin n) B)ˣ) * A * wallMatrix B n v := by
  ext i j
  rw [mul_wallMatrix_inv_apply, wallMatrix_mul_apply, mul_wallMatrix_apply,
    wallMatrix_inv_mul_apply, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
    mul_comm _ (wallConst v i.rev), wallConst_rev_mul_inv]

/-- An arc and the reverse of the arc back to the side before. -/
theorem arcMatrix_mul_add_two (hz : IsQuiverFamily n ω z) (hn : 0 < n) (x : Fin 3) :
    arcMatrix z x (x + 2) *
        ((wallMatrix B n (ω ^ n))⁻¹ : (Matrix (Fin n) (Fin n) B)ˣ) * arcMatrix z (x + 2) x *
        wallMatrix B n (ω ^ n) = 1 ∧
      ((wallMatrix B n (ω ^ n))⁻¹ : (Matrix (Fin n) (Fin n) B)ˣ) * arcMatrix z (x + 2) x *
        wallMatrix B n (ω ^ n) * arcMatrix z x (x + 2) = 1 := by
  have h1 : arcMatrix z (x + 2) x = bottomMatrix n fun a => cornerFamily z x (a ∘ rotate n) := by
    have h := arcMatrix_succ z (x + 2)
    rwa [(fin_three_add x).2.2.1, (fin_three_add x).2.2.2, ← cornerFamily_comp_rotate] at h
  rw [h1, arcMatrix_add_two]
  refine ⟨?_, ?_⟩
  · ext i j
    rw [mul_assoc, mul_assoc, mul_apply, one_apply, ← sum_top_mul_bottom (hz.isMonomialFamily x) hn]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_assoc, mul_wallMatrix_apply, wallMatrix_inv_mul_apply, smul_smul, mul_smul_comm,
      Units.val_mul]
  · ext i j
    rw [mul_apply, one_apply, ← sum_bottom_mul_top (hz.isMonomialFamily x) hn]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_wallMatrix_apply, wallMatrix_inv_mul_apply, smul_smul, smul_mul_assoc, Units.val_mul]

/-- **An arc and its reverse** are inverse up to the wall matrix. -/
theorem arcMatrix_mul_reverse (hz : IsQuiverFamily n ω z) (hn : 0 < n) {x y : Fin 3} (h : x ≠ y) :
    arcMatrix z x y * ((wallMatrix B n (ω ^ n))⁻¹ : (Matrix (Fin n) (Fin n) B)ˣ) *
      arcMatrix z y x * wallMatrix B n (ω ^ n) = 1 := by
  obtain rfl | rfl | rfl := SLnTriangle.fin_three_cases x y
  · exact absurd rfl h
  · have h2 := (arcMatrix_mul_add_two hz hn (x + 1)).2
    rw [(fin_three_add x).2.1] at h2
    set J := wallMatrix B n (ω ^ n)
    have h3 := congrArg (fun A => (J : Matrix (Fin n) (Fin n) B) * A * J⁻¹.val) h2
    simp only [mul_assoc, mul_one, Units.mul_inv_cancel_left, Units.mul_inv] at h3
    rw [← mul_assoc J.val, wallMatrix_conj, ← mul_assoc, ← mul_assoc] at h3
    exact h3
  · exact (arcMatrix_mul_add_two hz hn x).1

/-- **Two arcs that meet at a side** compose. -/
theorem arcMatrix_mul_succ (hz : IsQuiverFamily n ω z) (hn : 0 < n) (x : Fin 3) :
    arcMatrix z x (x + 1) * ((wallMatrix B n (ω ^ n))⁻¹ : (Matrix (Fin n) (Fin n) B)ˣ) *
      arcMatrix z (x + 1) (x + 2) = arcMatrix z x (x + 2) := by
  have h : arcMatrix z (x + 1) (x + 2) =
      arcMatrix z (x + 1) x * wallMatrix B n (ω ^ n) * arcMatrix z x (x + 2) := by
    have h1 := arcMatrix_succ z (x + 1)
    have h2 := arcMatrix_add_two z (x + 1)
    rw [(fin_three_add x).1, (fin_three_add x).2.1] at h1
    rw [(fin_three_add x).2.1, ← cornerFamily_comp_rotate] at h2
    ext i j
    rw [h1, h2, arcMatrix_add_two, bottomMatrix_eq_sum (hz.isMonomialFamily x) hn, mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_wallMatrix_apply, smul_mul_assoc]
  rw [h, ← mul_assoc, ← mul_assoc, arcMatrix_mul_reverse hz hn (by simp), one_mul]

/-- The matrix of the arcs to the next side is the bottom matrix of a rotated triangle. -/
theorem arcMatrix_succ_eq_rotate (z : (SmallVertex n → ℤ) → B) (x : Fin 3) :
    arcMatrix z x (x + 1) = bottomMatrix n fun a => cornerFamily z (x + 1) (a ∘ rotate n) := by
  rw [arcMatrix_succ, cornerFamily_comp_rotate, (fin_three_add x).1]

/-- The matrix of the arcs to the next side is upper triangular. -/
theorem arcMatrix_succ_eq_zero (z : (SmallVertex n → ℤ) → B) (x : Fin 3) {s t : Fin n} (h : t < s) :
    arcMatrix z x (x + 1) s t = 0 := by
  rw [arcMatrix_succ_eq_rotate]
  exact bottomMatrix_rot_eq_zero_of_lt _ h

/-- The matrix of the arcs to the next side is a quantum matrix. -/
theorem isQMatrix_arcMatrix_succ (hz : IsQuiverFamily n ω z) (hn : 0 < n) (x : Fin 3) :
    QuantumGroup.IsQMatrix (qParam n (ω ^ n))⁻¹ (arcMatrix z x (x + 1)) := by
  rw [arcMatrix_succ]
  exact isQMatrix_bottomMatrix (hz.isMonomialFamily _) hn

/-- The matrix of the arcs to the next side has quantum determinant `1`. -/
theorem qdet_arcMatrix_succ (hz : IsQuiverFamily n ω z) (hn : 0 < n) (x : Fin 3) (q : Rˣ) :
    QuantumGroup.qdet q (arcMatrix z x (x + 1)) = 1 := by
  rw [arcMatrix_succ_eq_rotate]
  exact qdet_bottomMatrix (hz.isMonomialFamily _) hn q

/-- The exponents of the entries of the arc matrices: they are balanced and have prescribed values
on the sides. -/
structure IsArcExponent (x y : Fin 3) (s t : Fin n) (k : SmallVertex n → ℤ) : Prop where
  balanced : k ∈ balancedExponents n
  tail : ∀ b : SmallVertex n, (b.1 (x + 2) : ℕ) = 0 → k b = sideExponent n s (b.1 (x + 1))
  head : ∀ b : SmallVertex n, (b.1 (y + 2) : ℕ) = 0 → k b = sideExponent n t (b.1 y)
  third : ∀ (u : Fin 3) (b : SmallVertex n), u ≠ x → u ≠ y → (b.1 (u + 2) : ℕ) = 0 → k b = 0

/-- **The exponents of the arc matrices.** -/
theorem arcMatrix_mem_span (z : (SmallVertex n → ℤ) → B) {x y : Fin 3} (h : x ≠ y) (s t : Fin n) :
    arcMatrix z x y s t ∈ Submodule.span R (z '' {k | IsArcExponent x y s t k}) := by
  have hs := s.2
  obtain rfl | rfl | rfl := SLnTriangle.fin_three_cases x y
  · exact absurd rfl h
  · have h1 := arcMatrix_succ z x
    obtain ⟨e1, e2, e3, e4⟩ := fin_three_add x
    rw [h1]
    refine transportSum_mem_span _ _ _ fun v hv => ⟨_, ?_, rfl⟩
    have hc := cornerPoint_value_bottom (x + 1) hv
    rw [e1, e2] at hc
    refine ⟨pathExponents_balanced (by omega) t.2 _ hv, fun b hb => ?_, fun b hb => ?_,
      fun u b hu hu' hb => ?_⟩
    · exact (hc b).2.1 hb
    · exact (hc b).1 (by rwa [e2] at hb)
    · obtain rfl : u = x + 2 := by
        rcases SLnTriangle.fin_three_cases x u with e | e | e
        exacts [absurd e hu, absurd e hu', e]
      exact (hc b).2.2 (by rwa [e4] at hb)
  · have h1 := arcMatrix_add_two z x
    obtain ⟨e1, e2, e3, e4⟩ := fin_three_add x
    rw [h1]
    refine transportSum_mem_span _ _ _ fun v hv => ⟨_, ?_, rfl⟩
    have hc := cornerPoint_value_top x hv
    refine ⟨pathExponents_balanced (by omega) t.2 _ hv, fun b hb => ?_, fun b hb => ?_,
      fun u b hu hu' hb => ?_⟩
    · exact (hc b).1 hb
    · exact (hc b).2.1 (by rwa [e4] at hb)
    · obtain rfl : u = x + 1 := by
        rcases SLnTriangle.fin_three_cases x u with e | e | e
        exacts [absurd e hu, e, absurd e hu']
      exact (hc b).2.2 (by rwa [e2] at hb)

/-- **The exchange at a side**: the arcs that leave a side and those that arrive there. -/
theorem arcMatrix_exchange (hz : IsQuiverFamily n ω z) (hn : 0 < n) (x : Fin 3) (p r a c : Fin n) :
    arcMatrix z x (x + 1) p a * arcMatrix z (x + 2) x c r = ∑ p', ∑ r',
      crossWeight (ω ^ n) true false p' r' r p •
        (arcMatrix z (x + 2) x c r' * arcMatrix z x (x + 1) p' a) := by
  obtain ⟨e1, e2, e3, e4⟩ := fin_three_add x
  have h := isExchange_gen_iff.1
    (isExchange_cornerArcs (a := x + 1) hz hn (.gen true) (.gen false)) r p a c
  have h1 := arcMatrix_succ z x
  have h2 := arcMatrix_succ z (x + 2)
  rw [e3, e4] at h2
  simp only [firstCornerArcs, lastCornerArcs, e1, e2] at h
  rw [h1, h2]
  exact h

/-- A fourfold sum in the reverse order. -/
theorem sum_reverse {ι M : Type*} [Fintype ι] [AddCommMonoid M] (f : ι → ι → ι → ι → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d := by
  have h := Fintype.sum_equiv ((Equiv.prodComm (ι × ι) (ι × ι)).trans
    (Equiv.prodCongr (Equiv.prodComm ι ι) (Equiv.prodComm ι ι)))
    (fun p : (ι × ι) × (ι × ι) => f p.1.1 p.1.2 p.2.1 p.2.2)
    (fun p => f p.2.2 p.2.1 p.1.2 p.1.1) fun _ => rfl
  simpa only [Fintype.sum_prod_type] using h

/-- **The arcs of a square that cross the diagonal in opposite directions** commute: the exchanges
at the two sides of the diagonal cancel. -/
theorem commute_crossing_arcs {z₁ z₂ : (SmallVertex n → ℤ) → B} (hz₁ : IsQuiverFamily n ω z₁)
    (hz₂ : IsQuiverFamily n ω z₂) (hn : 0 < n)
    (h : ∀ x y x' y' s t s' t', Commute (arcMatrix z₁ x y s t) (arcMatrix z₂ x' y' s' t'))
    (k₁ k₂ : Fin 3) (s t s' t' : Fin n) :
    Commute ((arcMatrix z₁ (k₁ + 2) k₁ * arcMatrix z₂ k₂ (k₂ + 1)) s t)
      ((arcMatrix z₂ (k₂ + 2) k₂ * arcMatrix z₁ k₁ (k₁ + 1)) s' t') := by
  set A := arcMatrix z₁ (k₁ + 2) k₁
  set A' := arcMatrix z₁ k₁ (k₁ + 1)
  set C := arcMatrix z₂ (k₂ + 2) k₂
  set C' := arcMatrix z₂ k₂ (k₂ + 1)
  have hA := arcMatrix_exchange hz₁ hn k₁
  have hC := arcMatrix_exchange hz₂ hn k₂
  have e1 : (A * C') s t * (C * A') s' t' = ∑ u, ∑ v, ∑ u', ∑ v',
      crossWeight (ω ^ n) true false u' v' v u • (A s u * A' v t' * (C s' v' * C' u' t)) := by
    rw [mul_apply, mul_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have h1 : A s u * C' u t * (C s' v * A' v t') = A s u * A' v t' * (C' u t * C s' v) := by
      rw [mul_assoc, mul_assoc, ← mul_assoc (C' u t), ((h _ _ _ _ _ _ _ _).mul_right
        (h _ _ _ _ _ _ _ _)).symm.eq]
    rw [h1, hC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v' _ => mul_smul_comm _ _ _
  have e2 : (C * A') s' t' * (A * C') s t = ∑ v', ∑ u', ∑ v, ∑ u,
      crossWeight (ω ^ n) true false v u u' v' • (A s u * A' v t' * (C s' v' * C' u' t)) := by
    rw [mul_apply, mul_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun v' _ => Finset.sum_congr rfl fun u' _ => ?_
    have hc : Commute (C s' v') (A' v' t' * A s u') :=
      ((h _ _ _ _ _ _ _ _).mul_left (h _ _ _ _ _ _ _ _)).symm
    have h1 : C s' v' * A' v' t' * (A s u' * C' u' t) =
        A' v' t' * A s u' * (C s' v' * C' u' t) := by
      rw [mul_assoc (C s' v'), ← mul_assoc (A' v' t'), ← mul_assoc (C s' v'), hc.eq, mul_assoc]
    rw [h1, hA, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => smul_mul_assoc _ _ _
  rw [Commute, SemiconjBy, e1, e2, sum_reverse]
  refine Finset.sum_congr rfl fun v' _ => Finset.sum_congr rfl fun u' _ =>
    Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  rw [crossWeight_comm]

end FurtherTheorems.SLnNaturality
