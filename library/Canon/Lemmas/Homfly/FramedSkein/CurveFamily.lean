/-
The bracket of the curves on the torus over a ring of coefficients.
-/
import Canon.Lemmas.EllipticHall.BracketBases
import Canon.Lemmas.Homfly.FramedSkein.AnnulusCommute
import Canon.Lemmas.Homfly.FramedSkein.Cables.Slopes
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.DoubleBracket
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Primitive
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Unimodular
import Canon.Lemmas.SkeinStructure.TorusCurves.SlopePowerSum

/-!
# The elements `P_x` over a ring of coefficients

Morton and Samuelson take for coefficients a ring in which the differences `s^k - s^(-k)` are
invertible.  There the skein algebra of the torus has one family `P` on the lattice with
`[k] P_(kx)` the sum of the closed curves winding `k` times along the primitive vector `x`, and it
satisfies `[P_x, P_y] = (s^D - s^(-D)) P_(x+y)`, `D = det x y`.

## Main definitions

* `Supplements.IsCurveFamily s P`: the family `P` consists of these elements.

## Main results

* `Supplements.IsCurveFamily.satisfiesBracket`: the bracket.
-/

noncomputable section

namespace Supplements

open EllipticHall Homfly Homfly.FramedAnnulus Homfly.TorusAlgebra Homfly.TorusLoop
open Matrix (SpecialLinearGroup)

variable {R : Type*} [CommRing R] {a z δ : R}

/-- The member at `k` times the first column of a matrix, times `[k]`, is the sum of the closed
curves winding `k` times along that column; the member at the origin is zero. -/
structure IsCurveFamily (s : Rˣ)
    (P : ℤ × ℤ → FramedSkeinAlgebra Surface.torusOrientation a z δ) : Prop where
  /-- The member at the origin. -/
  zero : P 0 = 0
  /-- The member at a multiple of a column. -/
  smul : ∀ (γ : SpecialLinearGroup (Fin 2) ℤ) (k : ℕ), 0 < k →
    (QuantumGroup.qInt s (k : ℤ) : R) • P ((k : ℤ) * γ 0 0, (k : ℤ) * γ 1 0) =
      decorate a z δ γ (∑ i ∈ Finset.range k, closure a z δ (crossingWord k i))

variable {s : Rˣ} {P : ℤ × ℤ → FramedSkeinAlgebra Surface.torusOrientation a z δ}

/-- Where the differences `s^n - s^(-n)` are units, the quantum integers are. -/
theorem isUnit_qInt (hs : ∀ n : ℤ, n ≠ 0 → IsUnit (qDiff s n)) {k : ℕ} (hk : 0 < k) :
    IsUnit (QuantumGroup.qInt s (k : ℤ) : R) := by
  have h := hs k (by omega)
  rw [← qDiff_one_mul_qInt] at h
  exact isUnit_of_mul_isUnit_right h

/-- Every non-zero vector is a multiple of a first column. -/
theorem exists_eq_mul_column {x : ℤ × ℤ} (hx : x ≠ 0) :
    ∃ (γ : SpecialLinearGroup (Fin 2) ℤ) (k : ℕ), 0 < k ∧
      x = ((k : ℤ) * γ 0 0, (k : ℤ) * γ 1 0) := by
  obtain ⟨p, q, hpq, hp, hq⟩ := Int.exists_gcd_one (deg_pos hx)
  obtain ⟨u, w, huw⟩ := Int.isCoprime_iff_gcd_eq_one.2 hpq
  refine ⟨⟨!![p, -w; q, u], ?_⟩, Int.gcd x.1 x.2, deg_pos hx, ?_⟩
  · rw [Matrix.det_fin_two_of]; linear_combination huw
  · exact Prod.ext (hp.trans (mul_comm _ _)) (hq.trans (mul_comm _ _))

/-- The family exists. -/
theorem exists_isCurveFamily (hs : ∀ n : ℤ, n ≠ 0 → IsUnit (qDiff s n)) :
    ∃ P : ℤ × ℤ → FramedSkeinAlgebra Surface.torusOrientation a z δ, IsCurveFamily s P := by
  have key : ∀ x : ℤ × ℤ, ∃ p : FramedSkeinAlgebra Surface.torusOrientation a z δ,
      (x = 0 → p = 0) ∧ ∀ (γ : SpecialLinearGroup (Fin 2) ℤ) (k : ℕ), 0 < k →
        x = ((k : ℤ) * γ 0 0, (k : ℤ) * γ 1 0) → (QuantumGroup.qInt s (k : ℤ) : R) • p =
          decorate a z δ γ (∑ i ∈ Finset.range k, closure a z δ (crossingWord k i)) := by
    intro x
    by_cases hx : x = 0
    · refine ⟨0, fun _ => rfl, fun γ k hk h => ?_⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hx ▸ h)
      have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        rw [← Matrix.det_fin_two]; exact γ.det_coe
      have hk' : (k : ℤ) ≠ 0 := by omega
      rw [(mul_eq_zero.1 h1.symm).resolve_left hk', (mul_eq_zero.1 h2.symm).resolve_left hk']
        at hdet
      norm_num at hdet
    obtain ⟨γ, k, hk, rfl⟩ := exists_eq_mul_column hx
    refine ⟨(↑(isUnit_qInt hs hk).unit⁻¹ : R) • decorate a z δ γ
      (∑ i ∈ Finset.range k, closure a z δ (crossingWord k i)), fun h => absurd h hx,
      fun γ' k' hk' h => ?_⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨rfl, c0, c1⟩ := eq_of_mul_col_eq hk' h1 h2
    rw [smul_smul, IsUnit.mul_val_inv, one_smul, decorate_congr c0 c1]
  choose P h0 hP using key
  exact ⟨P, h0 0 rfl, fun γ k hk => hP _ γ k hk rfl⟩

namespace IsCurveFamily

/-- The member at a first column is the decoration by the core. -/
theorem column (h : IsCurveFamily s P) (γ : SpecialLinearGroup (Fin 2) ℤ) :
    P (γ 0 0, γ 1 0) = decorate a z δ γ (closure a z δ (crossingWord 1 0)) := by
  simpa using h.smul γ 1 one_pos

/-- The member at a first column with a positive entry above is a line. -/
theorem line (h : IsCurveFamily s P) {p : ℕ} [NeZero p] {q : ℤ}
    (γ : SpecialLinearGroup (Fin 2) ℤ) (hp : γ 0 0 = p) (hq : γ 1 0 = q) :
    P (p, q) = element a z δ (isLoop_line p q 0) := by
  have e := h.column γ
  rw [hp, hq, decorate_eq_map, decorate_closure_one, mappingClassMap_element_axis γ hp hq] at e
  exact e.trans (element_line_height q _ _)

/-- A mapping class permutes the family. -/
theorem map (h : IsCurveFamily s P) (hs : ∀ n : ℤ, n ≠ 0 → IsUnit (qDiff s n))
    (γ : SpecialLinearGroup (Fin 2) ℤ) (x : ℤ × ℤ) :
    mappingClassMap a z δ γ (P x) =
      P (γ 0 0 * x.1 + γ 0 1 * x.2, γ 1 0 * x.1 + γ 1 1 * x.2) := by
  by_cases hx : x = 0
  · simp [hx, ← Prod.zero_eq_mk, h.zero]
  obtain ⟨γ', k, hk, rfl⟩ := exists_eq_mul_column hx
  refine (isUnit_qInt hs hk).smul_left_cancel.1 ?_
  rw [← map_smul, h.smul γ' k hk, mappingClassMap_decorate, ← h.smul (γ * γ') k hk]
  congr 2
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Prod.mk.injEq]
  constructor <;> ring

/-- The bracket transports along the matrices of `SL₂(ℤ)`. -/
theorem satisfiesBracket_of_map (h : IsCurveFamily s P)
    (hs : ∀ n : ℤ, n ≠ 0 → IsUnit (qDiff s n)) (γ : SpecialLinearGroup (Fin 2) ℤ)
    {x y x' y' : ℤ × ℤ}
    (hx : x' = (γ 0 0 * x.1 + γ 0 1 * x.2, γ 1 0 * x.1 + γ 1 1 * x.2))
    (hy : y' = (γ 0 0 * y.1 + γ 0 1 * y.2, γ 1 0 * y.1 + γ 1 1 * y.2))
    (hb : SatisfiesBracket s P x' y') : SatisfiesBracket s P x y := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact γ.det_coe
  have e : det x' y' = det x y := by
    subst hx hy
    simp only [det]
    linear_combination (x.1 * y.2 - x.2 * y.1) * hdet
  have hm : ∀ u, SkeinStructure.mappingClassAlgEquiv a z δ γ (P u) =
      P (γ 0 0 * u.1 + γ 0 1 * u.2, γ 1 0 * u.1 + γ 1 1 * u.2) := h.map hs γ
  unfold SatisfiesBracket at hb ⊢
  refine (SkeinStructure.mappingClassAlgEquiv a z δ γ).injective ?_
  rw [map_sub, map_mul, map_mul, map_smul, hm, hm, hm, ← hx, ← hy, hb, e]
  congr 2
  subst hx hy
  simp only [Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, Prod.mk.injEq]
  constructor <;> ring

/-- The members of one line commute. -/
theorem commute (h : IsCurveFamily s P) (hs : ∀ n : ℤ, n ≠ 0 → IsUnit (qDiff s n)) {x y : ℤ × ℤ}
    (hxy : det x y = 0) : Commute (P x) (P y) := by
  by_cases hx : x = 0
  · rw [hx, h.zero]; exact Commute.zero_left _
  by_cases hy : y = 0
  · rw [hy, h.zero]; exact Commute.zero_right _
  obtain ⟨g, k, hk, rfl⟩ := exists_eq_mul_column hx
  obtain ⟨g', k', hk', rfl⟩ := exists_eq_mul_column hy
  have hdd : (k : ℤ) * k' ≠ 0 := mul_ne_zero (by omega) (by omega)
  rw [det] at hxy
  have hc : g 0 0 * g' 1 0 = g 1 0 * g' 0 0 := mul_left_cancel₀ hdd (by linear_combination hxy)
  obtain ⟨u, w, huw⟩ := g.isCoprime_col 0
  obtain ⟨u', w', huw'⟩ := g'.isCoprime_col 0
  set t := u * g' 0 0 + w * g' 1 0
  have e0 : g' 0 0 = t * g 0 0 := by linear_combination -g' 0 0 * huw - w * hc
  have e1 : g' 1 0 = t * g 1 0 := by linear_combination -g' 1 0 * huw + u * hc
  have hunit : t = 1 ∨ t = -1 := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one (u' * g 0 0 + w' * g 1 0)
    (by linear_combination huw' - u' * e0 - w' * e1))
  obtain ⟨B, hB⟩ : ∃ B, decorate a z δ g'
      (∑ i ∈ Finset.range k', closure a z δ (crossingWord k' i)) = decorate a z δ g B := by
    rcases hunit with ht | ht <;> rw [ht] at e0 e1
    · exact ⟨_, LinearMap.congr_fun
        (decorate_congr (γ := g) (by rw [e0, one_mul]) (by rw [e1, one_mul])) _⟩
    · refine ⟨_, (LinearMap.congr_fun (decorate_congr (γ := -g) ?_ ?_) _).trans
        (decorate_neg g _)⟩ <;> simp [e0, e1]
  refine (isUnit_qInt hs hk).smul_left_cancel.1 ((isUnit_qInt hs hk').smul_left_cancel.1 ?_)
  rw [← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm, ← Algebra.mul_smul_comm,
    ← Algebra.smul_mul_assoc, h.smul g k hk, h.smul g' k' hk', hB]
  exact (decorate_stack g _ B).symm.trans ((congrArg _ (FramedSkeinAlgebra.mul_comm_annulus _ _ _
    _ B)).trans (decorate_stack g B _))

variable (hz : z = (s : R) - ↑s⁻¹)

include hz in
/-- The scalar of a switch times a quantum integer. -/
theorem mul_qInt (n : ℤ) : z * QuantumGroup.qInt s n = qDiff s n := by
  rw [hz, QuantumGroup.sub_inv_mul_qInt, qDiff]

include hz in
/-- The bracket of a basis of determinant `1`. -/
theorem satisfiesBracket_of_det_eq_one (h : IsCurveFamily s P)
    (hs : ∀ n : ℤ, n ≠ 0 → IsUnit (qDiff s n)) {x y : ℤ × ℤ} (hxy : det x y = 1) :
    SatisfiesBracket s P x y := by
  simp only [det] at hxy
  refine h.satisfiesBracket_of_map hs ⟨!![y.2 - x.2, x.1 - y.1; -x.2, x.1], ?_⟩
    (x' := (1, 0)) (y' := (1, 1)) ?_ ?_ ?_
  · rw [Matrix.det_fin_two_of]; linear_combination hxy
  · ext <;> simp <;> linarith
  · ext <;> simp <;> linarith
  have e₀ := h.line (p := 1) (q := 0) 1 rfl rfl
  have e₁ := h.line (p := 1) (q := 1) ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩ rfl rfl
  have e₂ := h.line (p := 2) (q := 1) ⟨!![2, 1; 1, 1], by simp [Matrix.det_fin_two]⟩ rfl rfl
  rw [SatisfiesBracket, show ((1, 0) : ℤ × ℤ) + (1, 1) = (2, 1) by simp,
    show qDiff s (det ((1, 0) : ℤ × ℤ) (1, 1)) = z by simp [qDiff, det, hz]]
  exact_mod_cast (e₀ ▸ e₁ ▸ e₂ ▸ line_mul_sub_one)

include hz in
/-- The bracket of primitive vectors of determinant `k` with a sum of length `k`. -/
theorem satisfiesBracket_of_primitive (h : IsCurveFamily s P)
    (hs : ∀ n : ℤ, n ≠ 0 → IsUnit (qDiff s n)) {x y : ℤ × ℤ} (hk : 0 < det x y)
    (hxy : deg (x + y) = (det x y).natAbs) : SatisfiesBracket s P x y := by
  by_cases h1 : det x y = 1
  · exact h.satisfiesBracket_of_det_eq_one hz hs h1
  obtain ⟨d, hd⟩ : ∃ d : ℕ, det x y = (d : ℤ) + 1 := ⟨(det x y - 1).toNat, by omega⟩
  have hd0 : NeZero d := ⟨by omega⟩
  obtain ⟨e, he⟩ : ∃ e, x + y = ((d : ℤ) + 1) • e := ⟨primitivePart (x + y), by
    conv_lhs => rw [← deg_zsmul_primitivePart (x + y), hxy, hd,
      show ((((d : ℤ) + 1).natAbs : ℕ) : ℤ) = (d : ℤ) + 1 by omega]⟩
  have he1 := congrArg Prod.fst he
  have he2 := congrArg Prod.snd he
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at he1 he2
  simp only [det] at hd
  have hxe : x.1 * e.2 - x.2 * e.1 = 1 :=
    mul_left_cancel₀ (show ((d : ℤ) + 1) ≠ 0 by omega)
      (by linear_combination hd - x.1 * he2 + x.2 * he1)
  refine h.satisfiesBracket_of_map hs
    ⟨!![(d : ℤ) * e.2 - x.2, x.1 - (d : ℤ) * e.1; -e.2, e.1], ?_⟩
    (x' := ((d : ℤ), -1)) (y' := (1, 1)) ?_ ?_ ?_
  · rw [Matrix.det_fin_two_of]; linear_combination hxe
  · ext <;> simp
    · linear_combination -(d : ℤ) * hxe
    · linear_combination hxe
  · obtain rfl : y = (((d : ℤ) + 1) * e.1 - x.1, ((d : ℤ) + 1) * e.2 - x.2) :=
      Prod.ext (by linear_combination he1) (by linear_combination he2)
    ext <;> simp <;> linear_combination -hxe
  have e₀ := h.line (p := d) (q := -1) ⟨!![(d : ℤ), 1; -1, 0], by simp [Matrix.det_fin_two]⟩ rfl rfl
  have e₁ := h.line (p := 1) (q := 1) ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩ rfl rfl
  have e₂ := h.smul 1 (d + 1) d.succ_pos
  rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq, Matrix.one_apply_ne one_ne_zero,
    mul_one, mul_zero] at e₂
  have e₃ := line_mul_sub (a := a) (z := z) (δ := δ) d
  rw [← e₀, ← e₂, smul_smul, mul_qInt hz] at e₃
  have hsum : ((d : ℤ), (-1 : ℤ)) + (1, 1) = (((d + 1 : ℕ) : ℤ), 0) := by simp
  rw [SatisfiesBracket, hsum, show det ((d : ℤ), (-1 : ℤ)) (1, 1) = ((d + 1 : ℕ) : ℤ) by simp [det]]
  exact_mod_cast (e₁ ▸ e₃)

include hz in
/-- The bracket of a primitive vector with a double one of determinant `2`. -/
theorem satisfiesBracket_of_double (h : IsCurveFamily s P)
    (hs : ∀ n : ℤ, n ≠ 0 → IsUnit (qDiff s n)) {x y : ℤ × ℤ} (hy : deg y = 2)
    (hxy : det x y = 2) : SatisfiesBracket s P x y := by
  obtain ⟨e, rfl⟩ : ∃ e, y = (2 : ℤ) • e :=
    ⟨primitivePart y, by conv_lhs => rw [← deg_zsmul_primitivePart y, hy, Nat.cast_ofNat]⟩
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hxy
  refine h.satisfiesBracket_of_map hs
    ⟨!![e.2 - x.2, x.1 - e.1; -e.2, e.1], ?_⟩ (x' := (1, -1)) (y' := (2, 0)) ?_ ?_ ?_
  · rw [Matrix.det_fin_two_of]; linarith
  · ext <;> simp <;> linarith
  · ext <;> simp <;> linarith
  have e₀ := h.line (p := 1) (q := 0) 1 rfl rfl
  have e₁ := h.line (p := 1) (q := -1) ⟨!![1, 0; -1, 1], by simp [Matrix.det_fin_two]⟩ rfl rfl
  have e₃ := h.line (p := 3) (q := -1) ⟨!![3, 1; -1, 0], by simp [Matrix.det_fin_two]⟩ rfl rfl
  have hQ : SatisfiesBracket s P (1, -1) (1, 0) :=
    h.satisfiesBracket_of_det_eq_one hz hs (by simp [det])
  have hQE : SatisfiesBracket s P (2, -1) (1, 0) :=
    h.satisfiesBracket_of_det_eq_one hz hs (by simp [det])
  have hD := h.smul 1 (1 + 1) two_pos
  rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq, Matrix.one_apply_ne one_ne_zero,
    mul_one, mul_zero] at hD
  have hz1 : qDiff s 1 = z := by simp [qDiff, hz]
  rw [SatisfiesBracket, show det ((1, -1) : ℤ × ℤ) (1, 0) = 1 by simp [det], hz1,
    show ((1, -1) : ℤ × ℤ) + (1, 0) = (2, -1) by simp] at hQ
  rw [SatisfiesBracket, show det ((2, -1) : ℤ × ℤ) (1, 0) = 1 by simp [det], hz1,
    show ((2, -1) : ℤ × ℤ) + (1, 0) = (3, -1) by simp] at hQE
  have key := double_mul_sub (a := a) (z := z) (δ := δ)
  rw [← hD, ← e₀, ← e₁, ← e₃] at key
  push_cast at key
  rw [hQ, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, ← smul_sub, hQE, smul_smul, smul_smul, ← add_smul] at key
  rw [SatisfiesBracket, show det ((1, -1) : ℤ × ℤ) (2, 0) = 2 by simp [det],
    show ((1, -1) : ℤ × ℤ) + (2, 0) = (3, -1) by simp]
  refine (isUnit_qInt hs two_pos).smul_left_cancel.1 (key.trans ?_)
  rw [smul_smul, ← mul_qInt hz, Nat.cast_ofNat, QuantumGroup.qInt_two]
  congr 1
  linear_combination (4 * z) * s.mul_inv.symm + z * (z + ((s : R) - ↑s⁻¹)) * hz

include hz in
/-- **The bracket of all pairs**: `[P_x, P_y] = (s^D - s^(-D)) P_(x+y)`, `D = det x y`. -/
theorem satisfiesBracket (h : IsCurveFamily s P) (hs : ∀ n : ℤ, n ≠ 0 → IsUnit (qDiff s n))
    (x y : ℤ × ℤ) : SatisfiesBracket s P x y := by
  refine satisfiesBracket_of_bases hs (fun x y => h.commute hs) (fun x y _ _ hxy => ?_)
    (fun x y _ => h.satisfiesBracket_of_double hz hs) x y
  rcases lt_trichotomy (det x y) 0 with hd | hd | hd
  · have e : det y x = -det x y := by simp [det]; ring
    refine (h.satisfiesBracket_of_primitive hz hs (by omega) ?_).symm
    rw [add_comm, e, Int.natAbs_neg, hxy]
  · exact satisfiesBracket_of_det_eq_zero (fun x y => h.commute hs) hd
  · exact h.satisfiesBracket_of_primitive hz hs hd hxy

end IsCurveFamily

end Supplements
