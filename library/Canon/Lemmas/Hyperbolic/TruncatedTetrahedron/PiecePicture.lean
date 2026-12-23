/-
The plane picture of a piece of a truncated tetrahedron seen from its ideal point.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Decomposition
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.PlaneTriangle

/-!
# A piece in the upper half-space

A motion takes the ideal point to `∞` and the plane of the face to the unit hemisphere.  The other
three planes of the piece become vertical and the truncations hemispheres orthogonal to the unit
one, so the piece is described by a `Hyperbolic.OneIdealVertexPicture`.

## Main results

* `UpperHalfSpace.TruncatedTetrahedron.exists_picture`.
-/

noncomputable section

open Real Matrix MeasureTheory Set ComplexConjugate

namespace UpperHalfSpace.TruncatedTetrahedron

/-- Two vectors of Minkowski space have a common orthogonal nonzero vector, and so have three. -/
theorem exists_orthogonal {ι : Type*} [Fintype ι] (hι : Fintype.card ι < 4)
    (v : ι → Fin 4 → ℝ) : ∃ x : Fin 4 → ℝ, x ≠ 0 ∧ ∀ i, minkowskiPairing x (v i) = 0 := by
  let f : (Fin 4 → ℝ) →ₗ[ℝ] ι → ℝ :=
    { toFun := fun x i => minkowskiPairing x (v i)
      map_add' := fun x y => funext fun i => minkowskiPairing_add_left x y (v i)
      map_smul' := fun c x => funext fun i => minkowskiPairing_smul_left c x (v i) }
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) (by simpa using hι))
  exact ⟨x, hx0, fun i => congrFun (LinearMap.mem_ker.1 hx) i⟩

/-- A frame whose time and last vectors come from a null vector and a spacelike one. -/
theorem exists_frame {p n : Fin 4 → ℝ} (hpp : minkowskiPairing p p = 0) (hp0 : 0 < p 0)
    (hnn : minkowskiPairing n n = -1) (hc : minkowskiPairing p n ≠ 0) :
    ∃ e : Fin 4 → Fin 4 → ℝ, (∀ i j, minkowskiPairing (e i) (e j) =
        if i = j then (if i = 0 then 1 else -1) else 0) ∧ 0 < e 0 0 ∧
      e 0 = |minkowskiPairing p n|⁻¹ • p + Real.sign (minkowskiPairing p n) • n ∧
      e 3 = -Real.sign (minkowskiPairing p n) • n := by
  set c := minkowskiPairing p n with hcdef
  obtain ⟨s, hs, hsc, hs2⟩ : ∃ s, Real.sign c = s ∧ |c| = s * c ∧ s * s = 1 := by
    rcases hc.lt_or_gt with h | h
    · exact ⟨-1, Real.sign_of_neg h, by rw [abs_of_neg h]; ring, by norm_num⟩
    · exact ⟨1, Real.sign_of_pos h, by rw [abs_of_pos h]; ring, by norm_num⟩
  rw [hs]
  have hac : |c|⁻¹ * (s * c) = 1 := by rw [← hsc, inv_mul_cancel₀ (abs_ne_zero.2 hc)]
  set e0 := |c|⁻¹ • p + s • n with he0
  set e3 := -s • n with he3
  have h00 : minkowskiPairing e0 e0 = 1 := by
    simp only [he0, minkowskiPairing_add_left, minkowskiPairing_add_right,
      minkowskiPairing_smul_left, minkowskiPairing_smul_right, hpp, hnn, minkowskiPairing_comm n p,
      ← hcdef]
    linear_combination 2 * hac - hs2
  have h03 : minkowskiPairing e0 e3 = 0 := by
    simp only [he0, he3, minkowskiPairing_add_left, minkowskiPairing_smul_left,
      minkowskiPairing_smul_right, hnn, ← hcdef]
    linear_combination -hac + hs2
  have h33 : minkowskiPairing e3 e3 = -1 := by
    simp only [he3, minkowskiPairing_smul_left, minkowskiPairing_smul_right, hnn]
    linear_combination -hs2
  have hpos : 0 < e0 0 := by
    rcases lt_trichotomy (e0 0) 0 with h | h | h
    · have h1 := minkowskiPairing_pos hpp.ge hp0 (y := -e0)
        (by simp only [minkowskiPairing, Pi.neg_apply] at h00 ⊢; linarith) (by simpa using h)
      have h2 : minkowskiPairing p e0 = s * c := by
        simp only [he0, minkowskiPairing_add_right, minkowskiPairing_smul_right, hpp, ← hcdef]
        ring
      have h3 : minkowskiPairing p (-e0) = -(s * c) := by
        rw [← h2]; simp only [minkowskiPairing, Pi.neg_apply]; ring
      rw [h3, ← hsc] at h1
      linarith [abs_nonneg c]
    · simp only [minkowskiPairing, h] at h00
      nlinarith [sq_nonneg (e0 1), sq_nonneg (e0 2), sq_nonneg (e0 3)]
    · exact h
  obtain ⟨x, hx, hxo⟩ := exists_orthogonal (by simp) ![e0, e3]
  have hx0 : minkowskiPairing x e0 = 0 := hxo 0
  have hx3 : minkowskiPairing x e3 = 0 := hxo 1
  have hxx : minkowskiPairing x x < 0 := minkowskiPairing_self_neg hx (h00 ▸ one_pos) hx0
  obtain ⟨y, hy, hyo⟩ := exists_orthogonal (by simp) ![e0, e3, x]
  have hy0 : minkowskiPairing y e0 = 0 := hyo 0
  have hy3 : minkowskiPairing y e3 = 0 := hyo 1
  have hyx : minkowskiPairing y x = 0 := hyo 2
  have hyy : minkowskiPairing y y < 0 := minkowskiPairing_self_neg hy (h00 ▸ one_pos) hy0
  have hn : ∀ z, minkowskiPairing z z < 0 → minkowskiPairing ((√(-minkowskiPairing z z))⁻¹ • z)
      ((√(-minkowskiPairing z z))⁻¹ • z) = -1 := fun z hz => by
    rw [minkowskiPairing_smul_left, minkowskiPairing_smul_right, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt (neg_nonneg.2 hz.le), inv_neg, neg_mul, inv_mul_cancel₀ hz.ne]
  refine ⟨![e0, (√(-minkowskiPairing x x))⁻¹ • x, (√(-minkowskiPairing y y))⁻¹ • y, e3],
    fun i j => ?_, hpos, rfl, rfl⟩
  fin_cases i <;> fin_cases j <;>
    simp [hn x hxx, hn y hyy, h00, h33, h03, hx0, hx3, hy0, hy3, hyx,
      minkowskiPairing_smul_left, minkowskiPairing_smul_right,
      minkowskiPairing_comm e3 e0, minkowskiPairing_comm e0 x, minkowskiPairing_comm e3 x,
      minkowskiPairing_comm e0 y, minkowskiPairing_comm e3 y, minkowskiPairing_comm x y]

variable {α : Fin 6 → ℝ} {ν : Fin 4 → ℝ} {n : Fin 4 → Fin 4 → ℝ}

/-- **The picture of a piece.** -/
theorem exists_picture (h : IsHyperidealAngles α)
    (hn : ∀ i j, minkowskiPairing (n i) (n j) = -gramMatrix α i j) (hν : IsIdealPoint α ν)
    (hfut : 0 < (∑ j, ν j • n j) 0) (k : Fin 4) :
    ∃ (u A : Fin 3 → ℂ) (r : Fin 3 → ℝ),
      Hyperbolic.OneIdealVertexPicture u A r (pieceAngle α ν k) (pieceBottom α ν k) ∧
      (∀ i, r i = |idealPairing α ν k| * √((gramMatrix α).adjugate (k.succAbove i)
        (k.succAbove i) / (gramMatrix α).det) / ν (k.succAbove i)) ∧
      (∀ i, (Complex.normSq (A (i + 1) - A (i + 2)) - r (i + 1) ^ 2 - r (i + 2) ^ 2) /
          (2 * r (i + 1) * r (i + 2)) =
        (gramMatrix α).adjugate (k.succAbove (i + 1)) (k.succAbove (i + 2)) /
          √((gramMatrix α).adjugate (k.succAbove (i + 1)) (k.succAbove (i + 1)) *
            (gramMatrix α).adjugate (k.succAbove (i + 2)) (k.succAbove (i + 2)))) ∧
      hyperbolicMeasure (piece α ν n k) = MeasureTheory.volume {P : Hyperbolic.UpperHalfSpace |
        (∀ i, (P.z * conj (u i)).re ≤ cos (pieceBottom α ν k i)) ∧
          1 ≤ Complex.normSq P.z + P.t ^ 2 ∧
          ∀ i, r i ^ 2 ≤ Complex.normSq (P.z - A i) + P.t ^ 2} := by
  classical
  have hd := h.det_gramMatrix_neg
  set c := idealPairing α ν with hcdef
  have hc : c k ≠ 0 := neg_ne_zero.2 (hν.2.2 k)
  set p := ∑ j, ν j • n j with hpdef
  have hpp : minkowskiPairing p p = 0 := minkowskiPairing_sum_smul_self hn hν
  have hpn : ∀ i, minkowskiPairing p (n i) = c i := minkowskiPairing_sum_smul_normal hn
  have hnn : minkowskiPairing (n k) (n k) = -1 := by rw [hn]; simp [gramMatrix]
  obtain ⟨e, he, he00, he0, he3⟩ := exists_frame hpp hfut hnn (by rwa [hpn])
  rw [hpn] at he0 he3
  set s := Real.sign (c k) with hsdef
  have hs2 : s * s = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero _ hc with h' | h' <;> rw [hsdef, h'] <;> norm_num
  have hsc : s * c k = |c k| := by
    rcases hc.lt_or_gt with h' | h'
    · rw [hsdef, Real.sign_of_neg h', abs_of_neg h']; ring
    · rw [hsdef, Real.sign_of_pos h', abs_of_pos h']; ring
  -- coordinates in the frame
  have hpair := minkowskiPairing_frame e he
  have hy0 : ∀ y, minkowskiPairing y (e 0) =
      |c k|⁻¹ * minkowskiPairing y p + s * minkowskiPairing y (n k) := fun y => by
    rw [he0, minkowskiPairing_add_right, minkowskiPairing_smul_right, minkowskiPairing_smul_right]
  have hy3 : ∀ y, minkowskiPairing y (e 3) = -(s * minkowskiPairing y (n k)) := fun y => by
    rw [he3, minkowskiPairing_smul_right]; ring
  obtain ⟨f, hf, hfX⟩ := exists_equiv_of_frame e he he00
  have pull : ∀ (X : UpperHalfSpace) (y : Fin 4 → ℝ),
      minkowskiPairing (toMinkowski X) y = toMinkowski (f X) 0 * minkowskiPairing y (e 0) -
        toMinkowski (f X) 1 * -minkowskiPairing y (e 1) -
        toMinkowski (f X) 2 * -minkowskiPairing y (e 2) -
        toMinkowski (f X) 3 * -minkowskiPairing y (e 3) := fun X y => by
    rw [hpair, hfX]
    simp only [Matrix.cons_val]
    ring
  -- vertical planes
  set q := fun t => pieceForm α ν k t t with hqdef
  have hq : ∀ i, 0 < q (k.succAbove i) := fun i =>
    pieceForm_self_pos hd.ne hn hν (Fin.succAbove_ne k i)
  set N := fun t => (√(q t))⁻¹ • (n t - pieceRatio α ν k t • n k) with hN
  have hNN : ∀ t v, minkowskiPairing (N t) (N v) =
      -(pieceForm α ν k t v / (√(q t) * √(q v))) := fun t v => by
    simp only [hN, minkowskiPairing_smul_left, minkowskiPairing_smul_right,
      minkowskiPairing_pieceNormal hn]
    ring
  have hNp : ∀ t, minkowskiPairing (N t) p = 0 := fun t => by
    rw [minkowskiPairing_comm, hN, minkowskiPairing_smul_right,
      minkowskiPairing_pieceNormal_ideal hn hν, mul_zero]
  set u : Fin 3 → ℂ := fun i =>
    ⟨-minkowskiPairing (N (k.succAbove i)) (e 1), -minkowskiPairing (N (k.succAbove i)) (e 2)⟩
  set b := pieceBottom α ν k with hbdef
  have huu : ∀ i j, (u i * conj (u j)).re = -minkowskiPairing (N (k.succAbove i))
      (N (k.succAbove j)) := fun i j => by
    rw [hpair, hy0, hy3, hy0, hy3, hNp, hNp]
    simp only [u, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hu1 : ∀ i, Complex.normSq (u i) = 1 := fun i => by
    have := huu i i
    rw [hNN, neg_neg, Real.mul_self_sqrt (hq i).le, div_self (hq i).ne'] at this
    rw [Complex.mul_conj, Complex.ofReal_re] at this
    exact this
  have hab : ∀ i j, |(u i * conj (u j)).re| ≤ 1 := fun i j => by
    have h1 : ‖u i * conj (u j)‖ = 1 := by
      rw [norm_mul, Complex.norm_conj, Complex.norm_def, hu1, Complex.norm_def, hu1]; simp
    exact h1 ▸ Complex.abs_re_le_norm _
  have hbot : ∀ i, cos (b i) = s * minkowskiPairing (N (k.succAbove i)) (n k) := fun i => by
    have hval : s * minkowskiPairing (N (k.succAbove i)) (n k) = s *
        (pieceRatio α ν k (k.succAbove i) - gramMatrix α k (k.succAbove i)) /
          √(pieceForm α ν k (k.succAbove i) (k.succAbove i)) := by
      simp only [hN, hqdef, minkowskiPairing_smul_left, minkowskiPairing_sub_left, hnn, hn,
        (gramMatrix_isSymm α).apply k (k.succAbove i)]
      ring
    rw [hbdef, pieceBottom, ← hcdef, ← hsdef, hval]
    set t := k.succAbove i
    have htk : t ≠ k := Fin.succAbove_ne k i
    have hform : pieceForm α ν k t t = 1 - 2 * pieceRatio α ν k t * gramMatrix α k t +
        pieceRatio α ν k t ^ 2 := by
      rw [pieceForm, (gramMatrix_isSymm α).apply k t,
        show gramMatrix α t t = 1 by simp [gramMatrix]]
      ring
    have hle : (pieceRatio α ν k t - gramMatrix α k t) ^ 2 ≤ pieceForm α ν k t t := by
      have := Real.cos_sq_le_one (α (edgeIndex k t))
      have e' : gramMatrix α k t = -cos (α (edgeIndex k t)) := by
        simp [gramMatrix, htk.symm]
      rw [hform, e']
      linarith
    have hpos : 0 < pieceForm α ν k t t := hq i
    have hsqrt : |pieceRatio α ν k t - gramMatrix α k t| ≤ √(pieceForm α ν k t t) :=
      Real.abs_le_sqrt hle
    have hbound : |s * (pieceRatio α ν k t - gramMatrix α k t) / √(pieceForm α ν k t t)| ≤ 1 := by
      rw [abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.2 hpos), div_le_one (Real.sqrt_pos.2 hpos)]
      have : |s| = 1 := by
        rcases Real.sign_apply_eq_of_ne_zero _ hc with h' | h' <;> simp [hsdef, h']
      rwa [this, one_mul]
    rw [Real.cos_arccos (abs_le.1 hbound).1 (abs_le.1 hbound).2]
  have hang : ∀ i, pieceAngle α ν k i ∈ Set.Icc 0 π ∧
      cos (pieceAngle α ν k i) = -(u (i + 1) * conj (u (i + 2))).re := fun i => by
    refine ⟨⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
    have hv : -pieceForm α ν k (k.succAbove (i + 1)) (k.succAbove (i + 2)) /
        √(pieceForm α ν k (k.succAbove (i + 1)) (k.succAbove (i + 1)) *
          pieceForm α ν k (k.succAbove (i + 2)) (k.succAbove (i + 2))) =
        -(u (i + 1) * conj (u (i + 2))).re := by
      rw [huu, hNN, Real.sqrt_mul (hq _).le]
      simp only [hqdef]
      ring
    have := abs_le.1 (hab (i + 1) (i + 2))
    rw [pieceAngle, hv, Real.cos_arccos (by linarith) (by linarith)]
  -- truncations
  set a := fun t => √((gramMatrix α).adjugate t t / (gramMatrix α).det) with hadef
  have ha : ∀ t, 0 < a t := fun t =>
    Real.sqrt_pos.2 (div_pos_of_neg_of_neg (h.adjugate_self_neg t) hd)
  set W := fun t => (a t)⁻¹ • gramDual α n t with hW
  have hWW : ∀ t v, minkowskiPairing (W t) (W v) =
      -((gramMatrix α).adjugate t v / (gramMatrix α).det) / (a t * a v) := fun t v => by
    simp only [hW, minkowskiPairing_smul_left, minkowskiPairing_smul_right,
      gramDual_pairing_gramDual hd.ne hn]
    ring
  have hW1 : ∀ t, minkowskiPairing (W t) (W t) = -1 := fun t => by
    rw [hWW, hadef, Real.mul_self_sqrt (div_pos_of_neg_of_neg (h.adjugate_self_neg t) hd).le,
      neg_div, div_self (div_pos_of_neg_of_neg (h.adjugate_self_neg t) hd).ne']
  have hWp : ∀ t, minkowskiPairing (W t) p = (a t)⁻¹ * ν t := fun t => by
    rw [minkowskiPairing_comm, hW, minkowskiPairing_smul_right,
      minkowskiPairing_sum_smul_gramDual hd.ne hn]
  set r : Fin 3 → ℝ := fun i => |c k| * a (k.succAbove i) / ν (k.succAbove i) with hrdef
  have hr : ∀ i, 0 < r i := fun i =>
    div_pos (mul_pos (abs_pos.2 hc) (ha _)) (hν.1 _)
  have hW0 : ∀ i, minkowskiPairing (W (k.succAbove i)) (e 0) = (r i)⁻¹ ∧
      minkowskiPairing (W (k.succAbove i)) (e 3) = 0 := fun i => by
    have h0 : minkowskiPairing (W (k.succAbove i)) (n k) = 0 := by
      simp only [hW, minkowskiPairing_smul_left, gramDual_pairing hd.ne hn,
        if_neg (Fin.succAbove_ne k i), mul_zero]
    refine ⟨?_, by rw [hy3, h0]; ring⟩
    rw [hy0, h0, hWp, hrdef]
    have := ha (k.succAbove i); have := hν.1 (k.succAbove i); have := abs_pos.2 hc
    field_simp
    ring
  set A : Fin 3 → ℂ := fun i =>
    ⟨-r i * minkowskiPairing (W (k.succAbove i)) (e 1),
      -r i * minkowskiPairing (W (k.succAbove i)) (e 2)⟩
  have hAA : ∀ i j, (A i * conj (A j)).re =
      1 - r i * r j * minkowskiPairing (W (k.succAbove i)) (W (k.succAbove j)) := fun i j => by
    rw [hpair, (hW0 i).1, (hW0 i).2, (hW0 j).1, (hW0 j).2]
    simp only [A, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have := hr i; have := hr j
    field_simp
    ring
  have hAu : ∀ i j, (A i * conj (u j)).re =
      cos (b j) - r i * minkowskiPairing (W (k.succAbove i)) (N (k.succAbove j)) := fun i j => by
    rw [hpair (W (k.succAbove i)), (hW0 i).1, (hW0 i).2, hy0 (N (k.succAbove j)), hNp, hbot]
    simp only [A, u, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have := hr i
    field_simp
    ring
  have hWN : ∀ i j, minkowskiPairing (W (k.succAbove i)) (N (k.succAbove j)) =
      if i = j then (a (k.succAbove i))⁻¹ * (√(q (k.succAbove j)))⁻¹ else 0 := fun i j => by
    simp only [hW, hN, minkowskiPairing_smul_left, minkowskiPairing_smul_right,
      minkowskiPairing_sub_right, gramDual_pairing hd.ne hn, if_neg (Fin.succAbove_ne k i),
      (Fin.succAbove_right_injective (p := k)).eq_iff]
    split_ifs <;> ring
  have hAorth : ∀ i, Complex.normSq (A i) = 1 + r i ^ 2 := fun i => by
    have := hAA i i
    rw [hW1, Complex.mul_conj, Complex.ofReal_re] at this
    linarith
  have hdist : ∀ i, (Complex.normSq (A (i + 1) - A (i + 2)) - r (i + 1) ^ 2 - r (i + 2) ^ 2) /
      (2 * r (i + 1) * r (i + 2)) =
        minkowskiPairing (W (k.succAbove (i + 1))) (W (k.succAbove (i + 2))) := fun i => by
    rw [Complex.normSq_sub, hAorth, hAorth, hAA]
    have := hr (i + 1); have := hr (i + 2)
    field_simp
    ring
  have hcof : ∀ i, minkowskiPairing (W (k.succAbove (i + 1))) (W (k.succAbove (i + 2))) =
      (gramMatrix α).adjugate (k.succAbove (i + 1)) (k.succAbove (i + 2)) /
        √((gramMatrix α).adjugate (k.succAbove (i + 1)) (k.succAbove (i + 1)) *
          (gramMatrix α).adjugate (k.succAbove (i + 2)) (k.succAbove (i + 2))) := fun i => by
    set t := k.succAbove (i + 1)
    set v := k.succAbove (i + 2)
    have ht := neg_pos.2 (h.adjugate_self_neg t)
    have hv := neg_pos.2 (h.adjugate_self_neg v)
    have hD := neg_pos.2 hd
    rw [hWW, hadef]
    simp only
    rw [← neg_div_neg_eq ((gramMatrix α).adjugate t t), Real.sqrt_div ht.le,
      ← neg_div_neg_eq ((gramMatrix α).adjugate v v), Real.sqrt_div hv.le,
      ← neg_mul_neg ((gramMatrix α).adjugate t t), Real.sqrt_mul ht.le]
    have := Real.sqrt_pos.2 ht; have := Real.sqrt_pos.2 hv; have := Real.sqrt_pos.2 hD
    have := hd.ne
    field_simp
    rw [Real.sq_sqrt hD.le]
    ring
  have hne3 : ∀ i : Fin 3, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by decide
  have hpic : Hyperbolic.OneIdealVertexPicture u A r (pieceAngle α ν k) b := by
    refine ⟨hu1, hang, fun i => ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, fun i => ?_,
      fun i => ?_, fun i => ?_, ?_, hr, hAorth, fun i => ?_⟩
    · rw [hAu, hWN, if_neg (hne3 i).1]; ring
    · rw [hAu, hWN, if_neg (hne3 i).2.1]; ring
    · rw [hAu, hWN, if_pos rfl]
      have : 0 < r i * ((a (k.succAbove i))⁻¹ * (√(q (k.succAbove i)))⁻¹) :=
        mul_pos (hr i) (mul_pos (inv_pos.2 (ha _)) (inv_pos.2 (Real.sqrt_pos.2 (hq i))))
      linarith
    · refine ⟨fun i => ν (k.succAbove i) * √(q (k.succAbove i)), fun i =>
        mul_pos (hν.1 _) (Real.sqrt_pos.2 (hq i)), ?_⟩
      have hsum : ∑ t, ν t • (n t - pieceRatio α ν k t • n k) = p := by
        simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul]
        have h0 : ∑ t, ν t * pieceRatio α ν k t = 0 := by
          simp only [pieceRatio, mul_div_assoc', ← Finset.sum_div]
          have : ∑ t, ν t * c t = 0 := by
            simp only [hcdef, idealPairing, mul_neg, Finset.sum_neg_distrib, neg_eq_zero]
            exact hν.2.1
          simp only [hcdef] at this
          rw [this, zero_div]
        rw [h0, zero_smul, sub_zero]
      rw [Fin.sum_univ_succAbove _ k, pieceRatio, div_self hc, one_smul, sub_self, smul_zero,
        zero_add] at hsum
      have hcoord : ∀ l : Fin 4, minkowskiPairing p (e l) = ∑ i, (ν (k.succAbove i) *
          √(q (k.succAbove i))) * minkowskiPairing (N (k.succAbove i)) (e l) := fun l => by
        rw [← hsum, minkowskiPairing_sum_left]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := Real.sqrt_pos.2 (hq i)
        simp only [hN, minkowskiPairing_smul_left]
        field_simp
      have hz : ∀ l : Fin 4, l = 1 ∨ l = 2 → minkowskiPairing p (e l) = 0 := by
        intro l hl
        have h1 : minkowskiPairing (e l) (e 0) = 0 := by rcases hl with rfl | rfl <;> simp [he]
        have h2 : minkowskiPairing (e l) (e 3) = 0 := by rcases hl with rfl | rfl <;> simp [he]
        rw [hy0] at h1
        rw [hy3] at h2
        rw [minkowskiPairing_comm]
        have h3 : |c k|⁻¹ * minkowskiPairing (e l) p = 0 := by linarith
        exact (mul_eq_zero.1 h3).resolve_left (inv_ne_zero (abs_ne_zero.2 hc))
      have z1 := (hcoord 1).symm.trans (hz 1 (.inl rfl))
      have z2 := (hcoord 2).symm.trans (hz 2 (.inr rfl))
      refine Complex.ext ?_ ?_
      · simp only [Complex.re_sum, Complex.real_smul, Complex.re_ofReal_mul, u, mul_neg,
          Finset.sum_neg_distrib, z1, neg_zero, Complex.zero_re]
      · simp only [Complex.im_sum, Complex.real_smul, Complex.im_ofReal_mul, u, mul_neg,
          Finset.sum_neg_distrib, z2, neg_zero, Complex.zero_im]
    · have h1 := hdist i
      have hne : k.succAbove (i + 1) ≠ k.succAbove (i + 2) :=
        Fin.succAbove_right_injective.ne (hne3 i).2.2
      have hone : 1 ≤ minkowskiPairing (W (k.succAbove (i + 1))) (W (k.succAbove (i + 2))) := by
        rw [hcof, one_le_div (Real.sqrt_pos.2 (mul_pos_of_neg_of_neg (h.adjugate_self_neg _)
          (h.adjugate_self_neg _))), Real.sqrt_le_left (h.adjugate_pos hne).le]
        exact h.mul_self_le_adjugate_sq hne
      rw [← h1, one_le_div (by have := hr (i + 1); have := hr (i + 2); positivity)] at hone
      linarith
  refine ⟨u, A, r, hpic, fun i => rfl, fun i => (hdist i).trans (hcof i), ?_⟩
  rw [← hyperbolicMeasure_image_of_pairing f hf (measurableSet_piece α ν n k)]
  have hsetm : MeasurableSet {P : Hyperbolic.UpperHalfSpace |
      (∀ i, (P.z * conj (u i)).re ≤ cos (b i)) ∧ 1 ≤ Complex.normSq P.z + P.t ^ 2 ∧
        ∀ i, r i ^ 2 ≤ Complex.normSq (P.z - A i) + P.t ^ 2} := by
    have hz : Measurable fun P : Hyperbolic.UpperHalfSpace => P.z :=
      measurable_fst.comp measurable_subtype_coe
    have ht : Measurable fun P : Hyperbolic.UpperHalfSpace => P.t :=
      measurable_snd.comp measurable_subtype_coe
    simp only [ofPred_and, ofPred_forall]
    refine (MeasurableSet.iInter fun i => ?_).inter (MeasurableSet.inter ?_
      (MeasurableSet.iInter fun i => ?_))
    · exact measurableSet_le (Complex.measurable_re.comp (hz.mul_const _)) measurable_const
    · exact measurableSet_le measurable_const
        ((Complex.continuous_normSq.measurable.comp hz).add (ht.pow_const 2))
    · exact measurableSet_le measurable_const
        ((Complex.continuous_normSq.measurable.comp (hz.sub_const _)).add (ht.pow_const 2))
  rw [← hyperbolicMeasure_preimage_toCoord hsetm]
  congr 1
  ext Y
  obtain ⟨X, rfl⟩ := f.surjective Y
  simp only [f.injective.mem_set_image, piece, mem_ofPred_eq, mem_preimage, toCoord_z, toCoord_t]
  have ht := (f X).height_pos
  have hbottom : 0 ≤ s * minkowskiPairing (toMinkowski X) (n k) ↔
      1 ≤ (f X).1 0 ^ 2 + (f X).1 1 ^ 2 + (f X).1 2 ^ 2 := by
    have e3' : toMinkowski (f X) 3 = s * minkowskiPairing (toMinkowski X) (n k) := by
      rw [hfX]; simp only [Matrix.cons_val, hy3]; ring
    rw [← e3']
    simp only [toMinkowski, Matrix.cons_val]
    rw [div_nonneg_iff]
    constructor
    · rintro (⟨h1, -⟩ | ⟨-, h2⟩) <;> linarith
    · exact fun h1 => .inl ⟨by linarith, by linarith⟩
  have hvert : ∀ i, 0 ≤ minkowskiPairing (toMinkowski X) (n (k.succAbove i) -
      pieceRatio α ν k (k.succAbove i) • n k) ↔
        ((⟨(f X).1 0, (f X).1 1⟩ : ℂ) * conj (u i)).re ≤ cos (b i) := fun i => by
    have hs := Real.sqrt_pos.2 (hq i)
    have eN : n (k.succAbove i) - pieceRatio α ν k (k.succAbove i) • n k =
        √(q (k.succAbove i)) • N (k.succAbove i) := by
      rw [hN, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    have hp0 : minkowskiPairing (N (k.succAbove i)) (e 0) = cos (b i) := by
      rw [hy0, hNp, hbot]; ring
    have hp3 : minkowskiPairing (N (k.succAbove i)) (e 3) = -cos (b i) := by
      rw [hy3, hbot]
    rw [eN, minkowskiPairing_smul_right, mul_nonneg_iff_of_pos_left hs, pull, hp0, hp3]
    simp only [toMinkowski, Matrix.cons_val, u, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    field_simp
    constructor <;> intro h1 <;> nlinarith
  have htrunc : ∀ i, 0 ≤ minkowskiPairing (toMinkowski X) (gramDual α n (k.succAbove i)) ↔
      r i ^ 2 ≤ Complex.normSq ((⟨(f X).1 0, (f X).1 1⟩ : ℂ) - A i) + (f X).1 2 ^ 2 := fun i => by
    have eW : gramDual α n (k.succAbove i) = a (k.succAbove i) • W (k.succAbove i) := by
      rw [hW, smul_smul, mul_inv_cancel₀ (ha _).ne', one_smul]
    rw [eW, minkowskiPairing_smul_right, mul_nonneg_iff_of_pos_left (ha _), pull, (hW0 i).1,
      (hW0 i).2]
    have hi := hr i
    have hA := hAorth i
    simp only [A, toMinkowski, Matrix.cons_val, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im] at hA ⊢
    field_simp
    constructor <;> intro h1 <;> nlinarith
  rw [hbottom]
  simp only [Complex.normSq_mk, ← pow_two]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => (hvert i).1 (h2 _ (Fin.succAbove_ne k i)).1, h1,
      fun i => (htrunc i).1 (h2 _ (Fin.succAbove_ne k i)).2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2, fun t htk => ?_⟩
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq htk
    exact ⟨(hvert i).2 (h1 i), (htrunc i).2 (h3 i)⟩

end UpperHalfSpace.TruncatedTetrahedron
