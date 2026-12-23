/-
Singular values of compounds, and a bound for the compound of a product.
-/
import Canon.Lemmas.FurtherNotions.Anosov.TopProjection

/-!
# Compounds and transversality

The norm of the `q`-th compound of an invertible matrix is the product of its first `q` singular
values.  When the first left singular vectors of `Y` and the last right singular vectors of `X` have
almost a vector in common, the compound of `X * Y` is much smaller than the product of the compounds
of `X` and `Y`.

## Main results

* `FurtherNotions.Anosov.norm_compound_le` and `FurtherNotions.Anosov.prod_le_norm_compound`
* `FurtherNotions.Anosov.norm_compound_mul_le`
-/

open Matrix Module FockGoncharov SUnitEquation
open scoped Matrix.Norms.L2Operator MatrixGroups

namespace FurtherNotions.Anosov

variable {m : ℕ}

/-- Among the products of `q` terms of a decreasing sequence the first is the greatest. -/
theorem prod_le_prod_range {d : ℕ → ℝ} (hd : Antitone d) (h0 : ∀ i, 0 ≤ d i) (s : Finset ℕ) :
    ∏ i ∈ s, d i ≤ ∏ i ∈ Finset.range s.card, d i := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, Finset.prod_range_succ, mul_comm]
    refine mul_le_mul ih (hd ?_) (h0 a) (Finset.prod_nonneg fun i _ => h0 i)
    simpa using Finset.card_le_card (fun x hx => Finset.mem_range.2 (ha x hx) : s ⊆ Finset.range a)

/-- A product of `q + 1` terms of a decreasing sequence with an index above `q`. -/
theorem prod_le_prod_range_mul {d : ℕ → ℝ} (hd : Antitone d) (h0 : ∀ i, 0 ≤ d i) {s : Finset ℕ}
    {q : ℕ} (hs : s.card = q + 1) {a : ℕ} (ha : a ∈ s) (hq : q < a) :
    ∏ i ∈ s, d i ≤ (∏ i ∈ Finset.range q, d i) * d (q + 1) := by
  rw [← Finset.insert_erase ha, Finset.prod_insert (Finset.notMem_erase a s), mul_comm]
  have hc : (s.erase a).card = q := by rw [Finset.card_erase_of_mem ha, hs]; rfl
  have := prod_le_prod_range hd h0 (s.erase a)
  rw [hc] at this
  exact mul_le_mul this (hd hq) (h0 a) (Finset.prod_nonneg fun i _ => h0 i)

theorem compound_star (q : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) :
    compound q (star A) = star (compound q A) := by
  rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    conjTranspose_eq_transpose_of_trivial]
  exact minors_transpose A

/-- The compound of an orthogonal matrix is orthogonal. -/
def compoundUnitary (q : ℕ) (U : unitary (Matrix (Fin m) (Fin m) ℝ)) :
    unitary (Matrix (Sub (Fin m) q) (Sub (Fin m) q) ℝ) :=
  ⟨compound q U.val, by
    rw [Unitary.mem_iff, ← compound_star, ← compound_mul, ← compound_mul,
      Unitary.coe_star_mul_self, Unitary.mul_star_self_of_mem U.2, compound_one]
    exact ⟨rfl, rfl⟩⟩

theorem compound_diagonal (q : ℕ) (d : Fin m → ℝ) :
    compound q (diagonal d) = diagonal fun s : Sub (Fin m) q => ∏ i ∈ s.1, d i :=
  GarsideBaxter.Anosov.minors_diagonal d

theorem norm_compound_unitary_mul_mul_star (q : ℕ) (U V : unitary (Matrix (Fin m) (Fin m) ℝ))
    (M : Matrix (Sub (Fin m) q) (Sub (Fin m) q) ℝ) :
    ‖compound q U.val * M * compound q (star V.val)‖ = ‖M‖ := by
  rw [compound_star]
  show ‖(compoundUnitary q U).val * M * star (compoundUnitary q V).val‖ = ‖M‖
  rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

/-- The products of singular values over subsets are at most that of the first ones. -/
theorem prod_singularValue_le (A : Matrix (Fin m) (Fin m) ℝ) {q : ℕ} (s : Sub (Fin m) q) :
    ∏ i ∈ s.1, singularValue A i ≤ ∏ i ∈ Finset.range q, singularValue A i := by
  have h := prod_le_prod_range (toEuclideanLin A).singularValues_antitone
    (toEuclideanLin A).singularValues_nonneg (s.1.map Fin.valEmbedding)
  rwa [Finset.prod_map, Finset.card_map, s.2] at h

/-- The compound of a matrix has norm at most the product of the first singular values. -/
theorem norm_compound_le (A : Matrix (Fin m) (Fin m) ℝ) (q : ℕ) :
    ‖compound q A‖ ≤ ∏ i ∈ Finset.range q, singularValue A i := by
  obtain ⟨V, hV, hAV⟩ := GarsideBaxter.Anosov.exists_orthogonal_transpose_mul_eq_diagonal A
  have hs : ∀ M : Matrix (Fin m) (Fin m) ℝ, star M = Mᵀ := fun M => by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have h0 : 0 ≤ ∏ i ∈ Finset.range q, singularValue A i :=
    Finset.prod_nonneg fun i _ => (toEuclideanLin A).singularValues_nonneg i
  set W : unitary (Matrix (Fin m) (Fin m) ℝ) :=
    ⟨V, Unitary.mem_iff.2 ⟨by rw [hs, hV], by rw [hs, mul_eq_one_comm.1 hV]⟩⟩
  rw [← CStarRing.norm_mul_coe_unitary _ (compoundUnitary q W)]
  refine le_of_sq_le_sq ?_ h0
  rw [sq, ← CStarRing.norm_star_mul_self]
  show ‖star (compound q A * compound q V) * (compound q A * compound q V)‖ ≤ _
  rw [← compound_mul, ← compound_star, ← compound_mul, hs, hAV, compound_diagonal,
    l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (sq_nonneg _)).2 fun s => ?_
  have h1 : 0 ≤ ∏ i ∈ s.1, singularValue A i :=
    Finset.prod_nonneg fun i _ => (toEuclideanLin A).singularValues_nonneg i
  rw [Finset.prod_pow, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((Real.norm_of_nonneg h1).trans_le (prod_singularValue_le A s)) 2

/-- The compound of an invertible matrix has norm at least the product of the first singular
values. -/
theorem prod_le_norm_compound (A : GL (Fin m) ℝ) {q : ℕ} (hq : q ≤ m) :
    ∏ i ∈ Finset.range q, singularValue A.val i ≤ ‖compound q A.val‖ := by
  have h : compound q A.val = compound q (leftFrame A).val *
      compound q (diagonal fun i : Fin m => singularValue A.val i) *
        compound q (star (rightFrame A).val) := by
    rw [← compound_mul, ← compound_mul, leftFrame_mul_mul_star]
  rw [h, norm_compound_unitary_mul_mul_star, compound_diagonal, l2_opNorm_diagonal]
  let s : Sub (Fin m) q := ⟨Finset.univ.filter fun i => (i : ℕ) < q, by
    rw [Fin.card_filter_val_lt, min_eq_right hq]⟩
  have hs : ∏ i ∈ Finset.range q, singularValue A.val i = ∏ i ∈ s.1, singularValue A.val i := by
    refine Eq.trans ?_ (Finset.prod_map s.1 Fin.valEmbedding fun i => singularValue A.val i)
    congr 1
    ext i
    simp only [Finset.mem_range, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, s]
    exact ⟨fun h => ⟨⟨i, h.trans_le hq⟩, h, rfl⟩, by rintro ⟨j, hj, rfl⟩; exact hj⟩
  rw [hs]
  exact (le_abs_self _).trans (norm_le_pi_norm (fun s : Sub (Fin m) q =>
    ∏ i ∈ s.1, singularValue A.val i) s)

/-- The entries of the compound of the singular values off the first one. -/
theorem norm_one_sub_mul_diagonal_le (A : GL (Fin m) ℝ) {p : ℕ} (hp : p < m) :
    ‖(1 - compound (p + 1) (coordProj m (p + 1))) *
      compound (p + 1) (diagonal fun i : Fin m => singularValue A.val i)‖ ≤
        ratio A p * ‖compound (p + 1) A.val‖ := by
  have hσ := singularValue_pos A hp
  have h0 := (toEuclideanLin A.val).singularValues_nonneg
  have hle : (∏ i ∈ Finset.range p, singularValue A.val i) * singularValue A.val (p + 1) ≤
      ratio A p * ‖compound (p + 1) A.val‖ := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (prod_le_norm_compound A
      (q := p + 1) hp) (div_nonneg (h0 _) (h0 _)))
    rw [Finset.prod_range_succ, ratio]
    field_simp
  refine le_trans ?_ hle
  rw [coordProj, compound_diagonal, compound_diagonal, ← diagonal_one, diagonal_sub,
    diagonal_mul_diagonal, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => h0 i) (h0 _))).2
    fun s => ?_
  by_cases hs : ∀ i ∈ s.1, (i : ℕ) < p + 1
  · rw [Finset.prod_congr rfl fun i hi => if_pos (hs i hi)]
    simpa using mul_nonneg (Finset.prod_nonneg fun i _ => h0 i) (h0 _)
  · push Not at hs
    obtain ⟨i, hi, hpi⟩ := hs
    rw [Finset.prod_eq_zero hi (if_neg (not_lt.2 hpi)), sub_zero, one_mul]
    have h := prod_le_prod_range_mul (toEuclideanLin A.val).singularValues_antitone h0
      (s := s.1.map Fin.valEmbedding) (q := p) (by rw [Finset.card_map, s.2])
      (Finset.mem_map_of_mem _ hi) hpi
    rw [Finset.prod_map] at h
    have h1 : 0 ≤ ∏ i ∈ s.1, singularValue A.val i := Finset.prod_nonneg fun i _ => h0 i
    exact (Real.norm_of_nonneg h1).trans_le h

/-- The orthogonal projection to the span of the first `p` right singular vectors of `A`. -/
noncomputable def rightProj (A : GL (Fin m) ℝ) (p : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  (rightFrame A).val * coordProj m p * star (rightFrame A).val

/-- Off the compound of the first left singular vectors the compound of `A` is small. -/
theorem norm_one_sub_compound_topProj_mul_le (A : GL (Fin m) ℝ) {p : ℕ} (hp : p < m) :
    ‖(1 - compound (p + 1) (topProj A (p + 1))) * compound (p + 1) A.val‖ ≤
      ratio A p * ‖compound (p + 1) A.val‖ := by
  refine le_trans (le_of_eq ?_) (norm_one_sub_mul_diagonal_le A hp)
  refine Eq.trans ?_ (norm_compound_unitary_mul_mul_star (p + 1) (leftFrame A) (rightFrame A) _)
  congr 1
  have h1 : compound (p + 1) A.val = compound (p + 1) (leftFrame A).val *
      compound (p + 1) (diagonal fun i : Fin m => singularValue A.val i) *
        compound (p + 1) (star (rightFrame A).val) := by
    rw [← compound_mul, ← compound_mul, leftFrame_mul_mul_star]
  have h2 : compound (p + 1) (star (leftFrame A).val) * compound (p + 1) (leftFrame A).val = 1 := by
    rw [← compound_mul, Unitary.coe_star_mul_self, compound_one]
  rw [topProj, compound_mul, compound_mul, h1]
  simp only [sub_mul, mul_sub, one_mul, mul_assoc]
  rw [← mul_assoc (compound (p + 1) (star (leftFrame A).val)), h2, one_mul]

/-- Off the compound of the first right singular vectors the compound of `A` is small. -/
theorem norm_compound_mul_one_sub_rightProj_le (A : GL (Fin m) ℝ) {p : ℕ} (hp : p < m) :
    ‖compound (p + 1) A.val * (1 - compound (p + 1) (rightProj A (p + 1)))‖ ≤
      ratio A p * ‖compound (p + 1) A.val‖ := by
  refine le_trans (le_of_eq ?_) (norm_one_sub_mul_diagonal_le A hp)
  refine Eq.trans ?_ (norm_compound_unitary_mul_mul_star (p + 1) (leftFrame A) (rightFrame A) _)
  congr 1
  have h1 : compound (p + 1) A.val = compound (p + 1) (leftFrame A).val *
      compound (p + 1) (diagonal fun i : Fin m => singularValue A.val i) *
        compound (p + 1) (star (rightFrame A).val) := by
    rw [← compound_mul, ← compound_mul, leftFrame_mul_mul_star]
  have h2 : compound (p + 1) (star (rightFrame A).val) * compound (p + 1) (rightFrame A).val =
      1 := by
    rw [← compound_mul, Unitary.coe_star_mul_self, compound_one]
  have h3 : compound (p + 1) (coordProj m (p + 1)) *
      compound (p + 1) (diagonal fun i : Fin m => singularValue A.val i) =
      compound (p + 1) (diagonal fun i : Fin m => singularValue A.val i) *
        compound (p + 1) (coordProj m (p + 1)) := by
    rw [← compound_mul, ← compound_mul, coordProj, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]
  rw [rightProj, compound_mul, compound_mul, h1]
  simp only [sub_mul, mul_sub, one_mul, mul_one, h3, mul_assoc]
  rw [← mul_assoc (compound (p + 1) (star (rightFrame A).val)), h2, one_mul]

/-- The dimension of the image of a projection is its trace. -/
theorem finrank_range_toEuclideanLin {P : Matrix (Fin m) (Fin m) ℝ} (hP : P * P = P) {q : ℕ}
    (ht : P.trace = q) : finrank ℝ (LinearMap.range (toEuclideanLin P)) = q := by
  have h : IsIdempotentElem (toEuclideanLin P) := LinearMap.ext fun x => by
    rw [Module.End.mul_apply, ← toEuclideanLin_mul_apply, hP]
  have := (LinearMap.isProj_range_iff_isIdempotentElem _).2 h |>.trace
  rw [toEuclideanLin_eq_toLin_orthonormal, trace_toLin_eq, ht] at this
  rw [toEuclideanLin_eq_toLin_orthonormal]
  exact_mod_cast this.symm

/-- The singular values are at most the norm. -/
theorem singularValue_le_norm (A : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) : singularValue A k ≤ ‖A‖ :=
  singularValues_le _ (W := ⊤) (by simp) (norm_nonneg A) fun x _ => norm_toEuclideanLin_le A x

/-- If a projection `P` of rank `p + 1` almost fixes a unit vector that `Q` almost kills, then the
compound of `Q * P` is small. -/
theorem norm_compound_mul_le_of_almost {P Q : Matrix (Fin m) (Fin m) ℝ} (hP : P * P = P)
    (hP1 : ‖P‖ ≤ 1) (hQ1 : ‖Q‖ ≤ 1) {p : ℕ} (ht : P.trace = (p + 1 : ℕ))
    {e : EuclideanSpace ℝ (Fin m)} (he : ‖e‖ = 1) {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (h1 : ‖toEuclideanLin (1 - P) e‖ ≤ δ) (h2 : ‖toEuclideanLin Q e‖ ≤ δ) :
    ‖compound (p + 1) (Q * P)‖ ≤ 4 * δ := by
  set f := toEuclideanLin P with hf
  have hff : ∀ x, f (f x) = f x := fun x => by rw [hf, ← toEuclideanLin_mul_apply, hP]
  have hfn : ∀ x, ‖f x‖ ≤ ‖x‖ := fun x => (norm_toEuclideanLin_le P x).trans
    (mul_le_of_le_one_left (norm_nonneg x) hP1)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans h1
  have he1 : toEuclideanLin (1 - P) e = e - f e := by
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply]
  rw [he1] at h1
  have hfe : 1 / 2 ≤ ‖f e‖ := by
    have := norm_sub_norm_le e (f e)
    linarith
  have hQfe : ‖toEuclideanLin Q (f e)‖ ≤ 4 * δ * ‖f e‖ := by
    have h3 : toEuclideanLin Q (f e) = toEuclideanLin Q e - toEuclideanLin Q (e - f e) := by
      rw [map_sub]; abel
    have h4 : ‖toEuclideanLin Q (e - f e)‖ ≤ δ := (norm_toEuclideanLin_le Q _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hQ1).trans h1)
    rw [h3]
    nlinarith [norm_sub_le (toEuclideanLin Q e) (toEuclideanLin Q (e - f e))]
  -- the kernel of `P` and `P e` span a subspace on which `Q * P` is small
  have hW : finrank ℝ (EuclideanSpace ℝ (Fin m)) ≤
      finrank ℝ (LinearMap.ker f ⊔ Submodule.span ℝ {f e} : Submodule ℝ _) + p := by
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker f) (Submodule.span ℝ {f e})
    have h4 : LinearMap.ker f ⊓ Submodule.span ℝ {f e} = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun x ⟨hx, hx'⟩ => ?_
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx'
      have : f (a • f e) = 0 := hx
      rwa [map_smul, hff] at this
    have h5 : f e ≠ 0 := fun h => by rw [h, norm_zero] at hfe; norm_num at hfe
    rw [h4, finrank_bot, finrank_span_singleton h5] at h3
    have h6 := f.finrank_range_add_finrank_ker
    rw [hf, finrank_range_toEuclideanLin hP ht, ← hf] at h6
    omega
  have hs : singularValue (Q * P) p ≤ 4 * δ := by
    refine singularValues_le _ hW (by positivity) fun x hx => ?_
    obtain ⟨k, hk, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have hfx : f (k + a • f e) = a • f e := by
      rw [map_add, map_smul, hff, show f k = 0 from hk, zero_add]
    rw [toEuclideanLin_mul_apply, ← hf, hfx, map_smul, norm_smul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hfn _) (by positivity))
    rw [hfx, norm_smul]
    nlinarith [mul_le_mul_of_nonneg_left hQfe (norm_nonneg a)]
  refine (norm_compound_le _ _).trans ?_
  rw [Finset.prod_range_succ]
  refine (mul_le_of_le_one_left ((toEuclideanLin (Q * P)).singularValues_nonneg p) ?_).trans hs
  refine Finset.prod_le_one (fun i _ => (toEuclideanLin (Q * P)).singularValues_nonneg i) fun i _ =>
    (singularValue_le_norm _ _).trans ((norm_mul_le _ _).trans ?_)
  exact mul_le_one₀ hQ1 (norm_nonneg _) hP1

theorem norm_coordProj_le_one (m p : ℕ) : ‖coordProj m p‖ ≤ 1 := by
  rw [coordProj, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  split_ifs <;> simp

theorem norm_topProj_le_one (A : GL (Fin m) ℝ) (p : ℕ) : ‖topProj A p‖ ≤ 1 := by
  rw [topProj, norm_unitary_mul_mul_star]
  exact norm_coordProj_le_one m p

theorem norm_rightProj_le_one (A : GL (Fin m) ℝ) (p : ℕ) : ‖rightProj A p‖ ≤ 1 := by
  rw [rightProj, norm_unitary_mul_mul_star]
  exact norm_coordProj_le_one m p

/-- The compound of a contraction is a contraction. -/
theorem norm_compound_le_one {A : Matrix (Fin m) (Fin m) ℝ} (hA : ‖A‖ ≤ 1) (q : ℕ) :
    ‖compound q A‖ ≤ 1 :=
  (norm_compound_le A q).trans <| Finset.prod_le_one
    (fun i _ => (toEuclideanLin A).singularValues_nonneg i)
    fun i _ => (singularValue_le_norm A i).trans hA

/-- The first right singular vectors of `X` are almost orthogonal to the first left ones of its
inverse. -/
theorem norm_rightProj_mul_topProj_inv_le (X : GL (Fin m) ℝ) {k p : ℕ} (h : k + (p + 1) + 1 = m) :
    ‖rightProj X (p + 1) * topProj X⁻¹ (k + 1)‖ ≤ ratio X p := by
  have e : rightProj X (p + 1) = X⁻¹.val * topProj X (p + 1) * X.val := by
    rw [mul_assoc, eq_comm, Units.inv_mul_eq_iff_eq_mul]
    have h1 := leftFrame_mul_mul_star X
    have h2 : coordProj m (p + 1) * diagonal (fun i : Fin m => singularValue X.val i) =
        diagonal (fun i : Fin m => singularValue X.val i) * coordProj m (p + 1) := by
      rw [coordProj, diagonal_mul_diagonal, diagonal_mul_diagonal]
      simp only [mul_comm]
    rw [topProj, rightProj]
    conv_lhs => rw [← h1]
    conv_rhs => rw [← h1]
    simp only [← mul_assoc]
    rw [mul_assoc _ (star (leftFrame X).val), Unitary.coe_star_mul_self, mul_one,
      mul_assoc _ (star (rightFrame X).val), Unitary.coe_star_mul_self, mul_one,
      mul_assoc _ (coordProj m (p + 1)), h2, ← mul_assoc]
  have e' : rightProj X (p + 1) * topProj X⁻¹ (k + 1) =
      X⁻¹.val * topProj X (p + 1) * (X⁻¹⁻¹.val * topProj X⁻¹ (k + 1)) := by
    rw [e, inv_inv, mul_assoc]
  rw [e', ratio, div_eq_inv_mul]
  refine (norm_mul_le _ _).trans (mul_le_mul (norm_inv_mul_topProj_le X (by omega))
    ((norm_inv_mul_topProj_le X⁻¹ (by omega)).trans ?_) (norm_nonneg _)
    (inv_nonneg.2 ((toEuclideanLin X.val).singularValues_nonneg p)))
  exact inv_le_of_inv_le₀ (singularValue_pos X (by omega)) (inv_singularValue_le X h)

/-- **The defect of transversality shrinks compounds.**  If a unit vector lies close to the first
`p + 1` left singular vectors of `Y` and to the first left singular vectors of `X⁻¹`, in the
complementary number, then the compound of `X * Y` is much smaller than the product of those of `X`
and `Y`. -/
theorem norm_compound_mul_le (X Y : GL (Fin m) ℝ) {k p : ℕ} (h : k + (p + 1) + 1 = m)
    {e : EuclideanSpace ℝ (Fin m)} (he : ‖e‖ = 1) {δ : ℝ} (hδ : δ + ratio X p ≤ 1 / 2)
    (h1 : ‖toEuclideanLin (1 - topProj Y (p + 1)) e‖ ≤ δ)
    (h2 : ‖toEuclideanLin (1 - topProj X⁻¹ (k + 1)) e‖ ≤ δ) :
    ‖compound (p + 1) (X * Y).val‖ ≤ (4 * δ + 5 * ratio X p + ratio Y p) *
      (‖compound (p + 1) X.val‖ * ‖compound (p + 1) Y.val‖) := by
  set P := topProj Y (p + 1)
  set Q := rightProj X (p + 1)
  have hX := ratio_nonneg X p
  have hQe : ‖toEuclideanLin Q e‖ ≤ δ + ratio X p := by
    have h3 : toEuclideanLin Q e = toEuclideanLin Q (toEuclideanLin (1 - topProj X⁻¹ (k + 1)) e) +
        toEuclideanLin (Q * topProj X⁻¹ (k + 1)) e := by
      rw [← toEuclideanLin_mul_apply, ← LinearMap.add_apply, ← map_add]
      congr 2
      noncomm_ring
    rw [h3]
    refine (norm_add_le _ _).trans (add_le_add ((norm_toEuclideanLin_le _ _).trans ?_)
      ((norm_toEuclideanLin_le _ _).trans ?_))
    · exact (mul_le_of_le_one_left (norm_nonneg _) (norm_rightProj_le_one X _)).trans h2
    · rw [he, mul_one]
      exact norm_rightProj_mul_topProj_inv_le X h
  have hQP := norm_compound_mul_le_of_almost (P := P) (Q := Q)
    (topProj_mul_topProj Y le_rfl) (norm_topProj_le_one Y _) (norm_rightProj_le_one X _)
    (trace_topProj Y (by omega)) he hδ (h1.trans (le_add_of_nonneg_right hX)) hQe
  have hsplit : compound (p + 1) (X * Y).val =
      compound (p + 1) X.val * (1 - compound (p + 1) Q) * compound (p + 1) Y.val +
        (compound (p + 1) X.val * compound (p + 1) Q *
          ((1 - compound (p + 1) P) * compound (p + 1) Y.val) +
        compound (p + 1) X.val * compound (p + 1) (Q * P) * compound (p + 1) Y.val) := by
    rw [Units.val_mul, compound_mul, compound_mul]
    noncomm_ring
  have a1 := norm_compound_mul_one_sub_rightProj_le X (p := p) (by omega)
  have a2 := norm_one_sub_compound_topProj_mul_le Y (p := p) (by omega)
  have a3 := norm_compound_le_one (norm_rightProj_le_one X (p + 1)) (p + 1)
  rw [hsplit]
  calc _ ≤ ratio X p * ‖compound (p + 1) X.val‖ * ‖compound (p + 1) Y.val‖ +
        (‖compound (p + 1) X.val‖ * 1 * (ratio Y p * ‖compound (p + 1) Y.val‖) +
          ‖compound (p + 1) X.val‖ * (4 * (δ + ratio X p)) * ‖compound (p + 1) Y.val‖) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
        · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right a1 (norm_nonneg _))
        · exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left a3 (norm_nonneg _))) a2 (norm_nonneg _) (by positivity))
        · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left hQP (norm_nonneg _))) (norm_nonneg _))
    _ = _ := by ring

end FurtherNotions.Anosov
