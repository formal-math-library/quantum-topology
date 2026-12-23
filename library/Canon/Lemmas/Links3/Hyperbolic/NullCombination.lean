/-
Continuity of the straight ideal simplices of hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Canon.Lemmas.Links3.Hyperbolic.HermitianPoint

/-!
# Combinations of the null matrices of vectors

Vectors `vᵢ` of different lines of `ℂ²` and weights `xᵢ ≥ 0`, two of them positive, give the
positive definite Hermitian matrix `∑ xᵢ vᵢ vᵢ*`, and so a point of hyperbolic space. It depends
continuously on the weights, and when all but one of them tend to zero it enters every horoball at
the point at infinity of the vector that is left.
-/

noncomputable section

open Hyperbolic Matrix Published2.HermitianModel Set Topology

open scoped ComplexOrder MatrixGroups OnePoint

namespace Published3.HermitianPoint

variable {ι : Type*} [Fintype ι] {v : ι → {v : Fin 2 → ℂ // v ≠ 0}}

/-- Every point at infinity is a parabolic fixed point of the group of all isometries. -/
theorem isParabolicFixedPoint_top (p : OnePoint ℂ) : IsParabolicFixedPoint ⊤ p := by
  obtain ⟨g, rfl⟩ := exists_moebiusAtInfinity_infty_eq p
  let t : SL(2, ℂ) := ⟨!![1, 1; 0, 1], by simp⟩
  refine ⟨g * t * g⁻¹, Subgroup.mem_top _, ?_, ?_⟩
  · have h : (t : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic :=
      (isParabolic_iff_of_upperTriangular rfl).2 ⟨rfl, one_ne_zero⟩
    have h1 := (GeneralLinearGroup.isParabolic_conj_iff (SpecialLinearGroup.toGL g)
      (SpecialLinearGroup.toGL t)).2 h
    rwa [← map_mul, ← map_inv, ← map_mul] at h1
  · rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply]
    exact congrArg (moebiusAtInfinity g) (OnePoint.smul_infty_eq_self_iff.2 rfl)

/-- Two vectors of different lines of `ℂ²` have nonzero determinant. -/
theorem det_ne_zero {v w : {v : Fin 2 → ℂ // v ≠ 0}}
    (h : Projectivization.mk' ℂ v ≠ Projectivization.mk' ℂ w) :
    v.1 0 * w.1 1 - v.1 1 * w.1 0 ≠ 0 := by
  intro h0
  refine h ((Projectivization.mk_eq_mk_iff' ℂ v.1 w.1 v.2 w.2).2 ?_)
  by_cases h1 : w.1 1 = 0
  · have h2 : w.1 0 ≠ 0 := fun h2 => w.2 (funext fun i => by fin_cases i <;> assumption)
    have h3 : v.1 1 = 0 := by
      rw [h1, mul_zero, zero_sub, neg_eq_zero] at h0
      exact (mul_eq_zero.1 h0).resolve_right h2
    refine ⟨v.1 0 / w.1 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h2]
    · simp [h1, h3]
  · refine ⟨v.1 1 / w.1 1, funext fun i => ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -h0
    · simp [h1]

/-- The value of the form with the matrix `∑ xᵢ vᵢ vᵢ*` at a vector. -/
theorem dotProduct_sum_mulVec (v : ι → Fin 2 → ℂ) (x : ι → ℝ) (u : Fin 2 → ℂ) :
    star u ⬝ᵥ ((∑ i, x i • vecMulVec (v i) (star (v i))) *ᵥ u) =
      ((∑ i, x i * Complex.normSq (star (v i) ⬝ᵥ u) : ℝ) : ℂ) := by
  rw [sum_mulVec, dotProduct_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, vecMulVec_mulVec, dotProduct_smul, dotProduct_smul, star_dotProduct u,
    Complex.ofReal_mul, ← Complex.mul_conj]
  generalize star (v i) ⬝ᵥ u = c
  simp [mul_comm]

/-- The matrix `∑ xᵢ vᵢ vᵢ*` is positive definite when two of the weights are positive. -/
theorem posDef_sum (hv : Function.Injective fun i => Projectivization.mk' ℂ (v i)) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) {i j : ι} (hij : i ≠ j) (hi : 0 < x i) (hj : 0 < x j) :
    (∑ i, x i • vecMulVec (v i).1 (star (v i).1)).PosDef := by
  refine .of_dotProduct_mulVec_pos ?_ fun u hu => ?_
  · rw [IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_smul, conjTranspose_vecMulVec, star_star, star_trivial]
  · rw [dotProduct_sum_mulVec]
    refine Complex.zero_lt_real.2 (lt_of_le_of_ne
      (Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (Complex.normSq_nonneg _)) fun h0 => hu ?_)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      fun k _ => mul_nonneg (hx k) (Complex.normSq_nonneg (star (v k).1 ⬝ᵥ u))).1 h0.symm
    have h2 : ∀ k, 0 < x k → star (v k).1 ⬝ᵥ u = 0 := fun k hk =>
      Complex.normSq_eq_zero.1 ((mul_eq_zero.1 (h1 k (Finset.mem_univ k))).resolve_left hk.ne')
    have a := h2 i hi
    have b := h2 j hj
    have c : star ((v i).1 0 * (v j).1 1 - (v i).1 1 * (v j).1 0) ≠ 0 :=
      star_ne_zero.2 (det_ne_zero (hv.ne hij))
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply] at a b
    simp only [star_sub, star_mul'] at c
    funext k
    fin_cases k
    · refine (mul_eq_zero.1 (?_ : (star ((v i).1 0) * star ((v j).1 1) -
        star ((v i).1 1) * star ((v j).1 0)) * u 0 = 0)).resolve_left c
      linear_combination star ((v j).1 1) * a - star ((v i).1 1) * b
    · refine (mul_eq_zero.1 (?_ : (star ((v i).1 0) * star ((v j).1 1) -
        star ((v i).1 1) * star ((v j).1 0)) * u 1 = 0)).resolve_left c
      linear_combination star ((v i).1 0) * b - star ((v j).1 0) * a

/-- In the standard simplex, two coordinates of a point other than the vertices are positive. -/
theorem exists_pos_pos {x : ι → ℝ} (hx : x ∈ stdSimplex ℝ ι) (h : ∀ i, x i ≠ 1) :
    ∃ i j, i ≠ j ∧ 0 < x i ∧ 0 < x j := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ : ι => (0 : ℝ))
    (g := x) (by rw [hx.2]; simp)
  have h1 : ∑ j ∈ Finset.univ.erase i, x j = 1 - x i := by
    rw [← hx.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
  have h2 : x i ≤ 1 := hx.2 ▸ Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
  obtain ⟨j, hj, hj'⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ.erase i)
    (f := fun _ : ι => (0 : ℝ)) (g := x)
    (by rw [h1]; simpa using lt_of_le_of_ne h2 (h i))
  exact ⟨i, j, (Finset.ne_of_mem_erase hj).symm, hi, hj'⟩

/-- The matrix `∑ xᵢ vᵢ vᵢ*` is positive definite at every point `x` of the standard simplex other
than the vertices. -/
theorem posDef_of_ne_one (hv : Function.Injective fun i => Projectivization.mk' ℂ (v i))
    (x : stdSimplex ℝ ι) (h : ∀ i, x i ≠ 1) :
    (∑ i, x i • vecMulVec (v i).1 (star (v i).1)).PosDef := by
  obtain ⟨i, j, hij, hi, hj⟩ := exists_pos_pos x.2 h
  exact posDef_sum hv x.2.1 hij hi hj

/-- Where one coordinate of a point of the standard simplex is one, the others are zero. -/
theorem eq_zero_of_eq_one {x : stdSimplex ℝ ι} {i : ι} (hi : x i = 1) {j : ι} (hj : j ≠ i) :
    x j = 0 := by
  classical
  have h := x.2.2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  have h0 : ∑ j ∈ Finset.univ.erase i, x.1 j = 0 := by
    have : x.1 i = 1 := hi
    linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => x.2.1 j).1 h0 j
    (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)

/-- At most one coordinate of a point of the standard simplex is one. -/
theorem eq_of_eq_one {x : stdSimplex ℝ ι} {i j : ι} (hi : x i = 1) (hj : x j = 1) : i = j := by
  by_contra h
  rw [eq_zero_of_eq_one hj h] at hi
  exact zero_ne_one hi

/-- The point of `∑ xⱼ uⱼ uⱼ*` has height greater than one when `uᵢ` is a vector of the point `∞`
and its weight is large against the others. -/
theorem one_lt_t {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (u : ι → Fin 2 → ℂ)
    (hM : (∑ i, x i • vecMulVec (u i) (star (u i))).PosDef) {i : ι} (hi : u i 1 = 0)
    (h : ∑ j, x j * Complex.normSq (u j 1) < x i * Complex.normSq (u i 0)) :
    1 < (ofHermitian _ hM).t := by
  classical
  set A := ∑ j ∈ Finset.univ.erase i, x j • vecMulVec (u j) (star (u j))
  have hA : 0 ≤ A.det.re := (Complex.le_def.1 (posSemidef_sum _ fun j _ =>
    (posSemidef_vecMulVec_self_star (u j)).smul (hx j) : A.PosSemidef).det_nonneg).1
  set N := ∑ i, x i • vecMulVec (u i) (star (u i)) with hN
  have e : N = x i • vecMulVec (u i) (star (u i)) + A := by
    rw [hN, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have e1 : N 1 1 = ((∑ j, x j * Complex.normSq (u j 1) : ℝ) : ℂ) := by
    rw [hN, Matrix.sum_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_apply, vecMulVec_apply, Complex.ofReal_mul, ← Complex.mul_conj]
    rfl
  have e2 : N.det = ((x i * Complex.normSq (u i 0) : ℝ) : ℂ) * N 1 1 + A.det := by
    rw [det_fin_two, det_fin_two, e]
    simp [vecMulVec_apply, hi, ← Complex.mul_conj]
    ring
  set q := ∑ j, x j * Complex.normSq (u j 1)
  have hq : 0 < q := by
    have := hM.diag_pos (i := 1)
    rw [e1] at this
    exact Complex.zero_lt_real.1 this
  have ht : (ofHermitian N hM).t = √N.det.re / (N 1 1).re := rfl
  rw [ht, e1, Complex.ofReal_re, one_lt_div hq]
  refine Real.lt_sqrt_of_sq_lt ?_
  rw [e2, e1, Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
  nlinarith

/-- The congruent matrix of `∑ xᵢ vᵢ vᵢ*`. -/
theorem mul_sum_mul (B : Matrix (Fin 2) (Fin 2) ℂ) (v : ι → Fin 2 → ℂ) (x : ι → ℝ) :
    B * (∑ i, x i • vecMulVec (v i) (star (v i))) * Bᴴ =
      ∑ i, x i • vecMulVec (B *ᵥ v i) (star (B *ᵥ v i)) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, star_mulVec]

/-- If the point `∞` is sent by `g` to the point at infinity of the vector `w`, then `g⁻¹ w` is a
vector of `∞`. -/
theorem inv_mulVec_one {g : SL(2, ℂ)} {w : {v : Fin 2 → ℂ // v ≠ 0}}
    (h : moebiusAtInfinity g ∞ = (OnePoint.equivProjectivization ℂ).symm
      (Projectivization.mk' ℂ w)) :
    ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).mulVec w.1 1 = 0 := by
  rw [moebiusAtInfinity, OnePoint.smul_infty_def] at h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ w.2).1
    ((OnePoint.equivProjectivization ℂ).symm.injective h)
  have h0 : a * w.1 0 = g 0 0 := congrFun ha 0
  have h1 : a * w.1 1 = g 1 0 := congrFun ha 1
  rw [SpecialLinearGroup.SL2_inv_expl, mulVec, dotProduct, Fin.sum_univ_two]
  change -g 1 0 * w.1 0 + g 0 0 * w.1 1 = 0
  linear_combination w.1 0 * h1 - w.1 1 * h0

/-- A map of the standard simplex to hyperbolic space with its cusps is continuous if it is given by
the matrices `∑ xᵢ vᵢ vᵢ*` and has the points at infinity of the vectors `vᵢ` as its vertices. -/
theorem continuous_of_sum {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hv : Function.Injective fun i => Projectivization.mk' ℂ (v i))
    (c : ι → {p : OnePoint ℂ // IsParabolicFixedPoint Γ p})
    (hc : ∀ i, (c i).1 = (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk' ℂ (v i)))
    {f : stdSimplex ℝ ι → CuspidalHalfSpace Γ}
    (h1 : ∀ (x : stdSimplex ℝ ι) (h : ∃ i, x i = 1), f x = CuspidalHalfSpace.ofCusp (c h.choose))
    (h2 : ∀ (x : stdSimplex ℝ ι) (h : (∑ i, x i • vecMulVec (v i).1 (star (v i).1)).PosDef),
      (∀ i, x i ≠ 1) → f x = CuspidalHalfSpace.ofPoint (ofHermitian _ h)) :
    Continuous f := by
  replace h1 : ∀ (x : stdSimplex ℝ ι) (i : ι), x i = 1 → f x = CuspidalHalfSpace.ofCusp (c i) :=
    fun x i hi => by
      have h : ∃ i, x i = 1 := ⟨i, hi⟩
      rw [h1 x h, eq_of_eq_one h.choose_spec hi]
  have hpos := posDef_of_ne_one hv
  have hcont : ∀ i, Continuous fun x : stdSimplex ℝ ι => x i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  set U : Set (stdSimplex ℝ ι) := {x | ∀ i, x i ≠ 1} with hUdef
  have hU : IsOpen U := by
    rw [hUdef, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (hcont i) continuous_const
  let F : U → UpperHalfSpace := fun x => ofHermitian _ (hpos x.1 x.2)
  have hF : Continuous F := continuous_ofHermitian
    (continuous_finsetSum _ fun i _ => ((hcont i).comp continuous_subtype_val).smul
      continuous_const) _
  have key : ∀ V : Set UpperHalfSpace, IsOpen V →
      IsOpen (f ⁻¹' (CuspidalHalfSpace.ofPoint '' V)) := fun V hV => by
    have e : f ⁻¹' (CuspidalHalfSpace.ofPoint '' V) = Subtype.val '' (F ⁻¹' V) := by
      ext x
      constructor
      · rintro ⟨p, hp, e⟩
        have hx : x ∈ U := fun i hi => by
          rw [h1 x i hi] at e
          exact Sum.inl_ne_inr e
        refine ⟨⟨x, hx⟩, ?_, rfl⟩
        rw [h2 x (hpos x hx) hx] at e
        rwa [Sum.inl_injective e] at hp
      · rintro ⟨⟨x, hx⟩, hp, rfl⟩
        exact ⟨_, hp, (h2 x (hpos x hx) hx).symm⟩
    rw [e]
    exact hU.isOpenMap_subtype_val _ (hV.preimage hF)
  refine continuous_generateFrom_iff.2 ?_
  rintro W (⟨V, hV, rfl⟩ | ⟨g, p, hp, rfl⟩)
  · exact key V hV
  rw [isOpen_iff_mem_nhds]
  intro x hx
  by_cases hxU : x ∈ U
  · have hx' : f x ∈ CuspidalHalfSpace.ofPoint '' horoball g := by
      refine hx.resolve_left fun hx => ?_
      rw [h2 x (hpos x hxU) hxU] at hx
      exact Sum.inl_ne_inr hx
    exact Filter.mem_of_superset ((key _ ((IsometryEquiv.constSMul g).toHomeomorph.isOpenMap _
      (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)))).mem_nhds hx')
      (preimage_mono (subset_insert _ _))
  · obtain ⟨i, hi⟩ : ∃ i, x i = 1 := by simpa [U] using hxU
    have hci : c i = p := by
      rcases hx with hx | ⟨y, -, hy⟩
      · rw [h1 x i hi] at hx
        exact Sum.inr_injective hx
      · rw [h1 x i hi] at hy
        exact (Sum.inl_ne_inr hy).elim
    set u : ι → Fin 2 → ℂ := fun j => ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ (v j).1
    have hu1 : u i 1 = 0 := inv_mulVec_one (by rw [hp, ← hci, hc])
    have hu0 : u i 0 ≠ 0 := fun h => (v i).2 <|
      mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (by
        rw [(g⁻¹).det_coe]
        exact isUnit_one)) <| by
        rw [mulVec_zero]
        exact funext fun k => by fin_cases k <;> assumption
    have hW : IsOpen {y : stdSimplex ℝ ι |
        ∑ j, y j * Complex.normSq (u j 1) < y i * Complex.normSq (u i 0)} :=
      isOpen_lt (continuous_finsetSum _ fun j _ => (hcont j).mul continuous_const)
        ((hcont i).mul continuous_const)
    refine Filter.mem_of_superset (hW.mem_nhds ?_) fun y hy => ?_
    · rw [mem_ofPred_eq, hi, one_mul, Finset.sum_eq_zero fun j _ => ?_]
      · exact Complex.normSq_pos.2 hu0
      · rcases eq_or_ne j i with rfl | hj
        · rw [hu1, map_zero, mul_zero]
        · rw [eq_zero_of_eq_one hi hj, zero_mul]
    · by_cases hyU : y ∈ U
      · refine Or.inr ⟨_, ⟨g⁻¹ • ofHermitian _ (hpos y hyU), ?_, smul_inv_smul g _⟩,
          (h2 y (hpos y hyU) hyU).symm⟩
        have h := posDef_congr g⁻¹ (hpos y hyU)
        have ht : ∀ N (hN : N.PosDef), N = ∑ j, y j • vecMulVec (u j) (star (u j)) →
            1 < (ofHermitian N hN).t := by
          rintro _ hN rfl
          exact one_lt_t y.2.1 u hN hu1 hy
        rw [mem_ofPred_eq, ← ofHermitian_congr g⁻¹ (hpos y hyU) h]
        exact ht _ h (mul_sum_mul _ _ _)
      · obtain ⟨k, hk⟩ : ∃ k, y k = 1 := by simpa [U] using hyU
        rcases eq_or_ne k i with rfl | hki
        · exact Or.inl (by rw [h1 y k hk, hci]; rfl)
        · rw [mem_ofPred_eq, eq_zero_of_eq_one hk hki.symm, zero_mul] at hy
          exact absurd hy (not_lt.2 (Finset.sum_nonneg fun j _ =>
            mul_nonneg (y.2.1 j) (Complex.normSq_nonneg _)))

end Published3.HermitianPoint

end
