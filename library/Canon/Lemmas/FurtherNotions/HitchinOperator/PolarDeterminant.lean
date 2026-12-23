/-
The polarised determinant of a holomorphic family of real linear maps.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Determinant

/-!
# The polarised determinant of a holomorphic family

The real determinant of a real linear map of `ℂ ^ m` is a complex determinant of twice the size,
built from the complex linear part `a` of the map, its antilinear part `b` and their conjugates.
With the parts of a second map in the lower rows it becomes a function of two maps, holomorphic in
the first one and antiholomorphic in the second one.

Let the maps `Φ ξ` depend holomorphically on `ξ` and carry the imaginary part of one positive
Hermitian form to those of others, with `Φ 0` the identity.  Then `a` is invertible and `a⁻¹ b` does
not increase the length, so by the lemma of Schwarz it is small for small `ξ`, and the polarised
determinant differs from the product of the determinants of the linear parts by a bounded factor.

## Main definitions and results

* `FurtherNotions.HitchinOperator.linearPart`, `FurtherNotions.HitchinOperator.antilinearPart`: the parts;
* `FurtherNotions.HitchinOperator.polarDet`: the polarised determinant;
* `FurtherNotions.HitchinOperator.polarDet_self`: on the diagonal it is the real determinant;
* `FurtherNotions.HitchinOperator.norm_polarDet_sq_le`: it has no zeros and is bounded near `0`.
-/

open Complex Matrix Metric
open scoped ComplexConjugate ComplexOrder

noncomputable section

namespace FurtherNotions.HitchinOperator

variable {m : ℕ}

/-- The complex linear part of a real linear map of `ℂ ^ m`. -/
def linearPart (Φ : (Fin m → ℂ) →ₗ[ℝ] Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun j k => 2⁻¹ * (Φ (Pi.single k 1) j - I * Φ (Pi.single k I) j)

/-- The complex antilinear part of a real linear map of `ℂ ^ m`. -/
def antilinearPart (Φ : (Fin m → ℂ) →ₗ[ℝ] Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun j k => 2⁻¹ * (Φ (Pi.single k 1) j + I * Φ (Pi.single k I) j)

/-- The polarised determinant of two real linear maps of `ℂ ^ m`. -/
def polarDet (Φ Ψ : (Fin m → ℂ) →ₗ[ℝ] Fin m → ℂ) : ℂ :=
  (fromBlocks (linearPart Φ) (antilinearPart Φ) ((antilinearPart Ψ).map conj)
    ((linearPart Ψ).map conj)).det

/-- A real linear map is the sum of its two parts. -/
theorem linearPart_mulVec_add (Φ : (Fin m → ℂ) →ₗ[ℝ] Fin m → ℂ) (u : Fin m → ℂ) :
    linearPart Φ *ᵥ u + antilinearPart Φ *ᵥ star u = Φ u := by
  have hu : u = ∑ k, ((u k).re • (Pi.single k 1 : Fin m → ℂ) +
      (u k).im • (Pi.single k I : Fin m → ℂ)) := by
    ext j
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp [Complex.re_add_im]
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  conv_rhs => rw [hu]
  ext j
  simp only [map_sum, map_add, map_smul, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, mulVec,
    dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [linearPart, antilinearPart, of_apply, Pi.star_apply, real_smul]
  have h1 : u k = (u k).re + (u k).im * I := (Complex.re_add_im (u k)).symm
  have h2 : star (u k) = (u k).re - (u k).im * I := by apply Complex.ext <;> simp
  linear_combination 2⁻¹ * (Φ (Pi.single k 1) j - I * Φ (Pi.single k I) j) * h1 +
    2⁻¹ * (Φ (Pi.single k 1) j + I * Φ (Pi.single k I) j) * h2 -
      Φ (Pi.single k I) j * (u k).im * Complex.I_sq

/-- The real and imaginary parts of the coordinates of a vector. -/
def reImEquiv (m : ℕ) : (Fin m → ℂ) ≃ₗ[ℝ] Fin m ⊕ Fin m → ℝ where
  toFun u := Sum.elim (fun k => (u k).re) fun k => (u k).im
  invFun x k := ⟨x (Sum.inl k), x (Sum.inr k)⟩
  map_add' u v := by ext (k | k) <;> simp
  map_smul' c u := by ext (k | k) <;> simp
  left_inv u := rfl
  right_inv x := by ext (k | k) <;> rfl

/-- The first coordinates are the real parts. -/
@[simp]
theorem reImEquiv_inl (u : Fin m → ℂ) (k : Fin m) :
    reImEquiv m u (Sum.inl k) = (u k).re := rfl

/-- The last coordinates are the imaginary parts. -/
@[simp]
theorem reImEquiv_inr (u : Fin m → ℂ) (k : Fin m) :
    reImEquiv m u (Sum.inr k) = (u k).im := rfl

/-- On the diagonal the polarised determinant is the real determinant. -/
theorem polarDet_self (Φ : (Fin m → ℂ) →ₗ[ℝ] Fin m → ℂ) : polarDet Φ Φ = LinearMap.det Φ := by
  let β := Module.Basis.ofEquivFun (reImEquiv m)
  have hl : ∀ k, β (Sum.inl k) = Pi.single k 1 := fun k => (reImEquiv m).injective (by
    rw [Module.Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
    ext (j | j) <;> by_cases h : j = k <;> simp [h])
  have hr : ∀ k, β (Sum.inr k) = Pi.single k I := fun k => (reImEquiv m).injective (by
    rw [Module.Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
    ext (j | j) <;> by_cases h : j = k <;> simp [h])
  let P : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := fromBlocks 1 (I • 1) 1 (-I • 1)
  have hP : P.det ≠ 0 := by
    rw [det_fromBlocks_one₁₁, one_mul, ← sub_smul, det_smul, det_one, mul_one]
    refine pow_ne_zero _ ?_
    rw [← neg_add', neg_ne_zero, ← two_mul]
    exact mul_ne_zero two_ne_zero I_ne_zero
  have hM : P * (LinearMap.toMatrix β β Φ).map ofRealHom =
      fromBlocks (linearPart Φ) (antilinearPart Φ) ((antilinearPart Φ).map conj)
        ((linearPart Φ).map conj) * P := by
    have h0 : ∀ p q, (LinearMap.toMatrix β β Φ) p q = reImEquiv m (Φ (β q)) p := fun p q => by
      rw [LinearMap.toMatrix_apply]
      rfl
    rw [← fromBlocks_toBlocks ((LinearMap.toMatrix β β Φ).map ofRealHom), fromBlocks_multiply,
      fromBlocks_multiply]
    have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
    have hc : ∀ z : ℂ, conj z = z.re - z.im * I := fun z => by apply Complex.ext <;> simp
    congr 1 <;> ext j k
    · simp [toBlocks₁₁, toBlocks₂₁, h0, hl, linearPart, antilinearPart]
      linear_combination re_add_im (Φ (Pi.single k 1) j)
    · simp [toBlocks₁₂, toBlocks₂₂, h0, hr, linearPart, antilinearPart]
      linear_combination re_add_im (Φ (Pi.single k I) j) + Φ (Pi.single k I) j * I_sq
    · simp [toBlocks₁₁, toBlocks₂₁, h0, hl, h2, linearPart, antilinearPart]
      linear_combination -hc (Φ (Pi.single k 1) j)
    · simp [toBlocks₁₂, toBlocks₂₂, h0, hr, h2, linearPart, antilinearPart]
      linear_combination -hc (Φ (Pi.single k I) j) + conj (Φ (Pi.single k I) j) * I_sq
  have h := congrArg Matrix.det hM
  rw [det_mul, det_mul, mul_comm] at h
  refine (mul_right_cancel₀ hP h).symm.trans ?_
  rw [← LinearMap.det_toMatrix β Φ]
  exact (RingHom.map_det ofRealHom _).symm

/-- The Cauchy-Schwarz inequality for the form of a positive matrix. -/
theorem norm_dotProduct_mulVec_sq_le {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.PosSemidef)
    (x y : Fin m → ℂ) :
    ‖x ⬝ᵥ K *ᵥ star y‖ ^ 2 ≤ (x ⬝ᵥ K *ᵥ star x).re * (y ⬝ᵥ K *ᵥ star y).re := by
  have h := @inner_mul_inner_self_le ℂ (Fin m → ℂ) _ (K.toSeminormedAddCommGroup hK)
    (K.toInnerProductSpace hK) (star x) (star y)
  rw [@norm_inner_symm ℂ (Fin m → ℂ) _ (K.toSeminormedAddCommGroup hK)
    (K.toInnerProductSpace hK) (star y) (star x), ← sq] at h
  have hi : ∀ a b : Fin m → ℂ, @inner ℂ (Fin m → ℂ) (K.toInnerProductSpace hK).toInner (star a)
      (star b) = a ⬝ᵥ K *ᵥ star b := fun a b => by
    change (K *ᵥ star b) ⬝ᵥ star (star a) = _
    rw [star_star, dotProduct_comm]
  rw [hi, hi, hi] at h
  exact h

/-- The form of a Hermitian matrix is Hermitian. -/
theorem star_dotProduct_mulVec {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian)
    (x y : Fin m → ℂ) : star (x ⬝ᵥ K *ᵥ star y) = y ⬝ᵥ K *ᵥ star x := by
  rw [← star_dotProduct_star, star_mulVec, star_star, hK.eq, dotProduct_mulVec]

variable {Φ : (Fin m → ℂ) →ₗ[ℝ] Fin m → ℂ} {K K₀ : Matrix (Fin m) (Fin m) ℂ}

/-- If a real linear map carries the imaginary part of a positive form to that of a second one, then
its antilinear part is dominated by its linear part. -/
theorem re_dotProduct_le (hK : K.PosSemidef) (hK₀ : K₀.IsHermitian)
    (hσ : ∀ u v, (Φ u ⬝ᵥ K *ᵥ star (Φ v)).im = (u ⬝ᵥ K₀ *ᵥ star v).im) {u v : Fin m → ℂ}
    (h : linearPart Φ *ᵥ v + antilinearPart Φ *ᵥ star u = 0) :
    (v ⬝ᵥ K₀ *ᵥ star v).re ≤ (u ⬝ᵥ K₀ *ᵥ star u).re := by
  have h1 : Φ (v + u) = (-I) • Φ ((-I) • (v - u)) := by
    rw [← linearPart_mulVec_add, ← linearPart_mulVec_add Φ ((-I) • (v - u))]
    have hs : star ((-I) • (v - u)) = I • (star v - star u) := by
      rw [star_smul, star_sub]
      simp
    rw [hs, star_add, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_sub, mulVec_sub,
      smul_add, smul_smul, smul_smul, neg_mul_neg, neg_mul, I_mul_I, neg_neg, neg_one_smul,
      one_smul, eq_neg_of_add_eq_zero_left h]
    abel
  have h2 := hσ (v + u) ((-I) • (v - u))
  have h3 : ∀ x : Fin m → ℂ, 0 ≤ (x ⬝ᵥ K *ᵥ star x).re := fun x => by
    have := (hK.dotProduct_mulVec_nonneg (star x))
    rw [star_star] at this
    exact (Complex.nonneg_iff.1 this).1
  have h4 := h3 (Φ ((-I) • (v - u)))
  have h5 := congrArg Complex.re (star_dotProduct_mulVec hK₀ u v)
  rw [h1, smul_dotProduct, smul_eq_mul] at h2
  have h6 : star ((-I) • (v - u)) = I • (star v - star u) := by
    rw [star_smul, star_sub]
    simp
  rw [h6, mulVec_smul, dotProduct_smul, smul_eq_mul, mulVec_sub, dotProduct_sub, add_dotProduct,
    add_dotProduct] at h2
  generalize Φ ((-I) • (v - u)) = w at h2 h4
  simp at h2 h5
  linarith

/-- The form of a positive definite matrix is definite. -/
theorem re_dotProduct_pos (hK : K.PosDef) {x : Fin m → ℂ} (hx : x ≠ 0) :
    0 < (x ⬝ᵥ K *ᵥ star x).re := by
  have := hK.dotProduct_mulVec_pos (star_ne_zero.2 hx)
  rw [star_star] at this
  exact (Complex.pos_iff.1 this).1

/-- The complex linear part of such a map is invertible. -/
theorem det_linearPart_ne_zero (hK : K.PosSemidef) (hK₀ : K₀.PosDef)
    (hσ : ∀ u v, (Φ u ⬝ᵥ K *ᵥ star (Φ v)).im = (u ⬝ᵥ K₀ *ᵥ star v).im) :
    (linearPart Φ).det ≠ 0 := fun h => by
  obtain ⟨v, hv, h⟩ := exists_mulVec_eq_zero_iff.2 h
  have h1 := re_dotProduct_le hK hK₀.isHermitian hσ (u := 0) (v := v) (by simp [h])
  have h2 := re_dotProduct_pos hK₀ hv
  simp at h1
  linarith

/-- The antilinear part of a real linear map, divided by the linear part. -/
def dilatation (Φ : (Fin m → ℂ) →ₗ[ℝ] Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  (linearPart Φ)⁻¹ * antilinearPart Φ

/-- The dilatation does not increase the length. -/
theorem re_dotProduct_dilatation_le (hK : K.PosSemidef) (hK₀ : K₀.PosDef)
    (hσ : ∀ u v, (Φ u ⬝ᵥ K *ᵥ star (Φ v)).im = (u ⬝ᵥ K₀ *ᵥ star v).im) (u : Fin m → ℂ) :
    ((dilatation Φ *ᵥ star u) ⬝ᵥ K₀ *ᵥ star (dilatation Φ *ᵥ star u)).re ≤
      (u ⬝ᵥ K₀ *ᵥ star u).re := by
  have h := re_dotProduct_le hK hK₀.isHermitian hσ (u := u) (v := -(dilatation Φ *ᵥ star u)) (by
    rw [mulVec_neg, mulVec_mulVec, dilatation, mul_nonsing_inv_cancel_left _ _
      (isUnit_iff_ne_zero.2 (det_linearPart_ne_zero hK hK₀ hσ)), neg_add_cancel])
  rwa [star_neg, mulVec_neg, neg_dotProduct_neg] at h

/-- A determinant close to one: the eigenvalues of `T` are small. -/
theorem norm_det_one_sub {T : Matrix (Fin m) (Fin m) ℂ} {r : ℝ} (hr : r ≤ 1)
    (hT : ∀ (μ : ℂ) (w : Fin m → ℂ), w ≠ 0 → T *ᵥ w = μ • w → ‖μ‖ ≤ r) :
    (1 - r) ^ m ≤ ‖(1 - T).det‖ ∧ ‖(1 - T).det‖ ≤ (1 + r) ^ m := by
  have hprod : ∀ s : Multiset ℂ, (∀ μ ∈ s, ‖μ‖ ≤ r) →
      (1 - r) ^ s.card ≤ ‖(s.map fun μ => 1 - μ).prod‖ ∧
        ‖(s.map fun μ => 1 - μ).prod‖ ≤ (1 + r) ^ s.card := fun s => by
    induction s using Multiset.induction with
    | empty => simp
    | cons μ s ih =>
      intro h
      have h1 := h μ (Multiset.mem_cons_self μ s)
      obtain ⟨h2, h3⟩ := ih fun ν hν => h ν (Multiset.mem_cons_of_mem hν)
      have h4 : 1 - r ≤ ‖1 - μ‖ := by
        have := norm_sub_norm_le (1 : ℂ) μ
        rw [norm_one] at this
        linarith
      have h5 : ‖1 - μ‖ ≤ 1 + r := by
        have := norm_sub_le (1 : ℂ) μ
        rw [norm_one] at this
        linarith
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ', pow_succ']
      have h6 : 0 ≤ 1 - r := sub_nonneg.2 hr
      exact ⟨mul_le_mul h4 h2 (pow_nonneg h6 _) (norm_nonneg _),
        mul_le_mul h5 h3 (norm_nonneg _) (h6.trans (h4.trans h5))⟩
  have h1 : (1 - T).det = (T.charpoly.roots.map fun μ => 1 - μ).prod := by
    rw [← (IsAlgClosed.splits T.charpoly).eval_eq_prod_roots_of_monic T.charpoly_monic,
      eval_charpoly]
    simp
  have h2 : T.charpoly.roots.card = m := by
    rw [← (IsAlgClosed.splits T.charpoly).natDegree_eq_card_roots, charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have h3 := hprod T.charpoly.roots fun μ hμ => by
    have h4 := (Polynomial.mem_roots'.1 hμ).2
    rw [Polynomial.IsRoot.def, eval_charpoly] at h4
    obtain ⟨w, hw, h5⟩ := exists_mulVec_eq_zero_iff.2 h4
    refine hT μ w hw ?_
    rw [sub_mulVec, sub_eq_zero] at h5
    rw [← h5]
    simp
  rwa [h2, ← h1] at h3

/-- The conjugate of a matrix acts on the conjugate vectors. -/
theorem map_conj_mulVec (A : Matrix (Fin m) (Fin m) ℂ) (x : Fin m → ℂ) :
    A.map conj *ᵥ x = star (A *ᵥ star x) := by
  ext i
  simp [mulVec, dotProduct]

/-- The polarised determinant in terms of the dilatations. -/
theorem polarDet_eq {Φ Ψ : (Fin m → ℂ) →ₗ[ℝ] Fin m → ℂ} (hΦ : (linearPart Φ).det ≠ 0)
    (hΨ : (linearPart Ψ).det ≠ 0) :
    polarDet Φ Ψ = (linearPart Φ).det * conj (linearPart Ψ).det *
      (1 - (dilatation Ψ).map conj * dilatation Φ).det := by
  let _ := invertibleOfIsUnitDet (linearPart Φ) (isUnit_iff_ne_zero.2 hΦ)
  have h1 : (linearPart Ψ).map conj * (dilatation Ψ).map conj = (antilinearPart Ψ).map conj := by
    rw [← Matrix.map_mul, dilatation, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 hΨ)]
  have h2 : conj (linearPart Ψ).det = ((linearPart Ψ).map conj).det := RingHom.map_det conj _
  have h3 : (linearPart Ψ).map conj -
      (antilinearPart Ψ).map conj * (linearPart Φ)⁻¹ * antilinearPart Φ =
        (linearPart Ψ).map conj * (1 - (dilatation Ψ).map conj * dilatation Φ) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
    rfl
  rw [polarDet, det_fromBlocks₁₁, invOf_eq_nonsing_inv, h3, det_mul, h2, mul_assoc]

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E}

/-- The determinant of a matrix of holomorphic functions is holomorphic. -/
theorem differentiableOn_det {ι : Type*} [Fintype ι] [DecidableEq ι] {A : E → Matrix ι ι ℂ}
    (hA : ∀ i j, DifferentiableOn ℂ (fun ξ => A ξ i j) s) :
    DifferentiableOn ℂ (fun ξ => (A ξ).det) s := by
  simp only [det_apply]
  refine DifferentiableOn.fun_sum fun σ _ => DifferentiableOn.const_smul ?_ _
  exact fun ξ hξ => (HasFDerivWithinAt.finsetProd fun i _ =>
    (hA (σ i) i ξ hξ).hasFDerivWithinAt).differentiableWithinAt

/-- The entries of the dilatation of a holomorphic family are holomorphic. -/
theorem differentiableOn_dilatation {Φ : E → (Fin m → ℂ) →ₗ[ℝ] Fin m → ℂ}
    (hΦ : ∀ u, DifferentiableOn ℂ (fun ξ => Φ ξ u) s) (h0 : ∀ ξ ∈ s, (linearPart (Φ ξ)).det ≠ 0)
    (i j : Fin m) : DifferentiableOn ℂ (fun ξ => dilatation (Φ ξ) i j) s := by
  have h1 : ∀ u i, DifferentiableOn ℂ (fun ξ => Φ ξ u i) s := fun u => differentiableOn_pi.1 (hΦ u)
  have ha : ∀ i j, DifferentiableOn ℂ (fun ξ => linearPart (Φ ξ) i j) s := fun i j =>
    ((h1 _ i).sub ((h1 _ i).const_mul I)).const_mul 2⁻¹
  have hb : ∀ i j, DifferentiableOn ℂ (fun ξ => antilinearPart (Φ ξ) i j) s := fun i j =>
    ((h1 _ i).add ((h1 _ i).const_mul I)).const_mul 2⁻¹
  have hinv : ∀ ξ i k, (linearPart (Φ ξ))⁻¹ i k =
      (linearPart (Φ ξ)).det⁻¹ * ((linearPart (Φ ξ)).updateRow k (Pi.single i 1)).det :=
    fun ξ i k => by
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, adjugate_apply]
  simp only [dilatation, mul_apply, hinv]
  refine DifferentiableOn.fun_sum fun k _ => (((differentiableOn_det ha).fun_inv h0).fun_mul
    (differentiableOn_det fun p q => ?_)).fun_mul (hb k j)
  by_cases h : p = k
  · subst h
    simp
  · simpa [h] using ha p q

/-- The identity has no antilinear part. -/
theorem dilatation_id : dilatation (LinearMap.id : (Fin m → ℂ) →ₗ[ℝ] Fin m → ℂ) = 0 := by
  have h : antilinearPart (LinearMap.id : (Fin m → ℂ) →ₗ[ℝ] Fin m → ℂ) = 0 := by
    ext j k
    by_cases h : j = k
    · subst h
      simp [antilinearPart]
    · simp [antilinearPart, h]
  rw [dilatation, h, mul_zero]

variable {R : ℝ} {Φ : E → (Fin m → ℂ) →ₗ[ℝ] Fin m → ℂ} {K : E → Matrix (Fin m) (Fin m) ℂ}

/-- The Schwarz lemma for the dilatation of a holomorphic family of maps that carry positive forms
to each other. -/
theorem re_dotProduct_dilatation_le_of_mem_ball (hK : ∀ ξ ∈ ball (0 : E) R, (K ξ).PosDef)
    (h0 : Φ 0 = LinearMap.id) (hΦ : ∀ u, DifferentiableOn ℂ (fun ξ => Φ ξ u) (ball 0 R))
    (hσ : ∀ ξ ∈ ball (0 : E) R, ∀ u v,
      (Φ ξ u ⬝ᵥ K ξ *ᵥ star (Φ ξ v)).im = (u ⬝ᵥ K 0 *ᵥ star v).im)
    {ξ : E} (hξ : ξ ∈ ball (0 : E) (R / 2)) (u : Fin m → ℂ) :
    ((dilatation (Φ ξ) *ᵥ star u) ⬝ᵥ K 0 *ᵥ star (dilatation (Φ ξ) *ᵥ star u)).re ≤
      4⁻¹ * (u ⬝ᵥ K 0 *ᵥ star u).re := by
  have hR : 0 < R := by
    have := (norm_nonneg ξ).trans_lt (mem_ball_zero_iff.1 hξ)
    linarith
  have hξR : ξ ∈ ball (0 : E) R := ball_subset_ball (by linarith) hξ
  have hK0 := hK 0 (mem_ball_self hR)
  set w := dilatation (Φ ξ) *ᵥ star u with hw
  set N : ℝ := (u ⬝ᵥ K 0 *ᵥ star u).re
  set N' : ℝ := (w ⬝ᵥ K 0 *ᵥ star w).re
  have hnn : ∀ x : Fin m → ℂ, 0 ≤ (x ⬝ᵥ K 0 *ᵥ star x).re := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact (re_dotProduct_pos hK0 hx).le
  let f : E → ℂ := fun ζ => (dilatation (Φ ζ) *ᵥ star u) ⬝ᵥ K 0 *ᵥ star w
  have hf : DifferentiableOn ℂ f (ball 0 R) := by
    have h1 := differentiableOn_dilatation hΦ fun ζ hζ =>
      det_linearPart_ne_zero (hK ζ hζ).posSemidef hK0 (hσ ζ hζ)
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.mul_const ?_ _
    change DifferentiableOn ℂ (fun ζ => ∑ j, dilatation (Φ ζ) i j * star u j) _
    exact DifferentiableOn.fun_sum fun j _ => (h1 i j).mul_const _
  have hf0 : f 0 = 0 := by simp [f, h0, dilatation_id]
  have hmaps : Set.MapsTo f (ball 0 R) (closedBall (f 0) (√(N * N'))) := fun ζ hζ => by
    rw [hf0, mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le ((norm_dotProduct_mulVec_sq_le hK0.posSemidef _ _).trans ?_)
    exact mul_le_mul_of_nonneg_right
      (re_dotProduct_dilatation_le (hK ζ hζ).posSemidef hK0 (hσ ζ hζ) u) (hnn w)
  have h1 := dist_le_div_mul_dist_of_mapsTo_ball hf hmaps hξR
  rw [hf0, dist_zero_right, dist_zero_right] at h1
  have h2 : N' ≤ ‖f ξ‖ := Complex.re_le_norm _
  have h3 : √(N * N') / R * ‖ξ‖ ≤ √(N * N') / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hR two_pos]
    have := mem_ball_zero_iff.1 hξ
    nlinarith [Real.sqrt_nonneg (N * N')]
  have h4 : N' ≤ √(N * N') / 2 := h2.trans (h1.trans h3)
  have h5 : N' ^ 2 ≤ N * N' / 4 := by
    have h6 := Real.sq_sqrt (mul_nonneg (hnn u) (hnn w))
    have h7 : N' ^ 2 ≤ (√(N * N') / 2) ^ 2 := pow_le_pow_left₀ (hnn w) h4 2
    rw [div_pow] at h7
    have h8 : √(N * N') ^ 2 = N * N' := h6
    rw [h8] at h7
    linarith
  rcases (hnn w).eq_or_lt with h | h
  · have h9 : N' = 0 := h.symm
    rw [h9]
    exact mul_nonneg (by norm_num) (hnn u)
  · have h9 : 0 < N' := h
    nlinarith

/-- **The polarised determinant of a holomorphic family.**  Let `Φ ξ` be a holomorphic family of
real linear maps that carry the imaginary part of one positive Hermitian form to those of others,
with `Φ 0` the identity.  Near `0` the polarised determinants do not vanish and are bounded by the
determinants. -/
theorem norm_polarDet_sq_le (hK : ∀ ξ ∈ ball (0 : E) R, (K ξ).PosDef) (h0 : Φ 0 = LinearMap.id)
    (hΦ : ∀ u, DifferentiableOn ℂ (fun ξ => Φ ξ u) (ball 0 R))
    (hσ : ∀ ξ ∈ ball (0 : E) R, ∀ u v,
      (Φ ξ u ⬝ᵥ K ξ *ᵥ star (Φ ξ v)).im = (u ⬝ᵥ K 0 *ᵥ star v).im)
    {ξ ξ' : E} (hξ : ξ ∈ ball (0 : E) (R / 2)) (hξ' : ξ' ∈ ball (0 : E) (R / 2)) :
    polarDet (Φ ξ) (Φ ξ') ≠ 0 ∧ ‖polarDet (Φ ξ) (Φ ξ')‖ ^ 2 ≤
      (5 / 3) ^ (2 * m) * (|LinearMap.det (Φ ξ)| * |LinearMap.det (Φ ξ')|) := by
  have hR : 0 < R := by
    have := (norm_nonneg ξ).trans_lt (mem_ball_zero_iff.1 hξ)
    linarith
  have hK0 := hK 0 (mem_ball_self hR)
  have hsub : ball (0 : E) (R / 2) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hdet : ∀ ζ ∈ ball (0 : E) (R / 2), (linearPart (Φ ζ)).det ≠ 0 := fun ζ hζ =>
    det_linearPart_ne_zero (hK ζ (hsub hζ)).posSemidef hK0 (hσ ζ (hsub hζ))
  have hT : ∀ ζ ∈ ball (0 : E) (R / 2), ∀ ζ' ∈ ball (0 : E) (R / 2),
      (3 / 4 : ℝ) ^ m ≤ ‖(1 - (dilatation (Φ ζ')).map conj * dilatation (Φ ζ)).det‖ ∧
        ‖(1 - (dilatation (Φ ζ')).map conj * dilatation (Φ ζ)).det‖ ≤ (5 / 4 : ℝ) ^ m := by
    intro ζ hζ ζ' hζ'
    have h := norm_det_one_sub (T := (dilatation (Φ ζ')).map conj * dilatation (Φ ζ)) (r := 1 / 4)
      (by norm_num) fun μ w hw hμ => by
        have h1 := re_dotProduct_dilatation_le_of_mem_ball hK h0 hΦ hσ hζ (star w)
        have h2 := re_dotProduct_dilatation_le_of_mem_ball hK h0 hΦ hσ hζ'
          (dilatation (Φ ζ) *ᵥ w)
        have h3 : dilatation (Φ ζ') *ᵥ star (dilatation (Φ ζ) *ᵥ w) = conj μ • star w := by
          have h4 := congrArg star hμ
          rwa [star_smul, ← mulVec_mulVec, map_conj_mulVec, star_star] at h4
        have h5 : 0 < (star w ⬝ᵥ K 0 *ᵥ star (star w)).re :=
          re_dotProduct_pos hK0 (star_ne_zero.2 hw)
        have h6 : ((conj μ • star w) ⬝ᵥ K 0 *ᵥ star (conj μ • star w)).re =
            ‖μ‖ ^ 2 * (star w ⬝ᵥ K 0 *ᵥ star (star w)).re := by
          rw [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul,
            ← Complex.normSq_eq_norm_sq, ← Complex.re_ofReal_mul, ← Complex.mul_conj]
          congr 2
          simp
        rw [h3, h6] at h2
        rw [star_star] at h1
        have h7 : ‖μ‖ ^ 2 ≤ (1 / 4) ^ 2 := by
          refine le_of_mul_le_mul_right ?_ h5
          rw [star_star] at h5 ⊢
          rw [star_star] at h2
          linarith
        exact (pow_le_pow_iff_left₀ (norm_nonneg μ) (by norm_num) two_ne_zero).1 h7
    norm_num at h
    exact h
  have hd : ∀ ζ ∈ ball (0 : E) (R / 2),
      ‖(linearPart (Φ ζ)).det‖ ^ 2 ≤ (4 / 3) ^ m * |LinearMap.det (Φ ζ)| := fun ζ hζ => by
    have h1 := congrArg norm
      ((polarDet_self (Φ ζ)).symm.trans (polarDet_eq (hdet ζ hζ) (hdet ζ hζ)))
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, ← sq] at h1
    rw [h1, mul_left_comm]
    refine le_mul_of_one_le_right (sq_nonneg _) ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hT ζ hζ ζ hζ).1 (by positivity))
    rw [← mul_pow]
    norm_num
  rw [polarDet_eq (hdet ξ hξ) (hdet ξ' hξ')]
  obtain ⟨h1, h2⟩ := hT ξ hξ ξ' hξ'
  refine ⟨mul_ne_zero (mul_ne_zero (hdet ξ hξ) ((map_ne_zero _).2 (hdet ξ' hξ')))
    (norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h1)), ?_⟩
  rw [norm_mul, norm_mul, RCLike.norm_conj, mul_pow, mul_pow]
  calc ‖(linearPart (Φ ξ)).det‖ ^ 2 * ‖(linearPart (Φ ξ')).det‖ ^ 2 *
        ‖(1 - (dilatation (Φ ξ')).map conj * dilatation (Φ ξ)).det‖ ^ 2
      ≤ (4 / 3) ^ m * |LinearMap.det (Φ ξ)| * ((4 / 3) ^ m * |LinearMap.det (Φ ξ')|) *
          ((5 / 4) ^ m) ^ 2 := by
        gcongr
        · exact hd ξ hξ
        · exact hd ξ' hξ'
    _ = (5 / 3) ^ (2 * m) * (|LinearMap.det (Φ ξ)| * |LinearMap.det (Φ ξ')|) := by
        have h3 : (5 / 3 : ℝ) ^ (2 * m) = (4 / 3) ^ m * (4 / 3) ^ m * ((5 / 4) ^ m) ^ 2 := by
          rw [← mul_pow, ← pow_mul, mul_comm m 2, pow_mul, pow_mul, ← mul_pow]
          norm_num
        rw [h3]
        ring

end Family

end FurtherNotions.HitchinOperator
