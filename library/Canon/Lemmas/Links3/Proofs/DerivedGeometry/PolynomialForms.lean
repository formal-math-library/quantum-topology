import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.DG.TensorProduct
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.ChernWeil.GradedDifferential
import Mathlib.RingTheory.PolynomialAlgebra

/-!
# Polynomials over an algebra of forms

An algebra of forms with its pieces and its differential is a commutative dg algebra when it is
the direct sum of its pieces: the forms of degree `k` sit in degree `-k`, because the differential
of a dg algebra lowers the degree.  Polynomials in one variable over the forms, with the
differential of the coefficients, are then the tensor product of this dg algebra with the
polynomial ring `ℝ[t]` in degree zero.

## Main results

* `dgAlgebra`: the dg algebra of an algebra of forms.
* `exists_iso_polynomial`: the polynomials over the forms as a tensor product.
-/

open CategoryTheory HodgeRiemann Polynomial CommDGAlgCat

noncomputable section

namespace Published3.Links.PolynomialForms

section Forms

variable {Ω : Type*} [Ring Ω] [Algebra ℝ Ω] (G : GradedDifferential Ω)

/-- The pieces indexed by the integers: the forms of degree `k` sit in degree `-k`. -/
def lowerDeg (n : ℤ) : Submodule ℝ Ω := if n ≤ 0 then G.gr n.natAbs else ⊥

/-- The piece in degree `-k` consists of the forms of degree `k`. -/
theorem lowerDeg_neg (k : ℕ) : lowerDeg G (-k) = G.gr k := by
  simp [lowerDeg]

variable {G}

/-- A nonzero element of a piece lies in a degree that is not positive. -/
theorem eq_zero_or_exists {n : ℤ} {a : Ω} (ha : a ∈ lowerDeg G n) :
    a = 0 ∨ ∃ k : ℕ, n = -k ∧ a ∈ G.gr k := by
  by_cases hn : n ≤ 0
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -k := ⟨n.natAbs, by omega⟩
    exact .inr ⟨k, rfl, by rwa [lowerDeg_neg] at ha⟩
  · exact .inl (by simpa [lowerDeg, hn] using ha)

/-- The signs in the two gradings agree. -/
theorem negOnePow_smul (k : ℕ) (a : Ω) :
    ((-(k : ℤ)).negOnePow : ℤ) • a = (-1 : ℝ) ^ k • a := by
  rw [Int.negOnePow_neg]
  obtain h | h := k.even_or_odd
  · rw [Int.negOnePow_even _ (by exact_mod_cast h), h.neg_one_pow, Units.val_one, one_smul,
      one_smul]
  · rw [Int.negOnePow_odd _ (by exact_mod_cast h), h.neg_one_pow, Units.val_neg, Units.val_one,
      neg_smul, neg_smul, one_smul, one_smul]

/-- A polynomial lies in a piece if its coefficients do. -/
theorem mem_lowerDeg_polynomial {n : ℤ} {f : Polynomial Ω} :
    f ∈ lowerDeg G.polynomial n ↔ ∀ m, f.coeff m ∈ lowerDeg G n := by
  by_cases hn : n ≤ 0
  · rw [lowerDeg, lowerDeg, if_pos hn, if_pos hn]
    rfl
  · simp [lowerDeg, hn, Polynomial.ext_iff]

variable (G)

/-- The pieces are compatible with products. -/
instance gradedMonoid : SetLike.GradedMonoid (lowerDeg G) where
  one_mem := by
    have h := lowerDeg_neg G 0
    rw [Nat.cast_zero, neg_zero] at h
    exact h ▸ G.one_mem
  mul_mem i j a b ha hb := by
    obtain rfl | ⟨k, rfl, ha'⟩ := eq_zero_or_exists ha
    · rw [zero_mul]; exact zero_mem _
    obtain rfl | ⟨l, rfl, hb'⟩ := eq_zero_or_exists hb
    · rw [mul_zero]; exact zero_mem _
    rw [← neg_add, ← Nat.cast_add, lowerDeg_neg]
    exact G.mul_mem ha' hb'

variable {G}

/-- If the forms are the direct sum of their pieces, so are they in the other indexing. -/
theorem isInternal_lowerDeg (h : DirectSum.IsInternal G.gr) :
    DirectSum.IsInternal (lowerDeg G) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_)
    (eq_top_iff.2 (h.submodule_iSup_eq_top ▸ iSup_le fun k =>
      (lowerDeg_neg G k).ge.trans (le_iSup _ _)))
  by_cases hn : n ≤ 0
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -k := ⟨n.natAbs, by omega⟩
    rw [lowerDeg_neg]
    refine (h.submodule_iSupIndep k).mono_right (iSup₂_le fun m hm a ha => ?_)
    obtain rfl | ⟨l, rfl, ha'⟩ := eq_zero_or_exists ha
    · exact zero_mem _
    · exact Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem (fun e => hm (by rw [e])) ha')
  · simp [lowerDeg, hn]

/-- The forms as a commutative dg algebra. -/
def dgAlgebra (h : DirectSum.IsInternal G.gr) : CommDGAlgCat ℝ where
  obj :=
    letI : GradedAlgebra (lowerDeg G) :=
      { gradedMonoid G with toDecomposition := (isInternal_lowerDeg h).chooseDecomposition }
    { carrier := Ω
      deg := lowerDeg G
      d := G.d
      d_mem := fun {n a} ha => by
        obtain rfl | ⟨k, rfl, ha'⟩ := eq_zero_or_exists ha
        · rw [map_zero]; exact zero_mem _
        · rw [← neg_add', ← Nat.cast_succ, lowerDeg_neg]
          exact G.d_mem ha'
      d_d := G.d_d
      d_mul := fun {n a} b ha => by
        obtain rfl | ⟨k, rfl, ha'⟩ := eq_zero_or_exists ha
        · simp
        · rw [negOnePow_smul, G.leibniz ha'] }
  property := fun {m n a b} ha hb => by
    obtain rfl | ⟨k, rfl, ha'⟩ := eq_zero_or_exists ha
    · simp
    obtain rfl | ⟨l, rfl, hb'⟩ := eq_zero_or_exists hb
    · simp
    rw [neg_mul_neg, ← Nat.cast_mul, ← Int.negOnePow_neg, negOnePow_smul]
    exact G.comm ha' hb'

/-- If the forms are the direct sum of their pieces, so are the polynomials over them. -/
theorem isInternal_polynomial (h : DirectSum.IsInternal G.gr) :
    DirectSum.IsInternal G.polynomial.gr := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun k => ?_)
    (eq_top_iff.2 fun f _ => ?_)
  · rw [Submodule.disjoint_def]
    intro f hf hf'
    ext m
    have hm : f.coeff m ∈ ⨆ (l : ℕ) (_ : l ≠ k), G.gr l := by
      have h1 : (⨆ (l : ℕ) (_ : l ≠ k), G.polynomial.gr l) ≤
          (⨆ (l : ℕ) (_ : l ≠ k), G.gr l).comap ((lcoeff Ω m).restrictScalars ℝ) :=
        iSup₂_le fun l hl g hg => Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem hl (hg m))
      exact h1 hf'
    exact (Submodule.disjoint_def.1 (h.submodule_iSupIndep k)) _ (hf m) hm
  · induction f using Polynomial.induction_on' with
    | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
    | monomial n a =>
      have h1 : (⨆ k, G.gr k) ≤
          (⨆ k, G.polynomial.gr k).comap ((monomial n).restrictScalars ℝ) :=
        iSup_le fun k b hb => Submodule.mem_iSup_of_mem k fun m => by
          rw [LinearMap.restrictScalars_apply, coeff_monomial]
          split_ifs
          exacts [hb, zero_mem _]
      exact h1 (h.submodule_iSup_eq_top ▸ trivial)

end Forms

/-! ### The tensor product with the polynomial ring -/

variable {Ω : Type} [Ring Ω] [Algebra ℝ Ω] {G : GradedDifferential Ω}
  (h : DirectSum.IsInternal G.gr)

/-- The polynomials with real coefficients commute with the constants. -/
theorem C_mul_map (a : Ω) (p : ℝ[X]) :
    C a * p.map (algebraMap ℝ Ω) = p.map (algebraMap ℝ Ω) * C a := by
  ext m
  rw [coeff_C_mul, coeff_mul_C, coeff_map, Algebra.commutes]

/-- The algebra map `a ⊗ p ↦ a p` from the tensor product to the polynomials over the forms. -/
def fromTensor : TensorCarrier (dgAlgebra h) (ofAlgebra ℝ ℝ[X]) →ₐ[ℝ] Polynomial Ω :=
  GradedTensorProduct.lift _ _ (CAlgHom (R := ℝ) (A := Ω)) (mapAlgHom (Algebra.ofId ℝ Ω))
    fun i j a p => by
      by_cases hj : j = 0
      · subst hj
        rw [zero_mul, uzpow_zero, one_smul]
        exact C_mul_map _ _
      · rw [show p = 0 from Subtype.ext (eq_zero_of_mem_degreeZeroDeg hj p.2)]
        simp

/-- The map on a tensor. -/
theorem fromTensor_tm (a : Ω) (p : ℝ[X]) :
    fromTensor h (tm (A := dgAlgebra h) (B := ofAlgebra ℝ ℝ[X]) a p) =
      C a * p.map (algebraMap ℝ Ω) :=
  GradedTensorProduct.lift_tmul _ _ _ _ _ _ _

/-- The coefficients of the image of a tensor. -/
theorem coeff_fromTensor (a : Ω) (p : ℝ[X]) (m : ℕ) :
    (fromTensor h (tm (A := dgAlgebra h) (B := ofAlgebra ℝ ℝ[X]) a p)).coeff m =
      p.coeff m • a := by
  rw [fromTensor_tm, coeff_C_mul, coeff_map, ← Algebra.commutes, ← Algebra.smul_def]

/-- The map is bijective. -/
theorem fromTensor_bijective : Function.Bijective (fromTensor h) := by
  have h1 : (fromTensor h).toLinearMap = (polyEquivTensor ℝ Ω).symm.toLinearMap ∘ₗ
      (GradedTensorProduct.of ℝ (dgAlgebra h).obj.deg
        (ofAlgebra ℝ ℝ[X]).obj.deg).symm.toLinearMap :=
    tensor_lhom_ext fun i j a p _ _ =>
      (fromTensor_tm h a p).trans (smul_eq_C_mul a).symm
  have h2 : ⇑(fromTensor h) = (polyEquivTensor ℝ Ω).symm ∘
      (GradedTensorProduct.of ℝ (dgAlgebra h).obj.deg (ofAlgebra ℝ ℝ[X]).obj.deg).symm :=
    congrArg DFunLike.coe h1
  rw [h2]
  exact (AlgEquiv.bijective _).comp (LinearEquiv.bijective _)

/-- The map carries the elements of degree `n` to polynomials with coefficients of degree `n`. -/
theorem fromTensor_mem {n : ℤ} {x : TensorCarrier (dgAlgebra h) (ofAlgebra ℝ ℝ[X])}
    (hx : x ∈ tensorDeg (dgAlgebra h) (ofAlgebra ℝ ℝ[X]) n) :
    fromTensor h x ∈ lowerDeg G.polynomial n := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    obtain ⟨i, j, a, p, rfl, ha, hp, rfl⟩ := hx
    by_cases hj : j = 0
    · rw [hj, add_zero, mem_lowerDeg_polynomial]
      exact fun m => coeff_fromTensor h a p m ▸ Submodule.smul_mem _ _ ha
    · rw [eq_zero_of_mem_degreeZeroDeg hj hp, tm_zero, map_zero]
      exact zero_mem _

/-- The map is compatible with the differentials. -/
theorem fromTensor_d (x : TensorCarrier (dgAlgebra h) (ofAlgebra ℝ ℝ[X])) :
    fromTensor h (tensorD (dgAlgebra h) (ofAlgebra ℝ ℝ[X]) x) =
      G.polynomial.d (fromTensor h x) := by
  induction x using tensor_induction with
  | h0 => simp only [map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | h i j a p ha hp =>
    have hd : (ofAlgebra ℝ ℝ[X]).obj.d p = 0 := rfl
    rw [tensorD_tm p ha, hd, tm_zero, smul_zero, add_zero]
    refine Polynomial.ext fun m => ?_
    refine (coeff_fromTensor h _ p m).trans (.trans ?_ (G.coeff_polyD _ m).symm)
    rw [coeff_fromTensor h a p m]
    exact (map_smul G.d _ _).symm

/-- Every polynomial with coefficients of degree `n` comes from an element of degree `n`. -/
theorem exists_fromTensor {n : ℤ} {f : Polynomial Ω} (hf : f ∈ lowerDeg G.polynomial n) :
    ∃ x ∈ tensorDeg (dgAlgebra h) (ofAlgebra ℝ ℝ[X]) n, fromTensor h x = f := by
  refine ⟨∑ m ∈ f.support, tm (A := dgAlgebra h) (B := ofAlgebra ℝ ℝ[X]) (f.coeff m) (X ^ m),
    sum_mem fun m _ => ?_, ?_⟩
  · have h1 : f.coeff m ∈ (dgAlgebra h).obj.deg n := mem_lowerDeg_polynomial.1 hf m
    have h2 := tm_mem (B := ofAlgebra ℝ ℝ[X]) h1 (mem_degreeZeroDeg_zero (X ^ m))
    rwa [add_zero] at h2
  · rw [map_sum]
    conv_rhs => rw [f.as_sum_support]
    refine Finset.sum_congr rfl fun m _ => (fromTensor_tm h _ _).trans ?_
    rw [Polynomial.map_pow, map_X, C_mul_X_pow_eq_monomial]

/-- Polynomials over an algebra of forms, with the differential of the coefficients, are the tensor
product of the forms with the polynomial ring `ℝ[t]` in degree zero: an isomorphism of commutative
dg algebras carries `a ⊗ p` to the polynomial `a p`. -/
theorem exists_iso_polynomial :
    ∃ e : tensor (dgAlgebra h) (ofAlgebra ℝ ℝ[X]) ≅ dgAlgebra (isInternal_polynomial h),
      ∀ (a : Ω) (p : ℝ[X]),
        e.hom.hom.toAlgHom (tm (A := dgAlgebra h) (B := ofAlgebra ℝ ℝ[X]) a p) =
          C a * p.map (algebraMap ℝ Ω) := by
  let e : TensorCarrier (dgAlgebra h) (ofAlgebra ℝ ℝ[X]) ≃ₐ[ℝ] Polynomial Ω :=
    AlgEquiv.ofBijective (fromTensor h) (fromTensor_bijective h)
  let f : DGAlgCat.Hom (tensor (dgAlgebra h) (ofAlgebra ℝ ℝ[X])).obj
      (dgAlgebra (isInternal_polynomial h)).obj :=
    ⟨fromTensor h, fromTensor_mem h, fromTensor_d h⟩
  let g : DGAlgCat.Hom (dgAlgebra (isInternal_polynomial h)).obj
      (tensor (dgAlgebra h) (ofAlgebra ℝ ℝ[X])).obj :=
    { toAlgHom := e.symm.toAlgHom
      map_mem := fun {n x} hx => by
        obtain ⟨y, hy, rfl⟩ := exists_fromTensor h hx
        exact (e.symm_apply_apply y).symm ▸ hy
      map_d := fun x => by
        obtain ⟨y, rfl⟩ := e.surjective x
        refine (congrArg e.symm (fromTensor_d h y).symm).trans ?_
        refine (e.symm_apply_apply _).trans (congrArg _ (e.symm_apply_apply y).symm) }
  exact ⟨ObjectProperty.isoMk _
    { hom := f
      inv := g
      hom_inv_id := DGAlgCat.Hom.ext (AlgHom.ext e.symm_apply_apply)
      inv_hom_id := DGAlgCat.Hom.ext (AlgHom.ext e.apply_symm_apply) }, fromTensor_tm h⟩

end Published3.Links.PolynomialForms
