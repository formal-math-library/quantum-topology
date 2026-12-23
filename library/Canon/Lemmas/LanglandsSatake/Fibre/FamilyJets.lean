import Canon.Lemmas.LanglandsSatake.Fibre.FamilyTranslation
import Canon.Lemmas.LanglandsSatake.Fibre.PolynomialLoop

/-!
# Jets at a moving point

The matrix of the jet of order `2 a` of an arc is multiplication by polynomials on the window of
`t ^ a`; conjugated by the substitution `t ↦ t + s` it is multiplication by the translated
polynomials on the window of `(t - s) ^ a`.  These matrices multiply as the arcs do, and the arcs
which are polynomial loops may be translated.

## Main definitions

* `LanglandsSatake.translatedJet`: a matrix on the slots conjugated by the substitution.

## Main results

* `LanglandsSatake.map_jetMatrix_eq_windowMatrix`, `LanglandsSatake.map_jetMatrix_jetPoint_mul`.
* `LanglandsSatake.translatedJet_windowMatrix`: multiplication at `s`.
* `LanglandsSatake.exists_arc_taylor`: translates of polynomial arcs.
-/

noncomputable section

open Polynomial Matrix LanglandsStatement
open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

universe u

namespace LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (M : ℕ) (j : Fin ρ.count) {A : Type u} [CommRing A]

/-- A matrix on the slots conjugated by the substitution `t ↦ t + s`. -/
def translatedJet (s : A) (C : Matrix (ρ.Slots j M) (ρ.Slots j M) A) :
    Matrix (ρ.Slots j M) (ρ.Slots j M) A :=
  slotTranslation ρ M s j * C * slotTranslation ρ M (-s) j

theorem translatedJet_mul (s : A) (C D : Matrix (ρ.Slots j M) (ρ.Slots j M) A) :
    translatedJet ρ M j s C * translatedJet ρ M j s D = translatedJet ρ M j s (C * D) := by
  have h := slotTranslation_mul_neg ρ M (-s) j
  rw [neg_neg] at h
  simp only [translatedJet, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (slotTranslation ρ M (-s) j), h, Matrix.one_mul]

theorem translatedJet_zero (C : Matrix (ρ.Slots j M) (ρ.Slots j M) A) :
    translatedJet ρ M j 0 C = C := by
  rw [translatedJet, neg_zero, slotTranslation_zero, Matrix.one_mul, Matrix.mul_one]

theorem translatedJet_map {A' : Type u} [CommRing A'] (φ : A →+* A') (s : A)
    (C : Matrix (ρ.Slots j M) (ρ.Slots j M) A) :
    (translatedJet ρ M j s C).map φ = translatedJet ρ M j (φ s) (C.map φ) := by
  rw [translatedJet, translatedJet, Matrix.map_mul, Matrix.map_mul, slotTranslation_map,
    slotTranslation_map, map_neg]

/-- Conjugation keeps invertibility. -/
theorem isUnit_det_translatedJet (s : A) {C : Matrix (ρ.Slots j M) (ρ.Slots j M) A}
    (hC : IsUnit C.det) : IsUnit (translatedJet ρ M j s C).det := by
  have h : ∀ t : A, IsUnit (slotTranslation ρ M t j).det := fun t =>
    Matrix.isUnit_det_of_right_inverse (slotTranslation_mul_neg ρ M t j)
  rw [translatedJet, Matrix.det_mul, Matrix.det_mul]
  exact ((h s).mul hC).mul (h (-s))

variable [Algebra k A]

/-- **A jet is multiplication by polynomials with its coefficients.** -/
theorem map_jetMatrix_eq_windowMatrix (φ : JetAlgebra k H (2 * M) →ₐ[k] A)
    {C : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) A[X]}
    (hC : ∀ a b i, i < 2 * M → (C a b).coeff i = φ (JetAlgebra.coordinate (ρ.coeff j a b) i)) :
    (ρ.jetMatrix j M).map φ =
      (windowMatrix (X ^ (2 * M)) (2 * M) (2 * M) C).submatrix Equiv.ulift Equiv.ulift := by
  nontriviality A
  ext ⟨b, s'⟩ ⟨a, s⟩
  change φ (if s' ≤ s then JetAlgebra.coordinate (ρ.coeff j a b) (s.1 - s'.1) else 0) =
    windowRemainder (X ^ (2 * M)) (ρ.size j) (2 * M) (C *ᵥ Pi.single b (X ^ (s' : ℕ))) (a, s)
  have h : (C *ᵥ Pi.single b (X ^ (s' : ℕ))) a = C a b * X ^ (s' : ℕ) := by
    simp [Matrix.mulVec_single]
  rw [windowRemainder_apply, h, modByMonic_eq_sub_mul_div, coeff_sub, coeff_X_pow_mul']
  have hs : ¬ 2 * M ≤ s.1 := not_le.2 s.2
  simp only [if_neg hs, sub_zero, coeff_mul_X_pow', apply_ite φ, map_zero, Fin.le_def]
  split_ifs
  · exact (hC a b _ (by omega)).symm
  · rfl

omit [Algebra k A] in
/-- **Conjugated, it is multiplication on the window of a power of `t - s`.** -/
theorem translatedJet_windowMatrix (s : A) (C : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) A[X]) :
    translatedJet ρ M j s
        ((windowMatrix (X ^ (2 * M)) (2 * M) (2 * M) C).submatrix Equiv.ulift Equiv.ulift) =
      (windowMatrix ((X - Polynomial.C s) ^ (2 * M)) (2 * M) (2 * M)
        (C.map (taylor (-s)))).submatrix Equiv.ulift Equiv.ulift := by
  nontriviality A
  rw [translatedJet, slotTranslation, slotTranslation, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.mul_assoc,
    windowMatrix_taylor (monic_X_pow _) (natDegree_X_pow _) (-s), ← Matrix.mul_assoc,
    windowTranslation_mul_neg, Matrix.one_mul, taylor_pow, taylor_X, map_neg, sub_eq_add_neg]

variable {M j}

/-- The polynomials of the jet of an arc. -/
theorem map_jetMatrix_jetPoint (η : ArcGroup k H k)
    {C : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) k[X]}
    (hC : ∀ a b i, i < 2 * M →
      (C a b).coeff i = PowerSeries.coeff i (η.val.ofConv (ρ.coeff j a b))) :
    (ρ.jetMatrix j M).map (ArcGroup.jetPoint η (2 * M)) =
      (windowMatrix (X ^ (2 * M)) (2 * M) (2 * M) C).submatrix Equiv.ulift Equiv.ulift :=
  map_jetMatrix_eq_windowMatrix ρ M j _ fun a b i hi =>
    (hC a b i hi).trans (ArcGroup.jetPoint_coordinate η hi _).symm

/-- **The matrices of jets multiply as the arcs do.** -/
theorem map_jetMatrix_jetPoint_mul (η η' : ArcGroup k H k) :
    (ρ.jetMatrix j M).map (ArcGroup.jetPoint η (2 * M)) *
        (ρ.jetMatrix j M).map (ArcGroup.jetPoint η' (2 * M)) =
      (ρ.jetMatrix j M).map (ArcGroup.jetPoint (η' * η) (2 * M)) := by
  let T : ArcGroup k H k → Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) k[X] := fun ζ =>
    Matrix.of fun a b => PowerSeries.trunc (2 * M) (ζ.val.ofConv (ρ.coeff j a b))
  have hT : ∀ ζ a b i, i < 2 * M →
      (T ζ a b).coeff i = PowerSeries.coeff i (ζ.val.ofConv (ρ.coeff j a b)) := fun ζ a b i hi => by
    simp only [T, Matrix.of_apply, PowerSeries.coeff_trunc, if_pos hi]
  have hprod : ∀ a b i, i < 2 * M → ((T η' * T η) a b).coeff i =
      PowerSeries.coeff i ((η' * η).val.ofConv (ρ.coeff j a b)) := fun a b i hi => by
    have h : (η' * η).val.ofConv (ρ.coeff j a b) =
        ∑ c, η'.val.ofConv (ρ.coeff j a c) * η.val.ofConv (ρ.coeff j c b) :=
      (congrFun₂ (HopfAlgebra.map_comatrix_convMul (ρ.isComatrix j) η'.val η.val) a b).trans
        (Matrix.mul_apply)
    rw [h, map_sum, Matrix.mul_apply, finsetSum_coeff]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Polynomial.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [hT η' a c p.1 (by omega), hT η c b p.2 (by omega)]
  rw [map_jetMatrix_jetPoint ρ η (hT η), map_jetMatrix_jetPoint ρ η' (hT η'),
    map_jetMatrix_jetPoint ρ (η' * η) hprod, Matrix.submatrix_mul_equiv,
    windowMatrix_mul (monic_X_pow _) (natDegree_X_pow _) (monic_X_pow _) (natDegree_X_pow _) _ _
      fun a b => dvd_mul_right _ _]

/-- **The polynomial arcs may be translated.** -/
theorem exists_arc_taylor {η : ArcGroup k H k}
    (hη : ArcGroup.toLoopGroup k H k η ∈ polynomialLoops k H) (s : k) :
    ∃ η' : ArcGroup k H k, ∀ a : H, ∃ P : k[X],
      η.val.ofConv a = (P : PowerSeries k) ∧ η'.val.ofConv a = (taylor s P : k[X]) := by
  obtain ⟨g', hg'⟩ := hη
  have hP : ∀ a : H, ∃ P : k[X], (P : PowerSeries k) = η.val.ofConv a := fun a => by
    obtain ⟨m, hm⟩ := mem_laurentPolynomials.1 (g'.val.ofConv a).2
    refine ⟨PowerSeries.trunc (m.toNat + 1) (η.val.ofConv a), PowerSeries.ext fun i => ?_⟩
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with h
    · rfl
    · have hval : ((g'.val.ofConv a : laurentPolynomials k) : LaurentSeries k) =
          (HahnSeries.ofPowerSeries ℤ k (η.val.ofConv a) : LaurentSeries k) :=
        congrArg (fun g : LoopGroup k H k => g.val.ofConv a) hg'
      have := hm i (by omega)
      rw [hval, HahnSeries.ofPowerSeries_apply_coeff] at this
      exact this.symm
  choose P hP using hP
  have hinj : Function.Injective (Polynomial.coeToPowerSeries.algHom (R := k) k) := fun p q h => by
    ext i
    have := congrArg (PowerSeries.coeff i) h
    simpa using this
  have hPcoe : ∀ a, Polynomial.coeToPowerSeries.algHom k (P a) = η.val.ofConv a := fun a => by
    rw [← hP a, Polynomial.coeToPowerSeries.algHom_apply]
    simp
  let P' : H →ₐ[k] k[X] :=
    { toFun := P
      map_one' := hinj (by rw [hPcoe, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [map_mul, hPcoe, hPcoe, hPcoe, map_mul])
      map_zero' := hinj (by rw [hPcoe, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [map_add, hPcoe, hPcoe, hPcoe, map_add])
      commutes' := fun c => hinj (by rw [hPcoe, AlgHom.commutes, AlgHom.commutes]) }
  refine ⟨HopfAlgebra.Points.ofAlgHom k H
      ((Polynomial.coeToPowerSeries.algHom k).comp ((taylorAlgHom s).comp P')),
    fun a => ⟨P a, (hP a).symm, ?_⟩⟩
  change Polynomial.coeToPowerSeries.algHom k (taylorAlgHom s (P a)) = _
  rw [Polynomial.coeToPowerSeries.algHom_apply]
  simp

end LanglandsSatake

end
