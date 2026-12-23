/-
Joint eigenvalues at the generic point of the torus.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.LaurentEvaluation
import Canon.Lemmas.GarsideBaxter.Transfer.Spectrum
import Canon.Lemmas.GarsideBaxter.Transfer.TQ
import Canon.Lemmas.GarsideBaxter.Transfer.WeightEmbedding

/-!
# Spectra at the generic point

Over a field receiving `ℂ⟦y⟧` and a compatible point `v` of the torus, a transfer matrix of a type 1
module at `v`, the series matrices of modules below zero and the Cartan factors commute.  So a
system of joint eigenvalues of the first on a weight space is carried by a common eigenvector of
all of them on `W`; if the eigenvalues of the series are `Q_j f_j` and the first are given by them
in Baxter's form, they are the substituted q-characters.

## Main declarations

* `GarsideBaxter.Transfer.evalTransferMatrix`.
* `GarsideBaxter.Transfer.commute_evalTransferMatrix`, `commute_seriesMatrix_of_scalar`.
* `GarsideBaxter.Transfer.exists_spectrum_of_baxterForm`.
-/

open Module Matrix TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open scoped ModuleCat

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q) (h : ℂ) (W : TypeOneModule C q)
  (hq : ¬ IsOfFinOrder q) {D : ℕ} (b : Basis (Fin D) ℂ W)
  {F : Type*} [CommRing F] [Algebra ℂ F]

/-- The coefficient of `z^m` of the transfer matrix of a type 1 module at a point of the torus
over an algebra, in a basis of `W`. -/
noncomputable def evalTransferMatrix (V : TypeOneModule C q) (v : I → Fˣ) (m : ℕ) :
    Matrix (Fin D) (Fin D) F :=
  ∑ y ∈ (finite_setOf_weightSpace_ne_bot V hq).toFinset, ((∏ i, v i ^ y i : Fˣ) : F) •
    (LinearMap.toMatrix b b (twistedTrace C q Θ h (Borel.restrict C q V) W m y)).map
      (algebraMap ℂ F)

variable {Θ h W}

omit [DecidableEq I] in
/-- A matrix of series times a matrix of scalars at a weight. -/
theorem map_coeffAt_mul_right {D : ℕ} (z : I → ℤ) (A : Matrix (Fin D) (Fin D) ℂ)
    (T : Matrix (Fin D) (Fin D) (MvPowerSeries I ℂ)) :
    (T * A.map MvPowerSeries.C).map (coeffAt C z) = T.map (coeffAt C z) * A := by
  ext r c
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [coeffAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  split_ifs <;> simp [MvPowerSeries.coeff_mul_C]

/-- **Commutation at the generic point.** Where the convolutions of the coefficients agree, the
transfer matrix at a point commutes with the matrix of series evaluated there. -/
theorem commute_evalTransferMatrix (hC : C.IsFiniteType) (V : TypeOneModule C q)
    {X : ModuleCat.{0} (borel C q)} (hX : IsBelowZero C q X) (m m' : ℕ)
    (hcomm : ∀ ν : I → ℤ,
      ∑ y ∈ (finite_setOf_weightSpace_ne_bot V hq).toFinset,
          twistedTrace C q Θ h (Borel.restrict C q V) W m y *
            twistedTrace C q Θ h X W m' (ν - y) =
        ∑ y ∈ (finite_setOf_weightSpace_ne_bot V hq).toFinset,
          twistedTrace C q Θ h X W m' (ν - y) *
            twistedTrace C q Θ h (Borel.restrict C q V) W m y)
    (φ : MvPowerSeries I ℂ →ₐ[ℂ] F) (v : I → Fˣ)
    (hv : ∀ n : I → ℕ, ((∏ i, v i ^ C.toWeight (fun i => (n i : ℤ)) i : Fˣ) : F) *
      ∏ i, φ (MvPowerSeries.X i) ^ n i = 1) :
    Commute (evalTransferMatrix Θ h W hq b V v m)
      ((loweringSeries C b (twistedTrace C q Θ h X W m')).map φ) := by
  set Y := (finite_setOf_weightSpace_ne_bot V hq).toFinset
  set A := fun y =>
    LinearMap.toMatrix b b (twistedTrace C q Θ h (Borel.restrict C q V) W m y)
  set T := (loweringSeries C b (twistedTrace C q Θ h X W m'))
  have hA : ∀ y, (A y).map (algebraMap ℂ F) = ((A y).map MvPowerSeries.C).map φ := fun y =>
    Matrix.ext fun r c => (φ.commutes (A y r c)).symm
  rw [Commute, SemiconjBy, evalTransferMatrix, Matrix.sum_mul, Matrix.mul_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul]
  change ∑ y ∈ Y, _ • ((A y).map _ * T.map φ) = ∑ y ∈ Y, _ • (T.map φ * (A y).map _)
  simp only [hA, ← Matrix.map_mul]
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  refine sum_weight_mul_eq hC φ.toRingHom v hv Y
    (fun y => ((A y).map MvPowerSeries.C * T : Matrix (Fin D) (Fin D) (MvPowerSeries I ℂ)) r c)
    (fun y => (T * (A y).map MvPowerSeries.C : Matrix (Fin D) (Fin D) (MvPowerSeries I ℂ)) r c)
    fun ν => ?_
  simp only [finsum_coeff_eq_coeffAt hC]
  have key := congrArg (fun f => LinearMap.toMatrix b b f r c) (hcomm ν)
  simp only [map_sum, Matrix.sum_apply, LinearMap.toMatrix_mul] at key
  refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_)
    (key.trans (Finset.sum_congr rfl fun y _ => ?_))
  · refine ((congrFun (congrFun (map_coeffAt_C_mul _ T _) r) c).trans ?_)
    rw [coeffAt_transferSeriesMatrix hC hq b hX, neg_sub]
  · refine (Eq.trans ?_ (congrFun (congrFun (map_coeffAt_mul_right _ _ T) r) c).symm)
    rw [coeffAt_transferSeriesMatrix hC hq b hX, neg_sub]

variable {e₀ : borel C q} {f₀ : QuantumLoop C q}

include hq in
/-- An operator that is scalar on each weight space commutes with the matrices of series. -/
theorem commute_seriesMatrix_of_scalar (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ)
    (X : ModuleCat.{0} (borel C q)) {K : End ℂ W} {c : (I → ℤ) → ℂ}
    (hK : ∀ z, ∀ w ∈ QuantumAffine.weightSpace C q W z, K w = c z • w) (m : ℕ)
    (φ : MvPowerSeries I ℂ →ₐ[ℂ] F) :
    Commute ((LinearMap.toMatrix b b K).map (algebraMap ℂ F))
      ((loweringSeries C b (twistedTrace C q Θ h X W m)).map φ) := by
  set A := LinearMap.toMatrix b b K
  rw [show A.map (algebraMap ℂ F) = (A.map MvPowerSeries.C).map φ from
    Matrix.ext fun r c => (φ.commutes (A r c)).symm, Commute, SemiconjBy, ← Matrix.map_mul,
    ← Matrix.map_mul]
  congr 1
  refine Matrix.ext fun r s => MvPowerSeries.ext fun k => ?_
  set T := twistedTrace C q Θ h X W m (fun j => -∑ i, C.cartan j i * (k i : ℤ))
  have hc : K * T = T * K := ext_of_iSup_eq_top W.typeOne.2 fun z w hw => by
    rw [Module.End.mul_apply, Module.End.mul_apply, hK z w hw,
      hK z _ (transferCoefficient_mem_weightSpace hq hΘ h X W m _ hw), map_smul]
  have key := congrArg (fun f => LinearMap.toMatrix b b f r s) hc
  simp only [LinearMap.toMatrix_mul, Matrix.mul_apply] at key
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, MvPowerSeries.coeff_C_mul,
    MvPowerSeries.coeff_mul_C]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_)
    (key.trans (Finset.sum_congr rfl fun a _ => ?_))
  · rw [coeff_transferSeriesMatrix]
    exact congrArg (A r a * ·) (LinearMap.toMatrix_apply b b T a s).symm
  · rw [coeff_transferSeriesMatrix]
    exact congrArg (· * A a s) (LinearMap.toMatrix_apply b b T r a)

variable {n : Type*} [Fintype n] [DecidableEq n] {y : I → ℤ}
  (bz : Basis n ℂ (QuantumAffine.weightSpace C q W y))

/-- The matrices on `W` at a point and their blocks are intertwined by the inclusion. -/
theorem evalTransferMatrix_mul_weightInclusion (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ)
    (V : TypeOneModule C q) (v : I → Fˣ) (m : ℕ) :
    evalTransferMatrix Θ h W hq b V v m * (weightInclusion b bz).map (algebraMap ℂ F) =
      (weightInclusion b bz).map (algebraMap ℂ F) *
        (coefficientMatrix Θ h W hq bz V m).map (torusEval v) := by
  rw [map_coefficientMatrix_eq_sum bz hq, evalTransferMatrix, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.map_mul,
    toMatrix_mul_weightInclusion b bz hq
      fun w hw => transferCoefficient_mem_weightSpace hq hΘ h _ W m z hw]

omit [Fintype I] [DecidableEq I] in
/-- An operator that is scalar on a weight space is that scalar on its inclusion. -/
theorem mul_weightInclusion_of_scalar {K : End ℂ W} {c : ℂ}
    (hK : ∀ w ∈ QuantumAffine.weightSpace C q W y, K w = c • w) :
    (LinearMap.toMatrix b b K).map (algebraMap ℂ F) * (weightInclusion b bz).map (algebraMap ℂ F) =
      algebraMap ℂ F c • (weightInclusion b bz).map (algebraMap ℂ F) := by
  have hT : LinearMap.toMatrix b b K * weightInclusion b bz = c • weightInclusion b bz := by
    rw [weightInclusion, ← LinearMap.toMatrix_comp, ← map_smul]
    congr 1
    exact LinearMap.ext fun w => hK w w.2
  rw [← Matrix.map_mul, hT]
  ext r s
  simp

section spectrum

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra ℂ Ω]

/-- **Spectra at the generic point.** A system of joint eigenvalues on a weight space is given by
polynomials, granted that the eigenvalues of the series of the modules `L_j` on a common
eigenvector are multiples of `Q_j f_j` and that those of type 1 modules are given by them in
Baxter's form. -/
theorem exists_spectrum_of_baxterForm (hC : C.IsFiniteType) (hh : Complex.exp h = q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) {ω : I → ℤ} (top : I × ℂˣ →₀ ℤ) {ht : I → ℕ}
    (hht : ∀ j, ω j - y j = ∑ i, C.cartan j i * (ht i : ℤ))
    (φ : MvPowerSeries I ℂ →ₐ[ℂ] Ω) (v : I → Ωˣ)
    (hv : ∀ n : I → ℕ, ((∏ i, v i ^ C.toWeight (fun i => (n i : ℤ)) i : Ωˣ) : Ω) *
      ∏ i, φ (MvPowerSeries.X i) ^ n i = 1)
    (L : I → ModuleCat.{0} (borel C q)) (hL : ∀ j, IsBelowZero C q (L j))
    (hLL : ∀ j j' m m', Commute (loweringSeries C b (twistedTrace C q Θ h (L j) W m))
      (loweringSeries C b (twistedTrace C q Θ h (L j') W m')))
    (hVL : ∀ (V : TypeOneModule C q) j m m' (ν : I → ℤ),
      ∑ z ∈ (finite_setOf_weightSpace_ne_bot V hq).toFinset,
          twistedTrace C q Θ h (Borel.restrict C q V) W m z *
            twistedTrace C q Θ h (L j) W m' (ν - z) =
        ∑ z ∈ (finite_setOf_weightSpace_ne_bot V hq).toFinset,
          twistedTrace C q Θ h (L j) W m' (ν - z) *
            twistedTrace C q Θ h (Borel.restrict C q V) W m z)
    (hQ : ∀ (μ : TypeOneModule C q → ℕ → Ω) (θ : I → PowerSeries Ω) (w : Fin D → Ω), w ≠ 0 →
      (∀ z : I → ℤ, (LinearMap.toMatrix b b (cartanFactor C q h z W)).map (algebraMap ℂ Ω) *ᵥ w =
        algebraMap ℂ Ω (Complex.exp (-h * (weightPairing C z y : ℂ))) • w) →
      (∀ j m, (loweringSeries C b (twistedTrace C q Θ h (L j) W m)).map φ *ᵥ w =
        PowerSeries.coeff m (θ j) • w) →
      (∀ V m, evalTransferMatrix Θ h W hq b V v m *ᵥ w = μ V m • w) →
      (∃ u : n → Ω, u ≠ 0 ∧
        ∀ V m, (coefficientMatrix Θ h W hq bz V m).map (torusEval v) *ᵥ u = μ V m • u) →
      ∃ Q : I → Polynomial Ω, ∀ i, ((Q i).coeff 0 = 1 ∧ (Q i).natDegree = ht i) ∧
        ∃ c : Ω, c ≠ 0 ∧ θ i = PowerSeries.C c *
          ((Q i : PowerSeries Ω) * (baxterSeries C q top i).map (algebraMap ℂ Ω)))
    (hTQ : ∀ (V : TypeOneModule C q) (μ : ℕ → Ω) (θ : I → PowerSeries Ω) (w : Fin D → Ω), w ≠ 0 →
      (∀ z : I → ℤ, (LinearMap.toMatrix b b (cartanFactor C q h z W)).map (algebraMap ℂ Ω) *ᵥ w =
        algebraMap ℂ Ω (Complex.exp (-h * (weightPairing C z y : ℂ))) • w) →
      (∀ j m, (loweringSeries C b (twistedTrace C q Θ h (L j) W m)).map φ *ᵥ w =
        PowerSeries.coeff m (θ j) • w) →
      (∀ j, PowerSeries.constantCoeff (θ j) ≠ 0) →
      (∀ m, evalTransferMatrix Θ h W hq b V v m *ᵥ w = μ m • w) →
      HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.mk μ) =
        (qCharacter C q V).coeff.sum fun M c => (c : LaurentSeries Ω) *
          (HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.C
              (((∏ i, v i ^ monomialWeight M i : Ωˣ) : Ω) *
                algebraMap ℂ Ω (Complex.exp (-h * (weightPairing C (monomialWeight M) y : ℂ))))) *
            M.prod fun x e =>
              (HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.rescale
                  (algebraMap ℂ Ω ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹)) (θ x.1)) /
                HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.rescale
                  (algebraMap ℂ Ω ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1)) (θ x.1))) ^ e))
    (μ : TypeOneModule C q → ℕ → Ω) (w₀ : n → Ω) (hw₀ : w₀ ≠ 0)
    (hμ : ∀ V m, (coefficientMatrix Θ h W hq bz V m).map (torusEval v) *ᵥ w₀ = μ V m • w₀) :
    ∃ Q : I → Polynomial Ω, (∀ i, (Q i).coeff 0 = 1 ∧ (Q i).natDegree = ht i) ∧
      ∀ V, HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.mk (μ V)) =
        spectrumSeries C q h ω top ht (fun i => (v i : Ω)) Q V := by
  classical
  set ι := (weightInclusion b bz).map (algebraMap ℂ Ω)
  -- the Cartan factors, and the projection to the weight space
  let π := componentProjection (QuantumAffine.weightSpace C q W) y
  let K : Option (I → ℤ) → End ℂ W := fun o => o.elim
    ((QuantumAffine.weightSpace C q W y).subtype ∘ₗ π) fun z => cartanFactor C q h z W
  let c : Option (I → ℤ) → (I → ℤ) → ℂ := fun o z' => o.elim (if z' = y then 1 else 0)
    fun z => Complex.exp (-h * (weightPairing C z z' : ℂ))
  have hK : ∀ o z', ∀ w ∈ QuantumAffine.weightSpace C q W z', K o w = c o z' • w := by
    rintro (_ | z) z' w hw
    · have hind := QuantumAffine.iSupIndep_weightSpace (C := C) (V := W)
        (Borel.not_isOfFinOrder_qPow hq)
      by_cases hz : z' = y
      · subst hz
        simp [K, c, π, componentProjection_apply_of_mem hind W.typeOne.2 hw]
      · simp [K, c, π, hz, componentProjection_apply_of_ne hind W.typeOne.2 hz hw]
    · exact cartanFactor_apply_of_mem hq h z W hw
  -- the system extends to the series of the `L_j`
  obtain ⟨w, ν, hw, hA, hB⟩ := exists_extended_eigenvector
    (A := Sum.elim (fun x : TypeOneModule C q × ℕ => evalTransferMatrix Θ h W hq b x.1 v x.2)
      fun o => (LinearMap.toMatrix b b (K o)).map (algebraMap ℂ Ω))
    (B := fun x : I × ℕ => (loweringSeries C b (twistedTrace C q Θ h (L x.1) W x.2)).map φ)
    (μ := Sum.elim (fun x => μ x.1 x.2) fun o => algebraMap ℂ Ω (c o y))
    (fun x x' => (hLL x.1 x'.1 x.2 x'.2).map φ.toRingHom.mapMatrix)
    (by
      rintro (⟨V, m⟩ | o) ⟨j, m'⟩
      · exact commute_evalTransferMatrix hq b hC V (hL j) m m' (hVL V j m m') φ v hv
      · exact commute_seriesMatrix_of_scalar hq b hΘ (L j) (hK o) m' φ)
    ⟨ι *ᵥ w₀, fun h0 => hw₀ (mulVec_map_weightInclusion_injective b bz hq (algebraMap ℂ Ω)
        (h0.trans (mulVec_zero ι).symm)), by
      rintro (⟨V, m⟩ | o)
      · rw [Sum.elim_inl, Sum.elim_inl, mulVec_mulVec,
          evalTransferMatrix_mul_weightInclusion hq b bz hΘ, ← mulVec_mulVec, hμ, mulVec_smul]
      · rw [Sum.elim_inr, Sum.elim_inr, mulVec_mulVec,
          mul_weightInclusion_of_scalar b bz (hK o y), smul_mulVec]⟩
  have hz : ∀ z : I → ℤ, (LinearMap.toMatrix b b (cartanFactor C q h z W)).map (algebraMap ℂ Ω) *ᵥ
      w = algebraMap ℂ Ω (Complex.exp (-h * (weightPairing C z y : ℂ))) • w :=
    fun z => hA (.inr (some z))
  -- the vector comes from the weight space
  set u := (LinearMap.toMatrix b bz π).map (algebraMap ℂ Ω) *ᵥ w
  have hιu : ι *ᵥ u = w := by
    have := hA (.inr none)
    simp only [Sum.elim_inr, K, c, Option.elim_none, if_true, map_one, one_smul] at this
    rw [LinearMap.toMatrix_comp b bz b, Matrix.map_mul, ← mulVec_mulVec] at this
    exact this
  have hu : ∀ V m, (coefficientMatrix Θ h W hq bz V m).map (torusEval v) *ᵥ u = μ V m • u :=
    fun V m => mulVec_map_weightInclusion_injective b bz hq (algebraMap ℂ Ω) (by
      change ι *ᵥ _ = ι *ᵥ _
      rw [mulVec_mulVec, ← evalTransferMatrix_mul_weightInclusion hq b bz hΘ, ← mulVec_mulVec, hιu,
        mulVec_smul, hιu]
      exact hA (.inl (V, m)))
  set θ : I → PowerSeries Ω := fun j => PowerSeries.mk fun m => ν (j, m)
  have hθ : ∀ j m, (loweringSeries C b (twistedTrace C q Θ h (L j) W m)).map φ *ᵥ w =
      PowerSeries.coeff m (θ j) • w := fun j m => by
    rw [PowerSeries.coeff_mk]
    exact hB (j, m)
  obtain ⟨Q, hQ⟩ := hQ μ θ w hw hz hθ (fun V m => hA (.inl (V, m)))
    ⟨u, fun h0 => hw (by rw [← hιu, h0, mulVec_zero]), hu⟩
  refine ⟨Q, fun i => (hQ i).1, fun V => ?_⟩
  choose c hc hθc using fun j => (hQ j).2
  rw [hTQ V (μ V) θ w hw hz hθ (fun j => ?_) fun m => hA (.inl (V, m)),
    spectrumSeries_eq_sum hC hh top hht v (fun _ => rfl) V]
  · -- the scalars cancel in the ratios
    refine Finsupp.sum_congr fun M _ => congrArg _ (congrArg _ (Finsupp.prod_congr fun x _ => ?_))
    have hC' : ∀ a : Ω, PowerSeries.rescale a (PowerSeries.C (c x.1)) = PowerSeries.C (c x.1) :=
      fun a => PowerSeries.ext fun m => by
        rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
        rcases eq_or_ne m 0 with rfl | hm <;> simp [*]
    simp only [hθc, map_mul, hC']
    rw [mul_div_mul_left]
    exact (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2 fun h0 => hc x.1 <| by
      simpa using congrArg (PowerSeries.coeff 0) h0
  · rw [hθc, map_mul, map_mul, Polynomial.constantCoeff_coe, (hQ j).1.1, one_mul,
      PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_baxterSeries, map_one, mul_one]
    exact hc j

end spectrum

end GarsideBaxter.Transfer
