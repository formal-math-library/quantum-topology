/-
`SL_N` as the complexification of `SU(N)`.
-/
import Canon.Lemmas.CharacterVariety.UnitaryDensity
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology
import Canon.Lemmas.MainEquivalence.Groups.SpecialLinear
import Canon.Lemmas.FurtherProofs.BundleQuotient.Doubling
import Canon.Lemmas.SatakeTheory.DerivedFoundations.AffineGroupPoints
import Mathlib.Analysis.Matrix.PosDef

/-!
# The complexification of the special unitary group

A regular function on `SL_N` that vanishes on `SU(N)` is zero, as every matrix of determinant one is
a member of a holomorphic family whose members at the real parameters are unitary.  So `SL_N` is the
complexification of `SU(N)`.

## Main definitions

* `UnitaryBundles.unitaryPoint N`: the matrices of `SU(N)` as points of `SL_N`.

## Main results

* `UnitaryBundles.isComplexification_unitaryPoint`: the complexification.
-/

noncomputable section

open HopfAlgebra Matrix WithConv
open scoped ComplexOrder

namespace UnitaryBundles

variable {N : ℕ}

instance : Algebra.FinitePresentation ℂ (SpecialLinearFunctions ℂ N) :=
  Algebra.FinitePresentation.of_finiteType.1 inferInstance

open Complex in
/-- Every matrix of determinant one is a member of a holomorphic family of such matrices that are
unitary at the real parameters. -/
theorem exists_holomorphic_family {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.det = 1) :
    ∃ G : ℂ → Matrix (Fin N) (Fin N) ℂ, (∀ i j, Differentiable ℂ fun z ↦ G z i j) ∧
      (∀ z, (G z).det = 1) ∧ (∀ x : ℝ, G x ∈ unitaryGroup (Fin N) ℂ) ∧ G (-I) = B := by
  have hP : (Bᴴ * B).PosDef := PosDef.conjTranspose_mul_self _
    (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det B).2 (hB ▸ isUnit_one)))
  set H := Bᴴ * B
  set U := hP.1.eigenvectorUnitary
  let a (i : Fin N) : ℝ := Real.log (hP.1.eigenvalues i) / 2
  have ha (i) : (hP.1.eigenvalues i : ℂ) = exp (2 * a i) := by
    rw [← ofReal_ofNat, ← ofReal_mul, ← ofReal_exp, mul_div_cancel₀ _ two_ne_zero,
      Real.exp_log (hP.eigenvalues_pos i)]
  have hsum : ∑ i, (a i : ℂ) = 0 := by
    have h : ∏ i, hP.1.eigenvalues i = 1 := by
      have h := hP.1.det_eq_prod_eigenvalues
      rw [show H.det = 1 by simp [H, det_conjTranspose, hB]] at h
      exact ofReal_injective (by rw [ofReal_prod, ofReal_one]; exact h.symm)
    have h' : ∑ i, a i = 0 := by
      rw [← Finset.sum_div, ← Real.log_prod (fun i _ ↦ (hP.eigenvalues_pos i).ne'), h,
        Real.log_one, zero_div]
    exact_mod_cast h'
  let E (z : ℂ) : Matrix (Fin N) (Fin N) ℂ := diagonal fun i ↦ exp ((I * z - 1) * a i)
  have hU : U.1 * star U.1 = 1 := mem_unitaryGroup_iff.1 U.2
  have hU' : star U.1 * U.1 = 1 := mem_unitaryGroup_iff'.1 U.2
  refine ⟨fun z ↦ B * (U.1 * E z * star U.1), fun i j ↦ ?_, fun z ↦ ?_, fun x ↦ ?_, ?_⟩
  · have hE (k l) : Differentiable ℂ fun z ↦ E z k l := by
      by_cases h : k = l
      · simp only [E, diagonal_apply, if_pos h]
        fun_prop
      · simp only [E, diagonal_apply, if_neg h]
        fun_prop
    simp only [Matrix.mul_apply]
    fun_prop
  · have h : U.1.det * (star U.1).det = 1 := by rw [← det_mul, hU, det_one]
    rw [det_mul, det_mul, det_mul, hB, one_mul, mul_right_comm, h, one_mul, det_diagonal,
      ← exp_sum, ← Finset.mul_sum, hsum, mul_zero, exp_zero]
  · have hH : H = U.1 * diagonal (fun i ↦ exp (2 * a i)) * star U.1 := by
      have h := hP.1.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h
      refine h.trans ?_
      congr 2
      exact congrArg diagonal (funext ha)
    rw [mem_unitaryGroup_iff', star_mul, star_mul, star_mul, star_star,
      show U.1 * (star (E x) * star U.1) * star B * (B * (U.1 * E x * star U.1)) =
        U.1 * (star (E x) * star U.1) * H * (U.1 * E x * star U.1) by
          simp only [mul_assoc, H, star_eq_conjTranspose], hH]
    have h : star (E x) * diagonal (fun i ↦ exp (2 * a i)) * E x = 1 := by
      rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
        diagonal_mul_diagonal, ← diagonal_one]
      refine congrArg diagonal (funext fun i ↦ ?_)
      rw [Pi.star_apply, star_def, ← exp_conj, ← exp_add, ← exp_add]
      simp only [map_mul, map_sub, conj_I, conj_ofReal, map_one]
      refine (congrArg exp ?_).trans exp_zero
      ring
    calc U.1 * (star (E x) * star U.1) * (U.1 * diagonal (fun i ↦ exp (2 * a i)) * star U.1) *
          (U.1 * E x * star U.1) = U.1 * (star (E x) * (star U.1 * U.1) *
            diagonal (fun i ↦ exp (2 * a i)) * (star U.1 * U.1) * E x) * star U.1 := by
          simp only [mul_assoc]
      _ = 1 := by rw [hU', mul_one, mul_one, h, mul_one, hU]
  · have h : E (-I) = 1 := by
      rw [← diagonal_one]
      exact congrArg diagonal (funext fun i ↦ by simp)
    change B * (U.1 * E (-I) * star U.1) = B
    rw [h, mul_one, hU, mul_one]

variable (N) in
/-- The matrices of `SU(N)` as points of `SL_N`. -/
def unitaryPoint : specialUnitaryGroup (Fin N) ℂ →* WithConv (SpecialLinearFunctions ℂ N →ₐ[ℂ] ℂ) :=
  (Units.coeHom _).comp <| (MulEquiv.ofBijective _
    SatakeTheory.DerivedFoundations.bijective_matrixOfPoint).symm.toMonoidHom.comp
      specialUnitaryGroup.toSpecialLinearGroup

/-- The point of a matrix takes the coordinate functions to the entries. -/
theorem unitaryPoint_entry (u : specialUnitaryGroup (Fin N) ℂ) (i j : Fin N) :
    (unitaryPoint N u).ofConv (SpecialLinearFunctions.entry ℂ N i j) = u.1 i j := by
  have h := (MulEquiv.ofBijective _ (SatakeTheory.DerivedFoundations.bijective_matrixOfPoint
    (k := ℂ) (R := ℂ) (n := N))).apply_symm_apply (specialUnitaryGroup.toSpecialLinearGroup u)
  exact congrFun (congrFun (congrArg Subtype.val h) i) j

/-- The point of a matrix is the evaluation of functions at the matrix. -/
theorem unitaryPoint_ofConv (u : specialUnitaryGroup (Fin N) ℂ) :
    (unitaryPoint N u).ofConv =
      SpecialLinearFunctions.lift u.1 (mem_specialUnitaryGroup_iff.1 u.2).2 :=
  SpecialLinearFunctions.algHom_ext fun i j ↦ (unitaryPoint_entry u i j).trans
    (SpecialLinearFunctions.lift_entry _ _ i j).symm

/-- **A function on `SL_N` is determined by its values on `SU(N)`.** -/
theorem eq_zero_of_forall_unitaryPoint [NeZero N] {f : SpecialLinearFunctions ℂ N}
    (h : ∀ u, (unitaryPoint N u).ofConv f = 0) : f = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  have := MainEquivalence.isDomain_specialLinearFunctions ℂ n
  refine (Algebra.FiniteType.isNilpotent_of_forall_algHom_eq_zero (k := ℂ) fun χ ↦ ?_).eq_zero
  obtain ⟨G, hG, hdet, hu, hχ⟩ := exists_holomorphic_family
    (B := χ.mapMatrix (SpecialLinearFunctions.generic ℂ (n + 1))) (by
      rw [← AlgHom.map_det, SpecialLinearFunctions.det_generic, map_one])
  let ev (z : ℂ) : SpecialLinearFunctions ℂ (n + 1) →ₐ[ℂ] ℂ :=
    SpecialLinearFunctions.lift (G z) (hdet z)
  have hχ' : χ = ev (-Complex.I) := SpecialLinearFunctions.algHom_ext fun i j ↦
    (congrFun (congrFun hχ i) j).symm.trans (SpecialLinearFunctions.lift_entry _ _ i j).symm
  rw [hχ']
  refine CharacterVariety.eq_zero_of_differentiable_of_forall_real (F := fun z ↦ ev z f) ?_
    (fun x ↦ ?_) _
  · obtain ⟨p, rfl⟩ : ∃ p, SpecialLinearFunctions.mk ℂ (n + 1) p = f :=
      Ideal.Quotient.mkₐ_surjective ℂ _ f
    clear h
    induction p using MvPolynomial.induction_on with
    | C a =>
      have h (z : ℂ) : ev z (SpecialLinearFunctions.mk ℂ (n + 1) (MvPolynomial.C a)) = a :=
        ((ev z).comp (SpecialLinearFunctions.mk ℂ (n + 1))).commutes a
      simp only [h]
      exact differentiable_const a
    | add p q hp hq =>
      simp only [map_add]
      exact hp.fun_add hq
    | mul_X p i hp =>
      have h (z : ℂ) : ev z (SpecialLinearFunctions.mk ℂ (n + 1) (MvPolynomial.X i)) =
        G z i.1 i.2 := SpecialLinearFunctions.lift_entry _ _ _ _
      simp only [map_mul, h]
      exact hp.fun_mul (hG i.1 i.2)
  · have h' := h ⟨G x, mem_specialUnitaryGroup_iff.2 ⟨hu x, hdet x⟩⟩
    rwa [unitaryPoint_ofConv] at h'

/-- **`SL_N` is the complexification of `SU(N)`.** -/
theorem isComplexification_unitaryPoint [NeZero N] : IsComplexification (unitaryPoint N) := by
  have : CompactSpace (specialUnitaryGroup (Fin N) ℂ) := FurtherTheory.Faithful.compactSpace_su
  have : IsTopologicalGroup (specialUnitaryGroup (Fin N) ℂ) :=
    FurtherTheory.Faithful.isTopologicalGroup_su
  have hle : specialUnitaryGroup (Fin N) ℂ ≤ unitaryGroup (Fin N) ℂ :=
    fun u hu ↦ (mem_specialUnitaryGroup_iff.1 hu).1
  let w : specialUnitaryGroup (Fin N) ℂ →* unitaryGroup (Fin N) ℂ := Submonoid.inclusion hle
  have hw : Continuous w := continuous_subtype_val.subtype_mk _
  have hinj : Function.Injective w := Set.inclusion_injective hle
  have hκ := LowDimensionalTopology.Complexification.isComplexification_toPoints
    (ρ := (unitaryGroup (Fin N) ℂ).subtype.comp w)
    (continuous_subtype_val.comp hw) (Subtype.val_injective.comp hinj) fun g ↦ (w g).2
  set κ := LowDimensionalTopology.Complexification.toPoints ((unitaryGroup (Fin N) ℂ).subtype.comp w)
  obtain ⟨c, hc, htop⟩ := BundleQuotient.exists_adjoin_eq_top hκ (w := w) hw hinj
  have hc' (g : specialUnitaryGroup (Fin N) ℂ) :
      (κ g).ofConv.mapMatrix (Matrix.of (c false)) = g.1 :=
    Matrix.ext fun i j ↦ hc g false i j
  have hdet : (Matrix.of (c false)).det = 1 := hκ.injective <| funext fun g ↦ by
    change (κ g).ofConv _ = (κ g).ofConv 1
    rw [AlgHom.map_det, hc', map_one]
    exact (mem_specialUnitaryGroup_iff.1 g.2).2
  let φ := SpecialLinearFunctions.lift (k := ℂ) (Matrix.of (c false)) hdet
  have hφ (g : specialUnitaryGroup (Fin N) ℂ) : (κ g).ofConv.comp φ = (unitaryPoint N g).ofConv :=
    SpecialLinearFunctions.algHom_ext fun i j ↦
      (congrArg (κ g).ofConv (SpecialLinearFunctions.lift_entry _ hdet i j)).trans <|
        (congrFun (congrFun (hc' g) i) j).trans (unitaryPoint_entry g i j).symm
  have hs : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, ← top_le_iff, ← htop, Algebra.adjoin_le_iff]
    rintro _ ⟨⟨b, i, j⟩, rfl⟩
    rcases b with _ | _
    · exact ⟨_, SpecialLinearFunctions.lift_entry _ hdet i j⟩
    · refine ⟨(SpecialLinearFunctions.generic ℂ N).adjugate i j, hκ.injective <| funext fun g ↦ ?_⟩
      have h₁ : (unitaryPoint N g).ofConv.mapMatrix (SpecialLinearFunctions.generic ℂ N) = g.1 :=
        Matrix.ext (unitaryPoint_entry g)
      have h₂ : g.1.adjugate = (g⁻¹).1 := by
        have h : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
        rw [← Matrix.inv_eq_left_inv h, Matrix.inv_def,
          show g.1.det = 1 from (mem_specialUnitaryGroup_iff.1 g.2).2, Ring.inverse_one, one_smul]
      refine (DFunLike.congr_fun (hφ g) _).trans (.trans ?_ (hc g true i j).symm)
      rw [← h₁, ← AlgHom.map_adjugate] at h₂
      exact congrFun (congrFun h₂ i) j
  refine ⟨(injective_iff_map_eq_zero (AlgHom.pi fun g ↦ (unitaryPoint N g).ofConv)).2 fun f hf ↦
    eq_zero_of_forall_unitaryPoint (congrFun hf), ?_⟩
  rw [← hκ.range_eq]
  refine Set.ext fun u ↦ ⟨?_, ?_⟩
  · rintro ⟨f, rfl⟩
    exact ⟨φ f, funext fun g ↦ DFunLike.congr_fun (hφ g) f⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨f, rfl⟩ := hs b
    exact ⟨f, funext fun g ↦ (DFunLike.congr_fun (hφ g) f).symm⟩

end UnitaryBundles
