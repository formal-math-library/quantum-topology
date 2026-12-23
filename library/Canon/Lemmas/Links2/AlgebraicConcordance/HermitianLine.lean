import Canon.Lemmas.Links2.AlgebraicConcordance.MilnorSignature
import Canon.Published2.AlgebraicConcordance.HermitianLine
import Mathlib.LinearAlgebra.PID
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Trace.Basic

/-!
# Lemmas on rank one hermitian forms

The Seifert form of a rank one hermitian form is admissible, multiplication by `x` takes its skew
part to its symmetric part, and its Milnor signatures are twice those of the hermitian form.
-/

open Polynomial TensorProduct Module ComplexConjugate

noncomputable section

namespace Published2.AlgebraicConcordance

variable {F : Type*} [Field F]

@[simp]
theorem involution_root (p : F[X]) (hp : p.comp (-X) = p) :
    involution p hp (AdjoinRoot.root p) = -AdjoinRoot.root p := by
  rw [involution]
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

@[simp]
theorem involution_involution (p : F[X]) (hp : p.comp (-X) = p) (y : AdjoinRoot p) :
    involution p hp (involution p hp y) = y := by
  have h : (involution p hp).comp (involution p hp) = AlgHom.id F _ := by
    refine AdjoinRoot.algHom_ext ?_
    rw [AlgHom.comp_apply, involution_root, map_neg, involution_root, neg_neg, AlgHom.id_apply]
  exact DFunLike.congr_fun h y

theorem trace_involution (p : F[X]) (hp : p.comp (-X) = p) (y : AdjoinRoot p) :
    Algebra.trace F _ (involution p hp y) = Algebra.trace F _ y :=
  Algebra.trace_eq_of_algEquiv (AlgEquiv.ofAlgHom (involution p hp) (involution p hp)
    (AlgHom.ext (involution_involution p hp)) (AlgHom.ext (involution_involution p hp))) y

namespace HermitianLine

variable (a : HermitianLine F)

theorem seifertForm_apply (y z : AdjoinRoot a.poly) : a.seifertForm y z = Algebra.trace F _
    (a.coeff * (1 + (AdjoinRoot.root a.poly)⁻¹) * y * involution a.poly a.even z) :=
  rfl

/-- The transposed form. -/
theorem seifertForm_flip_apply (y z : AdjoinRoot a.poly) : a.seifertForm z y = Algebra.trace F _
    (a.coeff * (1 - (AdjoinRoot.root a.poly)⁻¹) * y * involution a.poly a.even z) := by
  rw [seifertForm_apply, ← trace_involution a.poly a.even]
  congr 1
  simp only [map_mul, map_add, map_inv₀, involution_root, involution_involution, map_one,
    a.involution_coeff, inv_neg]
  ring

/-- The symmetric part is a trace form. -/
theorem seifertForm_add_flip (y z : AdjoinRoot a.poly) :
    (a.seifertForm + a.seifertForm.flip) y z =
      Algebra.trace F _ (2 * a.coeff * y * involution a.poly a.even z) := by
  change a.seifertForm y z + a.seifertForm z y = _
  rw [seifertForm_flip_apply a y z, seifertForm_apply, ← map_add]
  congr 1
  ring

/-- The skew part is a trace form. -/
theorem seifertForm_sub_flip (y z : AdjoinRoot a.poly) :
    (a.seifertForm - a.seifertForm.flip) y z = Algebra.trace F _
      (2 * a.coeff * (AdjoinRoot.root a.poly)⁻¹ * y * involution a.poly a.even z) := by
  change a.seifertForm y z - a.seifertForm z y = _
  rw [seifertForm_flip_apply a y z, seifertForm_apply, ← map_sub]
  congr 1
  ring

theorem root_ne_zero [CharZero F] : AdjoinRoot.root a.poly ≠ 0 := fun h => by
  have h1 : a.poly ∣ X := AdjoinRoot.mk_eq_zero.1 h
  have h2 : X = a.poly := eq_of_monic_of_dvd_of_natDegree_le a.monic monic_X h1
    (natDegree_X.trans_le a.irreducible.natDegree_pos)
  have h3 := a.even
  rw [← h2, X_comp] at h3
  have h4 := congrArg (fun q => q.coeff 1) h3
  simp only [coeff_neg, coeff_X_one] at h4
  exact (two_ne_zero : (2 : F) ≠ 0) (by linear_combination -h4)

instance : FiniteDimensional F (AdjoinRoot a.poly) :=
  (AdjoinRoot.powerBasis a.irreducible.ne_zero).finite

/-- A twisted trace form with nonzero coefficient is nondegenerate. -/
theorem eq_zero_of_trace_eq_zero [CharZero F] {d y : AdjoinRoot a.poly} (hd : d ≠ 0)
    (h : ∀ z, Algebra.trace F _ (d * y * involution a.poly a.even z) = 0) : y = 0 := by
  have h1 : d * y = 0 := (traceForm_nondegenerate F (AdjoinRoot a.poly)).1 _ fun z => by
    have := h (involution a.poly a.even z)
    rwa [involution_involution] at this
  exact (mul_eq_zero.1 h1).resolve_left hd

/-- The Seifert form is admissible. -/
theorem isAdmissible_seifertForm [CharZero F] : IsAdmissible a.seifertForm := by
  have := charZero_of_injective_algebraMap (algebraMap F (AdjoinRoot a.poly)).injective
  have h1 : 2 * a.coeff ≠ 0 := mul_ne_zero two_ne_zero a.coeff_ne_zero
  have h2 : 2 * a.coeff * (AdjoinRoot.root a.poly)⁻¹ ≠ 0 :=
    mul_ne_zero h1 (inv_ne_zero a.root_ne_zero)
  refine isAdmissible_iff_forall.2 ⟨fun y h => a.eq_zero_of_trace_eq_zero h2 fun z => ?_,
    fun y h => a.eq_zero_of_trace_eq_zero h1 fun z => ?_⟩
  · exact (a.seifertForm_sub_flip y z).symm.trans (sub_eq_zero.2 (h z))
  · exact (a.seifertForm_add_flip y z).symm.trans (add_eq_zero_iff_eq_neg.2 (h z))

/-- The operator of the Seifert form is multiplication by `x`. -/
theorem two_mul_isometricStructure_sub_one [CharZero F] :
    2 * isometricStructure a.seifertForm a.isAdmissible_seifertForm.1 - 1 =
      LinearMap.mulLeft F (AdjoinRoot.root a.poly) := by
  refine (eq_two_mul_isometricStructure_sub_one _ fun y z => ?_).symm
  rw [seifertForm_sub_flip, seifertForm_add_flip, LinearMap.mulLeft_apply]
  congr 1
  have := a.root_ne_zero
  field_simp

/-! ### Over the real numbers -/

variable [Algebra F ℝ]

/-- The signature at a purely imaginary root. -/
theorem signature_of_isRoot {z : ℂ} (hre : z.re = 0) (hz : a.poly.eval₂ (algebraMap F ℂ) z = 0) :
    a.signature z = SignType.sign (AdjoinRoot.lift (algebraMap F ℂ) z hz a.coeff).re :=
  dif_pos ⟨hre, hz⟩

/-- The signature vanishes elsewhere. -/
theorem signature_eq_zero {z : ℂ} (h : ¬(z.re = 0 ∧ a.poly.eval₂ (algebraMap F ℂ) z = 0)) :
    a.signature z = 0 :=
  dif_neg h

/-- The element `x` over the real numbers. -/
def realRoot : ℝ ⊗[F] AdjoinRoot a.poly := 1 ⊗ₜ AdjoinRoot.root a.poly

theorem aeval_realRoot_map (g : F[X]) :
    aeval a.realRoot (g.map (algebraMap F ℝ)) = 1 ⊗ₜ AdjoinRoot.mk a.poly g := by
  rw [aeval_map_algebraMap, ← AdjoinRoot.aeval_eq]
  exact aeval_algHom_apply (Algebra.TensorProduct.includeRight (R := F) (A := ℝ)) _ g

/-- Every element is a polynomial in `x`. -/
theorem exists_aeval_realRoot_eq (u : ℝ ⊗[F] AdjoinRoot a.poly) :
    ∃ f : ℝ[X], aeval a.realRoot f = u := by
  induction u with
  | zero => exact ⟨0, map_zero _⟩
  | add u v h h' =>
    obtain ⟨f, rfl⟩ := h
    obtain ⟨g, rfl⟩ := h'
    exact ⟨f + g, map_add _ _ _⟩
  | tmul r y =>
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨C r * g.map (algebraMap F ℝ), ?_⟩
    rw [map_mul, aeval_C, aeval_realRoot_map, ← Algebra.smul_def, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]

/-- The relations between the powers of `x`. -/
theorem aeval_realRoot_eq_zero_iff (f : ℝ[X]) :
    aeval a.realRoot f = 0 ↔ a.poly.map (algebraMap F ℝ) ∣ f := by
  have hm : (a.poly.map (algebraMap F ℝ)).Monic := a.monic.map _
  have h0 : aeval a.realRoot (a.poly.map (algebraMap F ℝ)) = 0 := by
    rw [aeval_realRoot_map, AdjoinRoot.mk_self, tmul_zero]
  refine ⟨fun h => ?_, fun ⟨g, hg⟩ => by rw [hg, map_mul, h0, zero_mul]⟩
  rw [← modByMonic_add_div f (a.poly.map (algebraMap F ℝ)), map_add, map_mul, h0, zero_mul,
    add_zero] at h
  rw [← modByMonic_eq_zero_iff_dvd hm]
  set g := f %ₘ a.poly.map (algebraMap F ℝ) with hg
  -- the powers of `x` below the degree of `p` are linearly independent
  have hd : g.natDegree < (AdjoinRoot.powerBasis' a.monic).dim := by
    have h1 : g.natDegree < (a.poly.map (algebraMap F ℝ)).natDegree :=
      natDegree_modByMonic_lt _ hm fun h1 => by
        have h2 := a.irreducible.natDegree_pos
        rw [← a.monic.natDegree_map (algebraMap F ℝ), h1, natDegree_one] at h2
        exact lt_irrefl 0 h2
    rwa [a.monic.natDegree_map] at h1
  let b := Algebra.TensorProduct.basis ℝ (AdjoinRoot.powerBasis' a.monic).basis
  have hb (i : Fin (AdjoinRoot.powerBasis' a.monic).dim) : b i = a.realRoot ^ (i : ℕ) := by
    rw [Algebra.TensorProduct.basis_apply, PowerBasis.basis_eq_pow, realRoot,
      Algebra.TensorProduct.tmul_pow, one_pow]
    rfl
  rw [aeval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range fun i => g.coeff i • a.realRoot ^ i] at h
  have h' := Fintype.linearIndependent_iff.1 b.linearIndependent (fun i => g.coeff i)
    (by simpa only [hb] using h)
  ext i
  by_cases hi : i < (AdjoinRoot.powerBasis' a.monic).dim
  · exact h' ⟨i, hi⟩
  · exact coeff_eq_zero_of_natDegree_lt (hd.trans_le (not_lt.1 hi))

/-- The operator of the Seifert form over the real numbers. -/
theorem baseChange_mulLeft_root : (LinearMap.mulLeft F (AdjoinRoot.root a.poly)).baseChange ℝ =
    Algebra.lmul ℝ _ a.realRoot := by
  ext y
  simp [realRoot]

/-- Membership in a primary component. -/
theorem mem_component_lmul {z : ℂ} {u : ℝ ⊗[F] AdjoinRoot a.poly} :
    u ∈ component (Algebra.lmul ℝ _ a.realRoot) z ↔
      ∃ k : ℕ, aeval a.realRoot (minpoly ℝ z ^ k) * u = 0 := by
  rw [mem_component]
  refine exists_congr fun k => ?_
  rw [aeval_algHom_apply]
  rfl

variable {z : ℂ} (hz : a.poly.eval₂ (algebraMap F ℂ) z = 0)

/-- The embedding at a root of the polynomial. -/
def place : ℝ ⊗[F] AdjoinRoot a.poly →ₐ[ℝ] ℂ :=
  Algebra.TensorProduct.lift (Algebra.ofId ℝ ℂ)
    (AdjoinRoot.liftAlgHom a.poly (Algebra.ofId F ℂ) z hz) fun _ _ => Commute.all _ _

theorem place_realRoot : a.place hz a.realRoot = z := by
  rw [place, realRoot, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

theorem place_aeval_realRoot (f : ℝ[X]) : a.place hz (aeval a.realRoot f) = aeval z f := by
  rw [← aeval_algHom_apply, place_realRoot]

include hz in
/-- The polynomial is the product of the minimal polynomial of `z` and a polynomial prime to it. -/
theorem exists_map_eq_mul [CharZero F] : ∃ r : ℝ[X], a.poly.map (algebraMap F ℝ) = minpoly ℝ z * r ∧
    IsCoprime (minpoly ℝ z) r := by
  obtain ⟨r, hr⟩ := minpoly.dvd ℝ z (p := a.poly.map (algebraMap F ℝ))
    (by rwa [aeval_map_algebraMap])
  have hs : (a.poly.map (algebraMap F ℝ)).Separable := a.irreducible.separable.map
  rw [hr] at hs
  exact ⟨r, hr, hs.isCoprime⟩

/-- The embedding is injective on the component. -/
theorem eq_zero_of_place_eq_zero [CharZero F] {u : ℝ ⊗[F] AdjoinRoot a.poly}
    (hu : u ∈ component (Algebra.lmul ℝ _ a.realRoot) z) (h : a.place hz u = 0) : u = 0 := by
  obtain ⟨f, rfl⟩ := a.exists_aeval_realRoot_eq u
  obtain ⟨k, hk⟩ := a.mem_component_lmul.1 hu
  obtain ⟨r, hr, hc⟩ := a.exists_map_eq_mul hz
  rw [← map_mul, aeval_realRoot_eq_zero_iff, hr] at hk
  rw [place_aeval_realRoot] at h
  rw [aeval_realRoot_eq_zero_iff, hr]
  exact hc.mul_dvd (minpoly.dvd ℝ z h)
    ((hc.symm.pow_right (n := k)).dvd_of_dvd_mul_left ((dvd_mul_left r _).trans hk))

/-- The embedding is onto on the component. -/
theorem exists_mem_component [CharZero F] (him : z.im ≠ 0) (w : ℂ) :
    ∃ u ∈ component (Algebra.lmul ℝ _ a.realRoot) z, a.place hz u = w := by
  obtain ⟨r, hr, hc⟩ := a.exists_map_eq_mul hz
  have hr0 : aeval z r ≠ 0 := fun h => by
    have h1 := (minpoly.dvd ℝ z h)
    exact (minpoly.irreducible (Algebra.IsIntegral.isIntegral z)).not_isUnit
      (hc.isUnit_of_dvd' dvd_rfl h1)
  set v := w / aeval z r with hv
  refine ⟨aeval a.realRoot (r * (C (v.re - v.im / z.im * z.re) + C (v.im / z.im) * X)), ?_, ?_⟩
  · refine a.mem_component_lmul.2 ⟨1, ?_⟩
    rw [pow_one, ← map_mul, aeval_realRoot_eq_zero_iff, hr]
    exact mul_dvd_mul_left _ (dvd_mul_right _ _)
  · have h : aeval z (C (v.re - v.im / z.im * z.re) + C (v.im / z.im) * X) = v := by
      rw [map_add, map_mul, aeval_C, aeval_C, aeval_X]
      apply Complex.ext <;> simp [him]
    rw [place_aeval_realRoot, map_mul, h, hv, mul_div_cancel₀ _ hr0]

/-- The component at `z` is a copy of the complex numbers. -/
def componentEquiv [CharZero F] (him : z.im ≠ 0) :
    component (Algebra.lmul ℝ _ a.realRoot) z ≃ₗ[ℝ] ℂ :=
  LinearEquiv.ofBijective ((a.place hz).toLinearMap.domRestrict _)
    ⟨(injective_iff_map_eq_zero _).2 fun u hu =>
      Subtype.ext (a.eq_zero_of_place_eq_zero hz u.2 hu),
    fun w => let ⟨u, hu, h⟩ := a.exists_mem_component hz him w; ⟨⟨u, hu⟩, h⟩⟩

/-- The trace of an element of the component. -/
theorem trace_of_mem_component [CharZero F] (him : z.im ≠ 0) {v : ℝ ⊗[F] AdjoinRoot a.poly}
    (hv : v ∈ component (Algebra.lmul ℝ _ a.realRoot) z) :
    Algebra.trace ℝ _ v = 2 * (a.place hz v).re := by
  have hm (u : ℝ ⊗[F] AdjoinRoot a.poly) :
      Algebra.lmul ℝ _ v u ∈ component (Algebra.lmul ℝ _ a.realRoot) z := by
    obtain ⟨k, hk⟩ := a.mem_component_lmul.1 hv
    refine a.mem_component_lmul.2 ⟨k, ?_⟩
    change _ * (v * u) = 0
    rw [← mul_assoc, hk, zero_mul]
  rw [Algebra.trace_apply, ← Algebra.trace_complex_apply, Algebra.trace_apply]
  rw [← LinearMap.trace_restrict_eq_of_forall_mem _ _ hm,
    ← LinearMap.trace_conj' _ (a.componentEquiv hz him)]
  congr 1
  refine LinearMap.ext fun w => ?_
  obtain ⟨u, rfl⟩ := (a.componentEquiv hz him).surjective w
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact map_mul (a.place hz) v u

/-- The involution over the real numbers. -/
def realInvolution : ℝ ⊗[F] AdjoinRoot a.poly →ₐ[ℝ] ℝ ⊗[F] AdjoinRoot a.poly :=
  Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) (involution a.poly a.even)

/-- The trace over the real numbers. -/
theorem trace_tmul (r : ℝ) (y : AdjoinRoot a.poly) :
    Algebra.trace ℝ (ℝ ⊗[F] AdjoinRoot a.poly) (r ⊗ₜ y) = Algebra.trace F _ y • r := by
  have h : Algebra.lmul ℝ (ℝ ⊗[F] AdjoinRoot a.poly) (r ⊗ₜ y) =
      r • (Algebra.lmul F _ y).baseChange ℝ := by
    ext u
    simp [TensorProduct.smul_tmul']
  rw [Algebra.trace_apply, h, map_smul, LinearMap.trace_baseChange, smul_eq_mul, mul_comm,
    ← Algebra.smul_def]
  rfl

/-- The symmetric part over the real numbers is a trace form. -/
theorem baseChange_seifertForm_add_flip (u v : ℝ ⊗[F] AdjoinRoot a.poly) :
    (a.seifertForm + a.seifertForm.flip).baseChange ℝ u v =
      Algebra.trace ℝ _ (1 ⊗ₜ (2 * a.coeff) * u * a.realInvolution v) := by
  induction u with
  | zero => simp
  | add u u' h h' => rw [map_add, LinearMap.add_apply, h, h', mul_add, add_mul, map_add]
  | tmul r y =>
    induction v with
    | zero => simp
    | add v v' h h' => rw [map_add, h, h', map_add, mul_add, map_add]
    | tmul s w =>
      rw [LinearMap.BilinForm.baseChange_tmul, seifertForm_add_flip, realInvolution,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, trace_tmul, one_mul]
      rfl

/-- On the imaginary axis the involution becomes complex conjugation. -/
theorem place_realInvolution (hre : z.re = 0) (u : ℝ ⊗[F] AdjoinRoot a.poly) :
    a.place hz (a.realInvolution u) = conj (a.place hz u) := by
  obtain ⟨f, rfl⟩ := a.exists_aeval_realRoot_eq u
  have h1 : a.realInvolution a.realRoot = -a.realRoot := by
    rw [realInvolution, realRoot, Algebra.TensorProduct.map_tmul, involution_root, tmul_neg]
    rfl
  have h2 : -z = Complex.conjAe z := Complex.ext (by simp [hre]) (by simp)
  rw [← aeval_algHom_apply, h1, ← aeval_algHom_apply, map_neg, place_realRoot, h2,
    place_aeval_realRoot]
  exact aeval_algHom_apply Complex.conjAe z f

/-- The coefficient at a purely imaginary root is real and not zero. -/
theorem place_coeff (hre : z.re = 0) :
    a.place hz (1 ⊗ₜ a.coeff) = (AdjoinRoot.lift (algebraMap F ℂ) z hz a.coeff).re ∧
      (AdjoinRoot.lift (algebraMap F ℂ) z hz a.coeff).re ≠ 0 := by
  have h1 : a.place hz (1 ⊗ₜ a.coeff) =
      AdjoinRoot.lift (algebraMap F ℂ) z hz a.coeff := by
    rw [place, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  have h2 := a.place_realInvolution hz hre (1 ⊗ₜ a.coeff)
  rw [realInvolution, Algebra.TensorProduct.map_tmul, a.involution_coeff, map_one, h1] at h2
  have h3 := Complex.conj_eq_iff_re.1 h2.symm
  refine ⟨h1.trans h3.symm, fun h => ?_⟩
  rw [h, Complex.ofReal_zero] at h3
  exact a.coeff_ne_zero ((map_eq_zero _).1 h3.symm)

/-- The values of the Seifert form on the component. -/
theorem seifertForm_apply_self_of_mem_component [CharZero F] (hre : z.re = 0) (him : z.im ≠ 0)
    {u : ℝ ⊗[F] AdjoinRoot a.poly} (hu : u ∈ component (Algebra.lmul ℝ _ a.realRoot) z) :
    a.seifertForm.baseChange ℝ u u =
      2 * (AdjoinRoot.lift (algebraMap F ℂ) z hz a.coeff).re *
        Complex.normSq (a.place hz u) := by
  have h1 := a.baseChange_seifertForm_add_flip u u
  rw [← baseChange_add_flip] at h1
  have h2 : 1 ⊗ₜ (2 * a.coeff) * u * a.realInvolution u ∈
      component (Algebra.lmul ℝ _ a.realRoot) z := by
    obtain ⟨k, hk⟩ := a.mem_component_lmul.1 hu
    refine a.mem_component_lmul.2 ⟨k, ?_⟩
    rw [← mul_assoc, mul_left_comm, hk, mul_zero, zero_mul]
  have h3 : (1 : ℝ) ⊗ₜ[F] (2 * a.coeff) = 2 * 1 ⊗ₜ a.coeff := by
    rw [two_mul, two_mul, tmul_add]
  rw [a.trace_of_mem_component hz him h2, map_mul, map_mul, place_realInvolution a hz hre, h3,
    map_mul, (a.place_coeff hz hre).1, mul_assoc, Complex.mul_conj, map_ofNat] at h1
  have h4 : a.seifertForm.baseChange ℝ u u + a.seifertForm.baseChange ℝ u u = _ := h1
  have h5 (r s : ℝ) : (2 * (r : ℂ) * s).re = 2 * r * s := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [h5] at h4
  linarith

/-- Away from the roots of the polynomial the signature vanishes. -/
theorem componentSignature_lmul_eq_zero (h : a.poly.eval₂ (algebraMap F ℂ) z ≠ 0)
    (b : LinearMap.BilinForm ℝ (ℝ ⊗[F] AdjoinRoot a.poly)) :
    componentSignature b (Algebra.lmul ℝ _ a.realRoot) z = 0 := by
  refine componentSignature_eq_zero_of_isCoprime (minpoly.aeval ℝ z) (q := a.poly.map _) ?_ <|
    (minpoly.irreducible (Algebra.IsIntegral.isIntegral z)).coprime_iff_not_dvd.2 fun h' => h <|
      (aeval_map_algebraMap ℝ z _).symm.trans (minpoly.dvd_iff.1 h')
  rw [aeval_algHom_apply, (a.aeval_realRoot_eq_zero_iff _).2 dvd_rfl, map_zero]

/-- **The Milnor signatures** of the Seifert form of a rank one hermitian form are twice the
signatures of the hermitian form. -/
theorem milnorSignature_seifertForm [CharZero F] (z : ℂ) :
    milnorSignature a.seifertForm a.isAdmissible_seifertForm z = 2 * a.signature z := by
  by_cases hre : z.re = 0
  swap
  · rw [a.signature_eq_zero fun h => hre h.1, milnorSignature_eq, mul_zero]
    exact componentSignature_eq_zero_of_re_ne_zero (baseChange_skew a.isAdmissible_seifertForm) hre
  rw [milnorSignature_eq, a.two_mul_isometricStructure_sub_one, baseChange_mulLeft_root]
  by_cases hz : a.poly.eval₂ (algebraMap F ℂ) z = 0
  swap
  · rw [a.signature_eq_zero fun h => hz h.2, mul_zero]
    exact a.componentSignature_lmul_eq_zero hz _
  rw [componentSignature]
  let W := component (Algebra.lmul ℝ _ a.realRoot) z
  let Q : QuadraticForm ℝ W :=
    (LinearMap.BilinMap.toQuadraticMap (a.seifertForm.baseChange ℝ)).restrict W
  change (sigPos (M := W) Q : ℤ) - sigNeg (M := W) Q = _
  have him : z.im ≠ 0 := fun h => by
    have h1 := AdjoinRoot.lift_root hz
    exact a.root_ne_zero ((map_eq_zero _).1 (h1.trans (Complex.ext hre h)))
  rw [a.signature_of_isRoot hre hz]
  set c := (AdjoinRoot.lift (algebraMap F ℂ) z hz a.coeff).re with hc
  have hfin : finrank ℝ W = 2 :=
    (a.componentEquiv hz him).finrank_eq.trans Complex.finrank_real_complex
  have hQ (u : W) : Q u = 2 * c * Complex.normSq (a.place hz u) :=
    a.seifertForm_apply_self_of_mem_component hz hre him u.2
  have hn (u : W) (hu : u ≠ 0) : 0 < Complex.normSq (a.place hz u) := Complex.normSq_pos.2 fun h =>
    hu (Subtype.ext (a.eq_zero_of_place_eq_zero hz u.2 h))
  rcases lt_or_gt_of_ne (a.place_coeff hz hre).2 with h | h
  · have h0 : QuadraticMap.PosDef (-Q) := fun u hu => by
      have := mul_neg_of_neg_of_pos h (hn u hu)
      rw [neg_apply, hQ]
      linarith
    obtain ⟨h1, h2⟩ := sigPos_of_posDef (M := W) h0
    rw [sigPos_neg (M := W), hfin] at h1
    rw [sigNeg_neg (M := W)] at h2
    rw [h1, h2, sign_neg h]
    rfl
  · have h0 : QuadraticMap.PosDef Q := fun u hu => by
      have := mul_pos h (hn u hu)
      rw [hQ]
      linarith
    obtain ⟨h1, h2⟩ := sigPos_of_posDef (M := W) h0
    rw [h1, h2, hfin, sign_pos h]
    rfl

end HermitianLine

end Published2.AlgebraicConcordance
