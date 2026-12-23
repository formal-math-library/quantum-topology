/-
The Euler characteristics of an object are a combination of the graded dimensions of the triples.
-/
import Canon.Lemmas.FloerLinks.Webster.ClassFactorGram
import Canon.Lemmas.FloerLinks.Webster.ClassTensorGram
import Canon.Lemmas.FloerLinks.Webster.DerivedClass
import Canon.Lemmas.FloerLinks.Webster.Proofs.ClassSpan
import Canon.Lemmas.FloerLinks.Webster.Proofs.StandardVectorCriteria

/-!
# Euler characteristics as combinations of graded dimensions

For a Cartan datum of finite type the Euler form of `T^λ` is unimodular over the Laurent series:
on tensor products of canonical bases its determinant has expansion in `1 + q ℤ[[q]]`. As the
classes of the triples span up to invertible series, every additive function of the projective
classes that is semilinear for the shift is a combination of the columns of the Euler form at the
triples; in particular the Euler characteristics of an object of `𝒱^λ`.

## Main results

* `FloerLinks.Webster.exists_unimodular_family`
* `FloerLinks.Webster.exists_eulerSeries_eq_sum_gram`
-/

noncomputable section

universe u v

open scoped TensorProduct DirectSum RatFunc LaurentPolynomial
open CategoryTheory

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup QuantumGroup.IntegrableModule

/-- An additive map that is semilinear on the powers of the variable is semilinear. -/
theorem map_laurent_smul {M R : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M] [CommRing R]
    (f : M →+ R) (φ : ℤ[T;T⁻¹] →+* R)
    (h : ∀ a x, f ((LaurentPolynomial.T a : ℤ[T;T⁻¹]) • x) = φ (LaurentPolynomial.T a) * f x)
    (p : ℤ[T;T⁻¹]) (x : M) : f (p • x) = φ p * f x := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_mul]
  | C_mul_T n a =>
    have hC : LaurentPolynomial.C a = (a : ℤ[T;T⁻¹]) := map_intCast LaurentPolynomial.C a
    rw [hC, mul_smul, Int.cast_smul_eq_zsmul, map_zsmul, h, map_mul, map_intCast, zsmul_eq_mul,
      mul_assoc]

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {ls : Fin l → I → ℕ}

/-- **The Euler form is unimodular** over the Laurent series in finite type: some finite family
spans the classes and the determinant of the form on it is invertible. -/
theorem exists_unimodular_family (hC : C.IsFiniteType)
    {B : (⨁ ν, KTheory.GradedK0 (plainGrading C Q ls ν)) →+
      (⨁ ν, KTheory.GradedK0 (plainGrading C Q ls ν)) →+ LaurentSeries ℤ}
    (hB : TensorProductAlgebra.K0.IsEulerForm C.pairing (fun i => (C.d i : ℤ)) Q ls B) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
      (x : J → ⨁ ν, KTheory.GradedK0 (plainGrading C Q ls ν)),
      Submodule.span ℤ[T;T⁻¹] (Set.range x) = ⊤ ∧
        IsUnit (Matrix.of fun i j => B (x i) (x j)).det := by
  classical
  obtain ⟨W, lam, hlam, rfl⟩ := exists_weightLattice C ls
  obtain ⟨B', η, hB', hT, -, -, hform⟩ :=
    TensorProductAlgebra.exists_addEquiv_k0_piTensorIntegralForm_anyColours C W Q lam hlam
  obtain rfl : B = B' := TensorProductAlgebra.K0.IsEulerForm.eq _ _ _ _ hB hB'
  choose N e deg hspan hdeg hint horth using fun m =>
    exists_basis_orthonormal_at_zero C (labels W (lam m)) hC
  let b := Basis.piTensorProduct e
  have hL : Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range b) =
      piTensorIntegralForm W lam hlam :=
    span_range_piTensorBasis C (fun m => labels W (lam m)) e hspan
  have hb : ∀ J, b J ∈ piTensorIntegralForm W lam hlam := fun J =>
    hL.le (Submodule.subset_span (Set.mem_range_self J))
  let x : (∀ m, Fin (N m)) → _ := fun J => η.symm ⟨b J, hb J⟩
  have hηx : ∀ J, (η (x J) : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) = b J :=
    fun J => by rw [AddEquiv.apply_symm_apply]
  refine ⟨∀ m, Fin (N m), inferInstance, inferInstance, x, eq_top_iff.2 fun z _ => ?_, ?_⟩
  · set S := Submodule.span ℤ[T;T⁻¹] (Set.range x)
    set V := ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)
    have hsmul : ∀ a ∈ laurentSubalgebra ℤ ℚ, ∀ w ∈ S, ∃ y ∈ S, (η y : V) = a • (η w : V) := by
      intro a ha
      unfold laurentSubalgebra at ha
      induction ha using Algebra.adjoin_induction with
      | mem r hr =>
        intro w hw
        rcases hr with rfl | rfl
        · exact ⟨_, S.smul_mem _ hw, hT w⟩
        · refine ⟨_, S.smul_mem (LaurentPolynomial.T 1) hw, ?_⟩
          have h1 := hT ((LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • w)
          rw [smul_smul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
            one_smul] at h1
          show _ = ((genericParameter ℚ)⁻¹ : (RatFunc ℚ)ˣ).val • (η w : V)
          rw [h1, smul_smul, Units.val_inv_eq_inv_val]
          exact (congrArg (· • (η (LaurentPolynomial.T (1 : ℤ) • w) : V))
            (inv_mul_cancel₀ (RatFunc.X_ne_zero (K := ℚ)))).trans (one_smul _ _) |>.symm
      | algebraMap n =>
        intro w hw
        exact ⟨n • w, S.toAddSubgroup.zsmul_mem hw n, by
          rw [map_zsmul, AddSubgroupClass.coe_zsmul, eq_intCast, Int.cast_smul_eq_zsmul]⟩
      | add r r' _ _ hr hr' =>
        intro w hw
        obtain ⟨y, hy, h⟩ := hr w hw
        obtain ⟨y', hy', h'⟩ := hr' w hw
        exact ⟨y + y', add_mem hy hy', by rw [map_add, Submodule.coe_add, h, h', add_smul]⟩
      | mul r r' _ _ hr hr' =>
        intro w hw
        obtain ⟨y', hy', h'⟩ := hr' w hw
        obtain ⟨y, hy, h⟩ := hr y' hy'
        exact ⟨y, hy, by rw [h, h', smul_smul]⟩
    suffices key : ∀ w ∈ Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range b),
        ∃ y ∈ S, (η y : V) = w by
      obtain ⟨y, hy, h⟩ := key (η z : V) (hL.ge (η z).2)
      rwa [← η.injective (Subtype.ext h)]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨J, rfl⟩ := hw
      exact ⟨x J, Submodule.subset_span ⟨J, rfl⟩, hηx J⟩
    | zero => exact ⟨0, zero_mem _, by rw [map_zero]; rfl⟩
    | add u v _ _ hu hv =>
      obtain ⟨y, hy, rfl⟩ := hu
      obtain ⟨y', hy', rfl⟩ := hv
      exact ⟨y + y', add_mem hy hy', by rw [map_add]; rfl⟩
    | smul a u _ hu =>
      obtain ⟨y, hy, rfl⟩ := hu
      exact hsmul a a.2 y hy
  · have hent : ∀ J K, (B (x J) (x K)).map (Int.castRingHom ℚ) =
        algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
          (twistedGram C (fun m => labels W (lam m)) e J K) := by
      intro J K
      rw [hform, hηx, hηx]
      rfl
    obtain ⟨p, hp1, hp⟩ := (isOnePlusExpansion_iff _).1 (isOnePlusExpansion_det_gram C
      (fun m => labels W (lam m)) e deg hdeg hint horth)
    let f : LaurentSeries ℤ →+* LaurentSeries ℚ :=
      { toFun := fun g => g.map (Int.castRingHom ℚ)
        map_one' := HahnSeries.map_one (Int.castRingHom ℚ).toMonoidWithZeroHom
        map_mul' := fun g g' => HahnSeries.map_mul (Int.castRingHom ℚ : ℤ →ₙ+* ℚ)
        map_zero' := HahnSeries.map_zero (Int.castRingHom ℚ).toAddMonoidHom.toZeroHom
        map_add' := fun g g' => HahnSeries.map_add (Int.castRingHom ℚ).toAddMonoidHom }
    have hdet : (Matrix.of fun i j => B (x i) (x j)).det = HahnSeries.ofPowerSeries ℤ ℤ p := by
      have hinj : Function.Injective f := fun g g' h => HahnSeries.ext (funext fun t =>
        Int.cast_injective (α := ℚ) (congrArg (fun q : LaurentSeries ℚ => q.coeff t) h))
      refine hinj ?_
      rw [RingHom.map_det]
      have hmat : f.mapMatrix (Matrix.of fun i j => B (x i) (x j)) =
          (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).mapMatrix
            (twistedGram C (fun m => labels W (lam m)) e) := Matrix.ext hent
      rw [hmat, ← RingHom.map_det, hp]
      refine HahnSeries.ext (funext fun t => ?_)
      show _ = ((HahnSeries.ofPowerSeries ℤ ℤ p).coeff t : ℚ)
      rcases le_or_gt 0 t with h | h
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
        rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
          PowerSeries.coeff_map]
        rfl
      · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range,
          HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range, Int.cast_zero] <;>
        · rintro ⟨n, rfl⟩
          exact absurd h (not_lt.2 (Int.natCast_nonneg n))
    rw [hdet]
    exact (PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hp1]; exact isUnit_one)).map _

variable {D : ℕ} [NeZero D] {ν : Multiset I}

/-- The homomorphism by which the shifts act on graded dimensions. -/
abbrev degreeHom (D : ℕ) [NeZero D] : ℤ[T;T⁻¹] →+* QSeries :=
  (qSubst D).comp QSeries.ofPolynomial

/-- It sends `T a` to `q^(D a / D)`. -/
theorem degreeHom_T (a : ℤ) :
    degreeHom D (LaurentPolynomial.T a) = QSeries.single (-(D * a)) 1 := by
  rw [degreeHom, RingHom.comp_apply,
    show QSeries.ofPolynomial (LaurentPolynomial.T a) = HahnSeries.single (-a) 1 from
      algebraMap_T_eq_single a, qSubst_single, mul_neg]

variable {B : (⨁ ν, KTheory.GradedK0 (plainGrading C Q ls ν)) →+
  (⨁ ν, KTheory.GradedK0 (plainGrading C Q ls ν)) →+ LaurentSeries ℤ}
  (hB : TensorProductAlgebra.K0.IsEulerForm C.pairing (fun i => (C.d i : ℤ)) Q ls B)

include hB

omit [Fintype I] in
/-- In the units of `1 / D` the Euler form is semilinear in the first variable. -/
theorem qSubst_eulerForm_smul_left (p : ℤ[T;T⁻¹])
    (z w : ⨁ ν, KTheory.GradedK0 (plainGrading C Q ls ν)) :
    qSubst D (B (p • z) w) = degreeHom D p * qSubst D (B z w) :=
  map_laurent_smul ((qSubst D).toAddMonoidHom.comp (B.flip w)) _ (fun a z => by
    show qSubst D (B _ w) = _
    rw [hB.T_smul_left, map_mul, qSubst_single, degreeHom_T, mul_neg]
    rfl) p z

omit [Fintype I] in
/-- It is semilinear for the inverse variable in the second one. -/
theorem qSubst_eulerForm_smul_right (p : ℤ[T;T⁻¹])
    (z w : ⨁ ν, KTheory.GradedK0 (plainGrading C Q ls ν)) :
    qSubst D (B z (p • w)) = degreeHom D (LaurentPolynomial.invert p) * qSubst D (B z w) :=
  map_laurent_smul ((qSubst D).toAddMonoidHom.comp (B z))
    ((degreeHom D).comp LaurentPolynomial.invert.toRingEquiv.toRingHom) (fun a w => by
      show qSubst D (B z _) = degreeHom D (LaurentPolynomial.invert (LaurentPolynomial.T a)) *
        qSubst D (B z w)
      rw [hB.T_smul_right, map_mul, qSubst_single, LaurentPolynomial.invert_T, degreeHom_T,
        mul_neg, neg_neg]) p w

omit [Fintype I] in
/-- On the classes of triples it is `gram`. -/
theorem qSubst_eulerForm_projClass (s t : StendhalTriple ls ν) :
    qSubst D (B
      (DirectSum.of (fun ν => KTheory.GradedK0 (plainGrading C Q ls ν)) ν
        (TensorProductAlgebra.K0.projClass C.pairing (fun i => (C.d i : ℤ)) Q ls s))
      (DirectSum.of (fun ν => KTheory.GradedK0 (plainGrading C Q ls ν)) ν
        (TensorProductAlgebra.K0.projClass C.pairing (fun i => (C.d i : ℤ)) Q ls t))) =
      gram C Q D ls s t := by
  refine qSeries_ext fun j => ?_
  by_cases h : (D : ℤ) ∣ j
  · obtain ⟨n, rfl⟩ := h
    rw [coeff_qSubst_mul, coeff_gram_mul]
    exact (hB.coeff_projClass _ _ _ _ s t n).2
  · rw [coeff_qSubst_eq_zero D _ h, coeff_gram_eq_zero s t h]

omit [Fintype I] in
/-- Against the triples of one block every class is a combination of their classes. -/
theorem exists_qSubst_eulerForm_eq_sum (x : ⨁ ν, KTheory.GradedK0 (plainGrading C Q ls ν)) :
    ∃ a : StendhalTriple ls ν → QSeries, ∀ s,
      qSubst D (B (DirectSum.of (fun ν => KTheory.GradedK0 (plainGrading C Q ls ν)) ν
        (TensorProductAlgebra.K0.projClass C.pairing (fun i => (C.d i : ℤ)) Q ls s)) x) =
        ∑ t, a t * gram C Q D ls s t := by
  classical
  set cls := fun t : StendhalTriple ls ν =>
    TensorProductAlgebra.K0.projClass C.pairing (fun i => (C.d i : ℤ)) Q ls t
  set of := DirectSum.of (fun ν => KTheory.GradedK0 (plainGrading C Q ls ν)) ν
  obtain ⟨c, hc, hmem⟩ := exists_isUnit_smul_mem_span_projClass (x ν)
  have key : ∀ z ∈ Submodule.span ℤ[T;T⁻¹] (Set.range cls), ∃ a : StendhalTriple ls ν → QSeries,
      ∀ s, qSubst D (B (of (cls s)) (of z)) = ∑ t, a t * gram C Q D ls s t := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨u, rfl⟩ := hz
      refine ⟨Pi.single u 1, fun s => (qSubst_eulerForm_projClass hB s u).trans ?_⟩
      simp [Pi.single_apply]
    | zero => exact ⟨0, fun s => by simp⟩
    | add z w _ _ hz hw =>
      obtain ⟨a, ha⟩ := hz
      obtain ⟨a', ha'⟩ := hw
      exact ⟨a + a', fun s => by simp [ha, ha', add_mul, Finset.sum_add_distrib]⟩
    | smul p z _ hz =>
      obtain ⟨a, ha⟩ := hz
      refine ⟨fun t => degreeHom D (LaurentPolynomial.invert p) * a t, fun s => ?_⟩
      rw [DirectSum.of_smul, qSubst_eulerForm_smul_right hB, ha, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => (mul_assoc _ _ _).symm
  obtain ⟨a, ha⟩ := key _ hmem
  obtain ⟨u, hu⟩ : IsUnit (degreeHom D (LaurentPolynomial.invert c)) := hc.map (qSubst D)
  refine ⟨fun t => ↑u⁻¹ * a t, fun s => ?_⟩
  have horth : B (of (cls s)) x = B (of (cls s)) (of (x ν)) := by
    have h : B (of (cls s)) = (B (of (cls s))).comp (of.comp (DFinsupp.evalAddMonoidHom ν)) := by
      refine DirectSum.addHom_ext fun ν' z => ?_
      show B (of (cls s)) (DirectSum.of (fun ν => KTheory.GradedK0 (plainGrading C Q ls ν)) ν' z) =
        B (of (cls s))
          (of ((DirectSum.of (fun ν => KTheory.GradedK0 (plainGrading C Q ls ν)) ν' z) ν))
      by_cases h : ν = ν'
      · subst h
        rw [DirectSum.of_eq_same]
      · rw [hB.1 ν ν' _ z h, DirectSum.of_eq_of_ne _ _ _ h, map_zero, map_zero]
    exact DFunLike.congr_fun h x
  have h := ha s
  rw [DirectSum.of_smul, qSubst_eulerForm_smul_right hB, ← horth, ← hu] at h
  calc qSubst D (B (of (cls s)) x)
      = ↑u⁻¹ * ((u : QSeries) * qSubst D (B (of (cls s)) x)) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = _ := by
        rw [h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => (mul_assoc _ _ _).symm

omit hB

/-- **The existence of classes**: the Euler characteristics of an object are a combination of the
graded dimensions of the triples. -/
theorem exists_eulerSeries_eq_sum_gram (hC : C.IsFiniteType)
    (X : ScaledDerivedCategory C Q D ls ν) :
    ∃ a : StendhalTriple ls ν → QSeries,
      ∀ s, eulerSeries s X = ∑ t, a t * gram C Q D ls s t := by
  classical
  obtain ⟨K, rfl⟩ := (Localization.Construction.objEquiv (scaledQuasiIso C Q D ls ν)).surjective X
  obtain ⟨B, hB⟩ := TensorProductAlgebra.K0.exists_isEulerForm C.pairing (fun i => (C.d i : ℤ)) Q
    ls fun _ =>
      TensorProductAlgebra.finite_of_parameters (Fact.out : IsParameterPolynomials C Q) _ _
  obtain ⟨J, _, _, x, hspan, hdet⟩ := exists_unimodular_family hC hB
  let F : (⨁ ν, KTheory.GradedK0 (plainGrading C Q ls ν)) →+ QSeries :=
    (k0Euler K).comp (DFinsupp.evalAddMonoidHom ν)
  have hF : ∀ (p : ℤ[T;T⁻¹]) z, F (p • z) = degreeHom D p * F z :=
    map_laurent_smul F _ fun a z => by
      show k0Euler K (((LaurentPolynomial.T a : ℤ[T;T⁻¹]) • z) ν) = _
      rw [DFinsupp.smul_apply, k0Euler_T_smul, degreeHom_T]
      rfl
  let M : Matrix J J QSeries := Matrix.of fun i j => qSubst D (B (x i) (x j))
  have hM : IsUnit M.det := by
    have h : M = (qSubst D).mapMatrix (Matrix.of fun i j => B (x i) (x j)) := rfl
    rw [h, ← RingHom.map_det]
    exact hdet.map _
  let y := M⁻¹.mulVec fun j => F (x j)
  have hy : ∀ z, F z = ∑ j, y j * qSubst D (B z (x j)) := by
    intro z
    have hz : z ∈ Submodule.span ℤ[T;T⁻¹] (Set.range x) := hspan ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      have h : (M.mulVec y) i = F (x i) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    | zero => simp
    | add z w _ _ hz hw => simp [hz, hw, mul_add, Finset.sum_add_distrib]
    | smul p z _ hz =>
      rw [hF, hz, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [qSubst_eulerForm_smul_left hB, mul_left_comm]
  choose a ha using fun j => exists_qSubst_eulerForm_eq_sum (D := D) (ν := ν) hB (x j)
  refine ⟨fun t => ∑ j, y j * a j t, fun s => ?_⟩
  have h0 : eulerSeries s ((scaledQuasiIso C Q D ls ν).Q.obj K) =
      F (DirectSum.of (fun ν => KTheory.GradedK0 (plainGrading C Q ls ν)) ν
        (TensorProductAlgebra.K0.projClass C.pairing (fun i => (C.d i : ℤ)) Q ls s)) := by
    show _ = k0Euler K ((DirectSum.of (fun ν => KTheory.GradedK0 (plainGrading C Q ls ν)) ν
      (TensorProductAlgebra.K0.projClass C.pairing (fun i => (C.d i : ℤ)) Q ls s)) ν)
    rw [DirectSum.of_eq_same, k0Euler_projClass]
  refine h0.trans ((hy _).trans ?_)
  rw [Finset.sum_congr rfl fun j _ => by rw [ha j s, Finset.mul_sum]]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul, mul_assoc]

end FloerLinks.Webster
