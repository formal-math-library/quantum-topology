/-
What the standard vectors say about the idempotents of the tensor product algebra.
-/
import Canon.Bridge.Proofs.Stendhal.Decategorification
import Canon.Lemmas.FloerLinks.Webster.ClassIdeal
import Canon.Lemmas.KLR.TensorProductFinite
import Canon.Lemmas.KTheory.EulerForm
import Canon.Lemmas.QuantumGroup.TensorShapovalov
import Canon.Lemmas.RootSystem.FiniteType

/-!
# Standard vectors and idempotents

By Webster's Theorem 4.38 the graded dimension of `e(s) T e(t)` is the twisted Shapovalov form of
the standard vectors of `s` and `t`. So `e(s)` vanishes with its standard vector, and if the
standard vector of `t` is a multiple of that of `s ≠ 0` then `e(t)` lies in the ideal of `e(s)`.

## Main results

* `FloerLinks.Webster.coeff_twistedShapovalov_standardVector`: the graded dimensions.
* `FloerLinks.Webster.idem_eq_zero_of_standardVector_eq_zero`
* `FloerLinks.Webster.idem_mem_span_of_standardVector_eq_smul`
-/

noncomputable section

universe u v

open scoped TensorProduct DirectSum RatFunc
open CategoryTheory

namespace FloerLinks.Webster

open KLR KLR.TensorProductAlgebra QuantumGroup QuantumGroup.IntegrableModule KTheory
open GradedModuleCatB

variable {I : Type u} [Fintype I]

/-- Every list of families of natural numbers is the list of labels of dominant weights of some
weight lattice. -/
theorem exists_weightLattice (C : CartanDatum I) {l : ℕ} (n : Fin l → I → ℕ) :
    ∃ (W : WeightLattice C ((I → ℤ) × (I → ℤ))) (lam : Fin l → (I → ℤ) × (I → ℤ)),
      ∃ _ : ∀ m, W.IsDominant (lam m), (fun m i => (W.coroot i (lam m)).toNat) = n := by
  classical
  let h : I → (I → ℤ) × (I → ℤ) →+ ℤ := fun i => AddMonoidHom.mk'
    (fun x => x.1 i + C.toWeight x.2 i) fun x y => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, CartanDatum.toWeight_apply, add_mul,
        Finset.sum_add_distrib]
      ring
  let φ : (I → ℤ) × (I → ℤ) →+ (I → ℤ) × (I → ℤ) →+ ℚ := AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk'
      (fun y => ∑ i, (x.2 i : ℚ) * ((C.d i : ℚ) * (h i y : ℚ))) fun y y' => by
        simp only [map_add, Int.cast_add, mul_add, Finset.sum_add_distrib])
    fun x x' => by
      ext y
      simp [add_mul, Finset.sum_add_distrib]
  have hroot : ∀ i j, h i (0, Pi.single j 1) = C.cartan i j := fun i j => by
    simp [h, CartanDatum.toWeight_single, CartanDatum.simpleRoot]
  have hφ : ∀ i y, φ (0, Pi.single i 1) y = (C.d i : ℚ) * (h i y : ℚ) := fun i y => by
    simp [φ, Pi.single_apply]
  refine ⟨{ free := inferInstance
            root := fun j => (0, Pi.single j 1)
            fundamental := fun i => (Pi.single i 1, 0)
            coroot := h
            form := φ
            form_root_self := fun i => by
              rw [hφ, hroot, C.cartan_diag]
              push_cast
              ring
            coroot_eq := fun i lam => by
              have hd : (C.d i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (C.d_pos i).ne'
              rw [hφ, hφ, hroot, C.cartan_diag]
              push_cast
              field_simp
            coroot_root := hroot
            coroot_fundamental_self := fun i => by simp [h, CartanDatum.toWeight_apply]
            coroot_fundamental_of_ne := fun i j hj => by
              simp [h, CartanDatum.toWeight_apply, hj] },
    fun m => (fun i => (n m i : ℤ), 0), fun m i => ?_, ?_⟩
  · simp [h, CartanDatum.toWeight_apply]
  · funext m i
    simp [h, CartanDatum.toWeight_apply]

/-- The maps of degree `m` between the modules of two idempotents are the diagrams of degree
`m` between them. -/
theorem finrank_hom_single {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] (e : A) (he : e * e = e) (hdeg : e ∈ 𝒜 0)
    (e' : A) (he' : e' * e' = e') (hdeg' : e' ∈ 𝒜 0) (m : ℤ) :
    Module.finrank k ((IdemModule.Datum.single e he hdeg 0).module⟦m⟧ ⟶
        (IdemModule.Datum.single e' he' hdeg' 0).module) =
      Module.finrank k (IdemModule.corner 𝒜 e e' m) := by
  have h1 := ((IdemModule.homEquiv (IdemModule.Datum.single e he hdeg 0)
      (IdemModule.Datum.single e' he' hdeg' 0) m).trans
    (IdemModule.homSpaceSingle e he hdeg 0 e' he' hdeg' 0 m)).finrank_eq
  rw [add_zero, sub_zero] at h1
  exact h1

/-- A subspace of a finite-dimensional algebra is finite-dimensional. -/
theorem finite_submodule {k A : Type*} [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
    (p : Submodule k A) : Module.Finite k p :=
  inferInstance

/-- The coefficients of a Laurent polynomial read at the inverse variable. -/
theorem coeff_eval₂_inv (p : LaurentPolynomial ℤ) (m : ℤ) :
    ((LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ p : RatFunc ℚ) :
        LaurentSeries ℚ).coeff m = (p.coeff (-m) : ℚ) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, HahnSeries.coeff_add, hp, hq]
    simp
  | C_mul_T a c =>
    conv_rhs => rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
    rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, map_mul, inv_zpow',
      eq_intCast, map_intCast, Units.val_zpow_eq_zpow_val, Units.val_mk0, map_zpow₀,
      RatFunc.coe_X, ← RatFunc.single_zpow, ← zsmul_eq_mul, HahnSeries.coeff_smul,
      HahnSeries.coeff_single]
    rcases eq_or_ne (-m) a with h | h
    · subst h
      simp
    · simp [show m ≠ -a by omega, Ne.symm h]

/-- The value at `1` of a Laurent polynomial is the sum of its coefficients. -/
theorem eval₂_one_eq_sum (p : LaurentPolynomial ℤ) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 p = ∑ m ∈ p.coeff.support, p.coeff m := by
  show _ = p.coeff.sum fun _ c => c
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    exact (Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl).symm
  | C_mul_T a c =>
    rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
      ← LaurentPolynomial.single_eq_C_mul_T, one_zpow, Units.val_one, mul_one, RingHom.id_apply,
      AddMonoidAlgebra.coeff_single]
    exact (Finsupp.sum_single_index (h := fun (_ : ℤ) (c : ℤ) => c) rfl).symm

variable [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)]

/-- The twisted Shapovalov form on the tensor product with labels `n`. -/
def twistedShapovalov {l : ℕ} (n : Fin l → I → ℕ) (v w : ⨂[RatFunc ℚ] m, Carrier C (n m)) :
    RatFunc ℚ :=
  Carrier.piTensorShapovalov C n w (Carrier.quasiRBar C n v)

/-- The space of the diagrams of degree `m` from `t` to `s`, in the units of the pairing of the
Cartan datum. -/
abbrev hom {l : ℕ} (n : Fin l → I → ℕ) {ν : Multiset I} (s t : StendhalTriple n ν) (m : ℤ) :
    Submodule k (TensorProductAlgebra Q n ν) :=
  IdemModule.corner (grading C.pairing (fun i => (C.d i : ℤ)) Q n ν) (idem Q n s) (idem Q n t) m

variable {l : ℕ} {n : Fin l → I → ℕ} {ν : Multiset I}

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The idempotent of a triple has degree `0` in the units of the pairing. -/
theorem idem_mem_grading_unit (s : StendhalTriple n ν) :
    idem Q n s ∈ grading C.pairing (fun i => (C.d i : ℤ)) Q n ν 0 :=
  mk_mem_grading Q n _ _ (StendhalAlgebra.idem_mem_grading Q n _ _ s)

omit [Fintype I] [DecidableEq I] in
/-- The spaces of diagrams between two triples are finite-dimensional. -/
instance finite_hom (s t : StendhalTriple n ν) (m : ℤ) : Module.Finite k (hom C Q n s t m) := by
  have : Module.Finite k (TensorProductAlgebra Q n ν) :=
    TensorProductAlgebra.finite_of_parameters (Fact.out : IsParameterPolynomials C Q) _ _
  exact finite_submodule _

omit [Fintype I] [DecidableEq I] in
/-- A space of diagrams of dimension `0` contains nothing but `0`. -/
theorem eq_zero_of_finrank_hom_eq_zero {s t : StendhalTriple n ν} {m : ℤ}
    (h : Module.finrank k (hom C Q n s t m) = 0) {x : TensorProductAlgebra Q n ν}
    (hx : x ∈ hom C Q n s t m) : x = 0 := by
  have h' : Subsingleton (hom C Q n s t m) := Module.finrank_zero_iff.1 h
  exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : hom C Q n s t m) 0)

/-- The coefficients of a rational function whose expansion has integral coefficients. -/
theorem coeff_eq_of_map_eq {f : LaurentSeries ℤ} {r : RatFunc ℚ} (m : ℤ)
    (h : f.map (Int.castRingHom ℚ) = (r : LaurentSeries ℚ)) :
    (r : LaurentSeries ℚ).coeff m = (f.coeff m : ℚ) := by
  rw [← h, HahnSeries.map_coeff]
  rfl

/-- The part of Webster's Theorem 4.38 that is used here. -/
theorem exists_classVector :
    ∃ (η : KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q n ν) →+
        ⨂[RatFunc ℚ] m, Carrier C (n m)),
      Function.Injective η ∧
      (∀ (p : LaurentPolynomial ℤ) x, η (p • x) =
        LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ p • η x) ∧
      ∀ s t : StendhalTriple n ν,
        η (SplitK0.of (projModule C.pairing (fun i => (C.d i : ℤ)) Q n s)) =
          Carrier.standardVector C n s ∧
        ∀ m : ℤ, ((twistedShapovalov C n (Carrier.standardVector C n s)
          (Carrier.standardVector C n t) : RatFunc ℚ) : LaurentSeries ℚ).coeff m =
            (Module.finrank k (hom C Q n s t m) : ℚ) := by
  obtain ⟨W, lam, hlam, rfl⟩ := exists_weightLattice C n
  obtain ⟨B, η, hB, hT, hstd, -, hform⟩ :=
    exists_addEquiv_k0_piTensorIntegralForm_anyColours C W Q lam hlam
  have hT' : ∀ (a : ℤ) x, ((η ((LaurentPolynomial.T a : LaurentPolynomial ℤ) • x)) :
      ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ ^ a : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) • (η x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) := by
    intro a x
    induction a using Int.induction_on generalizing x with
    | zero => rw [zpow_zero, Units.val_one, one_smul, LaurentPolynomial.T_zero, one_smul]
    | succ a ih =>
      have h1 := hT ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • x)
      rw [smul_smul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
        one_smul] at h1
      rw [LaurentPolynomial.T_add, mul_smul, ih, h1, smul_smul, zpow_add_one, Units.val_mul,
        Units.val_inv_eq_inv_val, Units.val_mk0, mul_assoc, inv_mul_cancel₀ RatFunc.X_ne_zero,
        mul_one]
    | pred a ih =>
      rw [show (-(a : ℤ) - 1) = -(a : ℤ) + -1 by ring, LaurentPolynomial.T_add, mul_smul, ih, hT,
        smul_smul, show (-(a : ℤ) + -1) = -(a : ℤ) - 1 by ring, zpow_sub_one, Units.val_mul,
        inv_inv, Units.val_mk0]
  refine ⟨(piTensorIntegralForm W lam hlam).subtype.toAddMonoidHom.comp
    (η.toAddMonoidHom.comp (DirectSum.of (fun ν => KTheory.GradedK0
      (grading C.pairing (fun i => (C.d i : ℤ)) Q _ ν)) ν)),
    Subtype.coe_injective.comp (η.injective.comp (DirectSum.of_injective ν)), fun p x => ?_,
    fun s t => ⟨hstd ν s, fun m => ?_⟩⟩
  · show ((η (DirectSum.of _ ν (p • x))) : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) = _
    rw [DirectSum.of_smul]
    suffices key : ∀ (p : LaurentPolynomial ℤ) y, (η (p • y) :
        ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) =
        LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ p •
            (η y : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) from key p _
    clear p x
    intro p y
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [add_smul, map_add, Submodule.coe_add, hp, hq, map_add, add_smul]
    | C_mul_T a c =>
      rw [mul_smul, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, mul_smul,
        show (LaurentPolynomial.C c : LaurentPolynomial ℤ) = (c : _) from
          map_intCast LaurentPolynomial.C c, Int.cast_smul_eq_zsmul, map_zsmul,
        AddSubgroupClass.coe_zsmul, hT', eq_intCast, Int.cast_smul_eq_zsmul]
  · have hP := hB.2 ν (projModule C.pairing (fun i => (C.d i : ℤ)) Q _ s).obj
      (projModule C.pairing (fun i => (C.d i : ℤ)) Q _ t).obj
      (projModule C.pairing (fun i => (C.d i : ℤ)) Q _ s).property
      (projModule C.pairing (fun i => (C.d i : ℤ)) Q _ t).property m
    have hval := hform
      (DirectSum.of (fun ν => KTheory.GradedK0
        (grading C.pairing (fun i => (C.d i : ℤ)) Q _ ν)) ν
          (SplitK0.of (projModule C.pairing (fun i => (C.d i : ℤ)) Q _ s)))
      (DirectSum.of (fun ν => KTheory.GradedK0
        (grading C.pairing (fun i => (C.d i : ℤ)) Q _ ν)) ν
          (SplitK0.of (projModule C.pairing (fun i => (C.d i : ℤ)) Q _ t)))
    refine (congrArg (fun r : RatFunc ℚ => ((r : LaurentSeries ℚ)).coeff m) ?_).trans
      ((coeff_eq_of_map_eq m hval).trans ((congrArg Int.cast hP.2).trans ?_))
    · rw [hstd, hstd]
      exact (RootForm.piTensorShapovalovFlip_eq_flip C (fun m => labels W (lam m)) _ _).symm
    rw [Int.cast_natCast, Nat.cast_inj]
    exact finrank_hom_single _ (idem_mul_idem Q _ s) (idem_mem_grading_unit C Q s) _
      (idem_mul_idem Q _ t) (idem_mem_grading_unit C Q t) m

/-- The graded dimension of the diagrams between two triples is the twisted Shapovalov form of
their standard vectors. -/
theorem coeff_twistedShapovalov_standardVector (s t : StendhalTriple n ν) (m : ℤ) :
    ((twistedShapovalov C n (Carrier.standardVector C n s) (Carrier.standardVector C n t) :
      RatFunc ℚ) : LaurentSeries ℚ).coeff m = (Module.finrank k (hom C Q n s t m) : ℚ) := by
  obtain ⟨η, -, -, h⟩ := exists_classVector C Q (n := n) (ν := ν)
  exact (h s t).2 m

/-- An idempotent whose standard vector vanishes is zero. -/
theorem idem_eq_zero_of_standardVector_eq_zero (s : StendhalTriple n ν)
    (h : Carrier.standardVector C n s = 0) : idem Q n s = 0 := by
  have h0 := coeff_twistedShapovalov_standardVector C Q s s 0
  rw [twistedShapovalov, h, map_zero, LinearMap.zero_apply] at h0
  have h1 : Module.finrank k (hom C Q n s s 0) = 0 := by
    rw [map_zero, HahnSeries.coeff_zero] at h0
    exact_mod_cast h0.symm
  have h2 : idem Q n s ∈ hom C Q n s s 0 :=
    ⟨by rw [idem_mul_idem, idem_mul_idem], idem_mem_grading_unit C Q s⟩
  exact eq_zero_of_finrank_hom_eq_zero C Q h1 h2

/-- If the standard vector of `t` is a multiple of that of `s` and `e(s) ≠ 0`, then `e(t)` lies
in the ideal of `e(s)`. -/
theorem idem_mem_span_of_standardVector_eq_smul (s t : StendhalTriple n ν)
    (hs : idem Q n s ≠ 0) {r : RatFunc ℚ}
    (h : Carrier.standardVector C n t = r • Carrier.standardVector C n s) :
    idem Q n t ∈ TwoSidedIdeal.span {idem Q n s} := by
  have : Module.Finite k (TensorProductAlgebra Q n ν) :=
    finite_of_parameters (Fact.out : IsParameterPolynomials C Q) _ _
  obtain ⟨η, hinj, hsmul, hη⟩ := exists_classVector C Q (n := n) (ν := ν)
  -- the graded dimension of `e(u) T e(s)`, with the variable inverted
  let g : StendhalTriple n ν → LaurentPolynomial ℤ := fun u =>
    AddMonoidAlgebra.ofCoeff (Finsupp.onFinset
      (((IdemModule.finite_setOf_grading_ne_bot
        (𝒜 := grading C.pairing (fun i => (C.d i : ℤ)) Q n ν)).image Neg.neg).toFinset)
      (fun m => (Module.finrank k (hom C Q n u s (-m)) : ℤ)) fun m hm => by
        rw [Set.Finite.mem_toFinset]
        refine ⟨-m, fun hbot => hm ?_, neg_neg m⟩
        have hsub : hom C Q n u s (-m) = ⊥ := eq_bot_iff.2 fun x hx => hbot.le hx.2
        rw [hsub, finrank_bot, Nat.cast_zero])
  set v := Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero
  have hval : ∀ u, LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) v⁻¹ (g u) =
      twistedShapovalov C n (Carrier.standardVector C n u) (Carrier.standardVector C n s) := by
    intro u
    refine (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective ?_
    ext m
    rw [show (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
      (twistedShapovalov C n (Carrier.standardVector C n u) (Carrier.standardVector C n s))).coeff
        m = (Module.finrank k (hom C Q n u s m) : ℚ) from (hη u s).2 m]
    rw [coeff_eval₂_inv]
    show ((Module.finrank k (hom C Q n u s (- -m)) : ℤ) : ℚ) = _
    rw [neg_neg, Int.cast_natCast]
  have hrel : twistedShapovalov C n (Carrier.standardVector C n t) (Carrier.standardVector C n s) =
      r * twistedShapovalov C n (Carrier.standardVector C n s) (Carrier.standardVector C n s) := by
    rw [twistedShapovalov, twistedShapovalov, h, map_smul, map_smul, smul_eq_mul]
  refine mem_span_of_class_eq (𝒜 := grading C.pairing (fun i => (C.d i : ℤ)) Q n ν)
    (idem_mul_idem Q n s) (idem_mem_grading_unit C Q s) (idem_mul_idem Q n t)
    (idem_mem_grading_unit C Q t) (a := g s) (b := g t) ?_ (hinj ?_)
  · rw [eval₂_one_eq_sum]
    refine (Finset.sum_pos' (fun m _ => Int.natCast_nonneg _) ⟨0, ?_, ?_⟩).ne'
    · refine Finsupp.mem_support_iff.2 fun h0 => hs ?_
      have h1 : Module.finrank k (hom C Q n s s (-0)) = 0 := Int.natCast_eq_zero.1 h0
      have h2 : idem Q n s ∈ hom C Q n s s (-0) := by
        rw [neg_zero]
        exact ⟨by rw [idem_mul_idem, idem_mul_idem], idem_mem_grading_unit C Q s⟩
      exact eq_zero_of_finrank_hom_eq_zero C Q h1 h2
    · show (0 : ℤ) < (Module.finrank k (hom C Q n s s (-0)) : ℤ)
      rw [neg_zero]
      have h2 : idem Q n s ∈ hom C Q n s s 0 :=
        ⟨by rw [idem_mul_idem, idem_mul_idem], idem_mem_grading_unit C Q s⟩
      have : Nontrivial (hom C Q n s s 0) :=
        ⟨⟨_, h2⟩, 0, fun e => hs (congrArg Subtype.val e)⟩
      exact_mod_cast Module.finrank_pos
  · rw [hsmul, hsmul, hval, hval, hrel]
    erw [(hη t t).1, (hη s s).1]
    rw [h, smul_smul, mul_comm]

end FloerLinks.Webster
