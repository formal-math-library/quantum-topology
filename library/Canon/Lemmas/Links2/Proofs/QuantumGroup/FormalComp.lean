/-
The quantum group over formal power series of the proofs with arbitrary scalings is the official
quantum group of an invariant inner product.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.FormalPowers
import Canon.Lemmas.QuantumGroup.UhComp.Hopf
import Canon.Other.Proofs.Lemmas.Algebra.CompletedCongruence

/-!
# The quantum group of an invariant inner product

Let `B` be an invariant inner product on the simple roots of a Cartan datum, with values `B i j`.
The quantum group `Canon.FormalQuantumGroup` of the proofs with the scalings `d i = B i i / 2` is
the official `QuantumGroup.UhComp` of `B`. The isomorphism carries the comultiplication
`Canon.FormalQuantumGroup.comul` of the proofs, given on a free algebra, to the official coproduct.

## Main definitions

* `Published2.Links.FormalUh.compEquiv`: the isomorphism.
* `Published2.Links.FormalUh.tensorSquareEquiv`: the completed tensor square of an algebra
  isomorphic to the quantum group of the proofs.

## Main statements

* `Published2.Links.FormalUh.compEquiv_E`, `compEquiv_F`, `compEquiv_H`, `compEquiv_K`: the
  generators agree.
* `Published2.Links.FormalUh.comul_compEquiv_mk`: the comultiplications agree.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open QuantumGroup (CartanDatum UhB UhComp)
open QuantumGroup.UhB (Pre preE preF preH preCartan preSerre preScalar cartanArg cartanSeries)
open scoped TensorProduct

namespace Published2.Links.FormalUh

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k]

section Square

variable {a : I → I → ℤ} {d : I → kˣ} {U : Type*} [Ring U] [Algebra k⟦X⟧ U]
  (e : Canon.FormalQuantumGroup a d ≃ₐ[k⟦X⟧] U)

attribute [local instance] isAdicComplete_tensorPower

/-- An algebra isomorphic to the quantum group in a factor of the completed tensor square. -/
def squareLeg (i : Fin 2) : U →ₐ[k⟦X⟧] TensorPower a d 2 :=
  (tensorLeg a d i).comp e.symm.toAlgHom

/-- The value of `squareLeg` on the image of an element of the quantum group. -/
@[simp]
theorem squareLeg_apply (i : Fin 2) (x : Canon.FormalQuantumGroup a d) :
    squareLeg e i (e x) = tensorLeg a d i x := by
  change tensorLeg a d i (e.symm (e x)) = _
  rw [AlgEquiv.symm_apply_apply]

/-- The two inclusions of an algebra in its completed tensor square. -/
def inclusion (k U : Type*) [CommRing k] [Ring U] [Algebra k⟦X⟧ U] :
    Fin 2 → U →ₐ[k⟦X⟧] Hadic.completedTensor k U U :=
  ![Hadic.inl k U U, Hadic.inr k U U]

omit [Algebra ℚ k] in
/-- The two inclusions commute. -/
theorem commute_inclusion (i j : Fin 2) (hij : i ≠ j) (x y : U) :
    Commute (inclusion k U i x) (inclusion k U j y) := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact (Hadic.inl_mul_inr k x y).trans (Hadic.inr_mul_inl k x y).symm
  · exact (Hadic.inr_mul_inl k y x).trans (Hadic.inl_mul_inr k y x).symm
  · exact absurd rfl hij

/-- The map of the completed tensor square of an algebra isomorphic to the quantum group. -/
def tensorSquareHom : Hadic.completedTensor k U U →ₐ[k⟦X⟧] TensorPower a d 2 :=
  Hadic.completedTensorLift k (squareLeg e 0) (squareLeg e 1) fun _ _ =>
    commute_tensorLeg (by decide) _ _

/-- The value of `tensorSquareHom` on a pure tensor. -/
theorem tensorSquareHom_tmul (x y : U) :
    tensorSquareHom e (Hadic.tmul k x y) = squareLeg e 0 x * squareLeg e 1 y :=
  Hadic.completedTensorLift_tmul k _ _ _ x y

/-- The value of `tensorSquareHom` in a factor. -/
theorem tensorSquareHom_inclusion (i : Fin 2) (x : U) :
    tensorSquareHom e (inclusion k U i x) = squareLeg e i x := by
  fin_cases i
  · change tensorSquareHom e (Hadic.inl k _ _ x) = _
    rw [Hadic.inl_apply, tensorSquareHom_tmul, map_one, mul_one]
    rfl
  · change tensorSquareHom e (Hadic.inr k _ _ x) = _
    rw [Hadic.inr_apply, tensorSquareHom_tmul, map_one, one_mul]
    rfl

/-- The inverse of `tensorSquareHom`. -/
def tensorSquareInv : TensorPower a d 2 →ₐ[k⟦X⟧] Hadic.completedTensor k U U :=
  powerLift (fun i => (inclusion k U i).comp e.toAlgHom)
    fun i j hij x y => commute_inclusion (k := k) i j hij (e x) (e y)

/-- The value of `tensorSquareInv` in a leg. -/
theorem tensorSquareInv_tensorLeg (i : Fin 2) (x : Canon.FormalQuantumGroup a d) :
    tensorSquareInv e (tensorLeg a d i x) = inclusion k U i (e x) :=
  powerLift_tensorLeg _ _ i x

/-- The completed tensor square of an algebra isomorphic to the quantum group of the proofs is the
second completed tensor power of the proofs. -/
def tensorSquareEquiv : Hadic.completedTensor k U U ≃ₐ[k⟦X⟧] TensorPower a d 2 :=
  AlgEquiv.ofAlgHom (tensorSquareHom e) (tensorSquareInv e)
    (algHom_ext_tensorLeg fun i x => by
      rw [AlgHom.comp_apply, tensorSquareInv_tensorLeg, tensorSquareHom_inclusion,
        squareLeg_apply, AlgHom.id_apply])
    (Hadic.completedTensor_algHom_ext k
      (fun x => by
        obtain ⟨x, rfl⟩ := e.surjective x
        change tensorSquareInv e (tensorSquareHom e (inclusion k U 0 (e x))) =
          inclusion k U 0 (e x)
        rw [tensorSquareHom_inclusion, squareLeg_apply, tensorSquareInv_tensorLeg])
      fun x => by
        obtain ⟨x, rfl⟩ := e.surjective x
        change tensorSquareInv e (tensorSquareHom e (inclusion k U 1 (e x))) =
          inclusion k U 1 (e x)
        rw [tensorSquareHom_inclusion, squareLeg_apply, tensorSquareInv_tensorLeg])

/-- The value of `tensorSquareEquiv` on a pure tensor. -/
theorem tensorSquareEquiv_tmul (x y : Canon.FormalQuantumGroup a d) :
    tensorSquareEquiv e (Hadic.tmul k (e x) (e y)) = tensorLeg a d 0 x * tensorLeg a d 1 y := by
  rw [← squareLeg_apply e 0, ← squareLeg_apply e 1]
  exact tensorSquareHom_tmul e _ _

end Square

section Series

variable {C : CartanDatum I} {d : I → kˣ} {t : C.Component → k⟦X⟧}
  (ht : ∀ i, C.d i • t (C.component i) = PowerSeries.C (half d i))

include ht in
/-- The parameters `q_i` agree. -/
theorem q_component_pow_eq (i : I) : UhB.q k (t (C.component i)) ^ C.d i = q d i := by
  refine Units.ext ?_
  rw [QuantumGroup.UhB.q_pow_val, ht, exp_subst_X_mul_C]
  rfl

/-- The Cartan series of the two commutators agree. -/
theorem cartanSeries_C_half (d : I → kˣ) (i : I) :
    cartanSeries k (PowerSeries.C (half d i)) =
      kRatio (k := k) d i (Polynomial.X : Polynomial k) := by
  refine qDiff_mul_left_cancel d i ?_
  rw [qDiff_mul_kRatio]
  have h := QuantumGroup.UhB.map_C_mul_cartanSeries (PowerSeries.C (half d i))
  have e : -cartanArg k (PowerSeries.C (half d i)) = cartanArg k (PowerSeries.C (-half d i)) := by
    simp [cartanArg]
  rw [e, exp_subst_cartanArg_C, exp_subst_cartanArg_C, exp_subst_X_mul_C,
    ← mul_neg, ← map_neg, exp_subst_X_mul_C] at h
  rw [qDiff, kSeries, kSeries, smul_neg, ← neg_smul]
  exact h

/-- The commutator series of `E i` and `F i` agree. -/
theorem series_kRatio_eq (d : I → kˣ) (i : I) :
    series I k (kRatio (k := k) d i (freeH i)) =
      preCartan k i (cartanSeries k (PowerSeries.C (half d i))) := by
  have h := mapAlgHom_kRatio d (Polynomial.aeval (symbols I k (freeH (k := k) i))) i Polynomial.X
  rw [Polynomial.aeval_X] at h
  rw [series_apply, mapAlgHom_kRatio, cartanSeries_C_half]
  refine h.symm.trans ?_
  rw [symbols_freeH]
  rfl

include ht

/-- The quantum Serre elements agree. -/
theorem series_serre_eq (i j : I) (x : I → Free I k) :
    series I k (serre d C.toOther.a (fun l => PowerSeries.C (x l)) i j) =
      preSerre k (t (C.component i)) C i j (PowerSeries.C (symbols I k (x i)))
        (PowerSeries.C (symbols I k (x j))) := by
  have hq : ∀ n l : ℕ, Canon.qBinom (q d i) n l =
      QuantumGroup.qBinomial (UhB.q k (t (C.component i)) ^ C.d i) n l := fun n l => by
    rw [QuantumGroup.otherQBinom_eq, q_component_pow_eq ht]
  simp only [serre, preSerre, map_sum, map_mul, map_pow, map_neg, map_one, series_C,
    series_scalarSeries, hq, CartanDatum.serreExp, CartanDatum.toOther_a]

/-- The defining relations of the two algebras are the same. -/
theorem series_image_rel_component :
    series I k '' {r | Rel d C.toOther.a r} = UhComp.ofSeries.relators k C t := by
  classical
  ext r
  constructor
  · rintro ⟨r, hr, rfl⟩
    cases hr with
    | H_H i j =>
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, j, by simp [preH]⟩)))))
    | H_E i j =>
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, j, by
        simp [preH, preE, Int.cast_smul_eq_zsmul]⟩)))))
    | H_F i j =>
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, j, by
        simp [preH, preF, Int.cast_smul_eq_zsmul]⟩))))
    | E_F i j =>
      by_cases hij : i = j
      · subst hij
        refine Or.inl (Or.inl (Or.inl (Or.inr ⟨i, ?_⟩)))
        rw [if_pos rfl, map_sub, series_kRatio_eq, ht]
        simp [preE, preF]
      · refine Or.inl (Or.inl (Or.inr ⟨i, j, hij, ?_⟩))
        rw [if_neg hij, sub_zero]
        simp [preE, preF]
    | serre_E i j h =>
      refine Or.inl (Or.inr ⟨i, j, h, ?_⟩)
      rw [series_serre_eq ht]
      simp [preE]
    | serre_F i j h =>
      refine Or.inr ⟨i, j, h, ?_⟩
      rw [series_serre_eq ht]
      simp [preF]
  · rintro ((((((⟨i, j, rfl⟩ | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, rfl⟩) | ⟨i, j, hij, rfl⟩) |
      ⟨i, j, hij, rfl⟩) | ⟨i, j, hij, rfl⟩)
    · exact ⟨_, Rel.H_H i j, by simp [preH]⟩
    · exact ⟨_, Rel.H_E i j, by simp [preH, preE, Int.cast_smul_eq_zsmul]⟩
    · exact ⟨_, Rel.H_F i j, by simp [preH, preF, Int.cast_smul_eq_zsmul]⟩
    · refine ⟨_, Rel.E_F i i, ?_⟩
      rw [if_pos rfl, map_sub, series_kRatio_eq, ht]
      simp [preE, preF]
    · refine ⟨_, Rel.E_F i j, ?_⟩
      rw [if_neg hij, sub_zero]
      simp [preE, preF]
    · refine ⟨_, Rel.serre_E i j hij, ?_⟩
      rw [series_serre_eq ht]
      simp [preE]
    · refine ⟨_, Rel.serre_F i j hij, ?_⟩
      rw [series_serre_eq ht]
      simp [preF]

/-- The closed ideals of the relations of the two algebras are the same. -/
theorem series_mem_component_ideal_iff (u : PowerSeries (Free I k)) :
    series I k u ∈ UhComp.ofSeries.ideal k C t ↔ u ∈ definingIdeal C.toOther.a d := by
  rw [UhComp.ofSeries.ideal, definingIdeal, Canon.HAdic.closedSpan, TwoSidedIdeal.mem_iInf,
    TwoSidedIdeal.mem_iInf]
  refine forall_congr' fun N => ?_
  rw [← map_mem_span_image_iff (series I k), Set.image_union, Set.image_singleton,
    series_image_rel_component ht, map_pow, series_X, span_union_eq_sup]

/-- The quantum group of the proofs is the official algebra with a parameter for each component of
the Dynkin diagram. -/
def componentEquiv : Canon.FormalQuantumGroup C.toOther.a d ≃ₐ[k⟦X⟧] UhComp.ofSeries k C t :=
  AlgEquiv.ofRingEquiv
    (f := RingCon.congr (c := (definingIdeal C.toOther.a d).ringCon)
      (d := (UhComp.ofSeries.ideal k C t).ringCon) (series I k) (by
        ext x y
        rw [RingCon.comap_rel, TwoSidedIdeal.rel_iff, TwoSidedIdeal.rel_iff,
          ← series_mem_component_ideal_iff ht, map_sub]))
    fun r => by
      change UhComp.ofSeries.mk k C t (series I k (scalarSeries r)) =
        UhComp.ofSeries.mk k C t (preScalar k r)
      rw [series_scalarSeries]

/-- The value of the isomorphism on the class of a series. -/
theorem componentEquiv_mk (u : PowerSeries (Free I k)) :
    componentEquiv ht (Canon.FormalQuantumGroup.mk C.toOther.a d u) =
      UhComp.ofSeries.mk k C t (series I k u) :=
  rfl

end Series

section Form

variable {C : CartanDatum I} {d : I → kˣ}
  {B : {B : I → I → k // (∀ i j, B i j = B j i) ∧
    (∀ i j, 2 * B i j = B i i * C.cartan i j) ∧ ∀ i, IsUnit (B i i)}}
  (hB : ∀ i, B.1 i i = 2 * d i)

include hB in
/-- The constant of the form at a node is half the scaling. -/
theorem d_smul_formConstant (i : I) :
    C.d i • C.formConstant k B (C.component i) = PowerSeries.C (half d i) := by
  change C.d i • PowerSeries.C (B.1 i i * algebraMap ℚ k (1 / (4 * C.d i))) = _
  have h : (C.d i : k) * algebraMap ℚ k (1 / (4 * C.d i)) = algebraMap ℚ k (1 / 4) := by
    have h0 : (C.d i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
    rw [← map_natCast (algebraMap ℚ k), ← map_mul]
    congr 1
    field_simp
  rw [← map_nsmul, nsmul_eq_mul, mul_left_comm, h, hB, half, mul_right_comm, mul_comm (2 : k),
    ← map_ofNat (algebraMap ℚ k) 2, ← map_mul]
  norm_num

/-- The quantum group over formal power series of the proofs is the official quantum group of the
invariant inner product `B` whose values `B i i` are twice its scalings. -/
def compEquiv : Canon.FormalQuantumGroup C.toOther.a d ≃ₐ[k⟦X⟧] UhComp k C B :=
  componentEquiv (d_smul_formConstant hB)

/-- `E i` is `E i`. -/
@[simp]
theorem compEquiv_E (i : I) : compEquiv hB (E C.toOther.a d i) = UhComp.genE k C B i := by
  refine (componentEquiv_mk _ _).trans ?_
  rw [series_C, symbols_freeE]
  rfl

/-- `F i` is `F i`. -/
@[simp]
theorem compEquiv_F (i : I) : compEquiv hB (F C.toOther.a d i) = UhComp.genF k C B i := by
  refine (componentEquiv_mk _ _).trans ?_
  rw [series_C, symbols_freeF]
  rfl

/-- `H i` is `H i`. -/
@[simp]
theorem compEquiv_H (i : I) : compEquiv hB (H C.toOther.a d i) = UhComp.genH k C B i := by
  refine (componentEquiv_mk _ _).trans ?_
  rw [series_C, symbols_freeH]
  rfl

/-- The class of the exponential of `H i` is `K i`. -/
theorem compEquiv_K (i : I) :
    compEquiv hB (Canon.FormalQuantumGroup.mk C.toOther.a d (kSeries d i (freeH i))) =
      (UhComp.genK k C B i : UhComp k C B) := by
  have h : series I k (kSeries d i (freeH i)) =
      preCartan k i ((exp (Polynomial k)).subst
        (cartanArg k (C.d i • C.formConstant k B (C.component i)))) := by
    rw [d_smul_formConstant hB, exp_subst_cartanArg_C, series_apply, kSeries,
      mapAlgHom_expSeries_apply, map_smul]
    refine Eq.trans ?_ (mapAlgHom_expSeries_apply (Polynomial.aeval
      (FreeAlgebra.ι k (Sum.inr (Sum.inr i) : I ⊕ I ⊕ I))) (half d i • Polynomial.X)).symm
    simp
  refine (componentEquiv_mk _ _).trans ?_
  rw [h]
  rfl

/-- The class of the exponential of `-H i` is the inverse of `K i`. -/
theorem compEquiv_K_inv (i : I) :
    compEquiv hB (Canon.FormalQuantumGroup.mk C.toOther.a d (kSeries d i (-freeH i))) =
      (((UhComp.genK k C B i)⁻¹ : (UhComp k C B)ˣ) : UhComp k C B) := by
  rw [← mul_one (compEquiv hB _), ← Units.mul_inv (UhComp.genK k C B i), ← mul_assoc,
    ← compEquiv_K hB, ← map_mul, ← map_mul, kSeries, kSeries, smul_neg]
  have h := expSeries_mul_neg (k := k) (-(half d i • (freeH i : Free I k)))
  rw [neg_neg] at h
  rw [h, map_one, map_one, one_mul]

/-- The comultiplications agree: the official coproduct of the class of a series is the class of the
comultiplication of the proofs at this series, for every invariant inner product. -/
theorem comul_compEquiv_mk (u : PowerSeries (Free I k)) :
    tensorSquareEquiv (compEquiv hB) (UhComp.comul k C B
        (compEquiv hB (Canon.FormalQuantumGroup.mk C.toOther.a d u))) =
      tensorMk C.toOther.a d (Canon.HAdic.extend (Canon.FormalQuantumGroup.comul d) u) := by
  have := isAdicComplete_tensorPower (a := C.toOther.a) (d := d) (n := 2)
  have h1 : compEquiv hB 1 = 1 := map_one _
  refine congrFun (congrArg DFunLike.coe (Hadic.ringHom_ext_of_C (X : k⟦X⟧)
    ((tensorSquareEquiv (compEquiv hB)).toRingHom.comp ((UhComp.comul k C B).toRingHom.comp
      ((compEquiv hB).toRingHom.comp (Canon.FormalQuantumGroup.mk C.toOther.a d).toRingHom)))
    ((tensorMk C.toOther.a d).toRingHom.comp
      (Canon.HAdic.extend (Canon.FormalQuantumGroup.comul d)).toRingHom) ?_ ?_ fun x => ?_)) u
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mk_X]
    change tensorSquareEquiv (compEquiv hB)
      (UhComp.comul k C B (compEquiv hB ((X : k⟦X⟧) • 1))) = _
    rw [map_smul, map_one, map_smul, map_one, map_smul, map_one]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← mul_one (X : PowerSeries (Free I k)), Canon.HAdic.extend_X_mul, map_one, mul_one,
      tensorMk_X]
  · change tensorSquareEquiv (compEquiv hB) (UhComp.comul k C B
      (compEquiv hB (Canon.FormalQuantumGroup.mk C.toOther.a d (PowerSeries.C x)))) =
        tensorMk C.toOther.a d (Canon.HAdic.extend (Canon.FormalQuantumGroup.comul d)
          (PowerSeries.C x))
    rw [Canon.HAdic.extend_apply_C]
    induction x using FreeAlgebra.induction with
    | grade0 c =>
      rw [mk_C_algebraMap, AlgEquiv.commutes, AlgHom.commutes, AlgEquiv.commutes, AlgHom.commutes]
      change tensorMk C.toOther.a d (scalarSeries (PowerSeries.C c)) = _
      rw [scalarSeries, PowerSeries.map_C, PowerSeries.algebraMap_apply]
    | grade1 x =>
      rcases x with i | i | i
      · change tensorSquareEquiv (compEquiv hB)
          (UhComp.comul k C B (compEquiv hB (H C.toOther.a d i))) = _
        rw [compEquiv_H, show UhComp.comul k C B (UhComp.genH k C B i) =
            Hadic.tmul k (UhComp.genH k C B i) 1 + Hadic.tmul k 1 (UhComp.genH k C B i) from
          UhComp.ofSeries.comul_H k C _ i, map_add, ← compEquiv_H hB, ← h1, tensorSquareEquiv_tmul,
          tensorSquareEquiv_tmul, map_one, map_one, one_mul, mul_one, H, tensorLeg_mk,
          tensorLeg_mk]
        simp [Canon.FormalQuantumGroup.comul]
      · change tensorSquareEquiv (compEquiv hB)
          (UhComp.comul k C B (compEquiv hB (E C.toOther.a d i))) = _
        rw [compEquiv_E, show UhComp.comul k C B (UhComp.genE k C B i) =
            Hadic.tmul k (UhComp.genE k C B i) 1 +
              Hadic.tmul k (UhComp.genK k C B i : UhComp k C B) (UhComp.genE k C B i) from
          UhComp.ofSeries.comul_E k C _ i, map_add, ← compEquiv_E hB, ← compEquiv_K hB, ← h1,
          tensorSquareEquiv_tmul, tensorSquareEquiv_tmul, map_one, mul_one, E, tensorLeg_mk,
          tensorLeg_mk, tensorLeg_mk]
        simp [Canon.FormalQuantumGroup.comul]
      · change tensorSquareEquiv (compEquiv hB)
          (UhComp.comul k C B (compEquiv hB (F C.toOther.a d i))) = _
        rw [compEquiv_F, show UhComp.comul k C B (UhComp.genF k C B i) =
            Hadic.tmul k (UhComp.genF k C B i)
              (((UhComp.genK k C B i)⁻¹ : (UhComp k C B)ˣ) : UhComp k C B) +
              Hadic.tmul k 1 (UhComp.genF k C B i) from
          UhComp.ofSeries.comul_F k C _ i, map_add, ← compEquiv_F hB, ← compEquiv_K_inv hB, ← h1,
          tensorSquareEquiv_tmul, tensorSquareEquiv_tmul, map_one, one_mul, F, tensorLeg_mk,
          tensorLeg_mk, tensorLeg_mk]
        simp [Canon.FormalQuantumGroup.comul]
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]

end Form

end Published2.Links.FormalUh
