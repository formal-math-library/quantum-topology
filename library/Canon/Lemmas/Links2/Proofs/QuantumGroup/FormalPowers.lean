/-
The completed tensor powers of the quantum group over formal power series of the proofs.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.FormalEquiv
import Canon.Hadic.Core
import Canon.Lemmas.Hadic.PowerBasis
import Canon.Other.Proofs.Lemmas.Algebra.CompletedBaseChange
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Basic

/-!
# The completed tensor powers of the quantum group over formal power series

The completed tensor powers `Canon.FormalQuantumGroup.TensorPower` of the proofs, presented by
series over the tensor powers of a free algebra, are the official completed tensor powers
`Hadic.completedPower` and, for two factors, `Hadic.completedTensor` of the `h`-adic quantum group
`QuantumGroup.UhB` at `v = e^{h/2}`.

## Main definitions

* `Published2.Links.FormalUh.powerLift`: commuting maps out of the quantum group, one for each
  factor, extend to a completed tensor power.
* `Published2.Links.FormalUh.power`, `Published2.Links.FormalUh.square`: the isomorphisms.

## Main statements

* `Published2.Links.FormalUh.algHom_ext_tensorLeg`: maps out of a completed tensor power are known
  on the factors.
* `Published2.Links.FormalUh.power_tprod`, `Published2.Links.FormalUh.square_tmul`: the values on
  pure tensors.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open scoped TensorProduct

namespace Published2.Links.FormalUh

open QuantumGroup (CartanDatum UhB)
open QuantumGroup.UhB (halfParameter)

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ} {n : ℕ}

/-- The class of the variable. -/
theorem tensorMk_X : tensorMk a d (X : PowerSeries (⨂[k] _ : Fin n, Free I k)) =
    (X : k⟦X⟧) • (1 : TensorPower a d n) := by
  rw [Algebra.smul_def, mul_one]
  change _ = tensorMk a d (scalarSeries X)
  rw [scalarSeries, PowerSeries.map_X]

/-- The class of the variable. -/
theorem mk_X : Canon.FormalQuantumGroup.mk a d (X : PowerSeries (Free I k)) =
    (X : k⟦X⟧) • (1 : Canon.FormalQuantumGroup a d) := by
  rw [Algebra.smul_def, mul_one]
  change _ = Canon.FormalQuantumGroup.mk a d (scalarSeries X)
  rw [scalarSeries, PowerSeries.map_X]

/-- The completed tensor powers are separated and complete. -/
theorem isAdicComplete_tensorPower :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (TensorPower a d n) :=
  Hadic.isAdicComplete_of_surjective (X : k⟦X⟧)
    {x | ∃ (i : Fin n) (r : _), Rel d a r ∧ Canon.legSeries (k := k) i r = x}
    (tensorMk a d).toRingHom tensorMk_surjective tensorMk_X fun p => by
      change tensorMk a d p = 0 ↔ _
      rw [← map_zero (tensorMk a d), tensorMk_eq_tensorMk_iff, sub_zero,
        relationIdeal, Canon.HAdic.closedSpan]
      simp only [span_union_eq_sup]

/-- The quantum group over formal power series is separated and complete. -/
theorem isAdicComplete_formal :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (Canon.FormalQuantumGroup a d) :=
  Hadic.isAdicComplete_of_surjective (X : k⟦X⟧) {x | Rel d a x}
    (Canon.FormalQuantumGroup.mk a d).toRingHom
    (RingCon.mk'_surjective (c := (definingIdeal a d).ringCon)) mk_X fun p => by
      change Canon.FormalQuantumGroup.mk a d p = 0 ↔ _
      rw [← map_zero (Canon.FormalQuantumGroup.mk a d), mk_eq_mk_iff, sub_zero,
        Canon.HAdic.closedSpan]
      simp only [span_union_eq_sup]

section Lift

variable {B : Type*} [Ring B] [Algebra k⟦X⟧ B]

/-- The scalars of a `k⟦X⟧`-algebra. -/
@[reducible]
def constAlgebra (B : Type*) [Ring B] [Algebra k⟦X⟧ B] : Algebra k B :=
  ((algebraMap k⟦X⟧ B).comp PowerSeries.C).toAlgebra' fun _ x => Algebra.commutes _ x

variable (φ : Fin n → Canon.FormalQuantumGroup a d →ₐ[k⟦X⟧] B)
  (hφ : ∀ i j, i ≠ j → ∀ x y, Commute (φ i x) (φ j y))

/-- The class of a scalar. -/
theorem mk_C_algebraMap (c : k) :
    Canon.FormalQuantumGroup.mk a d (PowerSeries.C (algebraMap k (Free I k) c)) =
      algebraMap k⟦X⟧ (Canon.FormalQuantumGroup a d) (PowerSeries.C c) := by
  change _ = Canon.FormalQuantumGroup.mk a d (scalarSeries (PowerSeries.C c))
  rw [scalarSeries, PowerSeries.map_C]

/-- Commuting maps out of the quantum group, on the tensor power of the free algebra. -/
def powerConst : (⨂[k] _ : Fin n, Free I k) →+* B :=
  letI := constAlgebra (k := k) B
  (Canon.tensorPowerLift (k := k)
    (fun i => ({ toRingHom := (φ i).toRingHom.comp
                  ((Canon.FormalQuantumGroup.mk a d).toRingHom.comp PowerSeries.C)
                 commutes' := fun c => by
                  change φ i (Canon.FormalQuantumGroup.mk a d (PowerSeries.C (algebraMap k _ c))) =
                    algebraMap k⟦X⟧ B (PowerSeries.C c)
                  rw [mk_C_algebraMap, AlgHom.commutes] } : Free I k →ₐ[k] B))
    fun i j hij x y => hφ i j hij _ _).toRingHom

/-- A symbol in a leg. -/
theorem powerConst_single (i : Fin n) (x : Free I k) :
    powerConst φ hφ
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n => Free I k) i x) =
      φ i (Canon.FormalQuantumGroup.mk a d (PowerSeries.C x)) := by
  let := constAlgebra (k := k) B
  exact Canon.tensorPowerLift_single _ _ i x

/-- The scalars. -/
theorem powerConst_algebraMap (c : k) :
    powerConst φ hφ (algebraMap k _ c) = algebraMap k⟦X⟧ B (PowerSeries.C c) := by
  let := constAlgebra (k := k) B
  exact AlgHom.commutes (Canon.tensorPowerLift _ _) c

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

/-- Commuting maps out of the quantum group, on series over the tensor power of the free
algebra. -/
def powerEval : PowerSeries (⨂[k] _ : Fin n, Free I k) →+* B :=
  Hadic.seriesEval (X : k⟦X⟧) (powerConst φ hφ)

/-- The value on a series in a leg. -/
theorem powerEval_legSeries (i : Fin n) (u : PowerSeries (Free I k)) :
    powerEval φ hφ (Canon.legSeries (k := k) i u) = φ i (Canon.FormalQuantumGroup.mk a d u) := by
  refine congrFun (congrArg DFunLike.coe (Hadic.ringHom_ext_of_C (X : k⟦X⟧)
    ((powerEval φ hφ).comp (Canon.legSeries (k := k) i).toRingHom)
    ((φ i).toRingHom.comp (Canon.FormalQuantumGroup.mk a d).toRingHom) ?_ ?_ fun a => ?_)) u
  · simp [powerEval, Canon.legSeries, mapAlgHom_apply]
  · simp [mk_X]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, legSeries_C_apply,
      powerEval, Hadic.seriesEval_C]
    exact powerConst_single φ hφ i a

/-- The extension of commuting maps out of the quantum group to a completed tensor power. -/
def powerLift : TensorPower a d n →ₐ[k⟦X⟧] B where
  toRingHom := (relationIdeal d a n).ringCon.lift (powerEval φ hφ)
    fun x y h => by
      refine sub_eq_zero.1 ?_
      rw [← map_sub]
      refine Hadic.eq_zero_of_mem_iInf_span_sup (X : k⟦X⟧)
        {x | ∃ (i : Fin n) (r : _), Rel d a r ∧ Canon.legSeries (k := k) i r = x}
        _ (Hadic.seriesEval_X _ _) ?_ _ ?_
      · rintro _ ⟨i, r, hr, rfl⟩
        change powerEval φ hφ _ = 0
        rw [powerEval_legSeries]
        have : Canon.FormalQuantumGroup.mk a d r = 0 := by
          rw [← map_zero (Canon.FormalQuantumGroup.mk a d), mk_eq_mk_iff, sub_zero]
          exact Canon.HAdic.subset_closedSpan _ hr
        rw [this, map_zero]
      · have := (TwoSidedIdeal.rel_iff _ _ _).1 h
        simpa only [relationIdeal, Canon.HAdic.closedSpan, span_union_eq_sup] using this
  commutes' r := by
    change powerEval φ hφ (scalarSeries r) = _
    exact Hadic.seriesEval_map_algebraMap _ (powerConst_algebraMap φ hφ) r

/-- The value of the extension on a class. -/
theorem powerLift_tensorMk (u : PowerSeries (⨂[k] _ : Fin n, Free I k)) :
    powerLift φ hφ (tensorMk a d u) = powerEval φ hφ u :=
  rfl

/-- The extension in a leg is the given map. -/
@[simp]
theorem powerLift_tensorLeg (i : Fin n) (x : Canon.FormalQuantumGroup a d) :
    powerLift φ hφ (tensorLeg a d i x) = φ i x := by
  obtain ⟨u, rfl⟩ :=
    RingCon.mk'_surjective (c := (definingIdeal a d).ringCon) x
  change powerLift φ hφ (tensorLeg a d i (Canon.FormalQuantumGroup.mk a d u)) = _
  rw [tensorLeg_mk, powerLift_tensorMk, powerEval_legSeries]
  rfl

end Lift

section Ext

variable {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B]

/-- The class of a pure tensor of symbols is the product of the symbols in the legs. -/
theorem tensorMk_C_tprod (v : Fin n → Free I k) :
    tensorMk a d (PowerSeries.C (PiTensorProduct.tprod k v)) =
      (List.ofFn fun i => tensorLeg a d i
        (Canon.FormalQuantumGroup.mk a d (PowerSeries.C (v i)))).prod := by
  rw [Canon.tprod_eq_prod_single, map_list_prod, map_list_prod, List.map_ofFn,
    List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  rw [tensorLeg_mk]
  simp [Canon.legSeries, mapAlgHom_apply, -PiTensorProduct.singleAlgHom_apply]

/-- Algebra maps out of a completed tensor power agree if they agree in every leg. -/
theorem algHom_ext_tensorLeg {f g : TensorPower a d n →ₐ[k⟦X⟧] B}
    (h : ∀ i x, f (tensorLeg a d i x) = g (tensorLeg a d i x)) : f = g := by
  have key : f.toRingHom.comp (tensorMk a d).toRingHom =
      g.toRingHom.comp (tensorMk a d).toRingHom := by
    refine Hadic.ringHom_ext_of_C_of_isHausdorff (X : k⟦X⟧) _ _ (by simp [tensorMk_X])
      (by simp [tensorMk_X]) fun z => ?_
    induction z using PiTensorProduct.induction_on with
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul_tprod c v =>
      rw [show c • PiTensorProduct.tprod k v = algebraMap k _ c * PiTensorProduct.tprod k v by
        convert Algebra.smul_def (R := k) (A := ⨂[k] _ : Fin n, Free I k) c
          (PiTensorProduct.tprod k v)]
      simp only [map_mul]
      refine congrArg₂ (· * ·) ?_ ?_
      · have e : tensorMk a d
            (PowerSeries.C (algebraMap k (⨂[k] _ : Fin n, Free I k) c)) =
            algebraMap k⟦X⟧ _ (PowerSeries.C c) := by
          change _ = tensorMk a d (scalarSeries (PowerSeries.C c))
          rw [scalarSeries, PowerSeries.map_C]
        simp [e]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, tensorMk_C_tprod,
          map_list_prod, List.map_ofFn]
        refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
        simp only [Function.comp_apply, h]
  refine AlgHom.ext fun x => ?_
  obtain ⟨u, rfl⟩ := tensorMk_surjective (a := a) (d := d) x
  exact congrFun (congrArg DFunLike.coe key) u

end Ext

section Legs

variable {C : CartanDatum I} (hd : ∀ i, (d i : k) = C.d i)

/-- The `h`-adic quantum group in a leg of a completed tensor power. -/
def legHom (i : Fin n) : UhB k C (halfParameter k) →ₐ[k⟦X⟧] TensorPower C.toOther.a d n :=
  (tensorLeg C.toOther.a d i).comp (equiv hd).symm.toAlgHom

/-- An element of the quantum group over formal power series in a leg. -/
@[simp]
theorem legHom_equiv (i : Fin n) (x : Canon.FormalQuantumGroup C.toOther.a d) :
    legHom hd i (equiv hd x) = tensorLeg C.toOther.a d i x := by
  change tensorLeg C.toOther.a d i ((equiv hd).symm (equiv hd x)) = _
  rw [AlgEquiv.symm_apply_apply]

/-- Different legs commute. -/
theorem commute_tensorLeg {a : I → I → ℤ} {i j : Fin n} (hij : i ≠ j)
    (x y : Canon.FormalQuantumGroup a d) :
    Commute (tensorLeg a d i x) (tensorLeg a d j y) := by
  obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal a d).ringCon) x
  obtain ⟨v, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal a d).ringCon) y
  change Commute (tensorMk a d (Canon.legSeries (k := k) i u))
    (tensorMk a d (Canon.legSeries (k := k) j v))
  refine Commute.map ?_ (tensorMk a d)
  exact Canon.HAdic.commute_of_coeff fun a b => by
    simpa [Canon.legSeries, mapAlgHom_apply, -PiTensorProduct.singleAlgHom_apply] using
      Canon.commute_singleAlgHom (k := k) hij _ _

/-- Different legs commute. -/
theorem commute_legHom {i j : Fin n} (hij : i ≠ j) (x y : UhB k C (halfParameter k)) :
    Commute (legHom hd i x) (legHom hd j y) :=
  commute_tensorLeg hij _ _

end Legs

attribute [local instance] isAdicComplete_tensorPower

section Powers

variable {C : CartanDatum I} (hd : ∀ i, (d i : k) = C.d i)

variable (n) in
/-- The map of a completed tensor power of the `h`-adic quantum group to the completed tensor power
of the proofs. -/
def powerHom : Hadic.completedPower k (UhB k C (halfParameter k)) n →ₐ[k⟦X⟧]
    TensorPower C.toOther.a d n :=
  Hadic.completionLift k
    (Canon.tensorPowerLift (fun i => legHom hd i) fun _ _ hij => commute_legHom hd hij)

variable (k C n) in
/-- The `h`-adic quantum group in a factor of its completed tensor power. -/
def powerIncl (i : Fin n) : UhB k C (halfParameter k) →ₐ[k⟦X⟧]
    Hadic.completedPower k (UhB k C (halfParameter k)) n :=
  (Hadic.toCompletion k (⨂[k⟦X⟧] _ : Fin n, UhB k C (halfParameter k))).comp
    (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => UhB k C (halfParameter k)) i)

variable (k C n) in
/-- The factors of a completed tensor power commute. -/
theorem commute_powerIncl (i j : Fin n) (hij : i ≠ j) (x y : UhB k C (halfParameter k)) :
    Commute (powerIncl k n C i x) (powerIncl k n C j y) :=
  (Canon.commute_singleAlgHom (k := k⟦X⟧) hij x y).map (Hadic.toCompletion k _)

variable (n) in
/-- The map of a completed tensor power of the proofs to the completed tensor power of the `h`-adic
quantum group. -/
def powerInv : TensorPower C.toOther.a d n →ₐ[k⟦X⟧]
    Hadic.completedPower k (UhB k C (halfParameter k)) n :=
  powerLift (fun i => (powerIncl k n C i).comp (equiv hd).toAlgHom)
    fun i j hij _ _ => commute_powerIncl k n C i j hij _ _

/-- The value of `powerInv` in a leg. -/
theorem powerInv_tensorLeg (i : Fin n) (x : Canon.FormalQuantumGroup C.toOther.a d) :
    powerInv n hd (tensorLeg C.toOther.a d i x) = powerIncl k n C i (equiv hd x) :=
  powerLift_tensorLeg _ _ i x

/-- The value of `powerHom` in a factor. -/
theorem powerHom_powerIncl (i : Fin n) (x : UhB k C (halfParameter k)) :
    powerHom n hd (powerIncl k n C i x) = legHom hd i x := by
  rw [powerIncl, AlgHom.comp_apply, powerHom, Hadic.completionLift_toCompletion,
    Canon.tensorPowerLift_single]

variable (n) in
/-- The completed tensor powers of the `h`-adic quantum group are those of the proofs. -/
def power : Hadic.completedPower k (UhB k C (halfParameter k)) n ≃ₐ[k⟦X⟧]
    TensorPower C.toOther.a d n :=
  AlgEquiv.ofAlgHom (powerHom n hd) (powerInv n hd)
    (algHom_ext_tensorLeg fun i x => by
      rw [AlgHom.comp_apply, powerInv_tensorLeg, powerHom_powerIncl, legHom_equiv, AlgHom.id_apply])
    (Hadic.completion_algHom_ext k fun s => by
      refine DFunLike.congr_fun (f := ((powerInv n hd).comp (powerHom n hd)).comp
        (Hadic.toCompletion k _)) (g := (AlgHom.id k⟦X⟧ _).comp (Hadic.toCompletion k _))
        (PiTensorProduct.algHom_ext fun i => AlgHom.ext fun x => ?_) s
      change powerInv n hd (powerHom n hd (powerIncl k n C i x)) = powerIncl k n C i x
      obtain ⟨x, rfl⟩ := (equiv hd).surjective x
      rw [powerHom_powerIncl, legHom_equiv, powerInv_tensorLeg])

/-- The value of `power` on a pure tensor. -/
theorem power_tprod (x : Fin n → UhB k C (halfParameter k)) :
    power n hd (Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) =
      (List.ofFn fun i => legHom hd i (x i)).prod := by
  change powerHom n hd _ = _
  rw [powerHom, Hadic.completionLift_toCompletion]
  simp [Canon.tensorPowerLift]

end Powers

section Square

variable {C : CartanDatum I} (hd : ∀ i, (d i : k) = C.d i)

/-- The map of the completed tensor square of the `h`-adic quantum group to that of the proofs. -/
def squareHom :
    Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k)) →ₐ[k⟦X⟧]
      TensorPower C.toOther.a d 2 :=
  Hadic.completedTensorLift k (legHom hd 0) (legHom hd 1) (commute_legHom hd (by decide))

variable (k C) in
/-- The two inclusions in the completed tensor square. -/
def squareIncl : Fin 2 → UhB k C (halfParameter k) →ₐ[k⟦X⟧]
    Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k)) :=
  ![Hadic.inl k (UhB k C (halfParameter k)) (UhB k C (halfParameter k)),
    Hadic.inr k (UhB k C (halfParameter k)) (UhB k C (halfParameter k))]

variable (k C) in
/-- The two inclusions in the completed tensor square commute. -/
theorem commute_squareIncl (i j : Fin 2) (hij : i ≠ j) (x y : UhB k C (halfParameter k)) :
    Commute (squareIncl k C i x) (squareIncl k C j y) := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact (Hadic.inl_mul_inr k x y).trans (Hadic.inr_mul_inl k x y).symm
  · exact (Hadic.inr_mul_inl k y x).trans (Hadic.inl_mul_inr k y x).symm
  · exact absurd rfl hij

/-- The map of the completed tensor square of the proofs to that of the `h`-adic quantum group. -/
def squareInv : TensorPower C.toOther.a d 2 →ₐ[k⟦X⟧]
    Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k)) :=
  powerLift (fun i => (squareIncl k C i).comp (equiv hd).toAlgHom)
    fun i j hij _ _ => commute_squareIncl k C i j hij _ _

/-- The value of `squareInv` in a leg. -/
theorem squareInv_tensorLeg (i : Fin 2) (x : Canon.FormalQuantumGroup C.toOther.a d) :
    squareInv hd (tensorLeg C.toOther.a d i x) = squareIncl k C i (equiv hd x) :=
  powerLift_tensorLeg _ _ i x

/-- The value of `squareHom` on a pure tensor. -/
theorem squareHom_tmul (x y : UhB k C (halfParameter k)) :
    squareHom hd (Hadic.tmul k x y) = legHom hd 0 x * legHom hd 1 y :=
  Hadic.completedTensorLift_tmul k _ _ _ x y

/-- The value of `squareHom` in a factor. -/
theorem squareHom_squareIncl (i : Fin 2) (x : UhB k C (halfParameter k)) :
    squareHom hd (squareIncl k C i x) = legHom hd i x := by
  fin_cases i
  · change squareHom hd (Hadic.inl k _ _ x) = _
    rw [Hadic.inl_apply, squareHom_tmul, map_one, mul_one]
    rfl
  · change squareHom hd (Hadic.inr k _ _ x) = _
    rw [Hadic.inr_apply, squareHom_tmul, map_one, one_mul]
    rfl

/-- The completed tensor square of the `h`-adic quantum group is that of the proofs. -/
def square :
    Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k)) ≃ₐ[k⟦X⟧]
      TensorPower C.toOther.a d 2 :=
  AlgEquiv.ofAlgHom (squareHom hd) (squareInv hd)
    (algHom_ext_tensorLeg fun i x => by
      rw [AlgHom.comp_apply, squareInv_tensorLeg, squareHom_squareIncl, legHom_equiv,
        AlgHom.id_apply])
    (Hadic.completedTensor_algHom_ext k
      (fun x => by
        obtain ⟨x, rfl⟩ := (equiv hd).surjective x
        change squareInv hd (squareHom hd (squareIncl k C 0 (equiv hd x))) =
          squareIncl k C 0 (equiv hd x)
        rw [squareHom_squareIncl, legHom_equiv, squareInv_tensorLeg])
      fun x => by
        obtain ⟨x, rfl⟩ := (equiv hd).surjective x
        change squareInv hd (squareHom hd (squareIncl k C 1 (equiv hd x))) =
          squareIncl k C 1 (equiv hd x)
        rw [squareHom_squareIncl, legHom_equiv, squareInv_tensorLeg])

/-- The value of `square` on a pure tensor. -/
theorem square_tmul (x y : UhB k C (halfParameter k)) :
    square hd (Hadic.tmul k x y) = legHom hd 0 x * legHom hd 1 y :=
  squareHom_tmul hd x y

end Square

end Published2.Links.FormalUh
