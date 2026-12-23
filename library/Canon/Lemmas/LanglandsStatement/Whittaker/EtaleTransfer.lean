import Canon.Lemmas.LanglandsStatement.Whittaker.ShriekTransfer
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.IsTensorProduct

/-!
# Transfer modules along an étale change of coordinates

Let `A → A'` carry coordinates to coordinates, as an étale map does, and let `B' = A' ⊗_A B`. An
operator `A → B` has one extension `A' → B'`, and these extensions followed by multiplications by
functions on `A'` make the transfer module of `A' → B'` the base change to `A'` of that of `A → B`
for the action of `A` before the operators.

## Main results

* `DerivedGeometry.CoordinateSystem.pushOperator`: the extension, with its characterisation.
* `DerivedGeometry.CoordinateSystem.bijective_pushTensor`: the base change.
-/

noncomputable section

open MvPolynomial MulOpposite TensorProduct

universe u

namespace DerivedGeometry

variable {k A B : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B]

/-- An operator preceded by the multiplication by a function. -/
abbrev mulBefore (a : A) (t : transferOperators k A B) : transferOperators k A B :=
  op (mulOperator (k := k) a) • t

theorem mulBefore_apply (a : A) (t : transferOperators k A B) (x : A) :
    (mulBefore a t).1 x = t.1 (a * x) :=
  rfl

namespace CoordinateSystem

variable [CharZero k] {A' B' : Type u} [CommRing A'] [Algebra k A'] [Algebra A A']
  [IsScalarTower k A A'] [CommRing B'] [Algebra k B'] [Algebra A B'] [IsScalarTower k A B']
  [Algebra A' B'] [IsScalarTower k A' B'] [IsScalarTower A A' B'] [Algebra B B']
  [IsScalarTower k B B'] [IsScalarTower A B B'] {n : ℕ} (c : CoordinateSystem k A (Fin n))
  (c' : CoordinateSystem k A' (Fin n)) (hc : ∀ i, c'.coord i = algebraMap A A' (c.coord i))

include hc

omit [CharZero k] in
/-- The derivations of the coordinates agree. -/
theorem deriv_algebraMap_of_coord (i : Fin n) (a : A) :
    c'.deriv i (algebraMap A A' a) = algebraMap A A' (c.deriv i a) := by
  classical
  let d : Derivation k A A' := (c'.deriv i).compAlgebraMap A
  let e : Derivation k A A' := (Algebra.linearMap A A').compDer (c.deriv i)
  have h : d = e := c.derivation_ext fun j => by
    change c'.deriv i (algebraMap A A' (c.coord j)) = algebraMap A A' (c.deriv i (c.coord j))
    simp [← hc, apply_ite (algebraMap A A')]
  exact Derivation.congr_fun h a

omit [CharZero k] in
theorem derivMonomial_algebraMap_of_coord (m : Fin n →₀ ℕ) (a : A) :
    c'.derivMonomial m (algebraMap A A' a) = algebraMap A A' (c.derivMonomial m a) := by
  induction hd : m.degree generalizing m a with
  | zero =>
    obtain rfl : m = 0 := (Finsupp.degree_eq_zero_iff m).1 hd
    simp
  | succ d ih =>
    obtain ⟨l, i, rfl⟩ :=
      DifferentialFrame.exists_eq_add_single (show m ≠ 0 by rintro rfl; simp at hd)
    rw [map_add, Finsupp.degree_single] at hd
    simp only [derivMonomial_add, derivMonomial_single, Module.End.mul_apply, Derivation.coeFn_coe,
      c.deriv_algebraMap_of_coord c' hc]
    exact ih l _ (by omega)

omit [CharZero k] in
/-- Restricted to `A`, an operator of `A'` has the same coefficients. -/
theorem transferOperator_algebraMap_of_coord (p : MvPolynomial (Fin n) B') (a : A) :
    c'.transferOperator B' p (algebraMap A A' a) = c.transferOperator B' p a := by
  induction p using MvPolynomial.induction_on' with
  | monomial m b =>
    simp [transferOperator_monomial, c.derivMonomial_algebraMap_of_coord c' hc,
      ← IsScalarTower.algebraMap_apply A A' B']
  | add p q hp hq => simp [hp, hq]

/-- An operator on `A'` is determined by its values on `A`. -/
theorem transferOperators_ext {t t' : transferOperators k A' B'}
    (h : ∀ a, t.1 (algebraMap A A' a) = t'.1 (algebraMap A A' a)) : t = t' := by
  obtain ⟨p, rfl⟩ := (c'.transferEquiv B').surjective t
  obtain ⟨q, rfl⟩ := (c'.transferEquiv B').surjective t'
  refine congrArg _ (c.transferOperator_injective B' (LinearMap.ext fun a => ?_))
  rw [← c.transferOperator_algebraMap_of_coord c' hc,
    ← c.transferOperator_algebraMap_of_coord c' hc]
  exact h a

omit hc in
/-- The extension of an operator along an étale map, in coordinates. -/
def pushOperator (c : CoordinateSystem k A (Fin n)) (c' : CoordinateSystem k A' (Fin n)) :
    transferOperators k A B →+ transferOperators k A' B' :=
  ((c'.transferEquiv B').toAddEquiv.toAddMonoidHom.comp
    (MvPolynomial.map (algebraMap B B')).toAddMonoidHom).comp
      (c.transferEquiv B).symm.toAddEquiv.toAddMonoidHom

/-- The extension extends. -/
theorem pushOperator_algebraMap (t : transferOperators k A B) (a : A) :
    (pushOperator (B' := B') c c' t).1 (algebraMap A A' a) = algebraMap B B' (t.1 a) := by
  obtain ⟨p, rfl⟩ := (c.transferEquiv B).surjective t
  show c'.transferOperator B'
    (MvPolynomial.map (algebraMap B B') ((c.transferEquiv B).symm (c.transferEquiv B p))) _ = _
  rw [LinearEquiv.symm_apply_apply, c.transferOperator_algebraMap_of_coord c' hc,
    ← c.comp_transferOperator B B']
  rfl

theorem pushOperator_mulBefore (a : A) (t : transferOperators k A B) :
    pushOperator (B' := B') c c' (mulBefore a t) =
      mulBefore (algebraMap A A' a) (pushOperator c c' t) :=
  c.transferOperators_ext c' hc fun x => by
    rw [c.pushOperator_algebraMap c' hc, mulBefore_apply, mulBefore_apply, ← map_mul,
      c.pushOperator_algebraMap c' hc]

theorem pushOperator_smul (b : B) (t : transferOperators k A B) :
    pushOperator (B' := B') c c' (b • t) = algebraMap B B' b • pushOperator c c' t :=
  c.transferOperators_ext c' hc fun x => by
    rw [c.pushOperator_algebraMap c' hc]
    show algebraMap B B' (b * t.1 x) = algebraMap B B' b * (pushOperator c c' t).1 _
    rw [c.pushOperator_algebraMap c' hc, map_mul]

theorem pushOperator_unit :
    pushOperator c c' (transferUnit k A B) = transferUnit k A' B' :=
  c.transferOperators_ext c' hc fun x => by
    rw [c.pushOperator_algebraMap c' hc]
    show algebraMap B B' (algebraMap A B x) = algebraMap A' B' (algebraMap A A' x)
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

theorem pushOperator_monomial (m : Fin n →₀ ℕ) :
    pushOperator c c' (c.transferEquiv B (monomial m 1)) =
      c'.transferEquiv B' (monomial m 1) :=
  c.transferOperators_ext c' hc fun x => by
    rw [c.pushOperator_algebraMap c' hc]
    show algebraMap B B' (c.transferOperator B (monomial m 1) x) =
      c'.transferOperator B' (monomial m 1) (algebraMap A A' x)
    rw [c.transferOperator_algebraMap_of_coord c' hc]
    simp [transferOperator_monomial, ← IsScalarTower.algebraMap_apply A B B']

variable [Module.Flat A A'] [Algebra.IsPushout A A' B B'] {N : Type*} [AddCommGroup N]
  [Module A N] (τ : N ≃+ transferOperators k A B) (hτ : ∀ a x, τ (a • x) = mulBefore a (τ x))

/-- The map `a ⊗ t ↦ t'∘a` for the extensions `t'`. -/
def pushTensor : A' ⊗[A] N →+ transferOperators k A' B' :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk'
      (fun a' => ((DistribSMul.toAddMonoidHom (transferOperators k A' B')
        (op (mulOperator (k := k) a'))).comp (pushOperator c c')).comp τ.toAddMonoidHom)
      fun a b => AddMonoidHom.ext fun x => by
        show op (mulOperator (k := k) (a + b)) • pushOperator c c' (τ x) = _
        rw [map_add, op_add, add_smul]
        rfl)
    fun a a' x => by
      show mulBefore (a • a') (pushOperator c c' (τ x)) =
        mulBefore a' (pushOperator c c' (τ (a • x)))
      rw [hτ, c.pushOperator_mulBefore c' hc, mulBefore, mulBefore, mulBefore, smul_smul,
        ← op_mul, ← map_mul, Algebra.smul_def]

omit [Module.Flat A A'] [Algebra.IsPushout A A' B B'] in
theorem pushTensor_tmul (a : A') (x : N) :
    pushTensor (B' := B') c c' hc τ hτ (a ⊗ₜ x) = mulBefore a (pushOperator c c' (τ x)) :=
  rfl

include hτ in
/-- The base change map to the transfer module is injective: filter by the order. -/
theorem injective_pushTensor :
    Function.Injective (pushTensor (B' := B') c c' hc τ hτ) := by
  classical
  let Θ := pushTensor (B' := B') c c' hc τ hτ
  have hadd : ∀ (a : A) (t t' : transferOperators k A B),
      mulBefore a (t + t') = mulBefore a t + mulBefore a t' := fun a => smul_add _
  let ι₀ : B →ₗ[A] N :=
    { toFun := fun b => τ.symm (b • transferUnit k A B)
      map_add' := fun b b' => by rw [add_smul, map_add]
      map_smul' := fun a b => τ.injective <| by
        rw [RingHom.id_apply, hτ, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
        refine Subtype.ext (LinearMap.ext fun x => ?_)
        show (a • b) * algebraMap A B x = b * algebraMap A B (a * x)
        rw [map_mul, Algebra.smul_def]
        ring }
  let δ : Fin n → N →ₗ[A] N := fun i =>
    { toFun := fun x => τ.symm (mulBefore (c.coord i) (τ x) - c.coord i • τ x)
      map_add' := fun x y => by
        rw [map_add, hadd, smul_add, ← map_add]
        congr 1
        abel
      map_smul' := fun a x => τ.injective <| by
        simp only [RingHom.id_apply, hτ, AddEquiv.apply_symm_apply]
        refine Subtype.ext (LinearMap.ext fun y => ?_)
        show (τ x).1 (a * (c.coord i * y)) - c.coord i • (τ x).1 (a * y) =
          (τ x).1 (c.coord i * (a * y)) - c.coord i • (τ x).1 (a * y)
        rw [mul_left_comm] }
  have hδ : ∀ i z (y : A'), (Θ ((δ i).lTensor A' z)).1 y =
      (Θ z).1 (c'.coord i * y) - c'.coord i • (Θ z).1 y := fun i z => by
    induction z using TensorProduct.induction_on with
    | zero => simp [Θ]
    | add p q hp hq =>
      intro y
      simp only [Θ, map_add, AddMemClass.coe_add, LinearMap.add_apply, smul_add] at hp hq ⊢
      rw [hp, hq]
      abel
    | tmul a x =>
      intro y
      have hext : pushOperator (B' := B') c c' (τ (δ i x)) =
          mulBefore (c'.coord i) (pushOperator c c' (τ x)) -
            c'.coord i • pushOperator c c' (τ x) := by
        refine c.transferOperators_ext c' hc fun z => ?_
        rw [show τ (δ i x) = mulBefore (c.coord i) (τ x) - c.coord i • τ x from
          τ.apply_symm_apply _, c.pushOperator_algebraMap c' hc, AddSubgroupClass.coe_sub,
          AddSubgroupClass.coe_sub, LinearMap.sub_apply, LinearMap.sub_apply, mulBefore_apply,
          mulBefore_apply, SetLike.val_smul_of_tower, SetLike.val_smul_of_tower,
          LinearMap.smul_apply, LinearMap.smul_apply, hc, ← map_mul,
          c.pushOperator_algebraMap c' hc, c.pushOperator_algebraMap c' hc]
        show algebraMap B B' ((τ x).1 (c.coord i * z) - c.coord i • (τ x).1 z) = _
        simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply A B B',
          ← IsScalarTower.algebraMap_apply A A' B']
      show (mulBefore a (pushOperator c c' (τ (δ i x)))).1 y =
        (mulBefore a (pushOperator c c' (τ x))).1 (c'.coord i * y) -
          c'.coord i • (mulBefore a (pushOperator c c' (τ x))).1 y
      rw [mulBefore_apply, mulBefore_apply, mulBefore_apply, hext, mul_left_comm a]
      rfl
  have hw : ∀ w : A' ⊗[A] B, Θ (ι₀.lTensor A' w) =
      Algebra.IsPushout.equiv A A' B B' w • transferUnit k A' B' := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp [Θ]
    | tmul a b =>
      rw [LinearMap.lTensor_tmul, pushTensor_tmul]
      show mulBefore a (pushOperator c c' (τ (τ.symm (b • transferUnit k A B)))) = _
      rw [AddEquiv.apply_symm_apply, c.pushOperator_smul c' hc, c.pushOperator_unit c' hc,
        Algebra.IsPushout.equiv_tmul]
      refine Subtype.ext (LinearMap.ext fun x => ?_)
      show algebraMap B B' b * algebraMap A' B' (a * x) = _ * algebraMap A' B' x
      rw [map_mul]
      ring
    | add p q hp hq => simp only [Θ, map_add, add_smul] at hp hq ⊢; rw [hp, hq]
  let L : ℕ → Submodule A N := fun m =>
    { carrier := {x | IsDifferentialOperatorLE A m (τ x).1}
      zero_mem' := by
        show IsDifferentialOperatorLE A m (τ 0).1
        rw [map_zero]
        exact .zero m
      add_mem' := fun {x y} hx hy => by
        show IsDifferentialOperatorLE A m (τ (x + y)).1
        rw [map_add]
        exact IsDifferentialOperatorLE.add hx hy
      smul_mem' := fun a x hx => by
        show IsDifferentialOperatorLE A m (τ (a • x)).1
        rw [hτ]
        exact IsDifferentialOperatorLE.comp (m := m) (n := 0) hx
          (IsDifferentialOperatorLE.lsmul a) }
  have hker : Function.Exact ι₀ (LinearMap.pi δ) := fun x => by
    constructor
    · intro hx
      obtain ⟨l, hl⟩ := (τ x).2
      refine ⟨(τ x).1 1, τ.injective ?_⟩
      show τ (τ.symm _) = _
      rw [AddEquiv.apply_symm_apply]
      refine Subtype.ext (LinearMap.ext fun a => ?_)
      refine (CoordinateSystem.apply_eq_mul_algebraMap c hl (fun i => ?_) a).symm
      refine LinearMap.ext fun y => ?_
      have := congrArg (fun t => (τ t).1 y) (congrFun hx i)
      simpa [δ, mulBefore_apply] using this
    · rintro ⟨b, rfl⟩
      funext i
      refine τ.injective (Subtype.ext (LinearMap.ext fun y => ?_))
      show (τ (τ.symm _)).1 y = _
      rw [AddEquiv.apply_symm_apply]
      show (τ (τ.symm (b • transferUnit k A B))).1 (c.coord i * y) -
        c.coord i • (τ (τ.symm (b • transferUnit k A B))).1 y = _
      rw [AddEquiv.apply_symm_apply]
      show b * algebraMap A B (c.coord i * y) - c.coord i • (b * algebraMap A B y) = (τ 0).1 y
      rw [map_mul, map_zero, Algebra.smul_def]
      show _ = (0 : B)
      ring
  have hinj : ∀ (m : ℕ) z, z ∈ LinearMap.range ((L m).subtype.lTensor A') → Θ z = 0 → z = 0 := by
    have hbase : ∀ z, (∀ i, (δ i).lTensor A' z = 0) → Θ z = 0 → z = 0 := fun z hz hΘ => by
      have h0 : (LinearMap.pi δ).lTensor A' z = 0 := by
        refine (TensorProduct.piRight A A A' fun _ : Fin n => N).injective (funext fun i => ?_)
        rw [map_zero, Pi.zero_apply, ← hz i]
        clear hz hΘ
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a x => simp
        | add p q hp hq => simp only [map_add, Pi.add_apply, hp, hq]
      obtain ⟨w, rfl⟩ := (Module.Flat.lTensor_exact A' hker z).1 h0
      rw [hw] at hΘ
      have h1 := congrArg (fun t : transferOperators k A' B' => t.1 1) hΘ
      have h2 : (Algebra.IsPushout.equiv A A' B B' w : B') = 0 := by
        refine Eq.trans ?_ h1
        show _ = (_ : B') * algebraMap A' B' 1
        rw [map_one, mul_one]
      rw [(EmbeddingLike.map_eq_zero_iff (f := Algebra.IsPushout.equiv A A' B B')).1 h2, map_zero]
    intro m
    induction m with
    | zero =>
      rintro _ ⟨z, rfl⟩ hΘ
      refine hbase _ (fun i => ?_) hΘ
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      rw [show δ i ∘ₗ (L 0).subtype = 0 from LinearMap.ext fun x => τ.injective (Subtype.ext
        (LinearMap.ext fun y => by
          show (τ (τ.symm _)).1 y = (τ 0).1 y
          rw [AddEquiv.apply_symm_apply, map_zero]
          exact sub_eq_zero.2 (x.2 (c.coord i) y))), LinearMap.lTensor_zero, LinearMap.zero_apply]
    | succ m ih =>
      rintro _ ⟨z, rfl⟩ hΘ
      refine hbase _ (fun i => ih _ ?_ ?_) hΘ
      · have hmem : ∀ x : L (m + 1), δ i x ∈ L m := fun x => by
          show IsDifferentialOperatorLE A m (τ (τ.symm _)).1
          rw [AddEquiv.apply_symm_apply]
          exact x.2 (c.coord i)
        refine ⟨((δ i ∘ₗ (L (m + 1)).subtype).codRestrict (L m) hmem).lTensor A' z, ?_⟩
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← LinearMap.comp_apply,
          ← LinearMap.lTensor_comp]
        rfl
      · refine Subtype.ext (LinearMap.ext fun y => ?_)
        rw [hδ, hΘ]
        simp
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨m, hm⟩ : ∃ m, z ∈ LinearMap.range ((L m).subtype.lTensor A') := by
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, zero_mem _⟩
    | tmul a x => exact ⟨(τ x).2.choose, ⟨a ⊗ₜ ⟨x, (τ x).2.choose_spec⟩, rfl⟩⟩
    | add p q hp hq =>
      obtain ⟨m, hm⟩ := hp
      obtain ⟨l, hl⟩ := hq
      have hle : ∀ {i j}, i ≤ j → LinearMap.range ((L i).subtype.lTensor A') ≤
          LinearMap.range ((L j).subtype.lTensor A') := fun {i j} hij => by
        rintro _ ⟨w, rfl⟩
        refine ⟨(Submodule.inclusion fun x hx =>
          IsDifferentialOperatorLE.mono hij hx).lTensor A' w, ?_⟩
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
        rfl
      exact ⟨max m l, add_mem (hle (le_max_left m l) hm) (hle (le_max_right m l) hl)⟩
  exact hinj m z hm hz

omit [Module.Flat A A'] in
include hτ in
/-- The base change map to the transfer module is surjective: move functions behind operators. -/
theorem surjective_pushTensor :
    Function.Surjective (pushTensor (B' := B') c c' hc τ hτ) := by
  classical
  let Θ := pushTensor (B' := B') c c' hc τ hτ
  intro t
  let S := Θ.range
  suffices h : t ∈ S from h
  have hB : ∀ (b : B) (s : transferOperators k A' B'), s ∈ S → algebraMap B B' b • s ∈ S := by
    rintro b _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp [Θ]
    | tmul a x =>
      refine ⟨a ⊗ₜ τ.symm (b • τ x), ?_⟩
      rw [pushTensor_tmul, pushTensor_tmul, AddEquiv.apply_symm_apply,
        c.pushOperator_smul c' hc]
      rfl
    | add p q hp hq => rw [map_add, smul_add]; exact add_mem hp hq
  have hP : ∀ P : (differentialOperators k A')ᵐᵒᵖ, P • transferUnit k A' B' ∈ S := fun P => by
    obtain ⟨s, rfl⟩ := c'.differentialFrame.transpose.nf.surjective P
    induction s using MvPolynomial.induction_on' with
    | monomial m a =>
      rw [DifferentialFrame.nf_monomial]
      refine ⟨((-1 : ℤ) ^ m.degree • a) ⊗ₜ τ.symm (c.transferEquiv B (monomial m 1)), ?_⟩
      rw [pushTensor_tmul, AddEquiv.apply_symm_apply, c.pushOperator_monomial c' hc, mul_smul]
      refine Subtype.ext (LinearMap.ext fun x => ?_)
      show c'.transferOperator B' (monomial m 1) (((-1 : ℤ) ^ m.degree • a) * x) =
        algebraMap A' B' ((DifferentialFrame.monomialHom c'.differentialFrame.transposeOp
          c'.differentialFrame.transposeOp_commute (Multiplicative.ofAdd m)).unop.1 (a * x))
      rw [c'.differentialFrame.unop_monomialHom_transpose, AddSubgroupClass.coe_zsmul,
        LinearMap.smul_apply, smul_mul_assoc, map_zsmul, map_zsmul,
        transferOperator_monomial, one_smul]
      exact congrArg (fun Q : Module.End k A' => _ • algebraMap A' B' (Q (a * x)))
        (c'.coe_monomialHom m).symm
    | add p q hp hq => rw [map_add, add_smul]; exact add_mem hp hq
  obtain ⟨q, rfl⟩ := (c'.transferEquiv B').surjective t
  induction q using MvPolynomial.induction_on' with
  | monomial m b' =>
    obtain ⟨w, rfl⟩ := (Algebra.IsPushout.equiv A A' B B').surjective b'
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have h := hB b _ (hP (op (mulOperator (k := k) a *
        ⟨c'.derivMonomial m, m.degree, c'.isDifferentialOperatorLE_derivMonomial m⟩)))
      convert h using 1
      refine Subtype.ext (LinearMap.ext fun x => ?_)
      show c'.transferOperator B' (monomial m _) x =
        algebraMap B B' b * algebraMap A' B' (a * c'.derivMonomial m x)
      rw [Algebra.IsPushout.equiv_tmul, transferOperator_monomial, map_mul]
      simp
      ring
    | add p q hp hq => rw [map_add, map_add, map_add]; exact add_mem hp hq
  | add p q hp hq => rw [map_add]; exact add_mem hp hq

include hτ in
/-- **The transfer module is the base change of the smaller one.** -/
theorem bijective_pushTensor :
    Function.Bijective (pushTensor (B' := B') c c' hc τ hτ) :=
  ⟨c.injective_pushTensor c' hc τ hτ, c.surjective_pushTensor c' hc τ hτ⟩

end CoordinateSystem

end DerivedGeometry

end
