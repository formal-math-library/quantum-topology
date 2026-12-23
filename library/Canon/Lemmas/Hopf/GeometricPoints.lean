/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Hopf.FunctionGroup
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.Quotient
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

/-!
# Points of affine group schemes and closed subgroup schemes

An affine group scheme over a field `k` is the spectrum of a commutative Hopf algebra `A`; its
points in a commutative `k`-algebra `R` are the units of the convolution monoid
`WithConv (A →ₐ[k] R)`, and every `k`-algebra map `A → R` is such a unit.  This file collects
facts on these points and on Hopf ideals that are used to test notions on subgroup schemes.

* `HopfPoint.ofAlgHom`: the point given by an algebra map.
* `HopfPoint.isHopfIdeal_ker_counit`, `HopfPoint.forall_mem_ker_counit_iff`: the augmentation
  ideal is a Hopf ideal, and the only point on it is the unit: the trivial subgroup.
* `HopfPoint.eq_zero_of_forall_algHom_eq_zero`: a form of the Nullstellensatz for algebras of
  finite type whose base change to an algebraically closed field is reduced.
* `HopfPoint.Constant.evalEquiv`: the points of the constant group scheme of a finite group
  `Γ` in a domain are the elements of `Γ`; `HopfPoint.Constant.vanishingIdeal`: the Hopf ideal
  of the constant subgroup scheme of a subgroup of `Γ`.
* `HopfPoint.gmPoint`, `HopfPoint.gm_ext`: the points of the multiplicative group
  `Spec k[T, T⁻¹]`; `HopfPoint.T_sub_one_notMem_span`: in characteristic `2` the subgroup `μ₂`
  is not the trivial subgroup.
* `HopfPoint.commutator_perm_three`: the commutator subgroup of `S₃` is `A₃`.
-/

open scoped TensorProduct LaurentPolynomial

open WithConv

namespace HopfPoint

section Basic

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [HopfAlgebra k A]
  {R : Type*} [CommRing R] [Algebra k R]

/-- The point of the affine group scheme `Spec A` given by a `k`-algebra map `A → R`, as a unit
of the convolution monoid: its inverse is the composite with the antipode. -/
noncomputable def ofAlgHom (f : A →ₐ[k] R) : (WithConv (A →ₐ[k] R))ˣ :=
  Units.map
    { toFun := fun g => toConv (f.comp g.ofConv)
      map_one' := WithConv.ofConv_injective (AlgHom.ext fun _ => f.commutes _)
      map_mul' := fun g h => by rw [AlgHom.comp_convMul_distrib] }
    (toUnits (toConv (AlgHom.id k A)))

/-- The point given by an algebra map is that map. -/
@[simp]
theorem ofAlgHom_apply (f : A →ₐ[k] R) (a : A) : (ofAlgHom f).val.ofConv a = f a :=
  rfl

/-- Two points that agree as maps are equal. -/
theorem ext {u v : (WithConv (A →ₐ[k] R))ˣ} (h : ∀ a, u.val.ofConv a = v.val.ofConv a) :
    u = v :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext h))

/-- Every point is the point given by its underlying algebra map. -/
theorem ofAlgHom_ofConv (u : (WithConv (A →ₐ[k] R))ˣ) : ofAlgHom u.val.ofConv = u :=
  ext fun _ => rfl

/-- The unit of the group of points is the counit. -/
theorem one_apply (a : A) :
    (1 : (WithConv (A →ₐ[k] R))ˣ).val.ofConv a = algebraMap k R (Coalgebra.counit a) :=
  rfl

/-- The points of a closed subscheme cut out by a coideal are closed under multiplication: if
two points vanish on the coideal, so does their product. -/
theorem mul_apply_eq_zero (J : Ideal A) [hJ : (J.restrictScalars k).IsCoideal]
    {u v : (WithConv (A →ₐ[k] R))ˣ} (hu : ∀ a ∈ J, u.val.ofConv a = 0)
    (hv : ∀ a ∈ J, v.val.ofConv a = 0) {a : A} (ha : a ∈ J) : (u * v).val.ofConv a = 0 := by
  rw [Units.val_mul, AlgHom.convMul_apply]
  have key : ∀ t : A ⊗[k] A,
      Algebra.TensorProduct.lift u.val.ofConv v.val.ofConv (fun _ _ => Commute.all _ _) t =
      Algebra.TensorProduct.lift (Ideal.Quotient.liftₐ J u.val.ofConv hu)
        (Ideal.Quotient.liftₐ J v.val.ofConv hv) (fun _ _ => Commute.all _ _)
        (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k J) (Ideal.Quotient.mkₐ k J) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul,
        Algebra.TensorProduct.lift_tmul]
      rfl
    | add s t hs ht => simp only [map_add, hs, ht]
  have h0 : Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k J) (Ideal.Quotient.mkₐ k J)
      (Coalgebra.comul (R := k) a) = 0 :=
    hJ.map_mkQ_comul_eq_zero ha
  exact (key _).trans ((congrArg _ h0).trans (map_zero _))

end Basic

/-- The group of points of a commutative affine group scheme, one whose Hopf algebra is
cocommutative, has trivial commutator subgroup. -/
theorem commutator_eq_bot (k : Type*) [CommRing k] (A : Type*) [CommRing A] [HopfAlgebra k A]
    [Coalgebra.IsCocomm k A] (R : Type*) [CommRing R] [Algebra k R] :
    commutator (WithConv (A →ₐ[k] R))ˣ = ⊥ :=
  (commutator_eq_bot_iff_center_eq_top _).2 CommGroup.center_eq_top

section Augmentation

variable (k : Type*) [Field k] (A : Type*) [CommRing A] [HopfAlgebra k A]

/-- The augmentation ideal, the kernel of the counit, is a Hopf ideal: it cuts out the trivial
subgroup. -/
theorem isHopfIdeal_ker_counit : (RingHom.ker (Bialgebra.counitAlgHom k A)).IsHopfIdeal k := by
  set I : Submodule k A := (RingHom.ker (Bialgebra.counitAlgHom k A)).restrictScalars k with hI
  have hle : I ≤ LinearMap.ker (Coalgebra.counit (R := k) (A := A)) := fun x hx => hx
  have hinj : Function.Injective (I.liftQ Coalgebra.counit hle) := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ fun x hx => hx
  refine { counit_eq_zero := fun x hx => hx, map_mkQ_comul_eq_zero := fun x hx => ?_,
           antipode_mem := fun x hx => ?_ }
  · apply TensorProduct.map_injective_of_flat_flat _ _ hinj hinj
    rw [map_zero, ← LinearMap.comp_apply, ← TensorProduct.map_comp, Submodule.liftQ_mkQ]
    have h1 : TensorProduct.map (Coalgebra.counit (R := k) (A := A)) Coalgebra.counit =
        (LinearMap.lTensor k Coalgebra.counit) ∘ₗ (LinearMap.rTensor A Coalgebra.counit) := by
      ext; simp
    rw [h1, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul, LinearMap.lTensor_tmul]
    have hx' : Coalgebra.counit (R := k) x = 0 := hx
    rw [hx', TensorProduct.tmul_zero]
  · change Coalgebra.counit (R := k) (HopfAlgebra.antipode k x) = 0
    rw [HopfAlgebra.counit_antipode]
    exact hx

variable {k A} in
/-- A point vanishes on the augmentation ideal exactly if it is the unit of the group of
points. -/
theorem forall_mem_ker_counit_iff {R : Type*} [CommRing R] [Algebra k R]
    (u : (WithConv (A →ₐ[k] R))ˣ) :
    (∀ a ∈ RingHom.ker (Bialgebra.counitAlgHom k A), u.val.ofConv a = 0) ↔ u = 1 := by
  constructor
  · intro h
    refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => ?_))
    have ha : a - algebraMap k A (Coalgebra.counit a) ∈
        RingHom.ker (Bialgebra.counitAlgHom k A) := by
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes]
      exact sub_self _
    have := h _ ha
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at this
    exact this
  · rintro rfl a ha
    change algebraMap k R (Coalgebra.counit a) = 0
    have ha' : Coalgebra.counit (R := k) a = 0 := ha
    rw [ha', map_zero]

/-- The quotient by the augmentation ideal is of finite type: it is `k`. -/
theorem finiteType_quotient_ker_counit :
    Algebra.FiniteType k (A ⧸ RingHom.ker (Bialgebra.counitAlgHom k A)) := by
  refine Algebra.FiniteType.of_surjective (Algebra.ofId k _) fun x => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨Coalgebra.counit a, ?_⟩
  rw [Algebra.ofId_apply, IsScalarTower.algebraMap_apply k A, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq, RingHom.mem_ker, map_sub, AlgHom.commutes]
  exact sub_self _

/-- A field is geometrically reduced over itself. -/
theorem isGeometricallyReduced_self : Algebra.IsGeometricallyReduced k k := by
  rw [Algebra.isGeometricallyReduced_field_iff]
  exact isReduced_of_injective (Algebra.TensorProduct.rid k k (AlgebraicClosure k))
    (AlgEquiv.injective _)

/-- The quotient by the augmentation ideal is geometrically reduced: it is `k`. -/
theorem isGeometricallyReduced_quotient_ker_counit :
    Algebra.IsGeometricallyReduced k (A ⧸ RingHom.ker (Bialgebra.counitAlgHom k A)) :=
  haveI := isGeometricallyReduced_self k
  Algebra.IsGeometricallyReduced.of_injective _
    (Ideal.kerLiftAlg_injective (Bialgebra.counitAlgHom k A))

end Augmentation

section Nullstellensatz

/-- A form of the Nullstellensatz: in an algebra `B` of finite type over a field `k` whose base
change to an algebraically closed extension `K` is reduced, an element that vanishes at every
`K`-point is zero. -/
theorem eq_zero_of_forall_algHom_eq_zero {k : Type*} [Field k] {B : Type*} [CommRing B]
    [Algebra k B] [Algebra.FiniteType k B] (K : Type*) [Field K] [Algebra k K] [IsAlgClosed K]
    [IsReduced (K ⊗[k] B)] {b : B} (hb : ∀ φ : B →ₐ[k] K, φ b = 0) : b = 0 := by
  have hft : Algebra.FiniteType K (K ⊗[k] B) := Algebra.FiniteType.baseChange K
  have hJ : IsJacobsonRing (K ⊗[k] B) := isJacobsonRing_of_finiteType (A := K)
  have hmem : (1 : K) ⊗ₜ[k] b ∈ (⊥ : Ideal (K ⊗[k] B)).jacobson := by
    rw [Ideal.jacobson, Ideal.mem_sInf]
    rintro m ⟨-, hm⟩
    let _ : Field (K ⊗[k] B ⧸ m) := Ideal.Quotient.field m
    have h1 : Algebra.FiniteType K (K ⊗[k] B ⧸ m) :=
      .of_surjective (Ideal.Quotient.mkₐ K m) (Ideal.Quotient.mkₐ_surjective K m)
    have h2 : Module.Finite K (K ⊗[k] B ⧸ m) := finite_of_finite_type_of_isJacobsonRing K _
    have hbij : Function.Bijective (algebraMap K (K ⊗[k] B ⧸ m)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    let e : K ≃ₐ[K] (K ⊗[k] B ⧸ m) := AlgEquiv.ofBijective (Algebra.ofId K _) hbij
    let φ : B →ₐ[k] K :=
      ((e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K m)).restrictScalars k).comp
        Algebra.TensorProduct.includeRight
    have h3 : e.symm (Ideal.Quotient.mk m ((1 : K) ⊗ₜ[k] b)) = 0 := hb φ
    rw [EmbeddingLike.map_eq_zero_iff] at h3
    exact Ideal.Quotient.eq_zero_iff_mem.1 h3
  rw [hJ.out Ideal.isRadical_bot, Ideal.mem_bot] at hmem
  have hinj : Function.Injective
      (Algebra.TensorProduct.includeRight : B →ₐ[k] K ⊗[k] B) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective
  exact hinj (hmem.trans (map_zero _).symm)

end Nullstellensatz

section Ideals

variable (k : Type*) [Field k] {A : Type*} [CommRing A] [HopfAlgebra k A]

/-- The zero ideal is a Hopf ideal: it cuts out the whole group. -/
theorem isHopfIdeal_bot : (⊥ : Ideal A).IsHopfIdeal k :=
  { counit_eq_zero := fun x hx => by rw [(Submodule.mem_bot A).1 hx, map_zero]
    map_mkQ_comul_eq_zero := fun x hx => by rw [(Submodule.mem_bot A).1 hx, map_zero, map_zero]
    antipode_mem := fun x hx => by rw [(Submodule.mem_bot A).1 hx, map_zero]; exact zero_mem _ }

/-- An ideal generated by one element `x` is a Hopf ideal as soon as the counit vanishes at
`x`, the coproduct of `x` vanishes in the tensor square of the quotient, and the antipode of
`x` lies in the ideal. -/
theorem isHopfIdeal_span_singleton (x : A) (hε : Coalgebra.counit (R := k) x = 0)
    (hΔ : Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k (Ideal.span {x}))
      (Ideal.Quotient.mkₐ k (Ideal.span {x})) (Coalgebra.comul (R := k) x) = 0)
    (hS : HopfAlgebra.antipode k x ∈ Ideal.span {x}) : (Ideal.span {x}).IsHopfIdeal k := by
  refine { counit_eq_zero := fun a ha => ?_, map_mkQ_comul_eq_zero := fun a ha => ?_,
           antipode_mem := fun a ha => ?_ }
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [Bialgebra.counit_mul, hε, mul_zero]
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    change ((Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k (Ideal.span {x}))
      (Ideal.Quotient.mkₐ k (Ideal.span {x}))).comp (Bialgebra.comulAlgHom k A)) (c * x) = 0
    rw [map_mul]
    change _ * Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k (Ideal.span {x}))
      (Ideal.Quotient.mkₐ k (Ideal.span {x})) (Coalgebra.comul (R := k) x) = 0
    rw [hΔ, mul_zero]
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    change HopfAlgebra.antipodeAlgHom k A (c * x) ∈ _
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ hS

end Ideals

namespace Constant

variable (k : Type*) [Field k] {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

/-- Restriction of functions on the group `Γ` to a subgroup. -/
def restrict (H : Subgroup Γ) : (Γ → k) →ₐ[k] (H → k) :=
  AlgHom.pi fun h : H => Pi.evalAlgHom k (fun _ : Γ => k) (h : Γ)

/-- The ideal of the functions on `Γ` that vanish on the subgroup `H`: the ideal of the constant
subgroup scheme of `H` in the constant group scheme of `Γ`. -/
def vanishingIdeal (H : Subgroup Γ) : Ideal (Γ → k) :=
  RingHom.ker (restrict k H)

variable {k}

omit [Fintype Γ] [DecidableEq Γ] in
/-- A function lies in the ideal of a subgroup exactly if it vanishes on the subgroup. -/
theorem mem_vanishingIdeal {H : Subgroup Γ} {f : Γ → k} :
    f ∈ vanishingIdeal k H ↔ ∀ x ∈ H, f x = 0 := by
  rw [vanishingIdeal, RingHom.mem_ker]
  exact ⟨fun h x hx => congrFun h ⟨x, hx⟩, fun h => funext fun x => h x x.2⟩

variable (k) (R : Type*) [CommRing R] [Algebra k R]

/-- The point of the constant group scheme of `Γ` given by an element of `Γ`: evaluation of
functions at it. -/
noncomputable def evalPoint (x : Γ) : (WithConv ((Γ → k) →ₐ[k] R))ˣ :=
  ofAlgHom ((Algebra.ofId k R).comp (Pi.evalAlgHom k (fun _ : Γ => k) x))

variable {k R}

/-- The point given by `x` evaluates functions at `x`. -/
theorem evalPoint_apply (x : Γ) (f : Γ → k) :
    (evalPoint k R x).val.ofConv f = algebraMap k R (f x) :=
  rfl

/-- The product of the points given by `x` and `y` is the point given by `x * y`. -/
theorem evalPoint_mul (x y : Γ) :
    evalPoint k R (x * y) = evalPoint k R x * evalPoint k R y := by
  refine ext fun f => ?_
  rw [evalPoint_apply, Units.val_mul, AlgHom.convMul_apply]
  have key : ∀ t : (Γ → k) ⊗[k] (Γ → k),
      Algebra.TensorProduct.lift (evalPoint k R x).val.ofConv (evalPoint k R y).val.ofConv
        (fun _ _ => Commute.all _ _) t =
      algebraMap k R (Algebra.TensorProduct.lift (Pi.evalAlgHom k (fun _ : Γ => k) x)
        (Pi.evalAlgHom k (fun _ : Γ => k) y) (fun _ _ => Commute.all _ _) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, evalPoint_apply,
        evalPoint_apply, map_mul]
      rfl
    | add s t hs ht => simp only [map_add, hs, ht]
  exact ((key _).trans (congrArg _ (Hadic.FunctionMonoid.lift_eval_comul f x y))).symm


/-- Distinct elements of `Γ` give distinct points. -/
theorem evalPoint_injective [Nontrivial R] : Function.Injective (evalPoint (Γ := Γ) k R) := by
  intro x y h
  by_contra hxy
  have h1 := congrArg (fun u : (WithConv ((Γ → k) →ₐ[k] R))ˣ => u.val.ofConv (Pi.single x 1)) h
  simp only [evalPoint_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hxy), map_one,
    map_zero] at h1
  exact one_ne_zero h1

/-- Every point of the constant group scheme of `Γ` in a domain is given by an element of
`Γ`. -/
theorem evalPoint_surjective [IsDomain R] : Function.Surjective (evalPoint (Γ := Γ) k R) := by
  intro u
  set φ : (Γ → k) →ₐ[k] R := u.val.ofConv with hφ
  have hsum : ∑ x : Γ, φ (Pi.single x 1) = 1 := by
    rw [← map_sum, Finset.univ_sum_single]
    exact map_one φ
  obtain ⟨x, hx⟩ : ∃ x : Γ, φ (Pi.single x 1) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_eq_zero fun x _ => hcon x] at hsum
    exact zero_ne_one hsum
  have hx1 : φ (Pi.single x 1) = 1 := by
    have hid : φ (Pi.single x 1) * φ (Pi.single x 1) = φ (Pi.single x 1) := by
      rw [← map_mul, ← Pi.single_mul, mul_one]
    exact mul_left_cancel₀ hx (hid.trans (mul_one _).symm)
  refine ⟨x, ext fun f => ?_⟩
  have hf : (f - algebraMap k (Γ → k) (f x)) * Pi.single x 1 = 0 := by
    funext y
    by_cases hy : y = x
    · subst hy; simp
    · simp [Pi.single_eq_of_ne hy]
  have := congrArg φ hf
  rw [map_mul, hx1, mul_one, map_sub, AlgHom.commutes, map_zero, sub_eq_zero] at this
  exact (evalPoint_apply x f).trans this.symm

variable (k R) in
/-- The points of the constant group scheme of a finite group `Γ` in a domain are the elements
of `Γ`. -/
noncomputable def evalEquiv [IsDomain R] : Γ ≃* (WithConv ((Γ → k) →ₐ[k] R))ˣ :=
  MulEquiv.ofBijective (MonoidHom.mk' (evalPoint k R) evalPoint_mul)
    ⟨evalPoint_injective, evalPoint_surjective⟩

/-- The unit of `Γ` gives the unit of the group of points. -/
theorem evalPoint_one [IsDomain R] : evalPoint (Γ := Γ) k R 1 = 1 :=
  map_one (evalEquiv k R)

/-- The identification of `Γ` with the points sends `x` to the point given by `x`. -/
theorem evalEquiv_apply [IsDomain R] (x : Γ) : evalEquiv k R x = evalPoint k R x :=
  rfl

/-- A point of the constant group scheme of `Γ` lies on the constant subgroup scheme of the
subgroup `H` exactly if it is given by an element of `H`. -/
theorem forall_mem_vanishingIdeal_iff [Nontrivial R] {H : Subgroup Γ} (x : Γ) :
    (∀ f ∈ vanishingIdeal k H, (evalPoint k R x).val.ofConv f = 0) ↔ x ∈ H := by
  classical
  constructor
  · intro h
    by_contra hx
    have hmem : (fun y : Γ => if y ∈ H then (0 : k) else 1) ∈ vanishingIdeal k H :=
      mem_vanishingIdeal.2 fun y hy => if_pos hy
    have := h _ hmem
    rw [evalPoint_apply, if_neg hx, map_one] at this
    exact one_ne_zero this
  · intro hx f hf
    rw [evalPoint_apply, mem_vanishingIdeal.1 hf x hx, map_zero]

/-- The commutator subgroup of the group of points of the constant group scheme of `Γ` in a
domain is the image of the commutator subgroup of `Γ`. -/
theorem map_commutator [IsDomain R] :
    (commutator Γ).map (evalEquiv k R).toMonoidHom =
      commutator (WithConv ((Γ → k) →ₐ[k] R))ˣ := by
  have htop : (⊤ : Subgroup Γ).map (evalEquiv k R).toMonoidHom = ⊤ :=
    Subgroup.map_top_of_surjective _ (evalEquiv k R).surjective
  rw [commutator_def, Subgroup.map_commutator, htop, ← commutator_def]


variable (k) in
/-- The functions vanishing on a subgroup form a Hopf ideal: the constant subgroup scheme of a
subgroup is a subgroup scheme. -/
theorem isHopfIdeal_vanishingIdeal (H : Subgroup Γ) : (vanishingIdeal k H).IsHopfIdeal k := by
  classical
  refine { counit_eq_zero := fun f hf => mem_vanishingIdeal.1 hf 1 H.one_mem,
           map_mkQ_comul_eq_zero := fun f hf => ?_,
           antipode_mem := fun f hf => mem_vanishingIdeal.2 fun x hx =>
             mem_vanishingIdeal.1 hf _ (H.inv_mem hx) }
  set ρ : ((Γ → k) ⧸ (vanishingIdeal k H).restrictScalars k) →ₗ[k] (H → k) :=
    (Ideal.kerLiftAlg (restrict k H)).toLinearMap with hρ
  have hinj : Function.Injective ρ := Ideal.kerLiftAlg_injective (restrict k H)
  apply TensorProduct.map_injective_of_flat_flat _ _ hinj hinj
  rw [map_zero, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
  have hcomp : ρ ∘ₗ ((vanishingIdeal k H).restrictScalars k).mkQ = (restrict k H).toLinearMap :=
    LinearMap.ext fun _ => rfl
  rw [hcomp]
  refine Module.Basis.ext_elem ((Pi.basisFun k H).tensorProduct (Pi.basisFun k H))
    fun ⟨x, y⟩ => ?_
  rw [map_zero, Finsupp.zero_apply, ← Hadic.FunctionMonoid.lift_eval_eq_repr]
  have key : ∀ t : (Γ → k) ⊗[k] (Γ → k),
      Algebra.TensorProduct.lift (Pi.evalAlgHom k (fun _ : H => k) x)
        (Pi.evalAlgHom k (fun _ : H => k) y) (fun _ _ => Commute.all _ _)
        (TensorProduct.map (restrict k H).toLinearMap (restrict k H).toLinearMap t) =
      Algebra.TensorProduct.lift (Pi.evalAlgHom k (fun _ : Γ => k) (x : Γ))
        (Pi.evalAlgHom k (fun _ : Γ => k) (y : Γ)) (fun _ _ => Commute.all _ _) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul,
        Algebra.TensorProduct.lift_tmul]
      rfl
    | add s t hs ht => simp only [map_add, hs, ht]
  exact (key _).trans ((Hadic.FunctionMonoid.lift_eval_comul f (x : Γ) (y : Γ)).trans
    (mem_vanishingIdeal.1 hf _ (H.mul_mem x.2 y.2)))

variable (k) in
/-- The algebra of functions on a finite type is geometrically reduced. -/
theorem isGeometricallyReduced_pi (ι : Type*) [Finite ι] :
    Algebra.IsGeometricallyReduced k (ι → k) := by
  classical
  have := Fintype.ofFinite ι
  rw [Algebra.isGeometricallyReduced_field_iff]
  exact isReduced_of_injective
    (Algebra.TensorProduct.piScalarRight k (AlgebraicClosure k) (AlgebraicClosure k) ι)
    (AlgEquiv.injective _)

variable (k) in
omit [DecidableEq Γ] in
/-- The constant subgroup scheme of a subgroup is of finite type. -/
theorem finiteType_quotient_vanishingIdeal (H : Subgroup Γ) :
    Algebra.FiniteType k ((Γ → k) ⧸ vanishingIdeal k H) :=
  Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k (vanishingIdeal k H))
    (Ideal.Quotient.mkₐ_surjective k _)

variable (k) in
omit [DecidableEq Γ] in
/-- The constant subgroup scheme of a subgroup is geometrically reduced. -/
theorem isGeometricallyReduced_quotient_vanishingIdeal (H : Subgroup Γ) :
    Algebra.IsGeometricallyReduced k ((Γ → k) ⧸ vanishingIdeal k H) :=
  haveI := isGeometricallyReduced_pi k H
  Algebra.IsGeometricallyReduced.of_injective _ (Ideal.kerLiftAlg_injective (restrict k H))

end Constant

section Gm

variable (k : Type*) [Field k]

/-- The point of the multiplicative group `𝔾ₘ = Spec k[T, T⁻¹]` in a `k`-algebra `R` given by a
unit `c` of `R`: the map `T ↦ c`. -/
noncomputable def gmPoint {R : Type*} [CommRing R] [Algebra k R] (c : Rˣ) :
    (WithConv (k[T;T⁻¹] →ₐ[k] R))ˣ :=
  ofAlgHom (AddMonoidAlgebra.lift k R ℤ ((Units.coeHom R).comp (zpowersHom Rˣ c)))

/-- The point given by the unit `c` sends `T ^ n` to `c ^ n`. -/
theorem gmPoint_T {R : Type*} [CommRing R] [Algebra k R] (c : Rˣ) (n : ℤ) :
    (gmPoint k c).val.ofConv (LaurentPolynomial.T n) = ((c ^ n : Rˣ) : R) := by
  change AddMonoidAlgebra.lift k R ℤ _ (AddMonoidAlgebra.single n 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- The multiplicative group has a point other than the unit in every field with more than two
elements, such as an algebraically closed field. -/
theorem exists_gmPoint_ne_one (K : Type*) [Field K] [Algebra k K] [Infinite K] :
    ∃ u : (WithConv (k[T;T⁻¹] →ₐ[k] K))ˣ, u ≠ 1 := by
  classical
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  refine ⟨gmPoint k (Units.mk0 c hc.1), fun h => hc.2 ?_⟩
  have h1 := congrArg (fun u : (WithConv (k[T;T⁻¹] →ₐ[k] K))ˣ =>
    u.val.ofConv (LaurentPolynomial.T 1)) h
  simp only [gmPoint_T, zpow_one, Units.val_mk0] at h1
  rw [h1]
  change algebraMap k K (Coalgebra.counit (R := k) (LaurentPolynomial.T 1 : k[T;T⁻¹])) = 1
  rw [LaurentPolynomial.counit_T, map_one]

/-- The Laurent polynomials are geometrically reduced: their base change to the algebraic
closure is a domain. -/
theorem isGeometricallyReduced_laurentPolynomial : Algebra.IsGeometricallyReduced k k[T;T⁻¹] := by
  rw [Algebra.isGeometricallyReduced_field_iff]
  exact isReduced_of_injective
    (AddMonoidAlgebra.scalarTensorEquiv k (M := ℤ) (AlgebraicClosure k)) (AlgEquiv.injective _)

end Gm

section More

variable (k : Type*) [Field k]

/-- The quotient of a geometrically reduced algebra by the zero ideal is geometrically
reduced. -/
theorem isGeometricallyReduced_quotient_bot (A : Type*) [CommRing A] [Algebra k A]
    [Algebra.IsGeometricallyReduced k A] :
    Algebra.IsGeometricallyReduced k (A ⧸ (⊥ : Ideal A)) :=
  Algebra.IsGeometricallyReduced.of_injective (AlgEquiv.quotientBot k A).toAlgHom
    (AlgEquiv.injective _)

variable {k} in
/-- A point of the multiplicative group is determined by its value at `T`. -/
theorem gm_ext {R : Type*} [CommRing R] [Algebra k R] {u v : (WithConv (k[T;T⁻¹] →ₐ[k] R))ˣ}
    (h : u.val.ofConv (LaurentPolynomial.T 1) = v.val.ofConv (LaurentPolynomial.T 1)) :
    u = v := by
  refine Units.ext (WithConv.ofConv_injective
    (AddMonoidAlgebra.algHom_ext (fun n => ?_) (Subsingleton.elim _ _)))
  change u.val.ofConv (LaurentPolynomial.T n) = v.val.ofConv (LaurentPolynomial.T n)
  induction n using Int.induction_on with
  | zero => rw [LaurentPolynomial.T_zero, map_one, map_one]
  | succ n ih => rw [LaurentPolynomial.T_add, map_mul, map_mul, ih, h]
  | pred n ih =>
    have hu : IsUnit (u.val.ofConv (LaurentPolynomial.T 1)) :=
      (LaurentPolynomial.isUnit_T 1).map _
    refine hu.mul_right_cancel ?_
    nth_rewrite 2 [h]
    rw [← map_mul, ← map_mul, ← LaurentPolynomial.T_add, sub_add_cancel, ih]

end More

section Perm

/-- The commutator subgroup of the symmetric group `S₃` is the alternating group `A₃`. -/
theorem commutator_perm_three :
    commutator (Equiv.Perm (Fin 3)) = alternatingGroup (Fin 3) := by
  refine le_antisymm alternatingGroup.commutator_perm_le fun g hg => ?_
  rw [commutator_eq_closure]
  refine Subgroup.subset_closure ?_
  rw [mem_commutatorSet_iff]
  rw [Equiv.Perm.mem_alternatingGroup] at hg
  revert g
  decide

/-- The alternating group `A₃` is not trivial. -/
theorem alternatingGroup_three_ne_bot : alternatingGroup (Fin 3) ≠ ⊥ := by
  intro h
  have : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) ∈ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide
  rw [h, Subgroup.mem_bot] at this
  revert this
  decide

/-- The alternating group `A₃` is not the whole symmetric group `S₃`. -/
theorem alternatingGroup_three_ne_top : alternatingGroup (Fin 3) ≠ ⊤ := by
  intro h
  have : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ∈ alternatingGroup (Fin 3) := by rw [h]; trivial
  rw [Equiv.Perm.mem_alternatingGroup] at this
  revert this
  decide

end Perm

section MuTwo

/-- In characteristic `2` the function `T - 1` on the multiplicative group is not a multiple of
`T ^ 2 - 1 = (T - 1) ^ 2`: the subgroup scheme `μ₂` is not the trivial subgroup. -/
theorem T_sub_one_notMem_span :
    (LaurentPolynomial.T 1 - 1 : (ZMod 2)[T;T⁻¹]) ∉
      Ideal.span {(LaurentPolynomial.T 2 - 1 : (ZMod 2)[T;T⁻¹])} := by
  intro h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
  have hne : (LaurentPolynomial.T 1 - 1 : (ZMod 2)[T;T⁻¹]) ≠ 0 := by
    intro h0
    rw [sub_eq_zero, ← LaurentPolynomial.T_zero] at h0
    exact one_ne_zero ((AddMonoidAlgebra.single_left_inj (one_ne_zero (α := ZMod 2))).1 h0)
  have h2 : (LaurentPolynomial.T 2 : (ZMod 2)[T;T⁻¹]) =
      LaurentPolynomial.T 1 * LaurentPolynomial.T 1 := by
    rw [← LaurentPolynomial.T_add]; rfl
  have h1 : c * (LaurentPolynomial.T 1 + 1) = 1 := by
    refine mul_right_cancel₀ hne ?_
    calc c * (LaurentPolynomial.T 1 + 1) * (LaurentPolynomial.T 1 - 1)
        = c * (LaurentPolynomial.T 2 - 1) := by rw [h2]; ring
      _ = 1 * (LaurentPolynomial.T 1 - 1) := by rw [hc, one_mul]
  have h3 := congrArg (Coalgebra.counit (R := ZMod 2)) h1
  rw [Bialgebra.counit_mul, map_add, LaurentPolynomial.counit_T, Bialgebra.counit_one] at h3
  revert h3
  generalize Coalgebra.counit (R := ZMod 2) c = d
  revert d
  decide

end MuTwo

end HopfPoint
