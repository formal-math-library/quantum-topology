/-
Hopf algebras of functionals.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Hopf algebras of functionals

Let `O` be a commutative Hopf algebra over a field and `A` an algebra of functionals on it, with
the convolution product. If `A` contains the slices `c' ↦ a (c' c)` of its elements, those of one
element in a finite-dimensional subspace, and their composites with the antipode, then `A` is a Hopf
algebra, with the coproduct dual to the product of `O`.

## Main definitions and results

* `FurtherNotions.PrimitiveClass.IsFiniteDual φ`: the condition.
* `FurtherNotions.PrimitiveClass.IsFiniteDual.hopfAlgebra`: the Hopf algebra.
* `FurtherNotions.PrimitiveClass.IsFiniteDual.map_valueAt_comul`: its coproduct.
-/

open WithConv
open scoped Coalgebra TensorProduct

noncomputable section

namespace FurtherNotions.PrimitiveClass

/-- Functionals that separate the points of two spaces separate, in products, the points of their
tensor product. -/
theorem eq_of_forall_map_eq {k V W ι κ : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {f : ι → V →ₗ[k] k} {g : κ → W →ₗ[k] k}
    (hf : ∀ v, (∀ i, f i v = 0) → v = 0) (hg : ∀ w, (∀ j, g j w = 0) → w = 0) {t t' : V ⊗[k] W}
    (h : ∀ i j, LinearMap.mul' k k (TensorProduct.map (f i) (g j) t) =
      LinearMap.mul' k k (TensorProduct.map (f i) (g j) t')) : t = t' := by
  classical
  rw [← sub_eq_zero]
  set s := t - t' with hs
  have h0 : ∀ i j, LinearMap.mul' k k (TensorProduct.map (f i) (g j) s) = 0 := fun i j => by
    rw [hs, map_sub, map_sub, h, sub_self]
  have e₁ : ∀ i j (x : V ⊗[k] W), LinearMap.mul' k k (TensorProduct.map (f i) (g j) x) =
      g j (TensorProduct.lid k W ((f i).rTensor W x)) := fun i j x => by
    induction x <;> simp_all
  have h1 : ∀ i, TensorProduct.lid k W ((f i).rTensor W s) = 0 := fun i =>
    hg _ fun j => (e₁ i j s).symm.trans (h0 i j)
  let b := Module.Free.chooseBasis k W
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective (Finsupp.ext fun l => ?_)
  rw [TensorProduct.equivFinsuppOfBasisRight_apply, map_zero, Finsupp.zero_apply]
  refine hf _ fun i => ?_
  have e₂ : ∀ x : V ⊗[k] W, f i (TensorProduct.rid k V ((b.coord l).lTensor V x)) =
      b.coord l (TensorProduct.lid k W ((f i).rTensor W x)) := fun x => by
    induction x <;> simp_all [mul_comm]
  rw [e₂, h1, map_zero]

variable {k A O : Type*} [Field k] [Ring A] [Algebra k A] [CommRing O] [HopfAlgebra k O]

/-- The value at `c` of the functional of an element. -/
def valueAt (φ : A →ₐ[k] WithConv (O →ₗ[k] k)) (c : O) : A →ₗ[k] k where
  toFun a := (φ a).ofConv c
  map_add' a b := by rw [map_add]; rfl
  map_smul' r a := by rw [map_smul]; rfl

/-- The algebra `A` of functionals on a commutative Hopf algebra `O` contains the slices
`c' ↦ a (c' c)` of its elements, those of one element in a finite-dimensional subspace, and their
composites with the antipode. -/
structure IsFiniteDual (φ : A →ₐ[k] WithConv (O →ₗ[k] k)) : Prop where
  /-- The elements are functionals. -/
  injective : Function.Injective φ
  /-- The slices of an element lie in a finite-dimensional subspace. -/
  exists_slices : ∀ a : A, ∃ L : Submodule k A, Module.Finite k L ∧ ∀ c : O, ∃ b ∈ L, ∀ c' : O,
    valueAt φ c' b = valueAt φ (c' * c) a
  /-- The antipode. -/
  exists_antipode : ∀ a : A, ∃ b : A, ∀ c : O,
    valueAt φ c b = valueAt φ (HopfAlgebra.antipode k c) a

variable {φ : A →ₐ[k] WithConv (O →ₗ[k] k)}

/-- An element without values is zero. -/
theorem IsFiniteDual.eq_zero (h : IsFiniteDual φ) (a : A) (ha : ∀ c, valueAt φ c a = 0) : a = 0 :=
  h.injective ((WithConv.ofConv_injective (LinearMap.ext ha)).trans (map_zero φ).symm)

/-- Elements are determined by their values. -/
theorem IsFiniteDual.eq_of_valueAt_eq (h : IsFiniteDual φ) {a b : A}
    (hab : ∀ c, valueAt φ c a = valueAt φ c b) : a = b :=
  sub_eq_zero.1 (h.eq_zero _ fun c => by rw [map_sub, hab, sub_self])

/-- Elements of `A ⊗ A` are determined by their values. -/
theorem IsFiniteDual.eq_of_map_valueAt_eq (h : IsFiniteDual φ) {t t' : A ⊗[k] A}
    (ht : ∀ c c' : O, LinearMap.mul' k k (TensorProduct.map (valueAt φ c) (valueAt φ c') t) =
      LinearMap.mul' k k (TensorProduct.map (valueAt φ c) (valueAt φ c') t')) : t = t' :=
  eq_of_forall_map_eq h.eq_zero h.eq_zero ht

/-- The functional of an element is linear. -/
def valueMap (φ : A →ₐ[k] WithConv (O →ₗ[k] k)) : O →ₗ[k] A →ₗ[k] k where
  toFun := valueAt φ
  map_add' c c' := LinearMap.ext fun a => map_add (φ a).ofConv c c'
  map_smul' r c := LinearMap.ext fun a => map_smul (φ a).ofConv r c

/-- The product of `O` has a dual at each element. -/
theorem IsFiniteDual.exists_comul (h : IsFiniteDual φ) (a : A) : ∃ t : A ⊗[k] A, ∀ c c' : O,
    LinearMap.mul' k k (TensorProduct.map (valueAt φ c) (valueAt φ c') t) =
      valueAt φ (c * c') a := by
  obtain ⟨L, hL, hs⟩ := h.exists_slices a
  choose b hb hbc using hs
  let B : O →ₗ[k] L →ₗ[k] k := (valueMap φ).compl₂ L.subtype
  have hB : Function.Surjective B := by
    refine LinearMap.flip_injective_iff₂.1 fun x y hxy => ?_
    exact Subtype.ext (h.eq_of_valueAt_eq fun c => LinearMap.congr_fun hxy c)
  let e := Module.finBasis k L
  choose p hp using fun i => hB (e.coord i)
  refine ⟨∑ i, (e i : A) ⊗ₜ[k] b (p i), fun c c' => ?_⟩
  have key : ∀ i, valueAt φ c' (b (p i)) = e.repr ⟨b c', hb c'⟩ i := fun i => by
    rw [hbc, mul_comm, ← hbc, ← e.coord_apply, ← hp i]
    rfl
  have hsum : ∑ i, e.repr ⟨b c', hb c'⟩ i • (e i : A) = b c' := by
    have := congrArg Subtype.val (e.sum_repr ⟨b c', hb c'⟩)
    rwa [Submodule.coe_sum] at this
  rw [← hbc, map_sum, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    ((map_sum (valueAt φ c) _ _).symm.trans (congrArg (valueAt φ c) hsum))
  rw [TensorProduct.map_tmul, LinearMap.mul'_apply, key, map_smul, smul_eq_mul, mul_comm]

/-- The coproduct dual to the product of `O`. -/
def IsFiniteDual.comul (h : IsFiniteDual φ) : A →ₗ[k] A ⊗[k] A where
  toFun a := (h.exists_comul a).choose
  map_add' a b := h.eq_of_map_valueAt_eq fun c c' => by
    rw [map_add, map_add, (h.exists_comul _).choose_spec, (h.exists_comul _).choose_spec,
      (h.exists_comul _).choose_spec, map_add]
  map_smul' r a := h.eq_of_map_valueAt_eq fun c c' => by
    rw [map_smul, map_smul, (h.exists_comul _).choose_spec, (h.exists_comul _).choose_spec,
      map_smul, RingHom.id_apply]

/-- The values of the coproduct. -/
theorem IsFiniteDual.map_valueAt_comul_apply (h : IsFiniteDual φ) (a : A) (c c' : O) :
    LinearMap.mul' k k (TensorProduct.map (valueAt φ c) (valueAt φ c') (h.comul a)) =
      valueAt φ (c * c') a :=
  (h.exists_comul a).choose_spec c c'

/-- The coalgebra `A`, with the coproduct dual to the product of `O`. -/
abbrev IsFiniteDual.coalgebra (h : IsFiniteDual φ) : Coalgebra k A where
  comul := h.comul
  counit := valueAt φ 1
  coassoc := LinearMap.ext fun a => by
    refine eq_of_forall_map_eq (f := valueAt φ) (g := fun p : O × O => LinearMap.mul' k k ∘ₗ
      TensorProduct.map (valueAt φ p.1) (valueAt φ p.2)) h.eq_zero
      (fun t ht => h.eq_of_map_valueAt_eq fun c c' => ?_) fun c p => ?_
    · rw [map_zero, map_zero]
      exact ht (c, c')
    · have e₁ : ∀ t : A ⊗[k] A, LinearMap.mul' k k (TensorProduct.map (valueAt φ c)
          (LinearMap.mul' k k ∘ₗ TensorProduct.map (valueAt φ p.1) (valueAt φ p.2))
          (TensorProduct.assoc k A A A (h.comul.rTensor A t))) =
          LinearMap.mul' k k (TensorProduct.map (valueAt φ (c * p.1)) (valueAt φ p.2) t) :=
        fun t => by
          induction t with
          | zero => simp only [map_zero]
          | add x y hx hy => simp only [map_add, hx, hy]
          | tmul x y =>
            rw [LinearMap.rTensor_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
              ← h.map_valueAt_comul_apply]
            induction h.comul x with
            | zero => simp only [map_zero, TensorProduct.zero_tmul, zero_mul]
            | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, add_mul, hx, hy]
            | tmul x z => simp [mul_assoc]
      have e₂ : ∀ t : A ⊗[k] A, LinearMap.mul' k k (TensorProduct.map (valueAt φ c)
          (LinearMap.mul' k k ∘ₗ TensorProduct.map (valueAt φ p.1) (valueAt φ p.2))
          (h.comul.lTensor A t)) =
          LinearMap.mul' k k (TensorProduct.map (valueAt φ c) (valueAt φ (p.1 * p.2)) t) :=
        fun t => by
          induction t with
          | zero => simp only [map_zero]
          | add x y hx hy => simp only [map_add, hx, hy]
          | tmul x y =>
            simp [h.map_valueAt_comul_apply]
      exact (e₁ _).trans ((h.map_valueAt_comul_apply a _ _).trans
        ((congrArg (fun c => valueAt φ c a) (mul_assoc c p.1 p.2)).trans
          ((h.map_valueAt_comul_apply a _ _).symm.trans (e₂ _).symm)))
  rTensor_counit_comp_comul := LinearMap.ext fun a => by
    have e : ∀ c (t : A ⊗[k] A), valueAt φ c (TensorProduct.lid k A ((valueAt φ 1).rTensor A t)) =
        LinearMap.mul' k k (TensorProduct.map (valueAt φ 1) (valueAt φ c) t) := fun c t => by
      induction t <;> simp_all
    refine (TensorProduct.lid k A).injective (h.eq_of_valueAt_eq fun c => ?_)
    refine (e c _).trans ((h.map_valueAt_comul_apply a _ _).trans ?_)
    simp
  lTensor_counit_comp_comul := LinearMap.ext fun a => by
    have e : ∀ c (t : A ⊗[k] A), valueAt φ c (TensorProduct.rid k A ((valueAt φ 1).lTensor A t)) =
        LinearMap.mul' k k (TensorProduct.map (valueAt φ c) (valueAt φ 1) t) := fun c t => by
      induction t <;> simp_all [mul_comm]
    refine (TensorProduct.rid k A).injective (h.eq_of_valueAt_eq fun c => ?_)
    refine (e c _).trans ((h.map_valueAt_comul_apply a _ _).trans ?_)
    simp

/-- The coproduct is dual to the product of `O`. -/
theorem IsFiniteDual.map_valueAt_comul (h : IsFiniteDual φ) (a : A) (c c' : O) :
    let _ := h.coalgebra
    LinearMap.mul' k k (TensorProduct.map (valueAt φ c) (valueAt φ c') (Coalgebra.comul a)) =
      valueAt φ (c * c') a :=
  h.map_valueAt_comul_apply a c c'

/-- The values of a product. -/
theorem valueAt_mul (c : O) (a b : A) :
    valueAt φ c (a * b) =
      ∑ i ∈ (ℛ k c).index, valueAt φ ((ℛ k c).left i) a * valueAt φ ((ℛ k c).right i) b := by
  refine Eq.trans ?_ ((ℛ k c).convMul_apply (φ a) (φ b))
  rw [← map_mul]
  rfl

/-- The values of the unit. -/
theorem valueAt_one (c : O) : valueAt φ c 1 = Coalgebra.counit c :=
  (congrArg (fun f : WithConv (O →ₗ[k] k) => f c) (map_one φ)).trans (LinearMap.convOne_apply c)

/-- The values of a product in `A ⊗ A`. -/
theorem map_valueAt_mul (c c' : O) (s t : A ⊗[k] A) :
    LinearMap.mul' k k (TensorProduct.map (valueAt φ c) (valueAt φ c') (s * t)) =
      ∑ i ∈ (ℛ k c).index, ∑ j ∈ (ℛ k c').index,
        LinearMap.mul' k k
          (TensorProduct.map (valueAt φ ((ℛ k c).left i)) (valueAt φ ((ℛ k c').left j)) s) *
        LinearMap.mul' k k
          (TensorProduct.map (valueAt φ ((ℛ k c).right i)) (valueAt φ ((ℛ k c').right j)) t) := by
  induction s with
  | zero => simp only [map_zero, zero_mul, Finset.sum_const_zero]
  | add x y hx hy => simp only [map_add, add_mul, hx, hy, Finset.sum_add_distrib]
  | tmul x y =>
    induction t with
    | zero => simp only [map_zero, mul_zero, Finset.sum_const_zero]
    | add z w hz hw => simp only [map_add, mul_add, hz, hw, Finset.sum_add_distrib]
    | tmul z w =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
        valueAt_mul, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _

/-- The values of a product at a product. -/
theorem valueAt_mul_mul (c c' : O) (a b : A) :
    valueAt φ (c * c') (a * b) = ∑ i ∈ (ℛ k c).index, ∑ j ∈ (ℛ k c').index,
      valueAt φ ((ℛ k c).left i * (ℛ k c').left j) a *
        valueAt φ ((ℛ k c).right i * (ℛ k c').right j) b := by
  have e : valueAt φ (c * c') (a * b) = LinearMap.mul' k k
      (TensorProduct.map (φ a).ofConv (φ b).ofConv (Coalgebra.comul (c * c'))) :=
    congrArg (fun f : WithConv (O →ₗ[k] k) => f (c * c')) (map_mul φ a b)
  rw [e, Bialgebra.comul_mul, ← (ℛ k c).eq, ← (ℛ k c').eq, Finset.sum_mul_sum]
  simp only [map_sum, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
    LinearMap.mul'_apply]
  rfl

/-- The antipode. -/
def IsFiniteDual.antipode (h : IsFiniteDual φ) : A →ₗ[k] A where
  toFun a := (h.exists_antipode a).choose
  map_add' a b := h.eq_of_valueAt_eq fun c => by
    rw [map_add, (h.exists_antipode _).choose_spec, (h.exists_antipode _).choose_spec,
      (h.exists_antipode _).choose_spec, map_add]
  map_smul' r a := h.eq_of_valueAt_eq fun c => by
    rw [map_smul, (h.exists_antipode _).choose_spec, (h.exists_antipode _).choose_spec,
      map_smul, RingHom.id_apply]

/-- The values of the antipode. -/
theorem IsFiniteDual.valueAt_antipode (h : IsFiniteDual φ) (a : A) (c : O) :
    valueAt φ c (h.antipode a) = valueAt φ (HopfAlgebra.antipode k c) a :=
  (h.exists_antipode a).choose_spec c

/-- If products of elements of `O` add up to the counit of `c`, the values of the coproduct there
add up to those of the counit. -/
theorem IsFiniteDual.sum_map_valueAt_comul (h : IsFiniteDual φ) (a : A) {c : O} {ι : Type*}
    {s : Finset ι} {f g : ι → O} (hs : ∑ i ∈ s, f i * g i = Coalgebra.counit (R := k) c • 1) :
    ∑ i ∈ s, LinearMap.mul' k k
      (TensorProduct.map (valueAt φ (f i)) (valueAt φ (g i)) (h.comul a)) =
      valueAt φ c (algebraMap k A (valueAt φ 1 a)) := by
  simp only [h.map_valueAt_comul_apply]
  refine (LinearMap.congr_fun (map_sum (valueMap φ) _ _) a |>.trans
    (LinearMap.sum_apply _ _ _)).symm.trans ?_
  rw [hs, map_smul, Algebra.algebraMap_eq_smul_one, map_smul, valueAt_one, smul_eq_mul, mul_comm]
  rfl

/-- **Such an algebra is a Hopf algebra.** -/
abbrev IsFiniteDual.hopfAlgebra (h : IsFiniteDual φ) : HopfAlgebra k A where
  __ := h.coalgebra
  counit_one := (valueAt_one 1).trans Bialgebra.counit_one
  mul_compr₂_counit := LinearMap.ext₂ fun a b => by
    have e : valueAt φ 1 (a * b) = LinearMap.mul' k k
        (TensorProduct.map (φ a).ofConv (φ b).ofConv (Coalgebra.comul 1)) :=
      congrArg (fun f : WithConv (O →ₗ[k] k) => f 1) (map_mul φ a b)
    rw [Bialgebra.comul_one] at e
    exact e
  comul_one := h.eq_of_map_valueAt_eq fun c c' => by
    refine (h.map_valueAt_comul_apply 1 c c').trans ?_
    rw [Algebra.TensorProduct.one_def, TensorProduct.map_tmul, LinearMap.mul'_apply, valueAt_one,
      valueAt_one, valueAt_one, Bialgebra.counit_mul]
  mul_compr₂_comul := LinearMap.ext₂ fun a b => h.eq_of_map_valueAt_eq fun c c' => by
    refine (h.map_valueAt_comul_apply (a * b) c c').trans
      ((valueAt_mul_mul c c' a b).trans ?_)
    refine Eq.trans ?_ (map_valueAt_mul c c' (h.comul a) (h.comul b)).symm
    simp only [h.map_valueAt_comul_apply]
  antipode := h.antipode
  mul_antipode_rTensor_comul := LinearMap.ext fun a => h.eq_of_valueAt_eq fun c => by
    have e : ∀ t : A ⊗[k] A, valueAt φ c (LinearMap.mul' k A (h.antipode.rTensor A t)) =
        ∑ i ∈ (ℛ k c).index, LinearMap.mul' k k (TensorProduct.map
          (valueAt φ (HopfAlgebra.antipode k ((ℛ k c).left i))) (valueAt φ ((ℛ k c).right i)) t) :=
      fun t => by
        induction t with
        | zero => simp only [map_zero, Finset.sum_const_zero]
        | add x y hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib]
        | tmul x y =>
          simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply, valueAt_mul,
            h.valueAt_antipode, TensorProduct.map_tmul]
    exact (e (h.comul a)).trans
      (h.sum_map_valueAt_comul a (HopfAlgebra.sum_antipode_mul_eq_smul (ℛ k c)))
  mul_antipode_lTensor_comul := LinearMap.ext fun a => h.eq_of_valueAt_eq fun c => by
    have e : ∀ t : A ⊗[k] A, valueAt φ c (LinearMap.mul' k A (h.antipode.lTensor A t)) =
        ∑ i ∈ (ℛ k c).index, LinearMap.mul' k k (TensorProduct.map
          (valueAt φ ((ℛ k c).left i)) (valueAt φ (HopfAlgebra.antipode k ((ℛ k c).right i))) t) :=
      fun t => by
        induction t with
        | zero => simp only [map_zero, Finset.sum_const_zero]
        | add x y hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib]
        | tmul x y =>
          simp only [LinearMap.lTensor_tmul, LinearMap.mul'_apply, valueAt_mul,
            h.valueAt_antipode, TensorProduct.map_tmul]
    exact (e (h.comul a)).trans
      (h.sum_map_valueAt_comul a (HopfAlgebra.sum_mul_antipode_eq_smul (ℛ k c)))

end FurtherNotions.PrimitiveClass
