/-
The associated graded bialgebra of a weighted basis.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Graded.Lead
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The associated graded bialgebra of a filtered basis

A filtered basis of a bialgebra is a weighted basis for which the structure maps are filtered.
The leading parts of the structure maps make the space a bialgebra, its associated graded.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.FilteredBasis`: a filtered basis.
* `GarsideBaxter.FiniteGeneration.Pointed.FilteredBasis.Gr`: the associated graded bialgebra.
* `GarsideBaxter.FiniteGeneration.Pointed.FilteredBasis.symbol`: the symbol in one degree.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.FilteredBasis.symbol_mul`,
  `GarsideBaxter.FiniteGeneration.Pointed.FilteredBasis.comul_symbol`: symbols of products and of
  coproducts.
-/

noncomputable section

open TensorProduct Coalgebra

namespace GarsideBaxter.FiniteGeneration.Pointed

open WeightedBasis

/-- A weighted basis of a bialgebra for which the structure maps are filtered. -/
structure FilteredBasis (k A σ : Type*) [Field k] [Ring A] [Bialgebra k A]
    extends WeightedBasis k A σ where
  /-- Weights add under the product. -/
  mul_mem : ∀ i j, basis i * basis j ∈ toWeightedBasis.above (weight i + weight j)
  /-- The coproduct does not lower the weight. -/
  comul_mem : ∀ i, comul (basis i) ∈ (toWeightedBasis.tensor toWeightedBasis).above (weight i)
  /-- The counit kills positive weights. -/
  counit_eq_zero : ∀ i, 0 < weight i → counit (R := k) (basis i) = 0

namespace WeightedBasis

variable {k M N P σ τ υ : Type*} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N]
  [Module k N] [AddCommGroup P] [Module k P] (B : WeightedBasis k M σ) (C : WeightedBasis k N τ)
  (D : WeightedBasis k P υ)

/-- The basis of the field is `1`. -/
theorem scalar_basis (u : Unit) : (scalar k).basis u = 1 := Module.Basis.singleton_apply ..

/-- Tensoring with `1` on the left keeps the weights. -/
theorem isHomogeneous_mk_one :
    B.IsHomogeneous ((scalar k).tensor B) (TensorProduct.mk k k M 1) :=
  isHomogeneous_of_basis (fun i => ((), i)) (fun i => by simp [tensor_basis, scalar_basis])
    fun i => Nat.zero_add _

/-- Tensoring with `1` on the right keeps the weights. -/
theorem isHomogeneous_flip_mk_one :
    B.IsHomogeneous (B.tensor (scalar k)) ((TensorProduct.mk k M k).flip 1) :=
  isHomogeneous_of_basis (fun i => (i, ())) (fun i => by simp [tensor_basis, scalar_basis])
    fun _ => rfl

/-- The left unitor keeps the weights. -/
theorem isHomogeneous_lid :
    ((scalar k).tensor B).IsHomogeneous B (TensorProduct.lid k M).toLinearMap :=
  isHomogeneous_of_basis Prod.snd (fun ⟨_, i⟩ => by simp [tensor_basis, scalar_basis])
    fun i => (Nat.zero_add _).symm

/-- The right unitor keeps the weights. -/
theorem isHomogeneous_rid :
    (B.tensor (scalar k)).IsHomogeneous B (TensorProduct.rid k M).toLinearMap :=
  isHomogeneous_of_basis Prod.fst (fun ⟨i, _⟩ => by simp [tensor_basis, scalar_basis]) fun _ => rfl

/-- The associator keeps the weights. -/
theorem isHomogeneous_assoc :
    ((B.tensor C).tensor D).IsHomogeneous (B.tensor (C.tensor D))
      (TensorProduct.assoc k M N P).toLinearMap :=
  isHomogeneous_of_basis (fun p => (p.1.1, (p.1.2, p.2)))
    (fun ⟨⟨i, j⟩, l⟩ => by simp [tensor_basis])
    fun _ => (Nat.add_assoc ..).symm

/-- The exchange of the middle factors keeps the weights. -/
theorem isHomogeneous_tensorTensorTensorComm :
    ((B.tensor B).tensor (B.tensor B)).IsHomogeneous ((B.tensor B).tensor (B.tensor B))
      (TensorProduct.tensorTensorTensorComm k M M M M).toLinearMap :=
  isHomogeneous_of_basis (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
    (fun ⟨⟨i, j⟩, l, m⟩ => by simp [tensor_basis]) fun _ => Nat.add_add_add_comm ..

end WeightedBasis

namespace FilteredBasis

variable {k A σ : Type*} [Field k] [Ring A] [Bialgebra k A] (D : FilteredBasis k A σ)

/-- The product is filtered. -/
theorem isFiltered_mul :
    (D.tensor D.toWeightedBasis).IsFiltered D.toWeightedBasis (LinearMap.mul' k A) :=
  fun ⟨i, j⟩ => by rw [tensor_basis, LinearMap.mul'_apply]; exact D.mul_mem i j

/-- The unit is filtered. -/
theorem isFiltered_unit : (scalar k).IsFiltered D.toWeightedBasis (Algebra.linearMap k A) :=
  fun _ => D.above_zero ▸ Submodule.mem_top

/-- The coproduct is filtered. -/
theorem isFiltered_comul :
    D.IsFiltered (D.tensor D.toWeightedBasis) (comul (R := k)) := D.comul_mem

/-- The counit is filtered. -/
theorem isFiltered_counit : D.IsFiltered (scalar k) (counit (R := k)) := fun i => by
  rcases Nat.eq_zero_or_pos (D.weight i) with h | h
  · rw [h, above_zero]; exact Submodule.mem_top
  · rw [D.counit_eq_zero i h]; exact Submodule.zero_mem _

/-- The leading part of the product. -/
def grMul : A ⊗[k] A →ₗ[k] A :=
  (D.tensor D.toWeightedBasis).lead D.toWeightedBasis (LinearMap.mul' k A)

/-- The leading part of the unit. -/
def grUnit : k →ₗ[k] A := (scalar k).lead D.toWeightedBasis (Algebra.linearMap k A)

/-- The leading part of the coproduct. -/
def grComul : A →ₗ[k] A ⊗[k] A := D.lead (D.tensor D.toWeightedBasis) (comul (R := k))

/-- The leading part of the counit. -/
def grCounit : A →ₗ[k] k := D.lead (scalar k) (counit (R := k))

/-- The leading part of the product is associative. -/
theorem grMul_assoc : D.grMul ∘ₗ TensorProduct.map D.grMul LinearMap.id =
    D.grMul ∘ₗ TensorProduct.map LinearMap.id D.grMul ∘ₗ
      (TensorProduct.assoc k A A A).toLinearMap := by
  have hid := isHomogeneous_id (B := D.toWeightedBasis)
  have has := isHomogeneous_assoc D.toWeightedBasis D.toWeightedBasis D.toWeightedBasis
  have h : LinearMap.mul' k A ∘ₗ TensorProduct.map (LinearMap.mul' k A) LinearMap.id =
      LinearMap.mul' k A ∘ₗ TensorProduct.map LinearMap.id (LinearMap.mul' k A) ∘ₗ
        (TensorProduct.assoc k A A A).toLinearMap :=
    TensorProduct.ext_threefold fun x y z => by simp [mul_assoc]
  have h' := congrArg (((D.tensor D.toWeightedBasis).tensor D.toWeightedBasis).lead
    D.toWeightedBasis) h
  rwa [lead_comp D.isFiltered_mul (D.isFiltered_mul.map hid.isFiltered),
    lead_comp D.isFiltered_mul ((hid.isFiltered.map D.isFiltered_mul).comp has.isFiltered),
    lead_comp (hid.isFiltered.map D.isFiltered_mul) has.isFiltered,
    lead_map D.isFiltered_mul hid.isFiltered, lead_map hid.isFiltered D.isFiltered_mul,
    hid.lead_eq, has.lead_eq] at h'

/-- The leading part of the unit is a left unit. -/
theorem grMul_unit_left : D.grMul ∘ₗ TensorProduct.map D.grUnit LinearMap.id =
    (TensorProduct.lid k A).toLinearMap := by
  have hid := isHomogeneous_id (B := D.toWeightedBasis)
  have hl := isHomogeneous_lid D.toWeightedBasis
  have h : LinearMap.mul' k A ∘ₗ TensorProduct.map (Algebra.linearMap k A) LinearMap.id =
      (TensorProduct.lid k A).toLinearMap :=
    TensorProduct.ext' fun r x => by simp [Algebra.smul_def]
  have h' := congrArg (((scalar k).tensor D.toWeightedBasis).lead D.toWeightedBasis) h
  rwa [lead_comp D.isFiltered_mul (D.isFiltered_unit.map hid.isFiltered),
    lead_map D.isFiltered_unit hid.isFiltered, hid.lead_eq, hl.lead_eq] at h'

/-- The leading part of the unit is a right unit. -/
theorem grMul_unit_right : D.grMul ∘ₗ TensorProduct.map LinearMap.id D.grUnit =
    (TensorProduct.rid k A).toLinearMap := by
  have hid := isHomogeneous_id (B := D.toWeightedBasis)
  have hl := isHomogeneous_rid D.toWeightedBasis
  have h : LinearMap.mul' k A ∘ₗ TensorProduct.map LinearMap.id (Algebra.linearMap k A) =
      (TensorProduct.rid k A).toLinearMap :=
    TensorProduct.ext' fun x r => by
      simp [Algebra.smul_def, Algebra.commutes]
  have h' := congrArg ((D.tensor (scalar k)).lead D.toWeightedBasis) h
  rwa [lead_comp D.isFiltered_mul (hid.isFiltered.map D.isFiltered_unit),
    lead_map hid.isFiltered D.isFiltered_unit, hid.lead_eq, hl.lead_eq] at h'

/-- The leading part of the coproduct is coassociative. -/
theorem grComul_coassoc :
    (TensorProduct.assoc k A A A).toLinearMap ∘ₗ D.grComul.rTensor A ∘ₗ D.grComul =
      D.grComul.lTensor A ∘ₗ D.grComul := by
  have hid := isHomogeneous_id (B := D.toWeightedBasis)
  have has := isHomogeneous_assoc D.toWeightedBasis D.toWeightedBasis D.toWeightedBasis
  have h : (TensorProduct.assoc k A A A).toLinearMap ∘ₗ
      TensorProduct.map (comul (R := k)) LinearMap.id ∘ₗ comul (R := k) =
        TensorProduct.map LinearMap.id (comul (R := k)) ∘ₗ comul (R := k) := Coalgebra.coassoc
  have h' := congrArg (D.lead (D.tensor (D.tensor D.toWeightedBasis))) h
  rw [lead_comp has.isFiltered ((D.isFiltered_comul.map hid.isFiltered).comp D.isFiltered_comul),
    lead_comp (D.isFiltered_comul.map hid.isFiltered) D.isFiltered_comul,
    lead_comp (hid.isFiltered.map D.isFiltered_comul) D.isFiltered_comul,
    lead_map D.isFiltered_comul hid.isFiltered, lead_map hid.isFiltered D.isFiltered_comul,
    hid.lead_eq, has.lead_eq] at h'
  exact h'

/-- The leading part of the counit is a left counit. -/
theorem grCounit_rTensor :
    D.grCounit.rTensor A ∘ₗ D.grComul = TensorProduct.mk k k A 1 := by
  have hid := isHomogeneous_id (B := D.toWeightedBasis)
  have h : TensorProduct.map (counit (R := k)) LinearMap.id ∘ₗ comul (R := k) =
      TensorProduct.mk k k A 1 := Coalgebra.rTensor_counit_comp_comul
  have h' := congrArg (D.lead ((scalar k).tensor D.toWeightedBasis)) h
  rwa [lead_comp (D.isFiltered_counit.map hid.isFiltered) D.isFiltered_comul,
    lead_map D.isFiltered_counit hid.isFiltered, hid.lead_eq,
    (isHomogeneous_mk_one D.toWeightedBasis).lead_eq] at h'

/-- The leading part of the counit is a right counit. -/
theorem grCounit_lTensor :
    D.grCounit.lTensor A ∘ₗ D.grComul = (TensorProduct.mk k A k).flip 1 := by
  have hid := isHomogeneous_id (B := D.toWeightedBasis)
  have h : TensorProduct.map LinearMap.id (counit (R := k)) ∘ₗ comul (R := k) =
      (TensorProduct.mk k A k).flip 1 := Coalgebra.lTensor_counit_comp_comul
  have h' := congrArg (D.lead (D.tensor (scalar k))) h
  rwa [lead_comp (hid.isFiltered.map D.isFiltered_counit) D.isFiltered_comul,
    lead_map hid.isFiltered D.isFiltered_counit, hid.lead_eq,
    (isHomogeneous_flip_mk_one D.toWeightedBasis).lead_eq] at h'

/-- The leading part of the counit is multiplicative. -/
theorem grCounit_mul : D.grCounit ∘ₗ D.grMul =
    (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map D.grCounit D.grCounit := by
  have hl := isHomogeneous_lid (scalar k)
  have h : counit (R := k) ∘ₗ LinearMap.mul' k A = (TensorProduct.lid k k).toLinearMap ∘ₗ
      TensorProduct.map (counit (R := k)) (counit (R := k)) :=
    TensorProduct.ext' fun x y => by simp
  have h' := congrArg ((D.tensor D.toWeightedBasis).lead (scalar k)) h
  rwa [lead_comp D.isFiltered_counit D.isFiltered_mul,
    lead_comp hl.isFiltered (D.isFiltered_counit.map D.isFiltered_counit),
    lead_map D.isFiltered_counit D.isFiltered_counit, hl.lead_eq] at h'

/-- The leading counit of the leading unit is one. -/
theorem grCounit_unit : D.grCounit ∘ₗ D.grUnit = LinearMap.id := by
  have h : counit (R := k) ∘ₗ Algebra.linearMap k A = LinearMap.id :=
    LinearMap.ext_ring (by simp)
  have h' := congrArg ((scalar k).lead (scalar k)) h
  rwa [lead_comp D.isFiltered_counit D.isFiltered_unit, isHomogeneous_id.lead_eq] at h'

/-- The leading coproduct of the leading unit is its square. -/
theorem grComul_unit : D.grComul ∘ₗ D.grUnit =
    TensorProduct.map D.grUnit D.grUnit ∘ₗ TensorProduct.mk k k k 1 := by
  have hl := isHomogeneous_mk_one (scalar k)
  have h : comul (R := k) ∘ₗ Algebra.linearMap k A =
      TensorProduct.map (Algebra.linearMap k A) (Algebra.linearMap k A) ∘ₗ
        TensorProduct.mk k k k 1 :=
    LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def])
  have h' := congrArg ((scalar k).lead (D.tensor D.toWeightedBasis)) h
  rwa [lead_comp D.isFiltered_comul D.isFiltered_unit,
    lead_comp (D.isFiltered_unit.map D.isFiltered_unit) hl.isFiltered,
    lead_map D.isFiltered_unit D.isFiltered_unit, hl.lead_eq] at h'

/-- The leading part of the coproduct is multiplicative. -/
theorem grComul_mul : D.grComul ∘ₗ D.grMul = TensorProduct.map D.grMul D.grMul ∘ₗ
    (TensorProduct.tensorTensorTensorComm k A A A A).toLinearMap ∘ₗ
      TensorProduct.map D.grComul D.grComul := by
  have ht := isHomogeneous_tensorTensorTensorComm D.toWeightedBasis
  have h : comul (R := k) ∘ₗ LinearMap.mul' k A =
      TensorProduct.map (LinearMap.mul' k A) (LinearMap.mul' k A) ∘ₗ
        (TensorProduct.tensorTensorTensorComm k A A A A).toLinearMap ∘ₗ
          TensorProduct.map (comul (R := k)) (comul (R := k)) :=
    TensorProduct.ext' fun x y => by
      simp only [LinearMap.comp_apply, LinearMap.mul'_apply, Bialgebra.comul_mul,
        TensorProduct.map_tmul]
      generalize comul (R := k) x = s
      generalize comul (R := k) y = t
      induction s with
      | zero => simp
      | add a b ha hb => simp [add_mul, TensorProduct.add_tmul, ha, hb]
      | tmul a b =>
        induction t with
        | zero => simp
        | add c d hc hd => simp [mul_add, TensorProduct.tmul_add, hc, hd]
        | tmul c d => simp
  have h' := congrArg ((D.tensor D.toWeightedBasis).lead (D.tensor D.toWeightedBasis)) h
  rwa [lead_comp D.isFiltered_comul D.isFiltered_mul,
    lead_comp (D.isFiltered_mul.map D.isFiltered_mul)
      (ht.isFiltered.comp (D.isFiltered_comul.map D.isFiltered_comul)),
    lead_comp ht.isFiltered (D.isFiltered_comul.map D.isFiltered_comul),
    lead_map D.isFiltered_mul D.isFiltered_mul, lead_map D.isFiltered_comul D.isFiltered_comul,
    ht.lead_eq] at h'

/-- The associated graded bialgebra of a filtered basis, on the same space. -/
def Gr (_D : FilteredBasis k A σ) : Type _ := A

instance : AddCommGroup D.Gr := inferInstanceAs (AddCommGroup A)

instance : Module k D.Gr := inferInstanceAs (Module k A)

/-- An element as an element of the associated graded. -/
def toGr : A ≃ₗ[k] D.Gr := LinearEquiv.refl k A

/-- The product of the associated graded. -/
def grMulₗ : D.Gr →ₗ[k] D.Gr →ₗ[k] D.Gr := TensorProduct.curry (R := k) D.grMul

instance : Ring D.Gr where
  __ := (inferInstance : AddCommGroup D.Gr)
  mul a b := D.grMulₗ a b
  one := D.toGr (D.grUnit 1)
  left_distrib a b c := map_add (D.grMulₗ a) b c
  right_distrib a b c := LinearMap.map_add₂ D.grMulₗ a b c
  zero_mul b := LinearMap.map_zero₂ D.grMulₗ b
  mul_zero a := map_zero (D.grMulₗ a)
  mul_assoc a b c := LinearMap.congr_fun D.grMul_assoc ((D.toGr.symm a ⊗ₜ D.toGr.symm b) ⊗ₜ
    D.toGr.symm c)
  one_mul a := (LinearMap.congr_fun D.grMul_unit_left (1 ⊗ₜ D.toGr.symm a)).trans (one_smul k a)
  mul_one a := (LinearMap.congr_fun D.grMul_unit_right (D.toGr.symm a ⊗ₜ 1)).trans (one_smul k a)

instance : Algebra k D.Gr :=
  Algebra.ofModule (fun r a b => LinearMap.map_smul₂ D.grMulₗ r a b :)
    fun r a b => (map_smul (D.grMulₗ a) r b :)

instance : Coalgebra k D.Gr where
  comul := D.grComul
  counit := D.grCounit
  coassoc := D.grComul_coassoc
  rTensor_counit_comp_comul := D.grCounit_rTensor
  lTensor_counit_comp_comul := D.grCounit_lTensor

/-- The product of the associated graded. -/
theorem toGr_mul_toGr (a b : A) : D.toGr a * D.toGr b = D.toGr (D.grMul (a ⊗ₜ b)) := rfl

/-- The coproduct of the associated graded. -/
theorem comul_toGr (a : A) : comul (R := k) (D.toGr a) =
    TensorProduct.map D.toGr.toLinearMap D.toGr.toLinearMap (D.grComul a) :=
  (LinearMap.congr_fun TensorProduct.map_id (D.grComul a)).symm

/-- The product of the graded tensor square in terms of the leading product. -/
theorem map_toGr_mul (s t : A ⊗[k] A) :
    TensorProduct.map D.toGr.toLinearMap D.toGr.toLinearMap s *
        TensorProduct.map D.toGr.toLinearMap D.toGr.toLinearMap t =
      TensorProduct.map D.toGr.toLinearMap D.toGr.toLinearMap (TensorProduct.map D.grMul D.grMul
        (TensorProduct.tensorTensorTensorComm k A A A A (s ⊗ₜ t))) := by
  induction s with
  | zero => simp
  | add a b ha hb => simp [add_mul, TensorProduct.add_tmul, ha, hb]
  | tmul a b =>
    induction t with
    | zero => simp
    | add c d hc hd => simp only [map_add, mul_add, TensorProduct.tmul_add, hc, hd]
    | tmul c d => simp [toGr_mul_toGr]

instance : Bialgebra k D.Gr :=
  Bialgebra.mk' k D.Gr
    (LinearMap.congr_fun D.grCounit_unit 1)
    (fun {a b} => (LinearMap.congr_fun D.grCounit_mul (D.toGr.symm a ⊗ₜ D.toGr.symm b)).trans rfl)
    (by
      change comul (R := k) (D.toGr (D.grUnit 1)) = _
      rw [comul_toGr, show D.grComul (D.grUnit 1) = _ from LinearMap.congr_fun D.grComul_unit 1]
      rfl)
    (fun {a b} => by
      obtain ⟨a, rfl⟩ := D.toGr.surjective a
      obtain ⟨b, rfl⟩ := D.toGr.surjective b
      rw [toGr_mul_toGr, comul_toGr, comul_toGr, comul_toGr, map_toGr_mul]
      congr 1
      exact LinearMap.congr_fun D.grComul_mul (a ⊗ₜ b))

instance [Module.Finite k A] : Module.Finite k D.Gr :=
  Module.Finite.equiv D.toGr

/-- The symbol in degree `n`. -/
def symbol (n : ℕ) : A →ₗ[k] D.Gr := D.toGr.toLinearMap ∘ₗ D.part n

/-- A symbol is the part of that weight in the associated graded. -/
theorem symbol_apply (n : ℕ) (a : A) : D.symbol n a = D.toGr (D.part n a) := rfl

/-- **The symbol of a product.** -/
theorem symbol_mul {m n : ℕ} {a b : A} (ha : a ∈ D.above m) (hb : b ∈ D.above n) :
    D.symbol (m + n) (a * b) = D.symbol m a * D.symbol n b := by
  rw [symbol_apply, symbol_apply, symbol_apply, toGr_mul_toGr, ← part_tmul ha hb]
  exact congrArg D.toGr (D.isFiltered_mul.lead_part (tmul_mem_above ha hb)).symm

/-- **The symbol of a coproduct.** -/
theorem comul_symbol {n : ℕ} {a : A} (ha : a ∈ D.above n) :
    comul (R := k) (D.symbol n a) = TensorProduct.map D.toGr.toLinearMap D.toGr.toLinearMap
      ((D.tensor D.toWeightedBasis).part n (comul a)) := by
  rw [symbol_apply, comul_toGr]
  exact congrArg _ (D.isFiltered_comul.lead_part ha)

/-- The counit is kept by the symbol of weight zero. -/
theorem counit_symbol_zero (a : A) :
    counit (R := k) (D.symbol 0 a) = (scalar k).part 0 (counit a) :=
  D.isFiltered_counit.lead_part (D.above_zero ▸ Submodule.mem_top)

/-- The symbol of the unit is the unit. -/
theorem symbol_zero_one : D.symbol 0 1 = 1 := by
  change D.toGr _ = D.toGr (D.grUnit 1)
  refine congrArg D.toGr ?_
  rw [grUnit, ← scalar_basis (k := k) (), lead_basis]
  simp [scalar]
  rfl

end FilteredBasis

end GarsideBaxter.FiniteGeneration.Pointed
