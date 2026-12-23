import Canon.Lemmas.OblomkovRozansky.PairFactorization
import Canon.OblomkovRozansky.KnorrerSlice

/-!
# A factorization for two strands and its reduction

For `GL₂` the potential of `𝒳_2` is `x̃₁ y₁ - x̃₂ y₂`, where `y_k` is the entry of `Y_k` above the
diagonal and `x̃_k` the entry of `g_k⁻¹ X g_k` below it.  So it has the factorization
`[x̃₁, y₁] ⊗ [-y₂, x̃₂]`, and minus the potential of the reduced space has the factorization
`[-y₂, x̃₂]`.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization OblomkovRozansky
open OblomkovRozansky.PairFactorization (pairRep pairRep_apply pairSign pairMap pairMap_apply
  pairObj upperEntry lowerEntry upperEntry_mem lowerEntry_mem strandCharacter strandCharacter_mem
  strandCharacter_rootSubgroup upperEntry_smul lowerEntry_smul potential_two)
open scoped TensorProduct

namespace FurtherTheory.KnorrerPair

/-- The inverse of the character of the first copy is regular. -/
theorem strandCharacter_inv_mem : (fun h => (((strandCharacter 0)⁻¹ h : ℂˣ) : ℂ)) ∈
    equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin 2) ℂ) 2 2 := by
  set E := equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin 2) ℂ) 2 2
  have hl : (fun h : EquivGroup (GL (Fin 2) ℂ) 2 2 => (h.2.2.1 : ℂ)) ∈ E :=
    Algebra.subset_adjoin (Or.inr (by simp))
  have hm : (fun h : EquivGroup (GL (Fin 2) ℂ) 2 2 => (h.2.2.2 : ℂ)) ∈ E :=
    Algebra.subset_adjoin (Or.inr (by simp))
  have h0 : (fun h : EquivGroup (GL (Fin 2) ℂ) 2 2 => (h.2.1 0 : GL (Fin 2) ℂ).val 0 0) ∈ E :=
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, 0, 0), rfl⟩)))
  have h1 : (fun h : EquivGroup (GL (Fin 2) ℂ) 2 2 => ((h.2.1 0 : GL (Fin 2) ℂ).val 1 1)⁻¹) ∈ E :=
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨(0, 1), rfl⟩))
  convert mul_mem (mul_mem h0 h1) (mul_mem (pow_mem hl 2) hm) using 1
  funext h
  simp [strandCharacter]
  ring

/-- The factorization `[x̃₁, y₁]` of the product `x̃₁ y₁`. -/
def firstPair : MixedFactorization (configurationSpace 2 2)
    fun z => lowerEntry 0 z * upperEntry 0 z :=
  pairObj _ (lowerEntry_mem 0) (upperEntry_mem 0) (strandCharacter 0)⁻¹ strandCharacter_inv_mem
    (fun r t => by simp [strandCharacter_rootSubgroup])
    (fun h z => by
      rw [lowerEntry_smul]
      simp
      field_simp)
    (fun h z => by
      have := upperEntry_smul 0 h z
      simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
      field_simp
      linear_combination this)

/-- The factorization `[-y₂, x̃₂]` of the product `-y₂ x̃₂`. -/
def secondPair : MixedFactorization (configurationSpace 2 2)
    fun z => -upperEntry 1 z * lowerEntry 1 z :=
  pairObj _ (a := -upperEntry 1) (Subalgebra.neg_mem _ (upperEntry_mem 1)) (lowerEntry_mem 1)
    (strandCharacter 1) (strandCharacter_mem 1) (strandCharacter_rootSubgroup 1)
    (fun h z => by simpa using upperEntry_smul 1 h z) (lowerEntry_smul 1)

/-- The factorization `[x̃₁, y₁] ⊗ [-y₂, x̃₂]` of the potential. -/
def tensorPair : MixedFactorization (configurationSpace 2 2) (potential 2) :=
  EquivariantFactorization.ofPotentialEqObj
    (fun z => (congrArg (· + _) (mul_comm (lowerEntry 0 z) _)).trans (potential_two z))
    (EquivariantFactorization.tensorObj firstPair secondPair)

/-- The entry of `g⁻¹ X g` below the diagonal. -/
def conjEntry (r : (reducedSpace 2).Point) : ℂ :=
  ((r.g⁻¹).val * r.X * r.g.val) 1 0

/-- The entry is a regular function. -/
theorem conjEntry_mem : conjEntry ∈ (reducedSpace 2).ring :=
  matrixMul_mem (matrixMul_mem (fun i j => by
    simpa [Matrix.coe_units_inv] using matrixInv_mem g_mem_reducedRing detInv_mem_reducedRing i j)
      X_mem_reducedRing) g_mem_reducedRing 1 0

/-- The group fixes the origin of the fibre. -/
theorem smul_zero_fibre (h : EquivGroup Unit 2 2) : h • (0 : strictUpper 2) = 0 :=
  Subtype.ext ((coe_smul_strictUpper h 0).trans (by simp))

/-- The point of the slice over a point of the reduced space with `Y₁ = 0`. -/
abbrev zeroPoint (r : (reducedSpace 2).Point) : (configurationSpace 2 2).Point :=
  slicePoint r (0 : strictUpper 2)

/-- The zero section is equivariant. -/
theorem zeroPoint_smul (h : EquivGroup Unit 2 2) (r : (reducedSpace 2).Point) :
    zeroPoint (h • r) = sliceHom 2 h • zeroPoint r := by
  have h0 : h • (0 : strictUpper 2) = 0 := Subtype.ext ((coe_smul_strictUpper h 0).trans (by simp))
  exact (congrArg (slicePoint (h • r)) h0).symm.trans (slicePoint_smul h r (0 : strictUpper 2))

/-- The factorization `[-y₂, x̃₂]` on the reduced space. -/
def reducedPair : MixedFactorization (reducedSpace 2) fun r => -reducedPotential 2 r :=
  EquivariantFactorization.ofPotentialEqObj (S := reducedSpace 2)
    (F := fun r => -r.Y 0 1 * conjEntry r)
    (fun r => by
      rw [← potential_slicePoint r (0 : strictUpper 2), ← potential_two]
      have : upperEntry 0 (zeroPoint r) = 0 := rfl
      rw [this, zero_mul, zero_add]
      rfl) <|
    pairObj (reducedSpace 2) (a := fun r => -r.Y 0 1) (b := conjEntry)
      (Subalgebra.neg_mem _ (Y_mem_reducedRing 0 1)) conjEntry_mem
      ((strandCharacter 1).comp (sliceHom 2)) (comp_sliceHom_mem (strandCharacter_mem 1))
      (fun r t => by
        rw [MonoidHom.comp_apply, sliceHom_rootSubgroup, map_mul, strandCharacter_rootSubgroup]
        exact Units.ext (by simp [strandCharacter, BorelSpace.groupIncl]))
      (fun h r => by
        have := upperEntry_smul 1 (sliceHom 2 h) (zeroPoint r)
        rw [← zeroPoint_smul] at this
        exact (mul_neg _ _).trans ((congrArg _ this).trans (mul_neg _ _).symm))
      (fun h r => by
        have := lowerEntry_smul 1 (sliceHom 2 h) (zeroPoint r)
        rw [← zeroPoint_smul] at this
        exact this)

/-- The reduced factorization has no corrections. -/
theorem reducedPair_diff_ne (T : Finset (Root 2 2)) (hT : T ≠ ∅) : reducedPair.diff T = 0 := by
  have h : reducedPair.diff = Forms.single ∅ fun r => pairMap (-r.Y 0 1) (conjEntry r) := rfl
  exact (congrFun h T).trans (Forms.single_apply_ne hT _)

/-- The differential of the reduced factorization. -/
theorem reducedPair_diff (r : (reducedSpace 2).Point) (q : ℂ × ℂ) :
    reducedPair.diff ∅ r q = pairMap (-r.Y 0 1) (conjEntry r) q := by
  have h : reducedPair.diff = Forms.single ∅ fun r => pairMap (-r.Y 0 1) (conjEntry r) := rfl
  exact LinearMap.congr_fun (congrFun ((congrFun h ∅).trans (Forms.single_apply_self _ _)) r) q

/-! ### The two parts of a value -/

/-- The part of a value in the first coordinate of the first factor. -/
def fstPart : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ) →ₗ[ℂ] ℂ × ℂ :=
  (TensorProduct.lid ℂ (ℂ × ℂ)).toLinearMap.comp ((LinearMap.fst ℂ ℂ ℂ).rTensor (ℂ × ℂ))

/-- The first part of a pure tensor. -/
theorem fstPart_tmul (p q : ℂ × ℂ) : fstPart (p ⊗ₜ[ℂ] q) = p.1 • q :=
  rfl

/-- The part of a value in the second coordinate of the first factor. -/
def sndPart : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ) →ₗ[ℂ] ℂ × ℂ :=
  (TensorProduct.lid ℂ (ℂ × ℂ)).toLinearMap.comp ((LinearMap.snd ℂ ℂ ℂ).rTensor (ℂ × ℂ))

/-- The second part of a pure tensor. -/
theorem sndPart_tmul (p q : ℂ × ℂ) : sndPart (p ⊗ₜ[ℂ] q) = p.2 • q :=
  rfl

/-- A vector of the tensor product from its two parts. -/
theorem eq_parts (w : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) :
    ((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ] fstPart w + ((0, 1) : ℂ × ℂ) ⊗ₜ[ℂ] sndPart w = w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    rw [fstPart_tmul, sndPart_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
      ← TensorProduct.add_tmul]
    simp
  | add x y hx hy =>
    rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add, add_add_add_comm, hx, hy]

/-- A vector of the tensor product is determined by its two parts. -/
theorem ext_parts {w w' : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)} (h : fstPart w = fstPart w')
    (h' : sndPart w = sndPart w') : w = w' := by
  rw [← eq_parts w, h, h', eq_parts]

/-- The differential of a pair is odd. -/
theorem pairSign_pairMap (a b : ℂ) (q : ℂ × ℂ) :
    pairSign (pairMap a b q) = -pairMap a b (pairSign q) := by
  simp [pairSign, pairMap_apply]

/-- The parity of a pair is an involution. -/
theorem pairSign_pairSign (q : ℂ × ℂ) : pairSign (pairSign q) = q := by
  simp [pairSign]

/-- The factorization has no corrections. -/
theorem tensorPair_diff_ne {T : Finset (Root 2 2)} (hT : T ≠ ∅) : tensorPair.diff T = 0 := by
  funext z
  refine TensorProduct.ext' fun p q => ?_
  show (Forms.single ∅ (fun y => pairMap (lowerEntry 0 y) (upperEntry 0 y)) T z).rTensor (ℂ × ℂ)
      (p ⊗ₜ[ℂ] q) + TensorProduct.map (pairSign ^ (1 + (T.card : ℤ)).natAbs)
    (Forms.single ∅ (fun y => pairMap ((-upperEntry 1) y) (lowerEntry 1 y)) T z) (p ⊗ₜ[ℂ] q) = 0
  rw [Forms.single_apply_ne hT, Forms.single_apply_ne hT]
  simp

/-- The differential on a pure tensor. -/
theorem tensorPair_diff (z : (configurationSpace 2 2).Point) (p q : ℂ × ℂ) :
    tensorPair.diff ∅ z (p ⊗ₜ[ℂ] q) =
      pairMap (lowerEntry 0 z) (upperEntry 0 z) p ⊗ₜ[ℂ] q +
        pairSign p ⊗ₜ[ℂ] pairMap (-upperEntry 1 z) (lowerEntry 1 z) q := by
  show (Forms.single ∅ (fun y => pairMap (lowerEntry 0 y) (upperEntry 0 y)) ∅ z).rTensor (ℂ × ℂ)
      (p ⊗ₜ[ℂ] q) + TensorProduct.map (pairSign ^ 1)
    (Forms.single ∅ (fun y => pairMap ((-upperEntry 1) y) (lowerEntry 1 y)) ∅ z) (p ⊗ₜ[ℂ] q) = _
  rw [Forms.single_apply_self, Forms.single_apply_self, pow_one]
  rfl

/-- On the slice the differential goes from the first coordinate of the first factor to the second,
by multiplication with `y₁`. -/
theorem diff_slicePoint (r : (reducedSpace 2).Point) (A : strictUpper 2)
    (w : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) :
    fstPart (tensorPair.diff ∅ (slicePoint r A) w) =
        pairMap (-r.Y 0 1) (conjEntry r) (fstPart w) ∧
      sndPart (tensorPair.diff ∅ (slicePoint r A) w) =
        A.1 0 1 • fstPart w - pairMap (-r.Y 0 1) (conjEntry r) (sndPart w) := by
  have hX : lowerEntry 0 (slicePoint r A) = 0 := by
    have : r.X 1 0 = 0 := r.upper (by decide)
    simpa [lowerEntry, slicePoint] using this
  have e : (tensorPair.diff ∅ (slicePoint r A) : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ) →ₗ[ℂ] _) =
      TensorProduct.map (pairMap 0 (A.1 0 1)) LinearMap.id +
        TensorProduct.map pairSign (pairMap (-r.Y 0 1) (conjEntry r)) :=
    TensorProduct.ext' fun p q => by
      refine (tensorPair_diff _ p q).trans ?_
      rw [hX]
      rfl
  constructor
  · have h : fstPart.comp (TensorProduct.map (pairMap 0 (A.1 0 1)) LinearMap.id +
        TensorProduct.map pairSign (pairMap (-r.Y 0 1) (conjEntry r))) =
        (pairMap (-r.Y 0 1) (conjEntry r)).comp fstPart := TensorProduct.ext' fun p q => by
      simp [fstPart_tmul, pairMap_apply, pairSign]
    exact (congrArg fstPart (LinearMap.congr_fun e w)).trans (LinearMap.congr_fun h w)
  · have h : sndPart.comp (TensorProduct.map (pairMap 0 (A.1 0 1)) LinearMap.id +
        TensorProduct.map pairSign (pairMap (-r.Y 0 1) (conjEntry r))) =
        A.1 0 1 • fstPart - (pairMap (-r.Y 0 1) (conjEntry r)).comp sndPart :=
      TensorProduct.ext' fun p q => by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add,
          TensorProduct.map_tmul, map_smul, fstPart_tmul, sndPart_tmul, pairMap_apply, pairSign,
          LinearMap.prodMap_apply, LinearMap.neg_apply, LinearMap.id_apply, smul_smul, neg_smul,
          sub_eq_add_neg]
    exact (congrArg sndPart (LinearMap.congr_fun e w)).trans (LinearMap.congr_fun h w)

end FurtherTheory.KnorrerPair
