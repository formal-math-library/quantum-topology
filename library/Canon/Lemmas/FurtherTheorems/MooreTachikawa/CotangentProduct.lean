/-
The cotangent bundle of a product of groups.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentBracket
import Canon.FurtherTheorems.MooreTachikawa.Product

/-!
# The cotangent bundle of a product of groups

The Lie algebra of a product of groups is the sum of those of the factors, so functions on the
cotangent bundle of the product are functions on the product of the cotangent bundles.  This
identification respects the brackets, the actions, the moment maps and the scalings.

## Main results

* `FurtherTheorems.MooreTachikawa.Correspondence.IsCotangent.prod`: the product of the cotangent
  bundles of two groups is the cotangent bundle of their product.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup
open LaurentPolynomial (T)

namespace FurtherTheorems.MooreTachikawa

variable {G H : ComplexAlgebraicGroup}

/-- The inclusion of the first factor of a product of groups, on functions. -/
def inFst (G H : ComplexAlgebraicGroup) : (prodGroup G H).functions →ₐc[ℂ] G.functions :=
  (Bialgebra.TensorProduct.rid ℂ ℂ G.functions : _ →ₐc[ℂ] _).comp
    (Bialgebra.TensorProduct.map (BialgHom.id ℂ G.functions)
      (Bialgebra.counitBialgHom ℂ H.functions))

/-- The inclusion of the second factor of a product of groups, on functions. -/
def inSnd (G H : ComplexAlgebraicGroup) : (prodGroup G H).functions →ₐc[ℂ] H.functions :=
  (Bialgebra.TensorProduct.lid ℂ H.functions : _ →ₐc[ℂ] _).comp
    (Bialgebra.TensorProduct.map (Bialgebra.counitBialgHom ℂ G.functions)
      (BialgHom.id ℂ H.functions))

@[simp]
theorem inFst_fst (f : G.functions) : inFst G H (fst G H f) = f := by
  rw [fst_apply]
  refine (show inFst G H (f ⊗ₜ[ℂ] (1 : H.functions)) =
    Coalgebra.counit (R := ℂ) (1 : H.functions) • f from rfl).trans ?_
  rw [Bialgebra.counit_one, one_smul]

@[simp]
theorem inFst_snd (f : H.functions) :
    inFst G H (snd G H f) = algebraMap ℂ G.functions (Coalgebra.counit (R := ℂ) f) := by
  rw [snd_apply, Algebra.algebraMap_eq_smul_one]
  rfl

@[simp]
theorem inSnd_snd (f : H.functions) : inSnd G H (snd G H f) = f := by
  rw [snd_apply]
  refine (show inSnd G H ((1 : G.functions) ⊗ₜ[ℂ] f) =
    Coalgebra.counit (R := ℂ) (1 : G.functions) • f from rfl).trans ?_
  rw [Bialgebra.counit_one, one_smul]

@[simp]
theorem inSnd_fst (f : G.functions) :
    inSnd G H (fst G H f) = algebraMap ℂ H.functions (Coalgebra.counit (R := ℂ) f) := by
  rw [fst_apply, Algebra.algebraMap_eq_smul_one]
  rfl

/-- The first component of a tangent vector of the first factor. -/
theorem map_fst_map_inFst (ξ : G.LieAlg) :
    PointDerivation.map (fst G H) (PointDerivation.map (inFst G H) ξ) = ξ :=
  PointDerivation.ext fun f ↦ by
    rw [PointDerivation.toForm_map, PointDerivation.toForm_map, inFst_fst]

/-- The second component of a tangent vector of the second factor. -/
theorem map_snd_map_inSnd (η : H.LieAlg) :
    PointDerivation.map (snd G H) (PointDerivation.map (inSnd G H) η) = η :=
  PointDerivation.ext fun f ↦ by
    rw [PointDerivation.toForm_map, PointDerivation.toForm_map, inSnd_snd]

theorem toForm_algebraMap {A : Type} [CommRing A] [HopfAlgebra ℂ A] (ξ : PointDerivation ℂ A)
    (c : ℂ) : PointDerivation.toForm ℂ A ξ (algebraMap ℂ A c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one, smul_zero]

theorem map_snd_map_inFst (ξ : G.LieAlg) :
    PointDerivation.map (snd G H) (PointDerivation.map (inFst G H) ξ) = 0 :=
  PointDerivation.ext fun f ↦ by
    rw [PointDerivation.toForm_map, PointDerivation.toForm_map, inFst_snd, toForm_algebraMap,
      map_zero, LinearMap.zero_apply]

theorem map_fst_map_inSnd (η : H.LieAlg) :
    PointDerivation.map (fst G H) (PointDerivation.map (inSnd G H) η) = 0 :=
  PointDerivation.ext fun f ↦ by
    rw [PointDerivation.toForm_map, PointDerivation.toForm_map, inSnd_fst, toForm_algebraMap,
      map_zero, LinearMap.zero_apply]

/-- A tangent vector of a product with vanishing components vanishes. -/
theorem prodGroup_lieAlg_ext {ζ ζ' : (prodGroup G H).LieAlg}
    (h : PointDerivation.map (fst G H) ζ = PointDerivation.map (fst G H) ζ')
    (h' : PointDerivation.map (snd G H) ζ = PointDerivation.map (snd G H) ζ') : ζ = ζ' := by
  refine PointDerivation.ext fun u ↦ ?_
  induction u using prodGroup_induction with
  | zero => rw [map_zero, map_zero]
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | mul f f' => rw [toForm_fst_mul_snd, toForm_fst_mul_snd, h, h']

/-- The Lie algebra of a product of groups is the sum of those of the factors. -/
theorem map_inFst_add_map_inSnd (ζ : (prodGroup G H).LieAlg) :
    PointDerivation.map (inFst G H) (PointDerivation.map (fst G H) ζ) +
      PointDerivation.map (inSnd G H) (PointDerivation.map (snd G H) ζ) = ζ :=
  prodGroup_lieAlg_ext
    (by rw [map_add, map_fst_map_inFst, map_fst_map_inSnd, add_zero])
    (by rw [map_add, map_snd_map_inFst, map_snd_map_inSnd, zero_add])

section Hom

variable {A A' : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing A'] [HopfAlgebra ℂ A']

/-- A homomorphism of groups intertwines left translations. -/
theorem apply_leftShift_comp (φ : A →ₐc[ℂ] A') (g : A' →ₐ[ℂ] ℂ) (f : A) :
    φ (leftShift (g.comp (φ : A →ₐ[ℂ] A')) f) = leftShift g (φ f) := by
  simp only [leftShift, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, AlgEquiv.coe_toAlgHom,
    ← CoalgHomClass.map_comp_comul_apply φ f]
  induction Coalgebra.comul (R := ℂ) f using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

/-- A homomorphism of groups intertwines right translations. -/
theorem apply_rightShift_comp (φ : A →ₐc[ℂ] A') (g : A' →ₐ[ℂ] ℂ) (f : A) :
    φ (rightShift (g.comp (φ : A →ₐ[ℂ] A')) f) = rightShift g (φ f) := by
  simp only [rightShift, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, AlgEquiv.coe_toAlgHom,
    ← CoalgHomClass.map_comp_comul_apply φ f]
  induction Coalgebra.comul (R := ℂ) f using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

/-- A homomorphism of groups intertwines left-invariant derivations. -/
theorem apply_leftInvariant_map (φ : A →ₐc[ℂ] A') (ξ : PointDerivation ℂ A') (f : A) :
    φ (PointDerivation.leftInvariant (PointDerivation.map φ ξ) f) =
      PointDerivation.leftInvariant ξ (φ f) := by
  simp only [PointDerivation.leftInvariant_apply, ← CoalgHomClass.map_comp_comul_apply φ f]
  induction Coalgebra.comul (R := ℂ) f using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, TensorProduct.map_tmul,
      PointDerivation.toForm_map]
    rfl

end Hom

/-- The map of cotangent functions of a homomorphism with a section. -/
def cotangentMap {K : ComplexAlgebraicGroup} (φ : G.functions →ₐc[ℂ] K.functions)
    (ψ : K.functions →ₐc[ℂ] G.functions) : G.CotangentFunctions →ₐ[ℂ] K.CotangentFunctions :=
  Algebra.TensorProduct.map (φ : G.functions →ₐ[ℂ] K.functions)
    (SymmetricAlgebra.lift (SymmetricAlgebra.ι ℂ K.LieAlg ∘ₗ (PointDerivation.map ψ).toLinearMap))

theorem cotangentMap_base {K : ComplexAlgebraicGroup} (φ : G.functions →ₐc[ℂ] K.functions)
    (ψ : K.functions →ₐc[ℂ] G.functions) (f : G.functions) :
    cotangentMap φ ψ (baseFunction f) = baseFunction (φ f) := by
  rw [baseFunction, cotangentMap, Algebra.TensorProduct.map_tmul, map_one]
  rfl

theorem cotangentMap_fibre {K : ComplexAlgebraicGroup} (φ : G.functions →ₐc[ℂ] K.functions)
    (ψ : K.functions →ₐc[ℂ] G.functions) (ξ : G.LieAlg) :
    cotangentMap φ ψ (fibreFunction ξ) = fibreFunction (PointDerivation.map ψ ξ) := by
  rw [fibreFunction, cotangentMap, Algebra.TensorProduct.map_tmul, map_one,
    SymmetricAlgebra.lift_ι_apply]
  rfl

section Cotangent

variable {S : Correspondence G G} {S' : Correspondence H H}
  (e : G.CotangentFunctions ≃ₐ[ℂ] S.carrier) (e' : H.CotangentFunctions ≃ₐ[ℂ] S'.carrier)

/-- The linear functions on the fibres of the cotangent bundle of a product of groups, as functions
on the product of the cotangent bundles. -/
def prodFibre : (prodGroup G H).LieAlg →ₗ[ℂ] S.carrier ⊗[ℂ] S'.carrier :=
  (TensorProduct.mk ℂ S.carrier S'.carrier).flip 1 ∘ₗ e.toLinearMap ∘ₗ
      TensorProduct.mk ℂ G.functions _ 1 ∘ₗ SymmetricAlgebra.ι ℂ G.LieAlg ∘ₗ
        (PointDerivation.map (fst G H)).toLinearMap +
    TensorProduct.mk ℂ S.carrier S'.carrier 1 ∘ₗ e'.toLinearMap ∘ₗ
      TensorProduct.mk ℂ H.functions _ 1 ∘ₗ SymmetricAlgebra.ι ℂ H.LieAlg ∘ₗ
        (PointDerivation.map (snd G H)).toLinearMap

/-- The functions on the cotangent bundle of a product of groups, as functions on the product of the
cotangent bundles. -/
def cotangentProdHom : (prodGroup G H).CotangentFunctions →ₐ[ℂ] S.carrier ⊗[ℂ] S'.carrier :=
  Algebra.TensorProduct.productMap
    (prodGroupLift
      (Algebra.TensorProduct.includeLeft.comp (e.toAlgHom.comp Algebra.TensorProduct.includeLeft))
      (Algebra.TensorProduct.includeRight.comp
        (e'.toAlgHom.comp Algebra.TensorProduct.includeLeft)))
    (SymmetricAlgebra.lift (prodFibre e e'))

theorem cotangentProdHom_fst (f : G.functions) :
    cotangentProdHom e e' (baseFunction (fst G H f)) = e (baseFunction f) ⊗ₜ 1 :=
  (Algebra.TensorProduct.productMap_left_apply _ _ _).trans (prodGroupLift_fst _ _ f)

theorem cotangentProdHom_snd (f : H.functions) :
    cotangentProdHom e e' (baseFunction (snd G H f)) = 1 ⊗ₜ e' (baseFunction f) :=
  (Algebra.TensorProduct.productMap_left_apply _ _ _).trans (prodGroupLift_snd _ _ f)

theorem cotangentProdHom_fibre (ζ : (prodGroup G H).LieAlg) :
    cotangentProdHom e e' (fibreFunction ζ) =
      e (fibreFunction (PointDerivation.map (fst G H) ζ)) ⊗ₜ 1 +
        1 ⊗ₜ e' (fibreFunction (PointDerivation.map (snd G H) ζ)) :=
  (Algebra.TensorProduct.productMap_right_apply _ _ _).trans (SymmetricAlgebra.lift_ι_apply _ ζ)

/-- The functions on the product of two cotangent bundles, as functions on the cotangent bundle of
the product. -/
def cotangentProdInv : S.carrier ⊗[ℂ] S'.carrier →ₐ[ℂ] (prodGroup G H).CotangentFunctions :=
  Algebra.TensorProduct.productMap
    ((cotangentMap (fst G H) (inFst G H)).comp e.symm.toAlgHom)
    ((cotangentMap (snd G H) (inSnd G H)).comp e'.symm.toAlgHom)

theorem cotangentProdInv_left (x : G.CotangentFunctions) :
    cotangentProdInv e e' (e x ⊗ₜ 1) = cotangentMap (fst G H) (inFst G H) x :=
  (Algebra.TensorProduct.productMap_left_apply _ _ _).trans
    (congrArg _ (e.symm_apply_apply x))

theorem cotangentProdInv_right (x : H.CotangentFunctions) :
    cotangentProdInv e e' (1 ⊗ₜ e' x) = cotangentMap (snd G H) (inSnd G H) x :=
  (Algebra.TensorProduct.productMap_right_apply _ _ _).trans
    (congrArg _ (e'.symm_apply_apply x))

theorem cotangentProdHom_cotangentMap_fst (x : G.CotangentFunctions) :
    cotangentProdHom e e' (cotangentMap (fst G H) (inFst G H) x) = e x ⊗ₜ 1 := by
  refine DFunLike.congr_fun (cotangentFunctions_algHom_ext
    (F := (cotangentProdHom e e').comp (cotangentMap (fst G H) (inFst G H)))
    (F' := Algebra.TensorProduct.includeLeft.comp e.toAlgHom) (fun f ↦ ?_) fun η ↦ ?_) x
  · exact (congrArg _ (cotangentMap_base _ _ f)).trans (cotangentProdHom_fst e e' f)
  · refine (congrArg _ (cotangentMap_fibre _ _ η)).trans ((cotangentProdHom_fibre e e' _).trans ?_)
    rw [map_fst_map_inFst, map_snd_map_inFst, fibreFunction, fibreFunction, map_zero, tmul_zero,
      map_zero, tmul_zero, add_zero]
    rfl

theorem cotangentProdHom_cotangentMap_snd (x : H.CotangentFunctions) :
    cotangentProdHom e e' (cotangentMap (snd G H) (inSnd G H) x) = 1 ⊗ₜ e' x := by
  refine DFunLike.congr_fun (cotangentFunctions_algHom_ext
    (F := (cotangentProdHom e e').comp (cotangentMap (snd G H) (inSnd G H)))
    (F' := Algebra.TensorProduct.includeRight.comp e'.toAlgHom) (fun f ↦ ?_) fun η ↦ ?_) x
  · exact (congrArg _ (cotangentMap_base _ _ f)).trans (cotangentProdHom_snd e e' f)
  · refine (congrArg _ (cotangentMap_fibre _ _ η)).trans ((cotangentProdHom_fibre e e' _).trans ?_)
    rw [map_fst_map_inSnd, map_snd_map_inSnd, fibreFunction, fibreFunction, map_zero, tmul_zero,
      map_zero, zero_tmul, zero_add]
    rfl

/-- The cotangent bundle of a product of groups is the product of the cotangent bundles. -/
def cotangentProd : (prodGroup G H).CotangentFunctions ≃ₐ[ℂ] S.carrier ⊗[ℂ] S'.carrier :=
  AlgEquiv.ofAlgHom (cotangentProdHom e e') (cotangentProdInv e e')
    (Algebra.TensorProduct.ext
      (AlgHom.ext fun a ↦ by
        obtain ⟨x, rfl⟩ := e.surjective a
        exact (congrArg (cotangentProdHom e e') (cotangentProdInv_left e e' x)).trans
          (cotangentProdHom_cotangentMap_fst e e' x))
      (AlgHom.ext fun a ↦ by
        obtain ⟨x, rfl⟩ := e'.surjective a
        exact (congrArg (cotangentProdHom e e') (cotangentProdInv_right e e' x)).trans
          (cotangentProdHom_cotangentMap_snd e e' x)))
    (cotangentFunctions_algHom_ext
      (DFunLike.congr_fun (prodGroup_algHom_ext
        (φ := ((cotangentProdInv e e').comp (cotangentProdHom e e')).comp
          Algebra.TensorProduct.includeLeft)
        (ψ := Algebra.TensorProduct.includeLeft)
        (fun f ↦ (congrArg (cotangentProdInv e e') (cotangentProdHom_fst e e' f)).trans
          ((cotangentProdInv_left e e' _).trans (cotangentMap_base _ _ f)))
        fun f ↦ (congrArg (cotangentProdInv e e') (cotangentProdHom_snd e e' f)).trans
          ((cotangentProdInv_right e e' _).trans (cotangentMap_base _ _ f))))
      fun ζ ↦ (congrArg (cotangentProdInv e e') (cotangentProdHom_fibre e e' ζ)).trans (by
        rw [map_add, cotangentProdInv_left, cotangentProdInv_right, cotangentMap_fibre,
          cotangentMap_fibre, ← tmul_add, ← map_add, map_inFst_add_map_inSnd]
        rfl))

theorem cotangentProd_fst (f : G.functions) :
    cotangentProd e e' (baseFunction (fst G H f)) = e (baseFunction f) ⊗ₜ 1 :=
  cotangentProdHom_fst e e' f

theorem cotangentProd_snd (f : H.functions) :
    cotangentProd e e' (baseFunction (snd G H f)) = 1 ⊗ₜ e' (baseFunction f) :=
  cotangentProdHom_snd e e' f

theorem cotangentProd_base (f : G.functions) (f' : H.functions) :
    cotangentProd e e' (baseFunction (fst G H f * snd G H f')) =
      e (baseFunction f) ⊗ₜ e' (baseFunction f') := by
  have h : baseFunction (fst G H f * snd G H f') =
      baseFunction (fst G H f) * baseFunction (snd G H f') := by
    rw [baseFunction, baseFunction, baseFunction, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  rw [h, map_mul, cotangentProd_fst, cotangentProd_snd, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul]

theorem cotangentProd_fibre (ζ : (prodGroup G H).LieAlg) :
    cotangentProd e e' (fibreFunction ζ) =
      e (fibreFunction (PointDerivation.map (fst G H) ζ)) ⊗ₜ 1 +
        1 ⊗ₜ e' (fibreFunction (PointDerivation.map (snd G H) ζ)) :=
  cotangentProdHom_fibre e e' ζ

/-- Functions on the group inside the functions on the product of the cotangent bundles. -/
def baseHom : (prodGroup G H).functions →ₐ[ℂ] S.carrier ⊗[ℂ] S'.carrier :=
  (cotangentProd e e').toAlgHom.comp Algebra.TensorProduct.includeLeft

theorem baseHom_apply (f : (prodGroup G H).functions) :
    baseHom e e' f = cotangentProd e e' (baseFunction f) :=
  rfl

variable {e e'}

theorem prod_bracket_base (he : S.IsTrivialization e) (he' : S'.IsTrivialization e')
    (f f' : (prodGroup G H).functions) :
    (S.poisson.tensorProduct S'.poisson).bracket (cotangentProd e e' (baseFunction f))
      (cotangentProd e e' (baseFunction f')) = 0 := by
  rw [← baseHom_apply, ← baseHom_apply]
  induction f using prodGroup_induction with
  | zero => rw [map_zero, map_zero, LinearMap.zero_apply]
  | add u v hu hv => rw [map_add, map_add, LinearMap.add_apply, hu, hv, add_zero]
  | mul f g =>
    induction f' using prodGroup_induction with
    | zero => rw [map_zero, map_zero]
    | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
    | mul f' g' =>
      rw [baseHom_apply, baseHom_apply, cotangentProd_base, cotangentProd_base,
        PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul, he.bracket_base,
        he'.bracket_base, zero_tmul, tmul_zero, add_zero]

theorem prod_bracket_fibre_base (he : S.IsTrivialization e) (he' : S'.IsTrivialization e')
    (ζ : (prodGroup G H).LieAlg) (f : (prodGroup G H).functions) :
    (S.poisson.tensorProduct S'.poisson).bracket (cotangentProd e e' (fibreFunction ζ))
      (cotangentProd e e' (baseFunction f)) =
        -cotangentProd e e' (baseFunction (PointDerivation.leftInvariant ζ f)) := by
  rw [← baseHom_apply, ← baseHom_apply]
  induction f using prodGroup_induction with
  | zero => rw [map_zero, map_zero, map_zero, map_zero, neg_zero]
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv, neg_add]
  | mul f g =>
    have h : PointDerivation.leftInvariant ζ (fst G H f * snd G H g) =
        fst G H f * snd G H (PointDerivation.leftInvariant (PointDerivation.map (snd G H) ζ) g) +
          fst G H (PointDerivation.leftInvariant (PointDerivation.map (fst G H) ζ) f) *
            snd G H g := by
      rw [Derivation.leibniz, ← apply_leftInvariant_map, ← apply_leftInvariant_map, smul_eq_mul,
        smul_eq_mul, mul_comm (snd G H g)]
    have h₁ := fun a ↦ (HamiltonianAction.bracket_one S.poisson a).1
    have h₂ := fun a ↦ (HamiltonianAction.bracket_one S'.poisson a).1
    rw [h, map_add (baseHom e e'), baseHom_apply, baseHom_apply, baseHom_apply, cotangentProd_base,
      cotangentProd_base, cotangentProd_base, cotangentProd_fibre, map_add, LinearMap.add_apply,
      PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul,
      PoissonAlgebra.tensorProductBracket_tmul, he.bracket_fibre_base, he'.bracket_fibre_base, h₁,
      h₂, zero_tmul, tmul_zero, add_zero, zero_add, one_mul, one_mul, neg_tmul, tmul_neg, neg_add,
      add_comm]
    rfl

theorem prod_bracket_fibre (he : S.IsTrivialization e) (he' : S'.IsTrivialization e')
    (ζ ζ' : (prodGroup G H).LieAlg) :
    (S.poisson.tensorProduct S'.poisson).bracket (cotangentProd e e' (fibreFunction ζ))
      (cotangentProd e e' (fibreFunction ζ')) = -cotangentProd e e' (fibreFunction ⁅ζ, ζ'⁆) := by
  have h₁ := fun a ↦ (HamiltonianAction.bracket_one S.poisson a).1
  have h₂ := fun a ↦ (HamiltonianAction.bracket_one S'.poisson a).1
  have k₁ := fun a ↦ (HamiltonianAction.bracket_one S.poisson a).2
  have k₂ := fun a ↦ (HamiltonianAction.bracket_one S'.poisson a).2
  simp only [cotangentProd_fibre, map_add, LinearMap.add_apply, PoissonAlgebra.tensorProduct,
    PoissonAlgebra.tensorProductBracket_tmul, he.bracket_fibre, he'.bracket_fibre, LieHom.map_lie,
    h₁, h₂, k₁, k₂, zero_tmul, tmul_zero, add_zero, zero_add, one_mul, mul_one, neg_tmul, tmul_neg,
    neg_add]

theorem prod_source_base (he : S.IsTrivialization e) (he' : S'.IsTrivialization e')
    (p : (prodGroup G H).Point) (f : (prodGroup G H).functions) :
    (externalAction S.source S'.source).act p (cotangentProd e e' (baseFunction f)) =
      cotangentProd e e' (baseFunction (leftShift (pointInv p) f)) := by
  refine DFunLike.congr_fun (prodGroup_algHom_ext
    (φ := ((externalAction S.source S'.source).act p).comp (baseHom e e'))
    (ψ := (baseHom e e').comp (leftShift (pointInv p))) (fun f ↦ ?_) fun f ↦ ?_) f
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, baseHom_apply, baseHom_apply, externalAction_act,
      cotangentProd_fst, Algebra.TensorProduct.map_tmul, map_one, he.source_base,
      ← apply_leftShift_comp, cotangentProd_fst, ← StatementNotions.pointInv_comp]
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, baseHom_apply, baseHom_apply, externalAction_act,
      cotangentProd_snd, Algebra.TensorProduct.map_tmul, map_one, he'.source_base,
      ← apply_leftShift_comp, cotangentProd_snd, ← StatementNotions.pointInv_comp]

theorem prod_target_base (he : S.IsTrivialization e) (he' : S'.IsTrivialization e')
    (p : (prodGroup G H).Point) (f : (prodGroup G H).functions) :
    (externalAction S.target S'.target).act p (cotangentProd e e' (baseFunction f)) =
      cotangentProd e e' (baseFunction (rightShift p f)) := by
  refine DFunLike.congr_fun (prodGroup_algHom_ext
    (φ := ((externalAction S.target S'.target).act p).comp (baseHom e e'))
    (ψ := (baseHom e e').comp (rightShift p)) (fun f ↦ ?_) fun f ↦ ?_) f
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, baseHom_apply, baseHom_apply, externalAction_act,
      cotangentProd_fst, Algebra.TensorProduct.map_tmul, map_one, he.target_base,
      ← apply_rightShift_comp, cotangentProd_fst]
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, baseHom_apply, baseHom_apply, externalAction_act,
      cotangentProd_snd, Algebra.TensorProduct.map_tmul, map_one, he'.target_base,
      ← apply_rightShift_comp, cotangentProd_snd]

theorem prod_source_fibre (he : S.IsTrivialization e) (he' : S'.IsTrivialization e')
    (p : (prodGroup G H).Point) (ζ : (prodGroup G H).LieAlg) :
    (externalAction S.source S'.source).act p (cotangentProd e e' (fibreFunction ζ)) =
      cotangentProd e e' (fibreFunction ζ) := by
  simp only [externalAction_act, cotangentProd_fibre, map_add, Algebra.TensorProduct.map_tmul,
    map_one, he.source_fibre, he'.source_fibre]

theorem prod_target_fibre (he : S.IsTrivialization e) (he' : S'.IsTrivialization e')
    (p : (prodGroup G H).Point) (ζ : (prodGroup G H).LieAlg) :
    (externalAction S.target S'.target).act p (cotangentProd e e' (fibreFunction ζ)) =
      cotangentProd e e' (fibreFunction (PointDerivation.adjoint p ζ)) := by
  simp only [externalAction_act, cotangentProd_fibre, map_add, Algebra.TensorProduct.map_tmul,
    map_one, he.target_fibre, he'.target_fibre, map_adjoint]

theorem prod_target_comoment (he : S.IsTrivialization e) (he' : S'.IsTrivialization e')
    (ζ : (prodGroup G H).LieAlg) :
    (externalAction S.target S'.target).comoment ζ = -cotangentProd e e' (fibreFunction ζ) := by
  rw [externalAction_comoment, cotangentProd_fibre, he.target_comoment, he'.target_comoment,
    neg_tmul, tmul_neg, neg_add]

theorem prod_scaling_base (he : S.IsTrivialization e) (he' : S'.IsTrivialization e')
    (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (f : (prodGroup G H).functions) :
    (S.scaling.prod S'.scaling).act t (cotangentProd e e' (baseFunction f)) =
      cotangentProd e e' (baseFunction f) := by
  refine DFunLike.congr_fun (prodGroup_algHom_ext
    (φ := ((S.scaling.prod S'.scaling).act t).comp (baseHom e e'))
    (ψ := baseHom e e') (fun f ↦ ?_) fun f ↦ ?_) f
  · rw [AlgHom.comp_apply, baseHom_apply, Scaling.prod_act, cotangentProd_fst,
      Algebra.TensorProduct.map_tmul, map_one, he.scaling_base]
  · rw [AlgHom.comp_apply, baseHom_apply, Scaling.prod_act, cotangentProd_snd,
      Algebra.TensorProduct.map_tmul, map_one, he'.scaling_base]

theorem prod_scaling_fibre (he : S.IsTrivialization e) (he' : S'.IsTrivialization e')
    (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (ζ : (prodGroup G H).LieAlg) :
    (S.scaling.prod S'.scaling).act t (cotangentProd e e' (fibreFunction ζ)) =
      t (T 2) • cotangentProd e e' (fibreFunction ζ) := by
  simp only [Scaling.prod_act, cotangentProd_fibre, map_add, Algebra.TensorProduct.map_tmul,
    map_one, he.scaling_fibre, he'.scaling_fibre, smul_add, smul_tmul', tmul_smul]

theorem restrictFibre_cotangentMap {K : ComplexAlgebraicGroup}
    (φ : G.functions →ₐc[ℂ] K.functions) (ψ : K.functions →ₐc[ℂ] G.functions) (k : K.Point)
    (x : G.CotangentFunctions) :
    restrictFibre k (cotangentMap φ ψ x) =
      SymmetricAlgebra.lift (SymmetricAlgebra.ι ℂ K.LieAlg ∘ₗ (PointDerivation.map ψ).toLinearMap)
        (restrictFibre (k.comp (φ : G.functions →ₐ[ℂ] K.functions)) x) := by
  refine DFunLike.congr_fun (cotangentFunctions_algHom_ext
    (F := (restrictFibre k).comp (cotangentMap φ ψ)) (F' := (SymmetricAlgebra.lift
      (SymmetricAlgebra.ι ℂ K.LieAlg ∘ₗ (PointDerivation.map ψ).toLinearMap)).comp
        (restrictFibre (k.comp (φ : G.functions →ₐ[ℂ] K.functions)))) (fun f ↦ ?_) fun η ↦ ?_) x
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, cotangentMap_base]
    simp [restrictFibre]
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, cotangentMap_fibre]
    simp [restrictFibre]

theorem prod_source_comoment (he : S.IsTrivialization e) (he' : S'.IsTrivialization e')
    (p : (prodGroup G H).Point) (ζ : (prodGroup G H).LieAlg) :
    restrictFibre p ((cotangentProd e e').symm ((externalAction S.source S'.source).comoment ζ)) =
      SymmetricAlgebra.ι ℂ (prodGroup G H).LieAlg (PointDerivation.adjoint (pointInv p) ζ) := by
  have h₁ : ∀ x : S.carrier, (cotangentProd e e').symm (x ⊗ₜ 1) =
      cotangentMap (fst G H) (inFst G H) (e.symm x) := fun x ↦ by
    conv_lhs => rw [← e.apply_symm_apply x]
    exact cotangentProdInv_left e e' _
  have h₂ : ∀ x : S'.carrier, (cotangentProd e e').symm (1 ⊗ₜ x) =
      cotangentMap (snd G H) (inSnd G H) (e'.symm x) := fun x ↦ by
    conv_lhs => rw [← e'.apply_symm_apply x]
    exact cotangentProdInv_right e e' _
  rw [externalAction_comoment, map_add, map_add, h₁, h₂, restrictFibre_cotangentMap,
    restrictFibre_cotangentMap, he.source_comoment, he'.source_comoment,
    SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, ← map_add, StatementNotions.pointInv_comp, StatementNotions.pointInv_comp,
    ← map_adjoint, ← map_adjoint]
  exact congrArg _ (map_inFst_add_map_inSnd _)

/-- The product of the cotangent bundles of two groups is that of their product. -/
theorem Correspondence.IsCotangent.prod {S : Correspondence G G} {S' : Correspondence H H}
    (h : S.IsCotangent) (h' : S'.IsCotangent) : (S.prod S').IsCotangent := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨cotangentProd e e', prod_bracket_base he he', prod_bracket_fibre_base he he',
    prod_bracket_fibre he he', prod_source_base he he', prod_source_fibre he he',
    prod_target_base he he', prod_target_fibre he he', prod_source_comoment he he',
    prod_target_comoment he he', prod_scaling_base he he', prod_scaling_fibre he he'⟩

end Cotangent

end FurtherTheorems.MooreTachikawa
