import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteTensor
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitAugmentation
import Canon.Lemmas.LanglandsSpectral.LS.Chart.SplitCospanFamily
import Canon.Lemmas.LanglandsSpectral.LS.Chart.TensorModules

/-!
# Tensor products of an algebra with a split extension

For an algebra `A`, an algebra `T` and a `T`-module `N` the tensor product of `A` in degree zero
with `T ⊕ N[j]` is the split extension of `A ⊗ T` by the extension of `N`, and its tensor product
with the quotient by `N` is `A ⊗ T`, naturally in `A`.

## Main definitions and results

* `LanglandsSpectral.tensorShiftComparison`, `LanglandsSpectral.tensorQuotientComparison`.
* `LanglandsSpectral.tensorShiftComparison_bijective`,
  `LanglandsSpectral.isHomologyBijective_tensorQuotientComparison`.
-/

universe u

open CategoryTheory TrivSqZeroExt CommDGAlgCat DerivedGeometry
open scoped TensorProduct

noncomputable section

namespace LanglandsSpectral

variable (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A] (T : Type u)
  [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N] [Module T N]
  [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (j : ℤ)

omit [Module k N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] in
/-- The map `x ↦ 1 ⊗ x` is semilinear. -/
theorem gen_one_smul (t : T) (x : N) : TensorModule.gen k A T N 1 (t • x) =
    rightHom k A T t • TensorModule.gen k A T N 1 x :=
  ((TensorModule.smul_gen (1 : A) 1 t x).trans (by rw [one_mul])).symm

/-- The split extension `T ⊕ N[j]` in that of `A ⊗ T`. -/
abbrev tensorShiftRight : squareZeroShift k T N j ⟶
    squareZeroShift k (A ⊗[k] T) (TensorModule k A T N) j :=
  shiftNat (rightHom k A T) (TensorModule.gen k A T N 1) (gen_one_smul k A T N) j

/-- **The map from `A ⊗ (T ⊕ N[j])` to the split extension of `A ⊗ T`.** -/
def tensorShiftComparison :
    tensor (CommDGAlgCat.ofAlgebra k A) (squareZeroShift k T N j) ⟶
      squareZeroShift k (A ⊗[k] T) (TensorModule k A T N) j :=
  tensorDesc
    (SplitSemilinearSequence.rightLeg Algebra.TensorProduct.includeLeft (TensorModule k A T N) j)
    (tensorShiftRight k A T N j)

/-- The map on a product of two elements. -/
theorem tensorShiftComparison_tm (a : A) (y : TrivSqZeroExt T N) :
    (tensorShiftComparison k A T N j).hom.toAlgHom
        (tm (A := CommDGAlgCat.ofAlgebra k A) (B := squareZeroShift k T N j) a y) =
      (inl (a ⊗ₜ[k] y.fst) + inr (TensorModule.gen k A T N a y.snd) :
        TrivSqZeroExt (A ⊗[k] T) (TensorModule k A T N)) := by
  refine (tensorDescAlgHom_tm (A := CommDGAlgCat.ofAlgebra k A) (B := squareZeroShift k T N j)
    (C := squareZeroShift k (A ⊗[k] T) (TensorModule k A T N) j) _ _ a y).trans ?_
  show (inl (a ⊗ₜ[k] (1 : T)) : TrivSqZeroExt (A ⊗[k] T) (TensorModule k A T N)) *
    extensionMap (rightHom k A T) (TensorModule.gen k A T N 1) (gen_one_smul k A T N) y = _
  refine TrivSqZeroExt.ext ?_ ?_
  · simp
  · rw [snd_mul, fst_inl, snd_inl, snd_extensionMap, smul_zero, add_zero,
      TensorModule.smul_gen, mul_one, one_smul]
    simp

/-- The pairs `(a ⊗ t, x)` as the products `a ⊗ t x`. -/
def tensorShiftPair : A ⊗[k] T →+ N →+
    TensorCarrier (CommDGAlgCat.ofAlgebra k A) (squareZeroShift k T N j) :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun t => AddMonoidHom.mk'
        (fun x => tm (A := CommDGAlgCat.ofAlgebra k A) (B := squareZeroShift k T N j) a
          (inr (t • x) : TrivSqZeroExt T N))
        fun x y => (congrArg (tm _) ((congrArg inr (smul_add t x y)).trans (inr_add T _ _))).trans
          (tm_add _ _ _))
      fun t t' => AddMonoidHom.ext fun x =>
        (congrArg (tm _) ((congrArg inr (add_smul t t' x)).trans (inr_add T _ _))).trans
          (tm_add _ _ _))
    fun a a' => AddMonoidHom.ext fun t => AddMonoidHom.ext fun x => add_tm _ _ _)
    fun c a t => AddMonoidHom.ext fun x => by
      show tm (A := CommDGAlgCat.ofAlgebra k A) (B := squareZeroShift k T N j) (c • a)
          (inr (t • x) : TrivSqZeroExt T N) =
        tm (A := CommDGAlgCat.ofAlgebra k A) (B := squareZeroShift k T N j) a
          (inr ((c • t) • x) : TrivSqZeroExt T N)
      rw [smul_assoc]
      exact (smul_tm c _ _).trans
        ((tm_smul c _ _).symm.trans (congrArg (tm _) (inr_smul (R := T) c (t • x)).symm))

/-- The elements `a ⊗ t` as the products `a ⊗ t`. -/
def tensorShiftBase : A ⊗[k] T →ₗ[k]
    TensorCarrier (CommDGAlgCat.ofAlgebra k A) (squareZeroShift k T N j) :=
  (GradedTensorProduct.of k (CommDGAlgCat.ofAlgebra k A).obj.deg
      (squareZeroShift k T N j).obj.deg).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (inlAlgHom k T N).toLinearMap

/-- The map back from the split extension of `A ⊗ T`. -/
def tensorShiftInverse : TrivSqZeroExt (A ⊗[k] T) (TensorModule k A T N) →+
    TensorCarrier (CommDGAlgCat.ofAlgebra k A) (squareZeroShift k T N j) :=
  AddMonoidHom.mk'
    (fun z =>
      tensorShiftBase k A T N j z.fst +
      ExtendedModule.liftAdd (tensorShiftPair k A T N j) (fun t y x => by
        induction y using TensorProduct.induction_on with
        | zero => simp only [mul_zero, map_zero, AddMonoidHom.zero_apply]
        | add y y' hy hy' => simp only [mul_add, map_add, AddMonoidHom.add_apply, hy, hy']
        | tmul a s =>
          rw [show rightHom k A T t * (a ⊗ₜ[k] s) = a ⊗ₜ[k] (t * s) from
            (Algebra.TensorProduct.tmul_mul_tmul 1 a t s).trans (by rw [one_mul])]
          show tm _ _ = tm _ _
          rw [mul_comm, mul_smul]) z.snd)
    fun z z' => by
      simp only [fst_add, snd_add, map_add]
      abel

/-- **The comparison of split extensions is bijective.** -/
theorem tensorShiftComparison_bijective :
    Function.Bijective (tensorShiftComparison k A T N j).hom.toAlgHom := by
  let U := (tensorShiftComparison k A T N j).hom.toAlgHom
  let V := tensorShiftInverse k A T N j
  have hVl : ∀ (a : A) (t : T), V (inl (a ⊗ₜ[k] t)) =
      tm (A := CommDGAlgCat.ofAlgebra k A) (B := squareZeroShift k T N j) a
        (inl t : TrivSqZeroExt T N) := fun a t => by
    refine (congrArg₂ (· + ·) (congrArg (tensorShiftBase k A T N j) (fst_inl _ _))
      ((congrArg _ (snd_inl _ _)).trans (map_zero _))).trans ((add_zero _).trans ?_)
    rfl
  have hVr : ∀ (a : A) (x : N), V (inr (TensorModule.gen k A T N a x)) =
      tm (A := CommDGAlgCat.ofAlgebra k A) (B := squareZeroShift k T N j) a
        (inr x : TrivSqZeroExt T N) := fun a x => by
    refine (congrArg₂ (· + ·) ((congrArg _ (fst_inr _ _)).trans (map_zero _))
      ((congrArg _ (snd_inr _ _)).trans
        (ExtendedModule.liftAdd_tmul _ _ (a ⊗ₜ[k] (1 : T)) x))).trans ((zero_add _).trans ?_)
    exact congrArg (tm _) (congrArg inr (one_smul T x))
  have hU : ∀ (a : A) (y : TrivSqZeroExt T N), U
      (tm (A := CommDGAlgCat.ofAlgebra k A) (B := squareZeroShift k T N j) a y) =
        (inl (a ⊗ₜ[k] y.fst) + inr (TensorModule.gen k A T N a y.snd) :
          TrivSqZeroExt (A ⊗[k] T) (TensorModule k A T N)) :=
    tensorShiftComparison_tm k A T N j
  have hVU : ∀ x, V (U x) = x := fun x => by
    induction x using tensor_induction (A := CommDGAlgCat.ofAlgebra k A)
        (B := squareZeroShift k T N j) with
    | h0 => exact (congrArg V (map_zero U)).trans (map_zero V)
    | hadd x y hx hy =>
      exact ((congrArg V (map_add U x y)).trans (map_add V _ _)).trans (congrArg₂ (· + ·) hx hy)
    | h i i' a y ha hy =>
      refine ((congrArg V (hU a y)).trans (map_add V _ _)).trans
        ((congrArg₂ (· + ·) (hVl a _) (hVr a _)).trans ((tm_add _ _ _).symm.trans
          (congrArg (tm _) (inl_fst_add_inr_snd_eq (y : TrivSqZeroExt T N)))))
  have hUl : ∀ r : A ⊗[k] T, U (V (inl r)) = inl r := fun r => by
    induction r using TensorProduct.induction_on with
    | zero =>
      exact (congrArg U ((congrArg V (inl_zero _)).trans (map_zero V))).trans
        ((map_zero U).trans (inl_zero _).symm)
    | tmul a t =>
      refine (congrArg U (hVl a t)).trans ((hU a _).trans ?_)
      simp
      rfl
    | add r r' hr hr' =>
      exact (congrArg U ((congrArg V (inl_add _ r r')).trans (map_add V _ _))).trans
        ((map_add U _ _).trans ((congrArg₂ (· + ·) hr hr').trans (inl_add _ r r').symm))
  have hUr : ∀ m : TensorModule k A T N, U (V (inr m)) = inr m := fun m => by
    induction m using TensorModule.induction_on with
    | h₀ =>
      exact (congrArg U ((congrArg V (inr_zero _)).trans (map_zero V))).trans
        ((map_zero U).trans (inr_zero _).symm)
    | ht a x =>
      refine (congrArg U (hVr a x)).trans ((hU a _).trans ?_)
      simp
      rfl
    | ha m m' hm hm' =>
      exact (congrArg U ((congrArg V (inr_add _ m m')).trans (map_add V _ _))).trans
        ((map_add U _ _).trans ((congrArg₂ (· + ·) hm hm').trans (inr_add _ m m').symm))
  have hUV : ∀ z, U (V z) = z := fun z =>
    (congrArg (fun w => U (V w)) (inl_fst_add_inr_snd_eq z).symm).trans
      (((congrArg U (map_add V _ _)).trans ((map_add U _ _).trans
        (congrArg₂ (· + ·) (hUl _) (hUr _)))).trans (inl_fst_add_inr_snd_eq z))
  exact ⟨Function.LeftInverse.injective hVU, Function.RightInverse.surjective hUV⟩

/-- **The map from `A ⊗ ((T ⊕ N[j]) ⧸ N)` to `A ⊗ T`.** -/
def tensorQuotientComparison : tensor (CommDGAlgCat.ofAlgebra k A)
    (DGQuotient.commQuotient (splitSquareZero k T N j).isDGIdeal_ann) ⟶
      CommDGAlgCat.ofAlgebra k (A ⊗[k] T) :=
  tensorToOfAlgebra (𝟙 _) (quotientAugment k T N j)

/-- The comparisons commute with the quotient maps. -/
theorem tensorMap_quotient_comparison :
    tensorMap (𝟙 _) (DGQuotient.commQuotientMap (splitSquareZero k T N j).isDGIdeal_ann) ≫
        tensorQuotientComparison k A T N j =
      tensorShiftComparison k A T N j ≫
        splitAugment k (A ⊗[k] T) (TensorModule k A T N) j := by
  refine tensor_hom_ext ?_ ?_
  · rw [reassoc_of% tensorLeft_tensorMap]
    rw [Category.id_comp, tensorQuotientComparison, tensorLeft_tensorToOfAlgebra,
      Category.id_comp, tensorShiftComparison, tensorLeft_tensorDesc_assoc]
    exact hom_ext_apply fun a => rfl
  · rw [reassoc_of% tensorRight_tensorMap]
    rw [tensorQuotientComparison, tensorRight_tensorToOfAlgebra, tensorShiftComparison,
      tensorRight_tensorDesc_assoc]
    exact hom_ext_apply fun y =>
      (fst_extensionMap (rightHom k A T) _ (gen_one_smul k A T N) y).symm

/-- **The comparison of quotients is bijective on homology over a flat algebra.** -/
theorem isHomologyBijective_tensorQuotientComparison [Module.Flat k A] :
    IsHomologyBijective (tensorQuotientComparison k A T N j) := by
  have hq := quotientAugment_bijective k T N j
  exact isHomologyBijective_of_surjective _
    (surjective_tensorToOfAlgebra Function.surjective_id hq.2)
    (exists_primitive_tensorToOfAlgebra_id fun a ha _ => ⟨0, map_zero _,
      (map_zero _).trans (hq.1 (ha.trans (map_zero _).symm)).symm⟩)

variable {A} {B : Type u} [CommRing B] [Algebra k B] (g : A →ₐ[k] B)

/-- The comparisons of split extensions are natural in the algebra. -/
theorem tensorShiftComparison_natural :
    tensorMap (CommDGAlgCat.ofAlgebraMap g) (𝟙 _) ≫ tensorShiftComparison k B T N j =
      tensorShiftComparison k A T N j ≫
        shiftNat (Algebra.TensorProduct.map g (AlgHom.id k T))
          (ExtendedModule.map _ (map_id_comp_rightHom g)) (ExtendedModule.map_smul _ _) j := by
  refine tensor_hom_ext ?_ ?_
  · rw [reassoc_of% tensorLeft_tensorMap]
    rw [tensorShiftComparison, tensorShiftComparison, tensorLeft_tensorDesc,
      tensorLeft_tensorDesc_assoc]
    refine hom_ext_apply fun (a : A) => ?_
    show (inl (g a ⊗ₜ[k] (1 : T)) : TrivSqZeroExt (B ⊗[k] T) (TensorModule k B T N)) =
      extensionMap (Algebra.TensorProduct.map g (AlgHom.id k T))
        (ExtendedModule.map _ (map_id_comp_rightHom g)) (ExtendedModule.map_smul _ _)
        (inl (a ⊗ₜ[k] (1 : T)))
    exact TrivSqZeroExt.ext (by simp) (by simp)
  · rw [reassoc_of% tensorRight_tensorMap]
    rw [tensorShiftComparison, tensorShiftComparison, Category.id_comp, tensorRight_tensorDesc,
      tensorRight_tensorDesc_assoc]
    refine shiftNat_eq_comp _ _ _ (fun t => ?_) (fun x => ?_) j
    · exact (AlgHom.congr_fun (map_id_comp_rightHom g) t).symm
    · rw [TensorModule.extendedModule_map_gen, map_one g]

/-- The comparisons of quotients are natural in the algebra. -/
theorem tensorQuotientComparison_natural :
    tensorMap (CommDGAlgCat.ofAlgebraMap g) (𝟙 _) ≫ tensorQuotientComparison k B T N j =
      tensorQuotientComparison k A T N j ≫
        CommDGAlgCat.ofAlgebraMap (Algebra.TensorProduct.map g (AlgHom.id k T)) := by
  refine tensor_hom_ext ?_ ?_
  · rw [reassoc_of% tensorLeft_tensorMap]
    rw [tensorQuotientComparison, tensorQuotientComparison, tensorLeft_tensorToOfAlgebra,
      reassoc_of% tensorLeft_tensorToOfAlgebra]
    exact hom_ext_apply fun (a : A) => by
      show g a ⊗ₜ[k] (1 : T) = Algebra.TensorProduct.map g (AlgHom.id k T) (a ⊗ₜ[k] (1 : T))
      simp
  · rw [reassoc_of% tensorRight_tensorMap]
    rw [tensorQuotientComparison, tensorQuotientComparison, tensorRight_tensorToOfAlgebra,
      reassoc_of% tensorRight_tensorToOfAlgebra, Category.id_comp]
    exact hom_ext_apply fun x => by
      show (1 : B) ⊗ₜ[k] _ = Algebra.TensorProduct.map g (AlgHom.id k T) ((1 : A) ⊗ₜ[k] _)
      simp

end LanglandsSpectral

end
