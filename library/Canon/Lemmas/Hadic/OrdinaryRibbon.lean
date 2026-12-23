/-
An ordinary quasitriangular Hopf algebra seen over a power series ring on which the variable acts
as zero: the tensor square, the structure maps, the universal R-matrix and the Drinfeld element.
-/
import Canon.Lemmas.Hadic.OrdinaryInvariant
import Canon.Lemmas.Hadic.RibbonLaws
import Canon.Lemmas.Hopf.Drinfeld
import Canon.Lemmas.Hopf.RMatrix

/-!
# Ordinary quasitriangular Hopf algebras in the `h`-adic setting

Let `H` be a Hopf algebra over a commutative ring `k`, regarded as an algebra over the power
series ring `k⟦X⟧` on which `X` acts as zero (`Hadic.exists_algebra_powerSeries_X_eq_zero`).
Then `H` is separated and complete (`Hadic.isAdicComplete_of_algebraMap_X_eq_zero`), and its
completed tensor square over `k⟦X⟧` is its tensor square over `k`: the canonical map
`Hadic.ordinaryTensor` is bijective (`Hadic.ordinaryTensor_bijective`).

The coproduct, the counit and the antipode of `H` are linear over `k⟦X⟧`
(`Hadic.ordinaryComul`, `Hadic.ordinaryCounit`, `Hadic.ordinaryAntipode`); the counit has its
values in `k`, on which `X` acts as zero, so that `H` is no Hopf algebra over `k⟦X⟧`.  For
these maps:

* `Hadic.isUniversalRMatrix_ordinaryTensor_iff`: the image of a two-tensor `R` of `H ⊗ H` is a
  universal R-matrix in the sense of `Hadic.IsUniversalRMatrix` exactly when `R` is one in the
  sense of `Hopf.IsUniversalRMatrix`;
* `Hadic.drinfeldElement_ordinaryTensor`: the Drinfeld element of the image of `R` is the
  Drinfeld element of `R`;
* `Hadic.completedTensorComm_ordinaryTensor`: the flips correspond.

For a Hopf algebra over `k⟦X⟧` in the algebraic sense the Drinfeld elements correspond under the
canonical map to the completed tensor square (`Hadic.drinfeldElement_toCompletion`).
-/

open PowerSeries TensorProduct

namespace Hadic

variable (k : Type*) [CommRing k]

section Injective

variable {A A' B B' : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring A'] [Algebra k⟦X⟧ A'] [Ring B]
  [Algebra k⟦X⟧ B] [Ring B'] [Algebra k⟦X⟧ B']

/-- The completed tensor product of two bijective algebra maps is injective. -/
theorem completedTensorMap_injective_of_bijective (f : A →ₐ[k⟦X⟧] A') (g : B →ₐ[k⟦X⟧] B')
    (hf : Function.Bijective f) (hg : Function.Bijective g) :
    Function.Injective (completedTensorMap k f g) := by
  have e : (completedTensorMap k ((AlgEquiv.ofBijective f hf).symm : A' →ₐ[k⟦X⟧] A)
      ((AlgEquiv.ofBijective g hg).symm : B' →ₐ[k⟦X⟧] B)).comp (completedTensorMap k f g) =
        AlgHom.id k⟦X⟧ (completedTensor k A B) := by
    rw [← completedTensorMap_comp]
    have e1 : ((AlgEquiv.ofBijective f hf).symm : A' →ₐ[k⟦X⟧] A).comp f = AlgHom.id k⟦X⟧ A :=
      AlgHom.ext fun z => (AlgEquiv.ofBijective f hf).symm_apply_apply z
    have e2 : ((AlgEquiv.ofBijective g hg).symm : B' →ₐ[k⟦X⟧] B).comp g = AlgHom.id k⟦X⟧ B :=
      AlgHom.ext fun z => (AlgEquiv.ofBijective g hg).symm_apply_apply z
    rw [e1, e2, completedTensorMap_id]
  exact Function.LeftInverse.injective
    (g := completedTensorMap k ((AlgEquiv.ofBijective f hf).symm : A' →ₐ[k⟦X⟧] A)
      ((AlgEquiv.ofBijective g hg).symm : B' →ₐ[k⟦X⟧] B)) fun z => AlgHom.congr_fun e z

end Injective


section Pair

variable (A B : Type*) [Ring A] [Algebra k A] [Algebra k⟦X⟧ A] [IsScalarTower k k⟦X⟧ A]
  [Ring B] [Algebra k B] [Algebra k⟦X⟧ B] [IsScalarTower k k⟦X⟧ B]

/-- The canonical map from the tensor product over `k` of two algebras over `k⟦X⟧` to their
completed tensor product over `k⟦X⟧`; it sends `a ⊗ b` to `a ⊗̂ b`. -/
noncomputable def ordinaryTensor : A ⊗[k] B →ₐ[k⟦X⟧] completedTensor k A B :=
  (toCompletion k (A ⊗[k⟦X⟧] B)).comp
    (Algebra.TensorProduct.mapOfCompatibleSMul k⟦X⟧ k k⟦X⟧ A B)

variable {A B}

/-- The canonical map sends `a ⊗ b` to `a ⊗̂ b`. -/
theorem ordinaryTensor_tmul (a : A) (b : B) : ordinaryTensor k A B (a ⊗ₜ[k] b) = tmul k a b :=
  rfl

/-- On a tensor square the canonical map is the change of the ground ring `Hopf.squareBaseChange`
followed by the map to the completion. -/
theorem ordinaryTensor_eq_squareBaseChange (z : A ⊗[k] A) :
    ordinaryTensor k A A z = toCompletion k (A ⊗[k⟦X⟧] A) (Hopf.squareBaseChange k k⟦X⟧ z) :=
  rfl

/-- If `X` acts as zero on `A`, the canonical map from `A ⊗ B` over `k` to the completed tensor
product over `k⟦X⟧` is bijective. -/
theorem ordinaryTensor_bijective (hA : algebraMap k⟦X⟧ A X = 0) (hB : algebraMap k⟦X⟧ B X = 0) :
    Function.Bijective (ordinaryTensor k A B) := by
  have : TensorProduct.CompatibleSMul k k⟦X⟧ A B :=
    ⟨fun c m n => by
      rw [smul_eq_constantCoeff_smul k hA, smul_eq_constantCoeff_smul k hB,
        TensorProduct.smul_tmul]⟩
  exact (toCompletion_bijective_of_algebraMap_X_eq_zero k (by
      rw [Algebra.TensorProduct.algebraMap_apply, hA, TensorProduct.zero_tmul])).comp
    (Algebra.TensorProduct.equivOfCompatibleSMul k⟦X⟧ k k⟦X⟧ A B).bijective

/-- The canonical map commutes with the flips. -/
theorem completedTensorComm_ordinaryTensor (z : A ⊗[k] B) :
    completedTensorComm k A B (ordinaryTensor k A B z) =
      ordinaryTensor k B A (TensorProduct.comm k A B z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end Pair

/-- An algebra over `k⟦X⟧` on which `X` acts as zero is separated and complete. -/
theorem isAdicComplete_of_algebraMap_X_eq_zero {M : Type*} [Ring M] [Algebra k⟦X⟧ M]
    (hX : algebraMap k⟦X⟧ M X = 0) : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) M :=
  isAdicComplete_of_pow_smul_eq_zero k 1 fun m => by
    rw [pow_one, Algebra.smul_def, hX, zero_mul]

section Ordinary

variable {H : Type*} [Ring H] [Algebra k H] [Algebra k⟦X⟧ H] [IsScalarTower k k⟦X⟧ H]

/-- On an algebra over `k` which is an algebra over `k⟦X⟧`, compatibly, and on which `X` acts as
zero, the scalar of a power series is the scalar of its constant coefficient. -/
theorem algebraMap_eq_algebraMap_constantCoeff (hX : algebraMap k⟦X⟧ H X = 0) (p : k⟦X⟧) :
    algebraMap k⟦X⟧ H p = algebraMap k H (constantCoeff p) := by
  rw [Algebra.algebraMap_eq_smul_one, smul_eq_constantCoeff_smul k hX,
    ← Algebra.algebraMap_eq_smul_one]

end Ordinary

section Hopf

variable {H : Type*} [Ring H] [HopfAlgebra k H] [Algebra k⟦X⟧ H] [IsScalarTower k k⟦X⟧ H]

/-- The coproduct of a Hopf algebra `H` over `k` on which `X` acts as zero, as a homomorphism of
`k⟦X⟧`-algebras into the completed tensor square, which is the tensor square over `k`. -/
noncomputable def ordinaryComul (hX : algebraMap k⟦X⟧ H X = 0) :
    H →ₐ[k⟦X⟧] completedTensor k H H :=
  (ordinaryTensor k H H).comp
    { (Bialgebra.comulAlgHom k H).toRingHom with
      commutes' := fun p => by
        change Bialgebra.comulAlgHom k H (algebraMap k⟦X⟧ H p) = algebraMap k⟦X⟧ (H ⊗[k] H) p
        rw [algebraMap_eq_algebraMap_constantCoeff k hX, AlgHom.commutes,
          Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
          algebraMap_eq_algebraMap_constantCoeff k hX] }

/-- The value of `Hadic.ordinaryComul` is the image of the coproduct over `k`. -/
theorem ordinaryComul_apply (hX : algebraMap k⟦X⟧ H X = 0) (x : H) :
    ordinaryComul k hX x = ordinaryTensor k H H (Coalgebra.comul (R := k) x) :=
  rfl

/-- The antipode of a Hopf algebra `H` over `k` on which `X` acts as zero, as a `k⟦X⟧`-linear
map. -/
noncomputable def ordinaryAntipode (hX : algebraMap k⟦X⟧ H X = 0) : H →ₗ[k⟦X⟧] H :=
  { HopfAlgebra.antipode k with
    map_smul' := fun c x => by
      change HopfAlgebra.antipode k (c • x) = c • HopfAlgebra.antipode k x
      rw [smul_eq_constantCoeff_smul k hX, smul_eq_constantCoeff_smul k hX, map_smul] }

/-- The values of `Hadic.ordinaryAntipode` are those of the antipode. -/
theorem ordinaryAntipode_apply (hX : algebraMap k⟦X⟧ H X = 0) (x : H) :
    ordinaryAntipode k hX x = HopfAlgebra.antipode k x :=
  rfl

section RMatrix

variable (hX : algebraMap k⟦X⟧ H X = 0)

/-- On a Hopf algebra over `k` on which `X` acts as zero, the Drinfeld element of the image of a
two-tensor `R` of `H ⊗ H` in the completed tensor square is the Drinfeld element of `R`. -/
theorem drinfeldElement_ordinaryTensor [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) H]
    (R : H ⊗[k] H) :
    drinfeldElement k (ordinaryAntipode k hX) (ordinaryTensor k H H R) =
      Hopf.drinfeldElement k R := by
  induction R using TensorProduct.induction_on with
  | zero =>
    unfold drinfeldElement Hopf.drinfeldElement
    simp
  | tmul a b =>
    rw [ordinaryTensor_tmul, drinfeldElement_tmul, ordinaryAntipode_apply]
    simp [Hopf.drinfeldElement]
  | add x y hx hy =>
    have h : ∀ z w : completedTensor k H H,
        drinfeldElement k (ordinaryAntipode k hX) (z + w) =
          drinfeldElement k (ordinaryAntipode k hX) z +
            drinfeldElement k (ordinaryAntipode k hX) w := fun z w => by
      unfold drinfeldElement
      rw [map_add]
    have h' : Hopf.drinfeldElement k (x + y) =
        Hopf.drinfeldElement k x + Hopf.drinfeldElement k y := by
      unfold Hopf.drinfeldElement
      simp
    rw [map_add, h, hx, hy, h']

/-- The canonical map from `(H ⊗ H) ⊗ H` over `k` to the completed triple tensor product
`(H ⊗̂ H) ⊗̂ H`, for an algebra `H` over `k` on which `X` acts as zero. -/
noncomputable def ordinaryTensorLeft :
    (H ⊗[k] H) ⊗[k] H →ₐ[k⟦X⟧] completedTensor k (completedTensor k H H) H :=
  (completedTensorMap k (ordinaryTensor k H H) (AlgHom.id k⟦X⟧ H)).comp
    (ordinaryTensor k (H ⊗[k] H) H)

/-- The canonical map from `H ⊗ (H ⊗ H)` over `k` to the completed triple tensor product
`H ⊗̂ (H ⊗̂ H)`, for an algebra `H` over `k` on which `X` acts as zero. -/
noncomputable def ordinaryTensorRight :
    H ⊗[k] (H ⊗[k] H) →ₐ[k⟦X⟧] completedTensor k H (completedTensor k H H) :=
  (completedTensorMap k (AlgHom.id k⟦X⟧ H) (ordinaryTensor k H H)).comp
    (ordinaryTensor k H (H ⊗[k] H))

/-- The canonical map from `(H ⊗ H) ⊗ H` sends `(f ⊗ id)(z)` to `(F ⊗̂ id)` of the image of `z`,
for an algebra map `f : H → H ⊗ H` over `k` and an algebra map `F : H → H ⊗̂ H` over `k⟦X⟧`
whose values are the images of those of `f`. -/
theorem ordinaryTensorLeft_map (f : H →ₐ[k] H ⊗[k] H) (F : H →ₐ[k⟦X⟧] completedTensor k H H)
    (hF : ∀ x, F x = ordinaryTensor k H H (f x)) (z : H ⊗[k] H) :
    ordinaryTensorLeft k (H := H) (Algebra.TensorProduct.map f (AlgHom.id k H) z) =
      completedTensorMap k F (AlgHom.id k⟦X⟧ H) (ordinaryTensor k H H z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    change tmul k (ordinaryTensor k H H (f a)) b = tmul k (F a) b
    rw [hF]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The canonical map from `H ⊗ (H ⊗ H)` sends `(id ⊗ f)(z)` to `(id ⊗̂ F)` of the image of `z`,
for an algebra map `f : H → H ⊗ H` over `k` and an algebra map `F : H → H ⊗̂ H` over `k⟦X⟧`
whose values are the images of those of `f`. -/
theorem ordinaryTensorRight_map (f : H →ₐ[k] H ⊗[k] H) (F : H →ₐ[k⟦X⟧] completedTensor k H H)
    (hF : ∀ x, F x = ordinaryTensor k H H (f x)) (z : H ⊗[k] H) :
    ordinaryTensorRight k (H := H) (Algebra.TensorProduct.map (AlgHom.id k H) f z) =
      completedTensorMap k (AlgHom.id k⟦X⟧ H) F (ordinaryTensor k H H z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    change tmul k a (ordinaryTensor k H H (f b)) = tmul k a (F b)
    rw [hF]
  | add x y hx hy => simp only [map_add, hx, hy]



/-- The element `a ⊗̂ 1` is the image of `a ⊗ 1`. -/
theorem inl_eq_ordinaryTensor (a : H) :
    inl k H H a = ordinaryTensor k H H (Algebra.TensorProduct.includeLeft (R := k) (S := k) a) :=
  rfl

/-- The element `1 ⊗̂ a` is the image of `1 ⊗ a`. -/
theorem inr_eq_ordinaryTensor (a : H) :
    inr k H H a = ordinaryTensor k H H (Algebra.TensorProduct.includeRight (R := k) a) :=
  rfl

include hX in
/-- For an algebra `H` over `k` on which `X` acts as zero, the canonical map from
`(H ⊗ H) ⊗ H` over `k` to `(H ⊗̂ H) ⊗̂ H` is injective. -/
theorem ordinaryTensorLeft_injective : Function.Injective (ordinaryTensorLeft k (H := H)) := by
  have hbij := ordinaryTensor_bijective k hX hX
  have h0 : algebraMap k⟦X⟧ (H ⊗[k] H) X = 0 := by
    rw [Algebra.TensorProduct.algebraMap_apply, hX, TensorProduct.zero_tmul]
  have h1 := (ordinaryTensor_bijective k h0 hX).1
  have h2 := completedTensorMap_injective_of_bijective k (ordinaryTensor k H H)
    (AlgHom.id k⟦X⟧ H) hbij Function.bijective_id
  intro x y hxy
  exact h1 (h2 hxy)

include hX in
/-- For an algebra `H` over `k` on which `X` acts as zero, the canonical map from
`H ⊗ (H ⊗ H)` over `k` to `H ⊗̂ (H ⊗̂ H)` is injective. -/
theorem ordinaryTensorRight_injective :
    Function.Injective (ordinaryTensorRight k (H := H)) := by
  have hbij := ordinaryTensor_bijective k hX hX
  have h0 : algebraMap k⟦X⟧ (H ⊗[k] H) X = 0 := by
    rw [Algebra.TensorProduct.algebraMap_apply, hX, TensorProduct.zero_tmul]
  have h1 := (ordinaryTensor_bijective k hX h0).1
  have h2 := completedTensorMap_injective_of_bijective k (AlgHom.id k⟦X⟧ H)
    (ordinaryTensor k H H) Function.bijective_id hbij
  intro x y hxy
  exact h1 (h2 hxy)


/-- For a Hopf algebra `H` over `k` on which `X` acts as zero, the image in the completed tensor
square of a two-tensor `R` of `H ⊗ H` over `k` is a universal R-matrix for the coproduct with
values in the completed tensor square exactly when `R` is a universal R-matrix of `H`. -/
theorem isUniversalRMatrix_ordinaryTensor_iff (R : H ⊗[k] H) :
    IsUniversalRMatrix k (ordinaryComul k hX) (ordinaryTensor k H H R) ↔
      Hopf.IsUniversalRMatrix k R := by
  have hbij := ordinaryTensor_bijective k hX hX
  have e1 := ordinaryTensorLeft_map k (Bialgebra.comulAlgHom k H) (ordinaryComul k hX)
    (ordinaryComul_apply k hX) R
  have e2 := ordinaryTensorLeft_map k
    (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H) (inl k H H)
    (inl_eq_ordinaryTensor k) R
  have e3 := ordinaryTensorLeft_map k
    (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (inr k H H)
    (inr_eq_ordinaryTensor k) R
  have e4 := ordinaryTensorRight_map k (Bialgebra.comulAlgHom k H) (ordinaryComul k hX)
    (ordinaryComul_apply k hX) R
  have e5 := ordinaryTensorRight_map k
    (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (inr k H H)
    (inr_eq_ordinaryTensor k) R
  have e6 := ordinaryTensorRight_map k
    (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H) (inl k H H)
    (inl_eq_ordinaryTensor k) R
  constructor
  · intro h
    refine ⟨?_, fun x => ?_, ?_, ?_⟩
    · exact (MulEquiv.isUnit_map (AlgEquiv.ofBijective (ordinaryTensor k H H) hbij)).1 h.isUnit
    · apply hbij.1
      rw [map_mul, map_mul, ← completedTensorComm_ordinaryTensor, ← ordinaryComul_apply k hX]
      exact h.mul_comul x
    · rw [← Hopf.comulFst_apply]
      exact ordinaryTensorLeft_injective k hX
        (e1.trans (h.comul_fst.trans ((congrArg₂ (· * ·) e2.symm e3.symm).trans
          (map_mul (ordinaryTensorLeft k (H := H)) _ _).symm)))
    · rw [← Hopf.comulSnd_apply]
      have h2 := ordinaryTensorRight_injective k hX
        (e4.trans (h.comul_snd.trans ((congrArg₂ (· * ·) e5.symm e6.symm).trans
          (map_mul (ordinaryTensorRight k (H := H)) _ _).symm)))
      change (Algebra.TensorProduct.assoc k k k H H H).symm
        (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) R) = _
      rw [h2, ← Hopf.assoc_leg13, ← Hopf.assoc_leg12, ← map_mul, AlgEquiv.symm_apply_apply]
  · intro h
    refine ⟨h.isUnit.map _, fun x => ?_, ?_, ?_⟩
    · rw [ordinaryComul_apply, completedTensorComm_ordinaryTensor, ← map_mul, ← map_mul,
        h.mul_comul]
    · exact e1.symm.trans ((congrArg (ordinaryTensorLeft k (H := H))
        h.map_comulAlgHom_id).trans ((map_mul (ordinaryTensorLeft k (H := H)) _ _).trans
          (congrArg₂ (· * ·) e2 e3)))
    · exact e4.symm.trans ((congrArg (ordinaryTensorRight k (H := H))
        h.map_id_comulAlgHom).trans ((map_mul (ordinaryTensorRight k (H := H)) _ _).trans
          (congrArg₂ (· * ·) e5 e6)))

end RMatrix

section Counit

variable [Algebra k⟦X⟧ k] [IsScalarTower k k⟦X⟧ k]

/-- The counit of a Hopf algebra `H` over `k` on which `X` acts as zero, as a homomorphism of
`k⟦X⟧`-algebras to the ground ring `k`, on which `X` acts as zero too. -/
noncomputable def ordinaryCounit (hX : algebraMap k⟦X⟧ H X = 0)
    (hk : algebraMap k⟦X⟧ k X = 0) : H →ₐ[k⟦X⟧] k :=
  { (Bialgebra.counitAlgHom k H).toRingHom with
    commutes' := fun p => by
      change Bialgebra.counitAlgHom k H (algebraMap k⟦X⟧ H p) = algebraMap k⟦X⟧ k p
      rw [algebraMap_eq_algebraMap_constantCoeff k hX, AlgHom.commutes,
        algebraMap_eq_algebraMap_constantCoeff k hk] }

/-- The values of `Hadic.ordinaryCounit` are those of the counit. -/
theorem ordinaryCounit_apply (hX : algebraMap k⟦X⟧ H X = 0) (hk : algebraMap k⟦X⟧ k X = 0)
    (x : H) : ordinaryCounit k hX hk x = Coalgebra.counit (R := k) x :=
  rfl

end Counit

end Hopf

section Algebraic

variable {A : Type*} [Ring A] [HopfAlgebra k⟦X⟧ A] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

/-- For a Hopf algebra `A` over `k⟦X⟧` in the algebraic sense, the Drinfeld element of the image
of a two-tensor `R` of `A ⊗ A` in the completed tensor square is the Drinfeld element of `R`. -/
theorem drinfeldElement_toCompletion (R : A ⊗[k⟦X⟧] A) :
    drinfeldElement k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (A ⊗[k⟦X⟧] A) R) =
      Hopf.drinfeldElement k⟦X⟧ R := by
  induction R using TensorProduct.induction_on with
  | zero =>
    unfold drinfeldElement Hopf.drinfeldElement
    simp
  | tmul a b =>
    change drinfeldElement k (HopfAlgebra.antipode k⟦X⟧) (tmul k a b) = _
    rw [drinfeldElement_tmul]
    simp [Hopf.drinfeldElement]
  | add x y hx hy =>
    have h : ∀ z w : completedTensor k A A,
        drinfeldElement k (HopfAlgebra.antipode k⟦X⟧) (z + w) =
          drinfeldElement k (HopfAlgebra.antipode k⟦X⟧) z +
            drinfeldElement k (HopfAlgebra.antipode k⟦X⟧) w := fun z w => by
      unfold drinfeldElement
      rw [map_add]
    have h' : Hopf.drinfeldElement k⟦X⟧ (x + y) =
        Hopf.drinfeldElement k⟦X⟧ x + Hopf.drinfeldElement k⟦X⟧ y := by
      unfold Hopf.drinfeldElement
      simp
    rw [map_add, h, hx, hy, h']

end Algebraic

end Hadic
