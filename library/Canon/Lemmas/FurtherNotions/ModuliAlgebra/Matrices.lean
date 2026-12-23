import Canon.Lemmas.ChainFactorization.CharacterVariety.InvariantMultiplication
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Coaction
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.RepBraiding
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Underlying
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.Extension

/-!
# Matrices over an algebra object of `Rep_q(G)`

A map of the coend algebra of `Rep_q(G)` into an algebra object gives a matrix with entries in this
algebra on every object of finite rank.  When the braiding is that of the R-matrix, the relations of
such maps in the category become the relations of the matrices with the R-matrix, in which the
moduli algebra is presented.

## Main results

* `FurtherNotions.ModuliAlgebra.loopMat j V`: the matrix of the map `j` on `V`.
* `FurtherNotions.ModuliAlgebra.isLoopFamily_loopMat`: the matrices of a map of algebras are a loop
  family.
* `FurtherNotions.ModuliAlgebra.exchange_loopMat_braiding`,
  `FurtherNotions.ModuliAlgebra.exchange_loopMat_linked`: the exchange relations of two maps.
-/

open CategoryTheory MonoidalCategory MonObj TensorProduct QuantumGroup ChainFactorization
  BraidedCategory

noncomputable section

namespace FurtherNotions.ModuliAlgebra

section Linear

variable {k : Type*} [CommRing k] {V W A : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [Ring A] [Algebra k A]

/-- A coefficient of a matrix, from its value on a vector. -/
theorem coef_eq_applyMatrix (T : Module.End k V ⊗[k] A) (v : V) (ξ : Module.Dual k V) :
    coef T v ξ = TensorProduct.lid k A (ξ.rTensor A (applyMatrix T v)) := by
  induction T using TensorProduct.induction_on with
  | zero => simp [coef]
  | tmul f a => simp [coef, entriesOf_tmul]
  | add s t hs ht =>
    simp only [coef] at hs ht ⊢
    simp only [map_add, LinearMap.add_apply, hs, ht]

/-- The operator of a product of matrices. -/
theorem applyExtend_mul (S T : Module.End k V ⊗[k] A) :
    applyExtend (S * T) = applyExtend S ∘ₗ applyExtend T := by
  refine TensorProduct.ext' fun v a => ?_
  rw [LinearMap.comp_apply, applyExtend_tmul, applyExtend_tmul, applyMatrix_mul]
  generalize applyMatrix T v = y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul w b =>
    rw [applyExtend_tmul, LinearMap.lTensor_tmul, applyExtend_tmul, ← LinearMap.comp_apply,
      ← LinearMap.lTensor_comp]
    congr 2
    ext c
    simp

/-- The operator of a constant matrix. -/
theorem applyExtend_const (e : Module.End k V) :
    applyExtend (e ⊗ₜ[k] (1 : A)) = e.rTensor A :=
  TensorProduct.ext' fun v a => by simp

/-- A matrix is determined by its operator. -/
theorem applyExtend_injective [Module.Finite k V] [Module.Free k V] :
    Function.Injective (applyExtend (k := k) (V := V) (A := A)) := fun S T h =>
  matrix_ext_apply fun v => by
    have := LinearMap.congr_fun h (v ⊗ₜ 1)
    simpa using this

/-- The operator of a matrix on the second factor. -/
theorem applyExtend_rightFactor (X : Module.End k W ⊗[k] A) :
    applyExtend (rightFactor V X) = (TensorProduct.assoc k V W A).symm.toLinearMap ∘ₗ
      (applyExtend X).lTensor V ∘ₗ (TensorProduct.assoc k V W A).toLinearMap := by
  refine TensorProduct.ext_threefold fun v w a => ?_
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht =>
    simp only [map_add, applyExtend_tmul, LinearMap.add_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
      TensorProduct.tmul_add] at hs ht ⊢
    rw [hs, ht]
  | tmul e b => rfl

/-- The operator of a matrix on the first factor is that on the second, after the flip. -/
theorem comm_comp_applyExtend_leftFactor (X : Module.End k V ⊗[k] A) :
    (TensorProduct.comm k V W).toLinearMap.rTensor A ∘ₗ applyExtend (leftFactor W X) =
      applyExtend (rightFactor W X) ∘ₗ (TensorProduct.comm k V W).toLinearMap.rTensor A := by
  refine TensorProduct.ext_threefold fun v w a => ?_
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht =>
    simp only [map_add, applyExtend_tmul, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.rTensor_tmul] at hs ht ⊢
    rw [hs, ht]
  | tmul e b => rfl

/-- Intertwined matrices, on vectors. -/
theorem endIntertwines_of_apply [Module.Finite k V] [Module.Free k V] {F : V →ₗ[k] W}
    {m : Module.End k V ⊗[k] A} {m' : Module.End k W ⊗[k] A}
    (h : ∀ v, F.rTensor A (applyMatrix m v) = applyMatrix m' (F v)) : EndIntertwines F m m' := by
  refine (rTensorHomEquivHomRTensor k V W A).injective (LinearMap.ext fun v => ?_)
  have h₁ : ∀ m : Module.End k V ⊗[k] A, rTensorHomEquivHomRTensor k V W A (afterMap A F m) v =
      F.rTensor A (applyMatrix m v) := fun m => by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp [rTensorHomEquivHomRTensor_apply]
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  have h₂ : ∀ m' : Module.End k W ⊗[k] A, rTensorHomEquivHomRTensor k V W A (beforeMap A F m') v =
      applyMatrix m' (F v) := fun m' => by
    induction m' using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp [rTensorHomEquivHomRTensor_apply]
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  rw [h₁, h₂, h]

/-- The operator of a constant matrix followed by the flip. -/
theorem comm_comp_applyExtend_sc {r : Module.End k (V ⊗[k] W)} {b : V ⊗[k] W →ₗ[k] W ⊗[k] V}
    (hb : b = (TensorProduct.comm k V W).toLinearMap ∘ₗ r) :
    (TensorProduct.comm k V W).toLinearMap.rTensor A ∘ₗ applyExtend (Slot.sc A r) =
      b.rTensor A := by
  rw [hb, LinearMap.rTensor_comp]
  exact congrArg _ (applyExtend_const _)

/-- The flip next to an algebra is injective. -/
theorem eq_of_comm_comp {f g : (V ⊗[k] W) ⊗[k] A →ₗ[k] (V ⊗[k] W) ⊗[k] A}
    (h : (TensorProduct.comm k V W).toLinearMap.rTensor A ∘ₗ f =
      (TensorProduct.comm k V W).toLinearMap.rTensor A ∘ₗ g) : f = g :=
  LinearMap.ext fun x => ((TensorProduct.comm k V W).rTensor A).injective (LinearMap.congr_fun h x)

variable [Module.Finite k V] [Module.Free k V] [Module.Finite k W] [Module.Free k W]

/-- **Fusion** of matrices, from that of their operators. -/
theorem fusion_of_operator {r : Module.End k (V ⊗[k] W)} {b : V ⊗[k] W →ₗ[k] W ⊗[k] V}
    (hb : b = (TensorProduct.comm k V W).toLinearMap ∘ₗ r) (M : Module.End k V ⊗[k] A)
    (L : Module.End k W ⊗[k] A) (T : Module.End k (V ⊗[k] W) ⊗[k] A)
    (h : b.rTensor A ∘ₗ applyExtend T =
      applyExtend (rightFactor W M) ∘ₗ b.rTensor A ∘ₗ applyExtend (rightFactor V L)) :
    Slot.sc A r * T = leftFactor W M * Slot.sc A r * rightFactor V L := by
  refine applyExtend_injective (eq_of_comm_comp ?_)
  rw [applyExtend_mul, applyExtend_mul, applyExtend_mul, ← LinearMap.comp_assoc,
    comm_comp_applyExtend_sc hb, h, ← comm_comp_applyExtend_sc (A := A) hb]
  simp only [← LinearMap.comp_assoc, comm_comp_applyExtend_leftFactor]

/-- **The exchange** of two matrices, from that of their operators. -/
theorem exchange_of_operator {r c : Module.End k (V ⊗[k] W)} {b : V ⊗[k] W →ₗ[k] W ⊗[k] V}
    (hb : b = (TensorProduct.comm k V W).toLinearMap ∘ₗ r) {d : W ⊗[k] V →ₗ[k] V ⊗[k] W}
    (hd : d ∘ₗ (TensorProduct.comm k V W).toLinearMap = c) (M : Module.End k V ⊗[k] A)
    (L : Module.End k W ⊗[k] A)
    (h : applyExtend (rightFactor W M) ∘ₗ b.rTensor A ∘ₗ applyExtend (rightFactor V L) =
      b.rTensor A ∘ₗ applyExtend (rightFactor V L) ∘ₗ d.rTensor A ∘ₗ
        applyExtend (rightFactor W M) ∘ₗ b.rTensor A) :
    leftFactor W M * Slot.sc A r * rightFactor V L =
      Slot.sc A r * rightFactor V L * Slot.sc A c * leftFactor W M * Slot.sc A r := by
  refine applyExtend_injective (eq_of_comm_comp ?_)
  have hc : applyExtend (Slot.sc A c) =
      d.rTensor A ∘ₗ (TensorProduct.comm k V W).toLinearMap.rTensor A := by
    rw [← hd, ← LinearMap.rTensor_comp]
    exact applyExtend_const _
  rw [← comm_comp_applyExtend_sc (A := A) hb] at h
  simp only [applyExtend_mul, ← LinearMap.comp_assoc, comm_comp_applyExtend_leftFactor] at h ⊢
  rw [h, hc]
  simp only [LinearMap.comp_assoc]
  rw [← LinearMap.comp_assoc _ (applyExtend (leftFactor W M)), comm_comp_applyExtend_leftFactor,
    LinearMap.comp_assoc]

end Linear

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

section Map

open ShortProofs.CharacterVariety.Model

variable {D : RibbonDatum G ℂ q} {B B' : Type*} [Ring B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B']
  (f : B →ₐ[ℂ] B')

/-- A map of algebras, on the entries of a matrix. -/
abbrev onEntries (V : FreeLusztigRep G ℂ q) :
    Module.End ℂ V.obj.V ⊗[ℂ] B →ₐ[ℂ] Module.End ℂ V.obj.V ⊗[ℂ] B' :=
  Algebra.TensorProduct.map (AlgHom.id ℂ _) f

/-- Two maps of algebras, one after the other, on the entries of a matrix. -/
theorem onEntries_comp {B'' : Type*} [Ring B''] [Algebra ℂ B''] (f' : B' →ₐ[ℂ] B'')
    (V : FreeLusztigRep G ℂ q) (m : Module.End ℂ V.obj.V ⊗[ℂ] B) :
    onEntries (f'.comp f) V m = onEntries f' V (onEntries f V m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul e a => rfl
  | add s t hs ht => simp only [map_add, hs, ht]

/-- A map of algebras does not change a constant matrix. -/
theorem map_sc {M : Type*} [AddCommGroup M] [Module ℂ M] (e : Module.End ℂ M) :
    Algebra.TensorProduct.map (AlgHom.id ℂ _) f (Slot.sc B e) = Slot.sc B' e := by
  simp

/-- A map of algebras carries a loop family to a loop family. -/
theorem isLoopFamily_onEntries {R : RFamily G ℂ q}
    {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B} (hX : IsLoopFamily R X) :
    IsLoopFamily R fun V => onEntries f V (X V) where
  natural {V W} h := by
    have key := congrArg (TensorProduct.map (LinearMap.id (M := V.obj.V →ₗ[ℂ] W.obj.V))
      f.toLinearMap) (hX.natural h)
    have e₁ : ∀ m : Module.End ℂ V.obj.V ⊗[ℂ] B, TensorProduct.map LinearMap.id f.toLinearMap
        (afterMap B h.hom.1 m) = afterMap B' h.hom.1 (onEntries f V m) := fun m => by
      induction m using TensorProduct.induction_on with
      | zero => simp
      | tmul e a => simp
      | add s t hs ht => simp only [map_add, hs, ht]
    have e₂ : ∀ m : Module.End ℂ W.obj.V ⊗[ℂ] B, TensorProduct.map LinearMap.id f.toLinearMap
        (beforeMap B h.hom.1 m) = beforeMap B' h.hom.1 (onEntries f W m) := fun m => by
      induction m using TensorProduct.induction_on with
      | zero => simp
      | tmul e a => simp
      | add s t hs ht => simp only [map_add, hs, ht]
    rwa [e₁, e₂] at key
  unit := (congrArg _ hX.unit).trans (onEntries f _).map_one'
  fusion V W := by
    have key := congrArg (Algebra.TensorProduct.map (AlgHom.id ℂ _) f) (hX.fusion V W)
    rw [map_mul, map_mul, map_mul, map_leftFactor, map_rightFactor, map_sc] at key
    exact key

/-- A map of algebras respects the exchange of two loops. -/
theorem exchange_onEntries {R : RFamily G ℂ q} {b : Bool}
    {L M : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B} (h : Exchange R b L M) :
    Exchange R b (fun V => onEntries f V (L V)) fun V => onEntries f V (M V) := fun V W => by
  have key := congrArg (Algebra.TensorProduct.map (AlgHom.id ℂ _) f) (h V W)
  simp only [map_mul, map_leftFactor, map_rightFactor, map_sc] at key
  exact key

end Map

variable [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)]
  {A : CoendAlgebra (LocallyFiniteLusztigRep G ℂ q)}
  {X : LocallyFiniteLusztigRep G ℂ q} [MonObj X]

/-- The coaction on `V` with values in an algebra, as a linear map. -/
def coactLin (j : A.X ⟶ X) (V : FreeLusztigRep G ℂ q) :
    V.obj.V →ₗ[ℂ] V.obj.V ⊗[ℂ] Carrier X :=
  lin (coact A (ofFree V) ≫ ofFree V ◁ j)

/-- The matrix on `V` of a map of the coend algebra into an algebra. -/
def loopMat (j : A.X ⟶ X) (V : FreeLusztigRep G ℂ q) : Module.End ℂ V.obj.V ⊗[ℂ] Carrier X :=
  haveI := V.property.1; haveI := V.property.2
  (rTensorHomEquivHomRTensor ℂ V.obj.V V.obj.V (Carrier X)).symm (coactLin j V)

/-- The matrix on `V` applied to a vector is the coaction. -/
theorem applyMatrix_loopMat (j : A.X ⟶ X) (V : FreeLusztigRep G ℂ q) (v : V.obj.V) :
    applyMatrix (loopMat j V) v = coactLin j V v := by
  have := V.property.1; have := V.property.2
  have h : ∀ (T : Module.End ℂ V.obj.V ⊗[ℂ] Carrier X),
      rTensorHomEquivHomRTensor ℂ V.obj.V V.obj.V (Carrier X) T v = applyMatrix T v := fun T => by
    induction T using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp [rTensorHomEquivHomRTensor_apply]
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  rw [← h, loopMat, LinearEquiv.apply_symm_apply]

/-- The operator of the matrix on `V` is that of the coaction. -/
theorem applyExtend_loopMat (j : A.X ⟶ X) (V : FreeLusztigRep G ℂ q) :
    applyExtend (loopMat j V) = lin (operator (coact A (ofFree V)) j) := by
  refine TensorProduct.ext' fun v a => ?_
  rw [applyExtend_tmul, applyMatrix_loopMat]
  let J : A.X.obj.V →ₗ[ℂ] Carrier X := lin j
  let m : Carrier X ⊗[ℂ] Carrier X →ₗ[ℂ] Carrier X := lin μ[X]
  have key : ∀ y : V.obj.V ⊗[ℂ] A.X.obj.V,
      (LinearMap.mulRight ℂ a).lTensor V.obj.V (J.lTensor V.obj.V y) =
        (m ∘ₗ J.rTensor (Carrier X)).lTensor V.obj.V
          (TensorProduct.assoc ℂ V.obj.V A.X.obj.V (Carrier X) (y ⊗ₜ[ℂ] a)) := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul w b => rfl
    | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]
  exact key (lin (coact A (ofFree V)) v)

/-- The linear map under the braiding of two objects of finite dimension. -/
def braidLin (V W : FreeLusztigRep G ℂ q) :
    V.obj.V ⊗[ℂ] W.obj.V →ₗ[ℂ] W.obj.V ⊗[ℂ] V.obj.V :=
  lin (β_ (ofFree V) (ofFree W)).hom

/-- The braiding of the objects of finite dimension is the R-matrix followed by the flip. -/
def IsRBraiding (D : RibbonDatum G ℂ q) : Prop := ∀ V W : FreeLusztigRep G ℂ q,
  braidLin V W = (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap ∘ₗ rMatrix D V W

omit [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)] in
/-- The braiding of the R-matrix on the locally finite objects is of this form. -/
theorem isRBraiding_braided (D : RibbonDatum G ℂ q) :
    @IsRBraiding I _ Λ _ _ _ G q (braided D) D := by
  let _ := braided D
  intro V W
  refine LinearMap.ext fun t => ?_
  have h := braiding_map D (X := ofFree V) (Y := ofFree W) (𝟙 V.obj) (𝟙 W.obj) t
  exact (congrArg (braidLin V W) (LinearMap.congr_fun TensorProduct.map_id t).symm).trans
    (h.trans (LinearMap.congr_fun TensorProduct.map_id _))

/-- The operator of a matrix on the second of two factors. -/
theorem applyExtend_rightFactor_loopMat (j : A.X ⟶ X) (V W : FreeLusztigRep G ℂ q) :
    applyExtend (rightFactor V.obj.V (loopMat j W)) =
      lin (onRight (ofFree V) (operator (coact A (ofFree W)) j)) := by
  rw [applyExtend_rightFactor, applyExtend_loopMat]
  rfl

/-- The matrices of a map of algebras out of the coend algebra are a loop family, for the R-matrices
`R` of the braiding. -/
theorem isLoopFamily_of_braidLin {R : RFamily G ℂ q} (hβ : ∀ V W : FreeLusztigRep G ℂ q,
      braidLin V W = (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap ∘ₗ (R V W).1)
    {j : A.X ⟶ X} (h1 : A.one ≫ j = η) (hj : (j ⊗ₘ j) ≫ μ = A.mul ≫ j) :
    ShortProofs.CharacterVariety.Model.IsLoopFamily R (loopMat j) where
  natural {V W} f := by
    have := V.property.1; have := V.property.2
    refine endIntertwines_of_apply fun v => ?_
    rw [applyMatrix_loopMat, applyMatrix_loopMat]
    have h : (coact A (ofFree V) ≫ ofFree V ◁ j) ≫ ofFreeHom f ▷ X =
        ofFreeHom f ≫ coact A (ofFree W) ≫ ofFree W ◁ j := by
      rw [Category.assoc, whisker_exchange, ← Category.assoc, coact_naturality, Category.assoc]
    exact LinearMap.congr_fun (congrArg lin h) v
  unit := by
    have := (𝟙_ (FreeLusztigRep G ℂ q)).property.1
    have := (𝟙_ (FreeLusztigRep G ℂ q)).property.2
    refine matrix_ext_apply fun c => ?_
    refine (applyMatrix_loopMat j (𝟙_ _) c).trans ?_
    have h : @coact _ _ _ _ A (ofFree (𝟙_ (FreeLusztigRep G ℂ q))) (hasRightDualOfFree _) ≫
        ofFree (𝟙_ (FreeLusztigRep G ℂ q)) ◁ j = (λ_ (𝟙_ _)).inv ≫ 𝟙_ _ ◁ η := by
      rw [← h1, whiskerLeft_comp, ← Category.assoc, ← coact_unit]
      congr 1
      exact coact_congr _ _ _
    refine (LinearMap.congr_fun (congrArg lin h) c).trans ?_
    have e : ∀ (η' : ℂ →ₗ[ℂ] Carrier X) (c : ℂ), (1 : ℂ) ⊗ₜ[ℂ] η' c = c ⊗ₜ[ℂ] η' 1 :=
      fun η' c => by
        rw [← _root_.mul_one c, ← smul_eq_mul, map_smul, ← TensorProduct.smul_tmul]
    exact e (lin η[X]) c
  fusion V W := by
    have := V.property.1; have := V.property.2
    have := W.property.1; have := W.property.2
    refine fusion_of_operator (hβ V W) _ _ _ ?_
    have h' : applyExtend (loopMat j (V ⊗ W)) =
        lin (operator (@coact _ _ _ _ A (ofFree V ⊗ ofFree W) hasRightDualTensor) j) := by
      rw [applyExtend_loopMat]
      congr 2
      exact coact_congr _ _ _
    rw [applyExtend_rightFactor_loopMat, applyExtend_rightFactor_loopMat]
    refine Eq.trans ?_ (congrArg lin (operator_fusion hj (ofFree V) (ofFree W)))
    exact congrArg (fun t => _ ∘ₗ t) h'

/-- **The matrices of a map of algebras out of the coend algebra are a loop family.** -/
theorem isLoopFamily_loopMat {D : RibbonDatum G ℂ q} (hβ : IsRBraiding D) {j : A.X ⟶ X}
    (h1 : A.one ≫ j = η) (hj : (j ⊗ₘ j) ≫ μ = A.mul ≫ j) :
    ShortProofs.CharacterVariety.Model.IsLoopFamily (rFamily D) (loopMat j) :=
  isLoopFamily_of_braidLin (R := rFamily D) hβ h1 hj

open ShortProofs.CharacterVariety.Model in
/-- **The exchange of two loops that are not linked.** -/
theorem exchange_loopMat_braiding {D : RibbonDatum G ℂ q} (hβ : IsRBraiding D) {j l : A.X ⟶ X}
    (h : (j ⊗ₘ l) ≫ μ = (β_ A.X A.X).hom ≫ (l ⊗ₘ j) ≫ μ) :
    Exchange (rFamily D) true (loopMat l) (loopMat j) := fun V W => by
  have := V.property.1; have := V.property.2
  have := W.property.1; have := W.property.2
  let d : W.obj.V ⊗[ℂ] V.obj.V →ₗ[ℂ] V.obj.V ⊗[ℂ] W.obj.V :=
    lin (β_ (ofFree V) (ofFree W)).inv
  have hd : d ∘ₗ (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap =
      ((crossing (rFamily D) true V W)⁻¹).1 := by
    have h0 : d ∘ₗ braidLin V W = LinearMap.id :=
      congrArg lin (β_ (ofFree V) (ofFree W)).hom_inv_id
    rw [hβ, ← LinearMap.comp_assoc] at h0
    exact (Units.inv_eq_of_mul_eq_one_left (u := rFamily D V W) h0).symm
  refine exchange_of_operator (hβ V W) hd _ _ ?_
  rw [applyExtend_rightFactor_loopMat, applyExtend_rightFactor_loopMat]
  exact congrArg lin (operator_exchange_braiding h (ofFree V) (ofFree W))

open ShortProofs.CharacterVariety.Model in
/-- **The exchange of two linked loops.** -/
theorem exchange_loopMat_linked [∀ Y : LocallyFiniteLusztigRep G ℂ q, (tensorLeft Y).IsLeftAdjoint]
    {D : RibbonDatum G ℂ q} (hβ : IsRBraiding D) {j l : A.X ⟶ X}
    (h : (j ⊗ₘ l) ≫ μ = A.linkedCrossing.hom ≫ (l ⊗ₘ j) ≫ μ) :
    Exchange (rFamily D) false (loopMat l) (loopMat j) := fun V W => by
  have := V.property.1; have := V.property.2
  have := W.property.1; have := W.property.2
  have hd : braidLin W V ∘ₗ (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap =
      ((crossing (rFamily D) false V W)⁻¹).1 := by
    rw [hβ]
    rfl
  refine exchange_of_operator (hβ V W) hd _ _ ?_
  rw [applyExtend_rightFactor_loopMat, applyExtend_rightFactor_loopMat]
  exact congrArg lin (operator_exchange_linked h (ofFree V) (ofFree W))

end FurtherNotions.ModuliAlgebra

end
