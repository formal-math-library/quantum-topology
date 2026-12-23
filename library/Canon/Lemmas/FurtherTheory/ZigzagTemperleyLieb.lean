import Canon.Lemmas.Zigzag.Splittings

/-!
# The Temperley–Lieb relations of the functors `P_i ⊗ₖ e_i -`

With the grading by path length the functors `U_i = P_i ⊗ₖ e_i -` satisfy `U_i U_i ≅ U_i ⊕ U_i{2}`
and `U_i U_j U_i ≅ U_i{2}` for neighbours `i`, `j`; so `F_i = U_i{-1}` satisfy
`F_i F_i ≅ F_i{1} ⊕ F_i{-1}` and `F_i F_j F_i ≅ F_i`.

## Main results

* `FurtherTheory.Zigzag.shiftBy`: the shift of the grading on finitely generated modules.
* `FurtherTheory.Zigzag.shiftTensorIso`: the tensor functor commutes with the shifts.
* `FurtherTheory.Zigzag.squareIso`: `U_i U_i` shifted by `a` is `U_i{a} ⊕ U_i{a + 2}`.
* `FurtherTheory.Zigzag.tripleIso`: `U_i U_j U_i ≅ U_i{2}` for neighbours.
-/

universe u

open CategoryTheory Limits ZigzagAlgebra

noncomputable section

namespace FurtherTheory.Zigzag

variable {k : Type u} [Field k] {m : ℕ}

attribute [local instance] scalarModule
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
attribute [local instance] HasBinaryBiproducts.of_hasBinaryProducts

local instance (M : GradedModuleCatB (grading k m)) :
    IsScalarTower k (ZigzagAlgebra k m) M :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

local instance (M : GradedModuleCatB (grading k m)) :
    SMulCommClass (ZigzagAlgebra k m) k M :=
  SMulCommClass.symm k (ZigzagAlgebra k m) M

variable (k m) in
/-- The shift `M ↦ M{a}` of the grading on finitely generated graded modules. -/
def shiftBy (a : ℤ) : ZigzagAlgebra.ModuleCat k m ⥤ ZigzagAlgebra.ModuleCat k m :=
  ObjectProperty.lift _ ((finiteModules k m).ι ⋙ GradedModuleCatB.shiftFunctor (grading k m) a)
    fun M => finiteModules_shift a M.2

/-- Consecutive shifts add up. -/
def shiftByAddIso (a b c : ℤ) (h : a + b = c) :
    shiftBy k m a ⋙ shiftBy k m b ≅ shiftBy k m c :=
  NatIso.ofComponents
    (fun M => (finiteModules k m).isoMk
      ((GradedModuleCatB.shiftAddIso M.obj a b).symm ≪≫ eqToIso (by rw [h]; rfl)))
    fun {M N} f => by
      subst h
      exact ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun _ => rfl)

/-- The shift by zero is the identity. -/
def shiftByZeroIso : shiftBy k m 0 ≅ 𝟭 (ZigzagAlgebra.ModuleCat k m) :=
  NatIso.ofComponents
    (fun M => (finiteModules k m).isoMk (GradedModuleCatB.shiftZeroIso M.obj))
    fun _ => ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun _ => rfl)

variable (i j : Fin m)

/-- A linear map of `e_i`-parts that raises degrees by `d` gives a morphism of the images under
the tensor functor, shifted by `a` and `a + d`. -/
def tensorHom {M N : GradedModuleCatB (grading k m)} (φ : idemPart i M →ₗ[k] idemPart i N)
    (d a b : ℤ) (h : a = b + d)
    (hφ : ∀ n v, v ∈ idemDeg i M n → φ v ∈ idemDeg i N (n + d)) :
    (projectiveTensorObj i M).shift a ⟶ (projectiveTensorObj i N).shift b :=
  GradedModuleCatB.ofLinearMap (M := (projectiveTensorObj i M).shift a)
    (N := (projectiveTensorObj i N).shift b) (mapTensor φ)
    fun n _ hx => mapTensor_mem φ d hφ (n := n - a) (n' := n - b) (by omega) hx

/-- The shift does not change `e_i M`: the image of `M{a}` is the image of `M`, shifted by `a`. -/
def shiftObjIso (a : ℤ) (M : GradedModuleCatB (grading k m)) :
    projectiveTensorObj i (M.shift a) ≅ (projectiveTensorObj i M).shift a where
  hom := GradedModuleCatB.ofLinearMap (M := projectiveTensorObj i (M.shift a))
    (N := (projectiveTensorObj i M).shift a)
    (mapTensor (idemShiftEquiv i a M).toLinearMap)
    fun n x hx => mapTensor_mem _ (-a)
      (fun n v hv => (sub_eq_add_neg n a) ▸ idemShiftEquiv_mem i hv) (by ring) hx
  inv := GradedModuleCatB.ofLinearMap (M := (projectiveTensorObj i M).shift a)
    (N := projectiveTensorObj i (M.shift a))
    (mapTensor (idemShiftEquiv i a M).symm.toLinearMap)
    fun n x hx => mapTensor_mem (n := n - a) _ a
      (fun n v hv => idemShiftEquiv_symm_mem i (by ring) hv) (by ring) hx
  hom_inv_id := GradedModuleCatB.hom_ext
    (TensorProduct.AlgebraTensorModule.ext fun _ _ => rfl)
  inv_hom_id := GradedModuleCatB.hom_ext
    (TensorProduct.AlgebraTensorModule.ext fun _ _ => rfl)

/-- The tensor functor commutes with the shifts. -/
def shiftTensorIso (a : ℤ) :
    shiftBy k m a ⋙ projectiveTensor i ≅ projectiveTensor i ⋙ shiftBy k m a :=
  NatIso.ofComponents (fun M => (finiteModules k m).isoMk (shiftObjIso i a M.obj))
    fun _ => ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext
      (TensorProduct.AlgebraTensorModule.ext fun _ _ => rfl))

/-- The projection of `U_i U_i M` to the `e_i`-coordinate of the middle factor. -/
def squareFst (a : ℤ) :
    projectiveTensor i ⋙ projectiveTensor i ⋙ shiftBy k m a ⟶
      projectiveTensor i ⋙ shiftBy k m a where
  app M := ObjectProperty.homMk
    (tensorHom i (coordMap (idemFun k i) i M.obj ∘ₗ
      (idemPart i (projectiveTensorObj i M.obj)).subtype) 0 a a (add_zero a).symm
      fun n v hv => by
        have h := coordMap_mem (idemFun k i) 0
          (fun b hb p hp => by rw [idemFun_apply, hp.1 hb, Pi.zero_apply]) hv
        rwa [add_zero, ← sub_zero n])
  naturality _ _ f := ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext
    (TensorProduct.AlgebraTensorModule.ext fun p x =>
      congrArg (tmulP p.1 p.2) (coordMap_projectiveTensorMap (idemFun k i) f.hom x.1)))

/-- The projection of `U_i U_i M` to the loop coordinate of the middle factor. -/
def squareSnd (a b : ℤ) (h : a + 2 = b) :
    projectiveTensor i ⋙ projectiveTensor i ⋙ shiftBy k m a ⟶
      projectiveTensor i ⋙ shiftBy k m b where
  app M := ObjectProperty.homMk
    (tensorHom i (loopPart i M.obj) (-2) a b (by omega)
      fun n v hv => by
        rw [← sub_eq_add_neg]
        exact coordMap_mem (loopFun k i) 2 (fun a ha p hp => loopFun_eq_zero i a ha p hp) hv)
  naturality _ _ f := ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext
    (TensorProduct.AlgebraTensorModule.ext fun p x =>
      congrArg (tmulP p.1 p.2) (coordMap_projectiveTensorMap (loopFun k i) f.hom x.1)))

/-- The inclusion with `e_i` in the middle factor. -/
def squareInl (a : ℤ) :
    projectiveTensor i ⋙ shiftBy k m a ⟶
      projectiveTensor i ⋙ projectiveTensor i ⋙ shiftBy k m a where
  app M := ObjectProperty.homMk
    (tensorHom i (insertMap (e i) (e_mul_e i) (e_mul_e i)) 0 a a (add_zero a).symm
      fun n v hv => tmulP_mem_deg _ (by ring) (e_mem_grading i) hv)
  naturality _ _ _ := ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext
    (TensorProduct.AlgebraTensorModule.ext fun _ _ => rfl))

/-- The inclusion with the loop in the middle factor. -/
def squareInr (a b : ℤ) (h : a + 2 = b) :
    projectiveTensor i ⋙ shiftBy k m b ⟶
      projectiveTensor i ⋙ projectiveTensor i ⋙ shiftBy k m a where
  app M := ObjectProperty.homMk
    (tensorHom i (insertMap (X i) (e_mul_X i) (X_mem i)) 2 b a (by omega)
      fun n v hv => tmulP_mem_deg _ (add_comm 2 n) (X_mem_grading i) hv)
  naturality _ _ _ := ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext
    (TensorProduct.AlgebraTensorModule.ext fun _ _ => rfl))

variable {i j}

/-- The coordinates of `e ⊗ v`. -/
theorem coordMap_insert_e {M : GradedModuleCatB (grading k m)} (v : idemPart i M) :
    coordMap (idemFun k i) i M (tmulP (e i) (e_mul_e i) v) = v ∧
      coordMap (loopFun k i) i M (tmulP (e i) (e_mul_e i) v) = 0 := by
  simp

/-- The coordinates of `X ⊗ v`. -/
theorem coordMap_insert_X {M : GradedModuleCatB (grading k m)} (v : idemPart i M) :
    coordMap (idemFun k i) i M (tmulP (X i) (X_mem i) v) = 0 ∧
      coordMap (loopFun k i) i M (tmulP (X i) (X_mem i) v) = v := by
  simp

variable (i j)

/-- `U_i U_i` is `U_i ⊕ U_i{2}`, stated with a common shift by `a`. -/
def squareIso (a b : ℤ) (h : a + 2 = b) :
    projectiveTensor i ⋙ projectiveTensor i ⋙ shiftBy k m a ≅
      (projectiveTensor i ⋙ shiftBy k m a) ⊞ (projectiveTensor i ⋙ shiftBy k m b) where
  hom := biprod.lift (squareFst i a) (squareSnd i a b h)
  inv := biprod.desc (squareInl i a) (squareInr i a b h)
  hom_inv_id := by
    rw [biprod.lift_desc]
    refine NatTrans.ext (funext fun M => ?_)
    refine ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext
      (TensorProduct.AlgebraTensorModule.ext fun p x => ?_))
    change tmulP p.1 p.2 (insertMap (e i) (e_mul_e i) (e_mul_e i)
          (coordMap (idemFun k i) i M.obj x.1)) +
        tmulP p.1 p.2 (insertMap (X i) (e_mul_X i) (X_mem i) (loopPart i M.obj x)) =
      tmulP p.1 p.2 x
    exact (tmulP_add p.1 p.2 _ _).symm.trans
      (congrArg _ (Subtype.ext (eq_tmulP_add_tmulP x).symm))
  inv_hom_id := by
    apply biprod.hom_ext <;> apply biprod.hom_ext' <;>
      simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst,
        biprod.lift_snd, Category.id_comp, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst,
        biprod.inr_snd] <;>
      refine NatTrans.ext (funext fun M => ?_) <;>
      refine ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext
        (TensorProduct.AlgebraTensorModule.ext fun p v => ?_))
    · exact congrArg (tmulP p.1 p.2) (coordMap_insert_e v).1
    · exact (congrArg (tmulP p.1 p.2) (coordMap_insert_X v).1).trans (tmulP_zero p.1 p.2)
    · exact (congrArg (tmulP p.1 p.2) (coordMap_insert_e v).2).trans (tmulP_zero p.1 p.2)
    · exact congrArg (tmulP p.1 p.2) (coordMap_insert_X v).2

/-- For neighbours `i`, `j` the composite `U_i U_j U_i` is `U_i` shifted by two. -/
def tripleIso (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    projectiveTensor i ⋙ projectiveTensor j ⋙ projectiveTensor i ≅
      projectiveTensor i ⋙ shiftBy k m 2 :=
  NatIso.ofComponents
    (fun M => (finiteModules k m).isoMk
      { hom := GradedModuleCatB.ofLinearMap
          (M := projectiveTensorObj i (projectiveTensorObj j (projectiveTensorObj i M.obj)))
          (N := (projectiveTensorObj i M.obj).shift 2)
          (mapTensor (loopPart i M.obj ∘ₗ
            idemPartMap i ((evaluation j).app ((projectiveTensor i).obj M)).hom))
          fun n x hx => mapTensor_mem _ (-2)
            (fun n v hv => by
              rw [← sub_eq_add_neg]
              exact coordMap_mem (loopFun k i) 2 (fun a ha p hp => loopFun_eq_zero i a ha p hp)
                (evaluationMap_mem j _ hv)) (by ring) hx
        inv := GradedModuleCatB.ofLinearMap (M := (projectiveTensorObj i M.obj).shift 2)
          (N := projectiveTensorObj i (projectiveTensorObj j (projectiveTensorObj i M.obj)))
          (mapTensor (doubleArr (j := j) M.obj))
          fun n x hx => mapTensor_mem (n := n - 2) _ 2
            (fun n v hv => tmulP_mem_deg _ (by ring) (arrowVec_mem_grading i j)
              (tmulP_mem_deg _ rfl (arrowVec_mem_grading j i) hv)) (by ring) hx
        hom_inv_id := GradedModuleCatB.hom_ext (TensorProduct.AlgebraTensorModule.ext fun p y =>
          congrArg (tmulP p.1 p.2) (doubleArr_loopPart h y))
        inv_hom_id := GradedModuleCatB.hom_ext (TensorProduct.AlgebraTensorModule.ext fun p v =>
          congrArg (tmulP p.1 p.2) ((congrArg (coordMap (loopFun k i) i M.obj)
            (doubleArr_evaluation h v)).trans (coordMap_insert_X v).2)) })
    fun {M N} f => ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext
      (TensorProduct.AlgebraTensorModule.ext fun p x => congrArg (tmulP p.1 p.2)
        ((congrArg (coordMap (loopFun k i) i N.obj)
          (congrArg (fun g => g.hom.1 x.1)
            ((evaluation j).naturality ((projectiveTensor i).map f)))).trans
          (coordMap_projectiveTensorMap (loopFun k i) f.hom _))))

end FurtherTheory.Zigzag
