import Canon.Lemmas.ChainFactorization.CharacterVariety.RMatrixLaws

/-!
# The braiding of an R-matrix family

The R-matrices of the objects of `Rep_q(G)`, followed by the exchange of the factors, are a
braiding.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization

universe u

noncomputable section

namespace FurtherTheory.CharacterVariety

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  {R : RFamily G k q} (hR : IsRMatrixFamily R)

/-- The R-matrix followed by the exchange. -/
def braiding (X Y : FreeLusztigRep G k q) : X ⊗ Y ≅ Y ⊗ X := (hR.exists_iso X Y).choose

theorem braiding_hom (X Y : FreeLusztigRep G k q) : (braiding hR X Y).hom.hom.1 =
    (TensorProduct.comm k X.obj.V Y.obj.V).toLinearMap ∘ₗ (R X Y).1 :=
  (hR.exists_iso X Y).choose_spec

theorem braiding_apply (X Y : FreeLusztigRep G k q) (t : X.obj.V ⊗[k] Y.obj.V) :
    (braiding hR X Y).hom.hom.1 t = TensorProduct.comm k X.obj.V Y.obj.V ((R X Y).1 t) :=
  LinearMap.congr_fun (braiding_hom hR X Y) t

section Slots

variable {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- The exchange of the first factor with the outer one of a pair, one after the other. -/
theorem assoc_comm_assoc_p13 (t : Module.End k (U ⊗[k] W)) (x : (U ⊗[k] V) ⊗[k] W) :
    TensorProduct.assoc k V W U (TensorProduct.comm k U (V ⊗[k] W)
        (TensorProduct.assoc k U V W (Slot.p13 k U V W t x))) =
      LinearMap.lTensor V ((TensorProduct.comm k U W).toLinearMap ∘ₗ t)
        (TensorProduct.assoc k V U W
          (LinearMap.rTensor W (TensorProduct.comm k U V).toLinearMap x)) := by
  refine LinearMap.congr_fun (f := (TensorProduct.assoc k V W U).toLinearMap ∘ₗ
    (TensorProduct.comm k U (V ⊗[k] W)).toLinearMap ∘ₗ (TensorProduct.assoc k U V W).toLinearMap ∘ₗ
      Slot.p13 k U V W t) (g := LinearMap.lTensor V ((TensorProduct.comm k U W).toLinearMap ∘ₗ t) ∘ₗ
        (TensorProduct.assoc k V U W).toLinearMap ∘ₗ
          LinearMap.rTensor W (TensorProduct.comm k U V).toLinearMap)
    (TensorProduct.ext_threefold fun u v w => ?_) x
  change TensorProduct.assoc k V W U (TensorProduct.comm k U (V ⊗[k] W)
    (TensorProduct.assoc k U V W (Slot.exchangeLast k U V W (t (u ⊗ₜ w) ⊗ₜ v)))) =
      v ⊗ₜ TensorProduct.comm k U W (t (u ⊗ₜ w))
  generalize t (u ⊗ₜ w) = y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul u w => rfl
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, TensorProduct.tmul_add, hx, hy]

/-- The exchange of the last factor with the outer one of a pair, one after the other. -/
theorem assoc_symm_comm_p13 (t : Module.End k (U ⊗[k] W)) (x : (U ⊗[k] V) ⊗[k] W) :
    (TensorProduct.assoc k W U V).symm
        (TensorProduct.comm k (U ⊗[k] V) W (Slot.p13 k U V W t x)) =
      LinearMap.rTensor V ((TensorProduct.comm k U W).toLinearMap ∘ₗ t)
        ((TensorProduct.assoc k U W V).symm (LinearMap.lTensor U
          (TensorProduct.comm k V W).toLinearMap (TensorProduct.assoc k U V W x))) := by
  refine LinearMap.congr_fun (f := (TensorProduct.assoc k W U V).symm.toLinearMap ∘ₗ
    (TensorProduct.comm k (U ⊗[k] V) W).toLinearMap ∘ₗ Slot.p13 k U V W t)
    (g := LinearMap.rTensor V ((TensorProduct.comm k U W).toLinearMap ∘ₗ t) ∘ₗ
      (TensorProduct.assoc k U W V).symm.toLinearMap ∘ₗ
        LinearMap.lTensor U (TensorProduct.comm k V W).toLinearMap ∘ₗ
          (TensorProduct.assoc k U V W).toLinearMap)
    (TensorProduct.ext_threefold fun u v w => ?_) x
  change (TensorProduct.assoc k W U V).symm (TensorProduct.comm k (U ⊗[k] V) W
    (Slot.exchangeLast k U V W (t (u ⊗ₜ w) ⊗ₜ v))) = TensorProduct.comm k U W (t (u ⊗ₜ w)) ⊗ₜ v
  generalize t (u ⊗ₜ w) = y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul u w => rfl
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

end Slots

/-- **The braiding of an R-matrix family.** -/
@[reducible]
def braided : BraidedCategory (FreeLusztigRep G k q) where
  braiding := braiding hR
  braiding_naturality_right X Y Z f := by
    refine ObjectProperty.hom_ext _ (LusztigRep.hom_ext
      (LinearMap.ext fun (t : X.obj.V ⊗[k] Y.obj.V) => ?_))
    change (braiding hR X Z).hom.hom.1 (TensorProduct.map LinearMap.id f.hom.1 t) =
      TensorProduct.map f.hom.1 LinearMap.id ((braiding hR X Y).hom.hom.1 t)
    rw [braiding_apply, braiding_apply]
    exact (congrArg _ (LinearMap.congr_fun (hR.natural (𝟙 X) f) t).symm).trans
      (TensorProduct.map_comm _ _ _).symm
  braiding_naturality_left {X Y} f Z := by
    refine ObjectProperty.hom_ext _ (LusztigRep.hom_ext
      (LinearMap.ext fun (t : X.obj.V ⊗[k] Z.obj.V) => ?_))
    change (braiding hR Y Z).hom.hom.1 (TensorProduct.map f.hom.1 LinearMap.id t) =
      TensorProduct.map LinearMap.id f.hom.1 ((braiding hR X Z).hom.hom.1 t)
    rw [braiding_apply, braiding_apply]
    exact (congrArg _ (LinearMap.congr_fun (hR.natural f (𝟙 Z)) t).symm).trans
      (TensorProduct.map_comm _ _ _).symm
  hexagon_forward X Y Z := by
    refine ObjectProperty.hom_ext _ (LusztigRep.hom_ext
      (LinearMap.ext fun (t : (X.obj.V ⊗[k] Y.obj.V) ⊗[k] Z.obj.V) => ?_))
    change TensorProduct.assoc k Y.obj.V Z.obj.V X.obj.V ((braiding hR X (Y ⊗ Z)).hom.hom.1
        (TensorProduct.assoc k X.obj.V Y.obj.V Z.obj.V t)) =
      LinearMap.lTensor Y.obj.V (braiding hR X Z).hom.hom.1 (TensorProduct.assoc k _ _ _
        (LinearMap.rTensor Z.obj.V (braiding hR X Y).hom.hom.1 t))
    refine Eq.trans (congrArg (TensorProduct.assoc k Y.obj.V Z.obj.V X.obj.V)
      ((braiding_apply hR X (Y ⊗ Z) _).trans (congrArg _
        ((LinearEquiv.symm_apply_eq _).1 (hR.tensor_right X Y Z t))))) ?_
    refine (assoc_comm_assoc_p13 _ _).trans ?_
    rw [braiding_hom hR X Z, braiding_hom hR X Y]
    exact congrArg _ (congrArg _ (LinearMap.rTensor_comp_apply _ _ _ _).symm)
  hexagon_reverse X Y Z := by
    refine ObjectProperty.hom_ext _ (LusztigRep.hom_ext
      (LinearMap.ext fun (t : X.obj.V ⊗[k] (Y.obj.V ⊗[k] Z.obj.V)) => ?_))
    change (TensorProduct.assoc k Z.obj.V X.obj.V Y.obj.V).symm
        ((braiding hR (X ⊗ Y) Z).hom.hom.1
          ((TensorProduct.assoc k X.obj.V Y.obj.V Z.obj.V).symm t)) =
      LinearMap.rTensor Y.obj.V (braiding hR X Z).hom.hom.1 ((TensorProduct.assoc k _ _ _).symm
        (LinearMap.lTensor X.obj.V (braiding hR Y Z).hom.hom.1 t))
    refine Eq.trans (congrArg (TensorProduct.assoc k Z.obj.V X.obj.V Y.obj.V).symm
      ((braiding_apply hR (X ⊗ Y) Z _).trans (congrArg _ (hR.tensor_left X Y Z _)))) ?_
    refine (assoc_symm_comm_p13 _ _).trans ?_
    rw [braiding_hom hR X Z, braiding_hom hR Y Z]
    refine congrArg _ (congrArg _ (Eq.trans (congrArg _ ?_)
      (LinearMap.lTensor_comp_apply _ _ _ _).symm))
    exact (LinearEquiv.apply_symm_apply _ _).trans
      (congrArg (LinearMap.lTensor X.obj.V (R Y Z).1) (LinearEquiv.apply_symm_apply _ _))

end FurtherTheory.CharacterVariety

end
