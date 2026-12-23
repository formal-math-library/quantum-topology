import Canon.Bridge.Proofs.DrinfeldCategory.Series
import Canon.DrinfeldCategory.Monoidal
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.Category

/-!
# Topologically free modules given by operators on a module over the power series

Let `M` be a free module over `k⟦ℏ⟧` of finite rank, with operators `σ x` for `x` in a Lie algebra
`g`. A topologically free module `V⟦ℏ⟧` of `g` is presented by them when `k⟦ℏ⟧ ⊗ V` is identified
with `M` and the action of `g` becomes `σ`. Then the morphisms are the linear maps that commute with
the operators, and tensor products, units and the associativity constraint of a series can be
computed on the modules over `k⟦ℏ⟧`.

## Main definitions

* `Published3.Links.WeightModules.IsPresentation`: operators on a module over the power series that
  are the action on a topologically free module.
* `Published3.Links.WeightModules.IsPresentation.hom`: the morphism of a linear map that commutes
  with the operators.
* `Published3.Links.WeightModules.tensorEquiv`, `tensorAction`: the presentation of a tensor
  product.

## Main results

* `Published3.Links.WeightModules.IsPresentation.associator_hom`: the associativity constraint.
* `Published3.Links.WeightModules.conj_seriesEnd_actSeries₃`: the action of a series in three legs.
-/

universe u

open CategoryTheory TopologicallyFreeLieModule Bridge.FormalRep
open Canon (seriesEnd)
open TensorProduct.AlgebraTensorModule (distribBaseChange)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Published3.Links.WeightModules

section Conjugation

variable {S A B M N : Type*} [CommRing S] [AddCommGroup A] [Module S A] [AddCommGroup B]
  [Module S B] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N] (e : A ≃ₗ[S] M)
  (d : B ≃ₗ[S] N)

theorem rTensor_conj (f : Module.End S M) :
    (e.symm.conj f).rTensor B = (TensorProduct.congr e d).symm.conj (f.rTensor N) :=
  TensorProduct.ext' fun a b => by simp [LinearEquiv.conj_apply]

theorem lTensor_conj (f : Module.End S N) :
    (d.symm.conj f).lTensor A = (TensorProduct.congr e d).symm.conj (f.lTensor M) :=
  TensorProduct.ext' fun a b => by simp [LinearEquiv.conj_apply]

theorem trans_conj_symm_conj (A' : B ≃ₗ[S] M) (f : Module.End S M) :
    (e.trans A'.symm).conj (e.symm.conj f) = A'.symm.conj f :=
  LinearMap.ext fun y => by simp [LinearEquiv.conj_apply]

end Conjugation

section Operators

variable {S g M M' N N' : Type*} [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup M']
  [Module S M'] [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N']

/-- The operators on a tensor product: the sum of those on the two factors. -/
def tensorAction (σ : g → Module.End S M) (τ : g → Module.End S N) (x : g) :
    Module.End S (M ⊗[S] N) :=
  (σ x).rTensor N + (τ x).lTensor M

theorem tensorAction_rTensor {σ : g → Module.End S M} {σ' : g → Module.End S M'} {f : M →ₗ[S] M'}
    (hf : ∀ x, f ∘ₗ σ x = σ' x ∘ₗ f) (τ : g → Module.End S N) (x : g) :
    f.rTensor N ∘ₗ tensorAction σ τ x = tensorAction σ' τ x ∘ₗ f.rTensor N :=
  TensorProduct.ext' fun a c => by
    have h : f (σ x a) = σ' x (f a) := LinearMap.congr_fun (hf x) a
    simp [tensorAction, h]

theorem tensorAction_lTensor {τ : g → Module.End S N} {τ' : g → Module.End S N'} {f : N →ₗ[S] N'}
    (hf : ∀ x, f ∘ₗ τ x = τ' x ∘ₗ f) (σ : g → Module.End S M) (x : g) :
    f.lTensor M ∘ₗ tensorAction σ τ x = tensorAction σ τ' x ∘ₗ f.lTensor M :=
  TensorProduct.ext' fun a c => by
    have h : f (τ x c) = τ' x (f c) := LinearMap.congr_fun (hf x) c
    simp [tensorAction, h]

end Operators

section Coherence

variable {k U V W M N P : Type*} [CommRing k] [AddCommGroup U] [Module k U] [AddCommGroup V]
  [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup M] [Module (PowerSeries k) M]
  [AddCommGroup N] [Module (PowerSeries k) N] [AddCommGroup P] [Module (PowerSeries k) P]

/-- The identifications of the two bracketings of a triple tensor product agree. -/
theorem assoc_congr_distrib (e : PowerSeries k ⊗[k] U ≃ₗ[PowerSeries k] M)
    (d : PowerSeries k ⊗[k] V ≃ₗ[PowerSeries k] N) (c : PowerSeries k ⊗[k] W ≃ₗ[PowerSeries k] P)
    (y : PowerSeries k ⊗[k] ((U ⊗[k] V) ⊗[k] W)) :
    TensorProduct.assoc (PowerSeries k) M N P ((distribBaseChange k (PowerSeries k) (U ⊗[k] V) W ≪≫ₗ
        TensorProduct.congr (distribBaseChange k (PowerSeries k) U V ≪≫ₗ
          TensorProduct.congr e d) c) y) =
      (distribBaseChange k (PowerSeries k) U (V ⊗[k] W) ≪≫ₗ TensorProduct.congr e
        (distribBaseChange k (PowerSeries k) V W ≪≫ₗ TensorProduct.congr d c))
          ((TensorProduct.assoc k U V W).toLinearMap.baseChange (PowerSeries k) y) := by
  refine LinearMap.congr_fun (f := (TensorProduct.assoc (PowerSeries k) M N P).toLinearMap ∘ₗ
      (distribBaseChange k (PowerSeries k) (U ⊗[k] V) W ≪≫ₗ
        TensorProduct.congr (distribBaseChange k (PowerSeries k) U V ≪≫ₗ
          TensorProduct.congr e d) c).toLinearMap)
    (g := (distribBaseChange k (PowerSeries k) U (V ⊗[k] W) ≪≫ₗ TensorProduct.congr e
        (distribBaseChange k (PowerSeries k) V W ≪≫ₗ TensorProduct.congr d c)).toLinearMap ∘ₗ
      (TensorProduct.assoc k U V W).toLinearMap.baseChange (PowerSeries k))
    (Canon.WeightRepresentation.baseChange_ext₂ fun a w => ?_) y
  induction a using TensorProduct.induction_on with
  | zero => rw [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, map_zero]
  | add a a' h h' => rw [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, map_add, h, h']
  | tmul u v => simp

end Coherence

section Presentation

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]
  {X Y Z X' Y' : TopologicallyFreeLieModule k g} [Module.Finite k X.V] [Module.Finite k Y.V]
  [Module.Finite k Z.V] [Module.Finite k X'.V] [Module.Finite k Y'.V]
  {M N P M' N' : Type*} [AddCommGroup M] [Module (PowerSeries k) M] [AddCommGroup N]
  [Module (PowerSeries k) N] [AddCommGroup P] [Module (PowerSeries k) P]
  [AddCommGroup M'] [Module (PowerSeries k) M'] [AddCommGroup N'] [Module (PowerSeries k) N']

/-- The isomorphism `e` of `k⟦ℏ⟧ ⊗ V` with `M` carries the action of `g` on the topologically free
module `X = V⟦ℏ⟧` to the operators `σ x` on `M`. -/
def IsPresentation (X : TopologicallyFreeLieModule k g) [Module.Finite k X.V]
    (e : PowerSeries k ⊗[k] X.V ≃ₗ[PowerSeries k] M) (σ : g → Module.End (PowerSeries k) M) :
    Prop :=
  ∀ x, seriesEnd k X.V (X.ρ x) = e.symm.conj (σ x)

variable {e : PowerSeries k ⊗[k] X.V ≃ₗ[PowerSeries k] M} {σ : g → Module.End (PowerSeries k) M}
  {d : PowerSeries k ⊗[k] Y.V ≃ₗ[PowerSeries k] N} {τ : g → Module.End (PowerSeries k) N}
  {c : PowerSeries k ⊗[k] Z.V ≃ₗ[PowerSeries k] P} {υ : g → Module.End (PowerSeries k) P}
  {e' : PowerSeries k ⊗[k] X'.V ≃ₗ[PowerSeries k] M'} {σ' : g → Module.End (PowerSeries k) M'}
  {d' : PowerSeries k ⊗[k] Y'.V ≃ₗ[PowerSeries k] N'} {τ' : g → Module.End (PowerSeries k) N'}
  (hX : IsPresentation X e σ) (hY : IsPresentation Y d τ) (hZ : IsPresentation Z c υ)
  (hX' : IsPresentation X' e' σ') (hY' : IsPresentation Y' d' τ')

/-- The morphism of modules given by a linear map that commutes with the operators. -/
def IsPresentation.hom (f : M →ₗ[PowerSeries k] N) (hf : ∀ x, f ∘ₗ σ x = τ x ∘ₗ f) : X ⟶ Y :=
  ⟨(Equiv.ofBijective _ seriesHom_bijective).symm (d.symm.toLinearMap ∘ₗ f ∘ₗ e.toLinearMap),
    fun x => seriesHom_bijective.1 (by
      have h := (Equiv.ofBijective _ (seriesHom_bijective (k := k) (M := X.V)
        (N := Y.V))).apply_symm_apply (d.symm.toLinearMap ∘ₗ f ∘ₗ e.toLinearMap)
      rw [seriesHom_comp, seriesHom_comp, seriesHom_ofSeries, seriesHom_ofSeries, hX x, hY x]
      refine (congrArg (· ∘ₗ _) h).trans (Eq.trans ?_ (congrArg (_ ∘ₗ ·) h).symm)
      refine LinearMap.ext fun y => ?_
      simpa [LinearEquiv.conj_apply] using LinearMap.congr_fun (hf x) (e y))⟩

theorem IsPresentation.seriesHom_hom (f : M →ₗ[PowerSeries k] N)
    (hf : ∀ x, f ∘ₗ σ x = τ x ∘ₗ f) :
    seriesHom (hX.hom hY f hf).1 = d.symm.toLinearMap ∘ₗ f ∘ₗ e.toLinearMap :=
  (Equiv.ofBijective _ seriesHom_bijective).apply_symm_apply _

include hX hY in
/-- Every morphism is given by one linear map that commutes with the operators. -/
theorem IsPresentation.exists_hom (F : X ⟶ Y) : ∃ f hf, F = hX.hom hY f hf := by
  refine ⟨d.toLinearMap ∘ₗ seriesHom F.1 ∘ₗ e.symm.toLinearMap, fun x => ?_,
    Subtype.ext (seriesHom_bijective.1 ?_)⟩
  · have h := congrArg seriesHom (F.2 x)
    rw [seriesHom_comp, seriesHom_comp, seriesHom_ofSeries, seriesHom_ofSeries, hX x, hY x] at h
    refine LinearMap.ext fun y => d.symm.injective ?_
    simpa [LinearEquiv.conj_apply] using LinearMap.congr_fun h (e.symm y)
  · rw [seriesHom_hom]
    refine LinearMap.ext fun y => ?_
    simp

/-- The morphism depends only on the linear map and on the two identifications. -/
theorem IsPresentation.hom_congr {σ₁ : g → Module.End (PowerSeries k) M}
    {τ₁ : g → Module.End (PowerSeries k) N} (hX₁ : IsPresentation X e σ₁)
    (hY₁ : IsPresentation Y d τ₁) {f f' : M →ₗ[PowerSeries k] N} {hf : ∀ x, f ∘ₗ σ x = τ x ∘ₗ f}
    {hf' : ∀ x, f' ∘ₗ σ₁ x = τ₁ x ∘ₗ f'} (h : f = f') :
    hX.hom hY f hf = hX₁.hom hY₁ f' hf' := by
  subst h
  rfl

omit [Module.Finite k X.V] [Module.Finite k Z.V] in
theorem IsPresentation.comp_comm {τ₁ : g → Module.End (PowerSeries k) N}
    (hY : IsPresentation Y d τ) (hY₁ : IsPresentation Y d τ₁) {f : M →ₗ[PowerSeries k] N}
    {f' : N →ₗ[PowerSeries k] P} (hf : ∀ x, f ∘ₗ σ x = τ x ∘ₗ f)
    (hf' : ∀ x, f' ∘ₗ τ₁ x = υ x ∘ₗ f') (x : g) : (f' ∘ₗ f) ∘ₗ σ x = υ x ∘ₗ f' ∘ₗ f := by
  have h : τ x = τ₁ x := d.symm.conj.injective ((hY x).symm.trans (hY₁ x))
  rw [LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc, h, hf', LinearMap.comp_assoc]

/-- Morphisms are composed by composing the linear maps. -/
theorem IsPresentation.hom_comp {τ₁ : g → Module.End (PowerSeries k) N}
    (hY₁ : IsPresentation Y d τ₁) {f : M →ₗ[PowerSeries k] N} {hf : ∀ x, f ∘ₗ σ x = τ x ∘ₗ f}
    {f' : N →ₗ[PowerSeries k] P} {hf' : ∀ x, f' ∘ₗ τ₁ x = υ x ∘ₗ f'} :
    hX.hom hY f hf ≫ hY₁.hom hZ f' hf' = hX.hom hZ (f' ∘ₗ f) (hY.comp_comm hY₁ hf hf') :=
  Subtype.ext (seriesHom_bijective.1 (by
    refine (seriesHom_comp _ _).trans ?_
    rw [seriesHom_hom, seriesHom_hom, seriesHom_hom]
    refine LinearMap.ext fun y => ?_
    simp))

theorem IsPresentation.hom_id : hX.hom hX LinearMap.id (fun _ => rfl) = 𝟙 X :=
  Subtype.ext (seriesHom_bijective.1 (by
    refine Eq.trans ?_ ((seriesHom_const LinearMap.id).trans LinearMap.baseChange_id).symm
    rw [seriesHom_hom]
    exact LinearMap.ext e.symm_apply_apply))

theorem IsPresentation.hom_injective {f f' : M →ₗ[PowerSeries k] N}
    {hf : ∀ x, f ∘ₗ σ x = τ x ∘ₗ f} {hf' : ∀ x, f' ∘ₗ σ x = τ x ∘ₗ f'}
    (h : hX.hom hY f hf = hX.hom hY f' hf') : f = f' := by
  have h1 := congrArg (fun F : X ⟶ Y => seriesHom F.1) h
  simp only [seriesHom_hom] at h1
  refine LinearMap.ext fun y => d.symm.injective ?_
  simpa using LinearMap.congr_fun h1 (e.symm y)

/-- Two modules presented by the same operators are isomorphic. -/
def IsPresentation.iso {d : PowerSeries k ⊗[k] Y.V ≃ₗ[PowerSeries k] M}
    (hY : IsPresentation Y d σ) : X ≅ Y where
  hom := hX.hom hY LinearMap.id fun _ => rfl
  inv := hY.hom hX LinearMap.id fun _ => rfl
  hom_inv_id := (hX.hom_comp hY hX hY).trans hX.hom_id
  inv_hom_id := (hY.hom_comp hX hY hX).trans hY.hom_id

instance finite_tensorObj : Module.Finite k (tensorObj X Y).V :=
  inferInstanceAs (Module.Finite k (X.V ⊗[k] Y.V))

/-- The tensor product of two identifications. -/
def tensorEquiv (e : PowerSeries k ⊗[k] X.V ≃ₗ[PowerSeries k] M)
    (d : PowerSeries k ⊗[k] Y.V ≃ₗ[PowerSeries k] N) :
    PowerSeries k ⊗[k] (tensorObj X Y).V ≃ₗ[PowerSeries k] M ⊗[PowerSeries k] N :=
  (distribBaseChange k (PowerSeries k) X.V Y.V).trans (TensorProduct.congr e d)

/-- A series of endomorphisms of the first factor of a tensor product. -/
theorem seriesEnd_rTensor {a : PowerSeries (Module.End k X.V)} {A : Module.End (PowerSeries k) M}
    (h : seriesEnd k X.V a = e.symm.conj A) :
    seriesEnd k (tensorObj X Y).V
        (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V Y.V) a) =
      (tensorEquiv e d).symm.conj (A.rTensor N) := by
  have h₁ : seriesEnd k (X.V ⊗[k] Y.V)
      (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V Y.V) a) =
        (distribBaseChange k (PowerSeries k) X.V Y.V).symm.conj
          ((seriesEnd k X.V a).rTensor (PowerSeries k ⊗[k] Y.V)) := by
    rw [← seriesHom_ofSeries, ← seriesHom_ofSeries]
    exact seriesHom_rTensor (FormalHom.ofSeries a)
  rw [h, rTensor_conj e d] at h₁
  exact h₁

/-- A series of endomorphisms of the second factor of a tensor product. -/
theorem seriesEnd_lTensor {a : PowerSeries (Module.End k Y.V)} {A : Module.End (PowerSeries k) N}
    (h : seriesEnd k Y.V a = d.symm.conj A) :
    seriesEnd k (tensorObj X Y).V
        (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Y.V X.V) a) =
      (tensorEquiv e d).symm.conj (A.lTensor M) := by
  have h₁ : seriesEnd k (X.V ⊗[k] Y.V)
      (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Y.V X.V) a) =
        (distribBaseChange k (PowerSeries k) X.V Y.V).symm.conj
          ((seriesEnd k Y.V a).lTensor (PowerSeries k ⊗[k] X.V)) := by
    rw [← seriesHom_ofSeries, ← seriesHom_ofSeries]
    exact seriesHom_lTensor (FormalHom.ofSeries a)
  rw [h, lTensor_conj e d] at h₁
  exact h₁

include hX hY in
theorem IsPresentation.tensor :
    IsPresentation (tensorObj X Y) (tensorEquiv e d) (tensorAction σ τ) := by
  intro x
  refine (congrArg (seriesEnd k (tensorObj X Y).V) (tensorObj_ρ_apply X Y x)).trans ?_
  refine (map_add (seriesEnd k (tensorObj X Y).V) _ _).trans ?_
  rw [tensorAction, map_add]
  exact congrArg₂ (· + ·) (seriesEnd_rTensor (hX x)) (seriesEnd_lTensor (hY x))

theorem IsPresentation.rTensorHom_hom (f : M →ₗ[PowerSeries k] M')
    (hf : ∀ x, f ∘ₗ σ x = σ' x ∘ₗ f) :
    rTensorHom (hX.hom hX' f hf) Y =
      (hX.tensor hY).hom (hX'.tensor hY) (f.rTensor N) (tensorAction_rTensor hf τ) :=
  Subtype.ext (seriesHom_bijective.1 (by
    refine (seriesHom_rTensor (P := Y.V) _).trans ?_
    rw [seriesHom_hom, seriesHom_hom]
    refine LinearMap.ext fun y => congrArg (distribBaseChange k (PowerSeries k) X'.V Y.V).symm ?_
    exact LinearMap.congr_fun (f := (e'.symm.toLinearMap ∘ₗ f ∘ₗ e.toLinearMap).rTensor
        (PowerSeries k ⊗[k] Y.V)) (g := (TensorProduct.congr e' d).symm.toLinearMap ∘ₗ
          f.rTensor N ∘ₗ (TensorProduct.congr e d).toLinearMap)
      (TensorProduct.ext' fun a c => by simp) _))

theorem IsPresentation.lTensorHom_hom (f : N →ₗ[PowerSeries k] N')
    (hf : ∀ x, f ∘ₗ τ x = τ' x ∘ₗ f) :
    lTensorHom X (hY.hom hY' f hf) =
      (hX.tensor hY).hom (hX.tensor hY') (f.lTensor M) (tensorAction_lTensor hf σ) :=
  Subtype.ext (seriesHom_bijective.1 (by
    refine (seriesHom_lTensor (P := X.V) _).trans ?_
    rw [seriesHom_hom, seriesHom_hom]
    refine LinearMap.ext fun y => congrArg (distribBaseChange k (PowerSeries k) X.V Y'.V).symm ?_
    exact LinearMap.congr_fun (f := (d'.symm.toLinearMap ∘ₗ f ∘ₗ d.toLinearMap).lTensor
        (PowerSeries k ⊗[k] X.V)) (g := (TensorProduct.congr e d').symm.toLinearMap ∘ₗ
          f.lTensor M ∘ₗ (TensorProduct.congr e d).toLinearMap)
      (TensorProduct.ext' fun a c => by simp) _))

instance finite_unit : Module.Finite k (TopologicallyFreeLieModule.unit k g).V :=
  inferInstanceAs (Module.Finite k k)

variable (k g) in
/-- The module of the unit is the ring of power series. -/
def unitEquiv : PowerSeries k ⊗[k] (TopologicallyFreeLieModule.unit k g).V ≃ₗ[PowerSeries k]
    PowerSeries k :=
  TensorProduct.AlgebraTensorModule.rid k (PowerSeries k) (PowerSeries k)

theorem isPresentation_unit :
    IsPresentation (TopologicallyFreeLieModule.unit k g) (unitEquiv k g) 0 := fun x => by
  rw [unit_ρ_apply, map_zero, Pi.zero_apply, map_zero]

theorem IsPresentation.lid_hom (h : ∀ x, (TensorProduct.lid (PowerSeries k) M).toLinearMap ∘ₗ
      tensorAction (0 : g → Module.End (PowerSeries k) (PowerSeries k)) σ x =
        σ x ∘ₗ (TensorProduct.lid (PowerSeries k) M).toLinearMap) :
    (lid X).hom = (isPresentation_unit.tensor hX).hom hX
      (TensorProduct.lid (PowerSeries k) M).toLinearMap h :=
  Subtype.ext (seriesHom_bijective.1 (by
    rw [seriesHom_hom]
    refine (seriesHom_const _).trans ?_
    refine Canon.WeightRepresentation.baseChange_ext₂ (M := k) (N := X.V) fun r v => ?_
    refine e.injective (Eq.trans ?_ (e.apply_symm_apply _).symm)
    change e ((1 : PowerSeries k) ⊗ₜ[k] (r • v)) = TensorProduct.lid (PowerSeries k) M
      (TensorProduct.congr (TensorProduct.AlgebraTensorModule.rid k (PowerSeries k) (PowerSeries k))
        e (distribBaseChange k (PowerSeries k) k X.V ((1 : PowerSeries k) ⊗ₜ[k] (r ⊗ₜ[k] v))))
    simp [← map_smul]))

theorem IsPresentation.rid_hom (h : ∀ x, (TensorProduct.rid (PowerSeries k) M).toLinearMap ∘ₗ
      tensorAction σ (0 : g → Module.End (PowerSeries k) (PowerSeries k)) x =
        σ x ∘ₗ (TensorProduct.rid (PowerSeries k) M).toLinearMap) :
    (rid X).hom = (hX.tensor isPresentation_unit).hom hX
      (TensorProduct.rid (PowerSeries k) M).toLinearMap h :=
  Subtype.ext (seriesHom_bijective.1 (by
    rw [seriesHom_hom]
    refine (seriesHom_const _).trans ?_
    refine Canon.WeightRepresentation.baseChange_ext₂ (M := X.V) (N := k) fun v r => ?_
    refine e.injective (Eq.trans ?_ (e.apply_symm_apply _).symm)
    change e ((1 : PowerSeries k) ⊗ₜ[k] (r • v)) = TensorProduct.rid (PowerSeries k) M
      (TensorProduct.congr e
        (TensorProduct.AlgebraTensorModule.rid k (PowerSeries k) (PowerSeries k))
          (distribBaseChange k (PowerSeries k) X.V k ((1 : PowerSeries k) ⊗ₜ[k] (v ⊗ₜ[k] r))))
    simp [← map_smul]))

end Presentation


/-- The linear map of a series of endomorphisms after a constant series. -/
theorem seriesHom_ofSeries_comp_const {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Module.Free k V] [Module.Finite k V] [Module.Free k W]
    [Module.Finite k W] (a : PowerSeries (Module.End k W)) (f : V →ₗ[k] W) :
    seriesHom (FormalHom.comp (FormalHom.ofSeries a) (FormalHom.const f)) =
      seriesEnd k W a ∘ₗ f.baseChange (PowerSeries k) := by
  rw [seriesHom_comp, seriesHom_ofSeries, seriesHom_const]

section Constraint

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]
  {X Y Z : TopologicallyFreeLieModule k g} [Module.Finite k X.V] [Module.Finite k Y.V]
  [Module.Finite k Z.V]
  {M N P : Type*} [AddCommGroup M] [Module (PowerSeries k) M] [AddCommGroup N]
  [Module (PowerSeries k) N] [AddCommGroup P] [Module (PowerSeries k) P]
  {e : PowerSeries k ⊗[k] X.V ≃ₗ[PowerSeries k] M} {σ : g → Module.End (PowerSeries k) M}
  {d : PowerSeries k ⊗[k] Y.V ≃ₗ[PowerSeries k] N} {τ : g → Module.End (PowerSeries k) N}
  {c : PowerSeries k ⊗[k] Z.V ≃ₗ[PowerSeries k] P} {υ : g → Module.End (PowerSeries k) P}
  (hX : IsPresentation X e σ) (hY : IsPresentation Y d τ) (hZ : IsPresentation Z c υ)
  {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}

/-- The linear map of the associativity constraint of an invertible invariant series. -/
theorem seriesHom_associator_hom (h₁ : IsUnit Φ)
    (h₂ : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3) :
    seriesHom (TopologicallyFreeLieModule.associator Φ X Y Z).hom.1 =
      seriesEnd k (X.V ⊗[k] (Y.V ⊗[k] Z.V)) (actSeries₃ X Y Z Φ) ∘ₗ
        (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.baseChange (PowerSeries k) := by
  exact (congrArg seriesHom (congrArg (fun u => FormalHom.comp (FormalHom.ofSeries
    (actSeries₃ X Y Z u)) (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap))
      (assocUnit_of_isUnit h₁ h₂))).trans (seriesHom_ofSeries_comp_const _ _)

/-- The identification of a triple tensor product, with the other bracketing. -/
def tripleEquiv (e : PowerSeries k ⊗[k] X.V ≃ₗ[PowerSeries k] M)
    (d : PowerSeries k ⊗[k] Y.V ≃ₗ[PowerSeries k] N)
    (c : PowerSeries k ⊗[k] Z.V ≃ₗ[PowerSeries k] P) :
    PowerSeries k ⊗[k] (tensorObj X (tensorObj Y Z)).V ≃ₗ[PowerSeries k]
      (M ⊗[PowerSeries k] N) ⊗[PowerSeries k] P :=
  (tensorEquiv e (tensorEquiv d c)).trans (TensorProduct.assoc (PowerSeries k) M N P).symm

theorem IsPresentation.associator_hom (h₁ : IsUnit Φ)
    (h₂ : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    {A : Module.End (PowerSeries k) ((M ⊗[PowerSeries k] N) ⊗[PowerSeries k] P)}
    (hA : (tripleEquiv e d c).conj (seriesEnd k (tensorObj X (tensorObj Y Z)).V
      (actSeries₃ X Y Z Φ)) = A)
    (hf : ∀ x, ((TensorProduct.assoc (PowerSeries k) M N P).toLinearMap ∘ₗ A) ∘ₗ
        tensorAction (tensorAction σ τ) υ x = tensorAction σ (tensorAction τ υ) x ∘ₗ
          (TensorProduct.assoc (PowerSeries k) M N P).toLinearMap ∘ₗ A) :
    (TopologicallyFreeLieModule.associator Φ X Y Z).hom =
      ((hX.tensor hY).tensor hZ).hom (hX.tensor (hY.tensor hZ))
        ((TensorProduct.assoc (PowerSeries k) M N P).toLinearMap ∘ₗ A) hf := by
  refine Subtype.ext (seriesHom_bijective.1 ((seriesHom_associator_hom h₁ h₂).trans
    (Eq.trans ?_ (IsPresentation.seriesHom_hom _ _ _ _).symm)))
  refine LinearMap.ext fun y => ?_
  refine (tensorEquiv e (tensorEquiv d c)).injective
    (Eq.trans ?_ ((tensorEquiv e (tensorEquiv d c)).apply_symm_apply _).symm)
  have h : TensorProduct.assoc (PowerSeries k) M N P (tensorEquiv (tensorEquiv e d) c y) =
      tensorEquiv e (tensorEquiv d c)
        ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.baseChange (PowerSeries k) y) :=
    assoc_congr_distrib e d c y
  rw [← hA]
  refine Eq.trans ?_ ((TensorProduct.assoc (PowerSeries k) M N P).apply_symm_apply _).symm
  refine congrArg (tensorEquiv e (tensorEquiv d c)) (congrArg (seriesEnd k _ _) ?_)
  exact ((tensorEquiv e (tensorEquiv d c)).symm_apply_eq.2 h).symm

end Constraint

/-- The action of series of endomorphisms, as a homomorphism of rings. -/
def seriesRingHom (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] [Module.Free k V]
    [Module.Finite k V] :
    PowerSeries (Module.End k V) →+* Module.End (PowerSeries k) (PowerSeries k ⊗[k] V) :=
  (seriesEnd k V).toRingHom

theorem seriesEnd_algebraMap_apply {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [Module.Free k V] [Module.Finite k V] (c : k) (y : PowerSeries k ⊗[k] V) :
    seriesEnd k V (algebraMap k _ c) y = PowerSeries.C c • y := by
  rw [AlgHom.commutes]
  exact (algebraMap_smul (PowerSeries k) c y).symm

section Associator

open Canon Canon.FiniteType Canon.WeightRepresentation

attribute [local instance] endAlgebra endAlgebra_isScalarTower

section Series

variable {k V E A : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup E] [Module (PowerSeries k) E] [Module.Free (PowerSeries k) E]
  [Module.Finite (PowerSeries k) E] [Ring A] [Algebra k A]
  (T : PowerSeries k ⊗[k] V ≃ₗ[PowerSeries k] E) (θ : A →ₐ[k] PowerSeries (Module.End k V))
  (ρ : A →ₐ[k] Module.End (PowerSeries k) E)

/-- The action of a series with coefficients in an algebra. -/
theorem conj_seriesEnd_extend (h : ∀ a, T.conj (seriesEnd k V (θ a)) = ρ a) (u : PowerSeries A) :
    T.conj (seriesEnd k V (PowerSeries.extend θ.toRingHom u)) = adicEval ρ u := by
  have hC (a : A) : T.conj (seriesEnd k V (PowerSeries.extend θ.toRingHom (PowerSeries.C a))) =
      ρ a := by
    rw [PowerSeries.extend_C]
    exact h a
  have hk (c : k) :
      T.conj (seriesEnd k V (PowerSeries.extend θ.toRingHom (algebraMap k (PowerSeries A) c))) =
        algebraMap k (Module.End (PowerSeries k) E) c := by
    rw [PowerSeries.algebraMap_apply, hC, ρ.commutes]
  let Ψ : PowerSeries A →ₐ[k] Module.End (PowerSeries k) E :=
    { T.conjRingEquiv.toRingHom.comp ((seriesRingHom k V).comp
        (PowerSeries.extend θ.toRingHom)) with
      commutes' := hk }
  have hΨ (u : PowerSeries A) :
      Ψ u = T.conj (seriesEnd k V (PowerSeries.extend θ.toRingHom u)) := rfl
  have hX : Ψ PowerSeries.X = (PowerSeries.X : PowerSeries k) • 1 := by
    rw [hΨ, PowerSeries.extend_X, seriesEnd_X, map_smul]
    exact congrArg _ (LinearMap.ext T.apply_symm_apply)
  rw [← hΨ, adicEval_eq ρ Ψ (fun a => (hΨ _).trans (hC a)) hX]

omit [Module.Free (PowerSeries k) E] [Module.Finite (PowerSeries k) E] in
/-- The action of a tensor power of an enveloping algebra is determined on the legs. -/
theorem conj_seriesEnd_of_leg {g : Type*} [LieRing g] [LieAlgebra k g] {n : ℕ}
    (θ : EnvelopingPower k g n →ₐ[k] PowerSeries (Module.End k V))
    (ρ : EnvelopingPower k g n →ₐ[k] Module.End (PowerSeries k) E)
    (h : ∀ i x, T.conj (seriesEnd k V (θ (leg i x))) = ρ (leg i x)) (a : EnvelopingPower k g n) :
    T.conj (seriesEnd k V (θ a)) = ρ a := by
  have hmul (a a' : Module.End (PowerSeries k) (PowerSeries k ⊗[k] V)) :
      T.conj (a * a') = T.conj a * T.conj a' := T.conj_comp a' a
  have hk (c : k) : T.conj (seriesEnd k V (algebraMap k _ c)) =
      algebraMap k (Module.End (PowerSeries k) E) c := by
    refine LinearMap.ext fun y => ?_
    change T (seriesEnd k V (algebraMap k _ c) (T.symm y)) = PowerSeries.C c • y
    rw [seriesEnd_algebraMap_apply, map_smul, T.apply_symm_apply]
  have ha : a ∈ Algebra.adjoin k (Set.range fun p : Fin n × g => leg (k := k) p.1 p.2) :=
    BraidedPair.adjoin_leg (k := k) (g := g) (n := n) ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨⟨i, x⟩, rfl⟩ := ha
    exact h i x
  | algebraMap c => rw [θ.commutes, hk, ρ.commutes]
  | add a a' _ _ ha ha' => rw [map_add, map_add, map_add, ha, ha', map_add]
  | mul a a' _ _ ha ha' => rw [map_mul, map_mul, hmul, ha, ha', map_mul]

end Series

variable {k : Type u} [Field k] {g : Type u} [LieRing g] [LieAlgebra k g]
  {X Y Z : TopologicallyFreeLieModule k g} [Module.Finite k X.V] [Module.Finite k Y.V]
  [Module.Finite k Z.V]
  {M N P : Type*} [AddCommGroup M] [Module (PowerSeries k) M] [AddCommGroup N]
  [Module (PowerSeries k) N] [AddCommGroup P] [Module (PowerSeries k) P]
  {e : PowerSeries k ⊗[k] X.V ≃ₗ[PowerSeries k] M} {σ : g → Module.End (PowerSeries k) M}
  {d : PowerSeries k ⊗[k] Y.V ≃ₗ[PowerSeries k] N} {τ : g → Module.End (PowerSeries k) N}
  {c : PowerSeries k ⊗[k] Z.V ≃ₗ[PowerSeries k] P} {υ : g → Module.End (PowerSeries k) P}
  (hX : IsPresentation X e σ) (hY : IsPresentation Y d τ) (hZ : IsPresentation Z c υ)

include hX hY hZ in
/-- The action of the tensor power of the enveloping algebra in three legs. -/
theorem conj_seriesEnd_act₃ (ρ : EnvelopingPower k g 3 →ₐ[k]
      Module.End (PowerSeries k) ((M ⊗[PowerSeries k] N) ⊗[PowerSeries k] P))
    (hρ : ∀ x, ρ (leg 0 x) = ((σ x).rTensor N).rTensor P ∧
      ρ (leg 1 x) = ((τ x).lTensor M).rTensor P ∧
        ρ (leg 2 x) = (υ x).lTensor (M ⊗[PowerSeries k] N))
    (a : EnvelopingPower k g 3) :
    (tripleEquiv e d c).conj (seriesEnd k (tensorObj X (tensorObj Y Z)).V (act₃ X Y Z a)) =
      ρ a := by
  refine conj_seriesEnd_of_leg (V := (tensorObj X (tensorObj Y Z)).V) (tripleEquiv e d c)
    (act₃ X Y Z) ρ (fun i x => ?_) a
  fin_cases i
  · refine (congrArg (fun b => (tripleEquiv e d c).conj (seriesEnd k _ b))
      (act₃_legι_zero X Y Z x)).trans ?_
    refine (congrArg (tripleEquiv e d c).conj
      (seriesEnd_rTensor (d := tensorEquiv d c) (hX x))).trans ?_
    refine (trans_conj_symm_conj _ _ _).trans (Eq.trans ?_ (hρ x).1.symm)
    exact TensorProduct.ext_threefold fun _ _ _ => rfl
  · refine (congrArg (fun b => (tripleEquiv e d c).conj (seriesEnd k _ b))
      (act₃_legι_one X Y Z x)).trans ?_
    refine (congrArg (tripleEquiv e d c).conj
      (seriesEnd_lTensor (e := e) (seriesEnd_rTensor (d := c) (hY x)))).trans ?_
    refine (trans_conj_symm_conj _ _ _).trans (Eq.trans ?_ (hρ x).2.1.symm)
    exact TensorProduct.ext_threefold fun _ _ _ => rfl
  · refine (congrArg (fun b => (tripleEquiv e d c).conj (seriesEnd k _ b))
      (act₃_legι_two X Y Z x)).trans ?_
    refine (congrArg (tripleEquiv e d c).conj
      (seriesEnd_lTensor (e := e) (seriesEnd_lTensor (e := d) (hZ x)))).trans ?_
    refine (trans_conj_symm_conj _ _ _).trans (Eq.trans ?_ (hρ x).2.2.symm)
    exact TensorProduct.ext_threefold fun _ _ _ => rfl

variable [Module.Free (PowerSeries k) M] [Module.Finite (PowerSeries k) M]
  [Module.Free (PowerSeries k) N] [Module.Finite (PowerSeries k) N]
  [Module.Free (PowerSeries k) P] [Module.Finite (PowerSeries k) P]

include hX hY hZ in
/-- The action of series with coefficients in the tensor power of the enveloping algebra. -/
theorem conj_seriesEnd_actSeries₃ (ρ : EnvelopingPower k g 3 →ₐ[k]
      Module.End (PowerSeries k) ((M ⊗[PowerSeries k] N) ⊗[PowerSeries k] P))
    (hρ : ∀ x, ρ (leg 0 x) = ((σ x).rTensor N).rTensor P ∧
      ρ (leg 1 x) = ((τ x).lTensor M).rTensor P ∧
        ρ (leg 2 x) = (υ x).lTensor (M ⊗[PowerSeries k] N))
    (Φ : PowerSeries (EnvelopingPower k g 3)) :
    (tripleEquiv e d c).conj (seriesEnd k (tensorObj X (tensorObj Y Z)).V
      (actSeries₃ X Y Z Φ)) = adicEval ρ Φ :=
  conj_seriesEnd_extend (V := (tensorObj X (tensorObj Y Z)).V) (tripleEquiv e d c) (act₃ X Y Z) ρ
    (conj_seriesEnd_act₃ hX hY hZ ρ hρ) Φ

end Associator

end Published3.Links.WeightModules
