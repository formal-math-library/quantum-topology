/-
A finite symmetric category with a braided fibre functor is the category of representations of a
finite group.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Tannakian.Symmetric
import Canon.Lemmas.CategoryTheory.FibreFunctor.Antipode
import Canon.Lemmas.CategoryTheory.FibreFunctor.MonoidalComparison
import Canon.Lemmas.CategoryTheory.FibreFunctor.Recognition
import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.PointRepresentation
import Mathlib.Algebra.Group.Shrink
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Symmetric categories with a fibre functor to vector spaces

Let `F` be a braided fibre functor on a symmetric category with finitely many simple objects, over
an algebraically closed field of characteristic zero. Its Hopf algebra of coefficients is finite
dimensional, so its points form a finite group and the category is that of its representations.

* `FurtherProofs.EmergentFermions.finite_coendCoalgebra`: finiteness of the coefficients.
* `FurtherProofs.EmergentFermions.exists_braided_equivalence`: the equivalence; a monoidal
  automorphism of the identity becomes the action of a central element.
-/

noncomputable section

open CategoryTheory MonoidalCategory WithConv TensorProduct Limits
open CategoryTheory.FibreFunctor Functor.LaxMonoidal

universe w v u

namespace FurtherProofs.EmergentFermions

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]

section Finite

variable [Preadditive C] (F : C ⥤ ModuleCat.{w} k) [F.Additive] [∀ X, Module.Finite k (F.obj X)]

/-- When the identity of every object is a sum of morphisms through finitely many objects, the
matrix coefficients of a functor to finite-dimensional spaces have finite dimension. -/
theorem finite_coendCoalgebra {m : ℕ} (S : Fin m → C)
    (hS : ∀ X : C, ∃ (n : ℕ) (j : Fin n → Fin m) (p : ∀ i, X ⟶ S (j i)) (q : ∀ i, S (j i) ⟶ X),
      ∑ i, p i ≫ q i = 𝟙 X) : Module.Finite k (CoendCoalgebra F) := by
  let Φ : (∀ i, Module.Dual k (F.obj (S i)) ⊗[k] F.obj (S i)) →ₗ[k] CoendCoalgebra F :=
    ∑ i, coendMk F (S i) ∘ₗ LinearMap.proj i
  have hmem : ∀ i t, coendMk F (S i) t ∈ LinearMap.range Φ := fun i t => ⟨Pi.single i t, by
    simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]⟩
  have h0 : (LinearMap.range Φ).mkQ = 0 := coend_linearMap_ext fun X ξ v => by
    obtain ⟨n, j, p, q, hpq⟩ := hS X
    have hv : v = ∑ i, (F.map (q i)).hom ((F.map (p i)).hom v) := by
      have h := congrArg (fun f => (F.map f).hom v) hpq
      simp only [F.map_id, F.map_sum, F.map_comp, ModuleCat.hom_sum, ModuleCat.hom_comp,
        LinearMap.sum_apply, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at h
      exact h.symm
    rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hv, tmul_sum,
      map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [← coendMk_map]
      exact hmem _ _
  refine Module.Finite.of_surjective Φ (LinearMap.range_eq_top.1 ?_)
  rw [← Submodule.ker_mkQ (LinearMap.range Φ), h0, LinearMap.ker_zero]

end Finite

section NatForm

variable (F : C ⥤ ModuleCat.{w} k) (θ : 𝟭 C ⟶ 𝟭 C)

/-- An endomorphism of the identity functor as a functional on the matrix coefficients. -/
def natForm : CoendCoalgebra F →ₗ[k] k :=
  coendLift F (fun X => LinearMap.id.compl₂ (F.map (θ.app X)).hom) fun X Y f η v => by
    have h := congrArg (fun g => (F.map g).hom v) (θ.naturality f)
    simp only [F.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, Functor.id_map] at h
    exact congrArg η h.symm

theorem natForm_coendMk (X : C) (ξ : Module.Dual k (F.obj X)) (v : F.obj X) :
    natForm F θ (coendMk F X (ξ ⊗ₜ v)) = ξ ((F.map (θ.app X)).hom v) :=
  coendLift_coendMk F _ _ X ξ v

/-- A functional on the matrix coefficients, evaluated on a coefficient. -/
theorem apply_coendMk [∀ X, Module.Finite k (F.obj X)] (φ : CoendCoalgebra F →ₗ[k] k) (X : C)
    (ξ : Module.Dual k (F.obj X)) (v : F.obj X) :
    φ (coendMk F X (ξ ⊗ₜ v)) = ξ (FDComod.act φ (comoduleObj F X) v) := by
  rw [← lid_rTensor_coendCoact F X ξ v]
  change _ = ξ (TensorProduct.rid k (F.obj X) (φ.lTensor (F.obj X) (coendCoact F X v)))
  induction coendCoact F X v using TensorProduct.induction_on with
  | zero => simp
  | tmul x a => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- An endomorphism of the identity functor acts through its functional. -/
theorem act_natForm [∀ X, Module.Finite k (F.obj X)] (X : C) :
    FDComod.act (natForm F θ) (comoduleObj F X) = (F.map (θ.app X)).hom :=
  LinearMap.ext fun v => sub_eq_zero.1 <| (Module.forall_dual_apply_eq_zero_iff k _).1 fun ξ => by
    rw [map_sub, sub_eq_zero]
    exact (apply_coendMk F _ X ξ v).symm.trans (natForm_coendMk F θ X ξ v)

end NatForm

section Tannaka

variable [MonoidalCategory C] [BraidedCategory C]
  (F : C ⥤ ModuleCat.{w} k) [F.Braided]

/-- A monoidal endomorphism of the identity functor is a point of the coefficients. -/
def pointOfNat (θ : 𝟭 C ⟶ 𝟭 C) [NatTrans.IsMonoidal θ] : CoendCoalgebra F →ₐ[k] k :=
  AlgHom.ofLinearMap (natForm F θ)
    (by
      have h : θ.app (𝟙_ C) = 𝟙 _ := by simpa using NatTrans.IsMonoidal.unit (τ := θ)
      rw [coend_one_eq, natForm_coendMk, h, F.map_id]
      exact unitDual_unitVector F)
    (fun a b => by
      have h : (coendMulMap F).compr₂ (natForm F θ) =
          (LinearMap.mul k k).compl₁₂ (natForm F θ) (natForm F θ) :=
        coend_linearMap_ext fun X ξ v => coend_linearMap_ext fun Y η w' => by
          change natForm F θ (coendMk F X (ξ ⊗ₜ v) * coendMk F Y (η ⊗ₜ w')) =
            natForm F θ (coendMk F X (ξ ⊗ₜ v)) * natForm F θ (coendMk F Y (η ⊗ₜ w'))
          have h : θ.app (X ⊗ Y) = θ.app X ▷ Y ≫ X ◁ θ.app Y := by
            simpa [MonoidalCategory.tensorHom_def] using NatTrans.IsMonoidal.tensor (τ := θ) X Y
          rw [coendMk_mul, natForm_coendMk, natForm_coendMk, natForm_coendMk, h, F.map_comp]
          refine (congrArg (dualTensorImage F X Y ξ η) ((congrArg (F.map (X ◁ θ.app Y)).hom
            (map_whiskerRight_tensorImage F (θ.app X) Y v w')).trans
              (map_whiskerLeft_tensorImage F X (θ.app Y) _ w'))).trans ?_
          exact dualTensorImage_tensorImage F X Y ξ η _ _
      exact LinearMap.congr_fun (LinearMap.congr_fun h a) b)

variable [RightRigidCategory C] [∀ X, Module.Finite k (F.obj X)]
  {G : Type*} [Group G] (p : G →* WithConv (CoendCoalgebra F →ₐ[k] k))

/-- The objects of the source of a fibre functor as representations of a group of points of its
Hopf algebra of coefficients. -/
def fibreFunctor : C ⥤ FDRep k G := toComodule F ⋙ pointFunctor p

instance : (fibreFunctor F p).Monoidal :=
  inferInstanceAs (toComodule F ⋙ pointFunctor p).Monoidal

/-- The braiding becomes the exchange of the factors. -/
instance : (fibreFunctor F p).Braided where
  braided X Y := by
    ext : 2
    exact TensorProduct.ext' fun a b => map_braiding_tensorImage F X Y a b

end Tannaka

/-- **A finite symmetric category with a braided fibre functor to vector spaces is the category of
representations of a finite group**, and a monoidal endomorphism `θ` of its identity functor with
`θ ≫ θ = 𝟙` becomes the action of a central element of square one. -/
theorem exists_braided_equivalence [IsAlgClosed k] [CharZero k] [Abelian C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (F : C ⥤ ModuleCat.{w} k)
    [F.Braided] [F.Additive] [F.Linear k] [F.Faithful] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [∀ X, Module.Finite k (F.obj X)]
    [Module.Finite k (CoendCoalgebra F)] (θ : 𝟭 C ⟶ 𝟭 C) [NatTrans.IsMonoidal θ]
    (hθ : θ ≫ θ = 𝟙 (𝟭 C)) :
    ∃ (G : Type w) (_ : Group G) (_ : Finite G) (u : G) (hu : u ∈ Subgroup.center G)
      (E : C ⥤ FDRep k G) (_ : E.Braided), u ^ 2 = 1 ∧ E.IsEquivalence ∧ E.Linear k ∧
        ∀ X, E.map (θ.app X) = FDRep.parity u hu (E.obj X) := by
  have : Finite (CoendCoalgebra F →ₐ[k] k) :=
    (linearIndependent_algHom_toLinearMap k (CoendCoalgebra F) k).finite
  have : Finite (WithConv (CoendCoalgebra F →ₐ[k] k)) :=
    Finite.of_injective _ WithConv.ofConv_injective
  let G := Shrink.{w} (WithConv (CoendCoalgebra F →ₐ[k] k))
  let p : G ≃* WithConv (CoendCoalgebra F →ₐ[k] k) := Shrink.mulEquiv
  have : Finite G := Finite.of_equiv _ p.symm.toEquiv
  let q := pointAction p.toMonoidHom
  let u : G := p.symm (toConv (pointOfNat F θ))
  have hq : ∀ X, q (comoduleObj F X) u = (F.map (θ.app X)).hom := fun X => by
    refine Eq.trans ?_ (act_natForm F θ X)
    change FDComod.act (p (p.symm (toConv (pointOfNat F θ)))).ofConv.toLinearMap _ = _
    rw [MulEquiv.apply_symm_apply]
    rfl
  have hact : ∀ g h : G, (∀ X, q (comoduleObj F X) g = q (comoduleObj F X) h) → g = h := by
    refine fun g h hgh => p.injective (WithConv.ofConv_injective
      (AlgHom.toLinearMap_injective (coend_linearMap_ext fun X ξ v => ?_)))
    rw [apply_coendMk, apply_coendMk]
    exact congrArg ξ (LinearMap.congr_fun (hgh X) v)
  have hu : u ∈ Subgroup.center G := Subgroup.mem_center_iff.2 fun g => hact _ _ fun X => by
    rw [map_mul, map_mul, hq]
    exact (FDComod.act_comm (p g).ofConv.toLinearMap ((toComodule F).map (θ.app X))).symm
  have hu2 : u ^ 2 = 1 := hact _ _ fun X => by
    have h := congrArg (fun τ => (F.map (NatTrans.app τ X)).hom) hθ
    rw [pow_two, map_mul, hq, map_one]
    rw [NatTrans.comp_app, F.map_comp] at h
    exact h.trans (congrArg ModuleCat.Hom.hom (F.map_id X))
  have := toComodule_isEquivalence F
  have := pointFunctor_full p.toMonoidHom p.surjective
  have := pointFunctor_essSurj p.toMonoidHom p.bijective
  have : (pointFunctor p.toMonoidHom).IsEquivalence := { }
  refine ⟨G, inferInstance, inferInstance, u, hu, fibreFunctor F p.toMonoidHom, inferInstance, hu2,
    inferInstanceAs (toComodule F ⋙ pointFunctor p.toMonoidHom).IsEquivalence, ⟨fun f c => ?_⟩,
    fun X => ?_⟩
  · ext : 2
    exact congrArg ModuleCat.Hom.hom (F.map_smul c f)
  · ext : 2
    exact (hq X).symm

end FurtherProofs.EmergentFermions

end
