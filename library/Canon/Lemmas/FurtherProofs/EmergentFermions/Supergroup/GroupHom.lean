/-
Braided equivalences of categories of representations of finite groups.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Tannakian.Symmetric
import Canon.Lemmas.Comodule.Tannaka.FibreFunctor.Comparison
import Canon.Lemmas.Hopf.FunctionGroup
import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.PointRepresentation
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.RepresentationTheory.Tannaka

/-!
# The group of a category of representations

A braided equivalence `Rep G ⥤ Rep H` over an algebraically closed field of characteristic zero
gives an injective homomorphism `H →* G`: the underlying spaces of the values of the functor are a
fibre functor of `Rep G`, so isomorphic to the forgetful one, and the elements of `H` act on it.

* `FurtherProofs.EmergentFermions.exists_injective_hom`: this homomorphism.
-/

open CategoryTheory MonoidalCategory TensorProduct Functor.LaxMonoidal Functor.OplaxMonoidal
open WithConv

universe u

namespace FurtherProofs.EmergentFermions

variable {k : Type u} [Field k] {G H : Type u} [Group G] [Group H]

/-- The underlying vector space of a representation. -/
abbrev space (k H : Type u) [Field k] [Group H] : FDRep k H ⥤ ModuleCat.{u} k :=
  Action.forget (FGModuleCat k) H ⋙ ObjectProperty.ι _

/-- Finite limits of finite-dimensional spaces are those of vector spaces. -/
theorem preservesFiniteLimits_ι (k : Type u) [Field k] :
    Limits.PreservesFiniteLimits (ModuleCat.isFG.{u} k).ι :=
  inferInstanceAs (Limits.PreservesFiniteLimits (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)))

/-- Finite colimits of finite-dimensional spaces are those of vector spaces. -/
theorem preservesFiniteColimits_ι (k : Type u) [Field k] :
    Limits.PreservesFiniteColimits (ModuleCat.isFG.{u} k).ι :=
  inferInstanceAs (Limits.PreservesFiniteColimits (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)))

section Points

variable (k G) [Finite G]

open scoped Classical in
/-- The group of points of the algebra of functions on a finite group. -/
theorem exists_points :
    ∃ (A : Type u) (_ : CommRing A) (_ : HopfAlgebra k A) (_ : Module.Finite k A)
      (p : G →* WithConv (A →ₐ[k] k)), Function.Bijective p := by
  have := Fintype.ofFinite G
  let _ := Hadic.FunctionMonoid.hopfAlgebra k G
  refine ⟨G → k, inferInstance, inferInstance, inferInstance,
    { toFun := fun g => toConv (Pi.evalAlgHom k (fun _ => k) g)
      map_one' := ?_
      map_mul' := fun g h => ?_ }, fun g h hgh => ?_, fun χ => ?_⟩
  · refine WithConv.ofConv_injective (AlgHom.ext fun f => ?_)
    rfl
  · refine WithConv.ofConv_injective (AlgHom.ext fun f => ?_)
    refine (Hadic.FunctionMonoid.lift_eval_comul f g h).symm.trans ?_
    refine Eq.trans ?_ (LinearMap.congr_fun (congrArg ofConv (AlgHom.toLinearMap_convMul
      (toConv (Pi.evalAlgHom k (fun _ => k) g)) (toConv (Pi.evalAlgHom k (fun _ => k) h)))) f).symm
    change _ = LinearMap.mul' k k (TensorProduct.map (Pi.evalAlgHom k (fun _ => k) g).toLinearMap
      (Pi.evalAlgHom k (fun _ => k) h).toLinearMap (Hadic.FunctionMonoid.comul k G f))
    generalize Hadic.FunctionMonoid.comul k G f = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  · have h1 : (Pi.single g 1 : G → k) g = (Pi.single g 1 : G → k) h :=
      congrArg (fun χ : WithConv ((G → k) →ₐ[k] k) => χ.ofConv (Pi.single g 1)) hgh
    by_contra h2
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h2)] at h1
    exact one_ne_zero h1
  · obtain ⟨g, hg⟩ := χ.ofConv.eq_piEvalAlgHom
    exact ⟨g, WithConv.ofConv_injective hg.symm⟩

end Points

/-- A group element that acts trivially on every representation is the unit. -/
theorem eq_one_of_forall_rho [Finite H] (h : H) (hh : ∀ Y : FDRep k H, Y.ρ h = 1) : h = 1 := by
  classical
  let R : FDRep k H := FDRep.of (TannakaDuality.FiniteGroup.rightRegular (k := k) (G := H))
  have h1 : (fun t : H => (Pi.single h (1 : k) : H → k) (t * h)) = Pi.single h 1 :=
    LinearMap.congr_fun (hh R) (Pi.single h (1 : k) : H → k)
  have h2 := congrFun h1 1
  by_contra hne
  simp [Pi.single_eq_of_ne (Ne.symm hne)] at h2

/-- A braided equivalence of categories of representations comes from an injection of groups. -/
theorem exists_injective_hom [CharZero k] [IsAlgClosed k] [Finite G] [Finite H] {u : G}
    {hu : u ∈ Subgroup.center G} {v : H} {hv : v ∈ Subgroup.center H}
    (F : FDRep k G ⥤ FDRep k H) [F.Monoidal] [F.Additive] [F.Linear k] [F.IsEquivalence]
    (hF : ∀ X Y, μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X)
    (hp : ∀ X, F.map (FDRep.parity u hu X) = FDRep.parity v hv (F.obj X)) :
    ∃ φ : H →* G, Function.Injective φ ∧ φ v = u := by
  obtain ⟨A, _, _, _, p, hbij⟩ := exists_points k G
  have := pointFunctor_full p hbij.surjective
  have := pointFunctor_essSurj p hbij
  have : (pointFunctor p).IsEquivalence := { }
  have := preservesFiniteLimits_ι k
  have := preservesFiniteColimits_ι k
  let Ψ : FDComod k A ⥤ FDRep k H := pointFunctor p ⋙ F
  let Φ : FDComod k A ⥤ ModuleCat.{u} k := Ψ ⋙ space k H
  have : ∀ M, Module.Finite k (Φ.obj M) := fun M => (Ψ.obj M).V.property
  have : Φ.PreservesMonomorphisms := inferInstance
  have : Φ.PreservesEpimorphisms := inferInstance
  have : Φ.Additive := inferInstance
  have : Φ.Linear k := inferInstance
  have hΨ : ∀ M N, μ Ψ M N ≫ Ψ.map (FDComod.flip M N) =
      (β_ (Ψ.obj M) (Ψ.obj N)).hom ≫ μ Ψ N M := fun M N => by
    have h1 : μ (pointFunctor p) M N ≫ (pointFunctor p).map (FDComod.flip M N) =
        (β_ ((pointFunctor p).obj M) ((pointFunctor p).obj N)).hom ≫ μ (pointFunctor p) N M := by
      ext : 2
      exact TensorProduct.ext' fun a b => rfl
    change (μ F _ _ ≫ F.map (μ (pointFunctor p) M N)) ≫ F.map ((pointFunctor p).map _) =
      _ ≫ μ F _ _ ≫ F.map (μ (pointFunctor p) N M)
    rw [Category.assoc, ← F.map_comp, h1, F.map_comp, ← Category.assoc, hF, Category.assoc]
    rfl
  obtain ⟨e, he⟩ := FDComod.exists_monoidal_iso_forgetModule Φ fun M N x y =>
    congr($(hΨ M N).hom.hom.hom (x ⊗ₜ[k] y))
  let E : ∀ M : FDComod k A, Ψ.obj M ≃ₗ[k] M := fun M => (e.app M).toLinearEquiv
  have hnat : ∀ {M N : FDComod k A} (f : M ⟶ N) (x : Ψ.obj M),
      E N ((Ψ.map f).hom.hom.hom x) = FDComod.Hom.toLinearMap f (E M x) := fun f x =>
    congr($(e.hom.naturality f).hom x)
  have hten : ∀ (M N : FDComod k A) (x : Ψ.obj M) (y : Ψ.obj N),
      E (M ⊗ N) ((μ Ψ M N).hom.hom.hom (x ⊗ₜ[k] y)) = E M x ⊗ₜ[k] E N y := fun M N x y =>
    congr($(he.tensor M N).hom (x ⊗ₜ[k] y))
  have hone : E (𝟙_ (FDComod k A)) ((ε Ψ).hom.hom.hom (1 : k)) = (1 : k) :=
    congr($(he.unit).hom (1 : k))
  let T : H → ∀ M : FDComod k A, M →ₗ[k] M := fun h M =>
    (E M).toLinearMap ∘ₗ (Ψ.obj M).ρ h ∘ₗ (E M).symm.toLinearMap
  have hρ : ∀ {X Y : FDRep k H} (f : X ⟶ Y) (h : H) (x : X),
      f.hom.hom.hom (X.ρ h x) = Y.ρ h (f.hom.hom.hom x) := fun f h x =>
    congr($(f.comm h).hom.hom x)
  have hT : ∀ h, ∃ g : G, ∀ M, T h M = pointAction p M g := fun h => by
    have h1 : ∀ {M N : FDComod k A} (f : M ⟶ N),
        FDComod.Hom.toLinearMap f ∘ₗ T h M = T h N ∘ₗ FDComod.Hom.toLinearMap f := fun {M N} f => by
      refine LinearMap.ext fun x => ?_
      obtain ⟨x, rfl⟩ := (E M).surjective x
      change FDComod.Hom.toLinearMap f (E M ((Ψ.obj M).ρ h ((E M).symm (E M x)))) =
        E N ((Ψ.obj N).ρ h ((E N).symm (FDComod.Hom.toLinearMap f (E M x))))
      rw [← hnat, ← hnat, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hρ]
    have h2 : ∀ M N : FDComod k A, T h (FDComod.tensorObj M N) =
        TensorProduct.map (T h M) (T h N) := fun M N => by
      refine TensorProduct.ext' fun x y => ?_
      obtain ⟨x, rfl⟩ := (E M).surjective x
      obtain ⟨y, rfl⟩ := (E N).surjective y
      change E (M ⊗ N) ((Ψ.obj (M ⊗ N)).ρ h ((E (M ⊗ N)).symm (E M x ⊗ₜ[k] E N y))) =
        E M ((Ψ.obj M).ρ h ((E M).symm (E M x))) ⊗ₜ[k] E N ((Ψ.obj N).ρ h ((E N).symm (E N y)))
      rw [← hten, ← hten, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.symm_apply_apply, ← hρ]
      rfl
    have h3 : T h (FDComod.unitObj k A) = LinearMap.id := by
      refine LinearMap.ext_ring ?_
      change E (𝟙_ (FDComod k A)) ((Ψ.obj _).ρ h ((E (𝟙_ (FDComod k A))).symm (1 : k))) = (1 : k)
      rw [← hone, LinearEquiv.symm_apply_apply, ← hρ]
      rfl
    obtain ⟨χ, hχ⟩ := FDComod.exists_algHom_of_monoidal (T h) h1 h2 h3
    obtain ⟨g, hg⟩ := hbij.2 (toConv χ)
    exact ⟨g, fun M => by rw [hχ, pointAction_apply, hg]⟩
  choose φ hφ using hT
  have huniq : ∀ g g' : G, (∀ M, pointAction p M g = pointAction p M g') → g = g' := fun g g' h =>
    hbij.1 (WithConv.ofConv_injective (AlgHom.toLinearMap_injective (FDComod.act_injective h)))
  have hTφ : ∀ h M (x : Ψ.obj M), pointAction p M (φ h) (E M x) = E M ((Ψ.obj M).ρ h x) :=
    fun h M x => by
      rw [← hφ]
      change E M ((Ψ.obj M).ρ h ((E M).symm (E M x))) = _
      rw [LinearEquiv.symm_apply_apply]
  refine ⟨MonoidHom.mk' φ fun h h' => huniq _ _ fun M => ?_, ?_, ?_⟩
  · refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := (E M).surjective x
    rw [map_mul, Module.End.mul_apply, hTφ, hTφ, hTφ, map_mul, Module.End.mul_apply]
  · refine (injective_iff_map_eq_one _).2 fun h hh => eq_one_of_forall_rho (k := k) h fun Y => ?_
    have hh' : φ h = 1 := hh
    let M := Ψ.objPreimage Y
    let i : Ψ.obj M ≅ Y := Ψ.objObjPreimageIso Y
    refine LinearMap.ext fun y => ?_
    have h3 : ∀ x : Ψ.obj M, (Ψ.obj M).ρ h x = x := fun x => (E M).injective (by
      rw [← hTφ, hh', map_one, Module.End.one_apply])
    have h4 : i.hom.hom.hom.hom (i.inv.hom.hom.hom y) = y := congr($(i.inv_hom_id).hom.hom.hom y)
    rw [← h4, ← hρ, h3]
    rfl
  · refine huniq _ _ fun M => LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := (E M).surjective x
    obtain ⟨f, hf⟩ := (pointFunctor p).map_surjective (FDRep.parity u hu ((pointFunctor p).obj M))
    have h5 := hnat f x
    refine (hTφ v M x).trans (Eq.trans ?_ (h5.trans ?_))
    · refine congrArg (E M) ?_
      change _ = (F.map ((pointFunctor p).map f)).hom.hom.hom x
      rw [hf, hp]
      rfl
    · exact LinearMap.congr_fun (congrArg (fun t => t.hom.hom.hom) hf) (E M x)

end FurtherProofs.EmergentFermions
