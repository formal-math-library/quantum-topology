/-
Comodules over a commutative Hopf algebra as representations of its group of points.
-/
import Canon.Comodule.Forgetful
import Canon.Lemmas.Comodule.ActComm
import Canon.Lemmas.Hopf.DualRepComodule
import Canon.Lemmas.Comodule.Tannaka.MonoidalEndomorphism
import Canon.Lemmas.Hopf.CartierReduced
import Mathlib.RepresentationTheory.FDRep

/-!
# Representations of the points of a Hopf algebra

A group `G` of points of a commutative Hopf algebra `A` over a field `k` acts on every
finite-dimensional comodule over `A`.

* `FurtherProofs.EmergentFermions.pointFunctor`: the functor from comodules to representations.
-/

noncomputable section

open CategoryTheory MonoidalCategory WithConv TensorProduct

universe u v w

namespace FurtherProofs.EmergentFermions

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [HopfAlgebra k A] {G : Type w} [Group G]
  (p : G →* WithConv (A →ₐ[k] k))

/-- A group of points of a Hopf algebra acts on each comodule. -/
def pointAction (M : FDComod k A) : Representation k G M where
  toFun g := FDComod.act (p g).ofConv.toLinearMap M
  map_one' := by
    rw [map_one]
    have h : (1 : WithConv (A →ₐ[k] k)).ofConv.toLinearMap = Coalgebra.counit :=
      LinearMap.ext fun a => rfl
    exact (congrArg (fun φ => FDComod.act φ M) h).trans (FDComod.act_counit M)
  map_mul' g h := by
    rw [map_mul]
    exact FDComod.act_mul (toConv (p g).ofConv.toLinearMap) (toConv (p h).ofConv.toLinearMap) M

theorem pointAction_apply (M : FDComod k A) (g : G) :
    pointAction p M g = FDComod.act (p g).ofConv.toLinearMap M := rfl

/-- The functor that restricts comodules to a group of points. -/
def pointFunctor : FDComod k A ⥤ FDRep k G where
  obj M := FDRep.of (pointAction p M)
  map f := ⟨FGModuleCat.ofHom (FDComod.Hom.toLinearMap f), fun g => by
    ext x
    exact (LinearMap.congr_fun (FDComod.act_comm (p g).ofConv.toLinearMap f) x)⟩

/-- The unit comparison of the restriction to a group of points. -/
def pointFunctorε : 𝟙_ (FDRep k G) ≅ (pointFunctor p).obj (𝟙_ (FDComod k A)) :=
  Action.mkIso (Iso.refl _) fun g => by
    ext
    exact (LinearMap.congr_fun (FDComod.act_unit (p g).ofConv) (1 : k)).symm

/-- The tensor comparison of the restriction to a group of points. -/
def pointFunctorμ (M N : FDComod k A) :
    (pointFunctor p).obj M ⊗ (pointFunctor p).obj N ≅ (pointFunctor p).obj (M ⊗ N) :=
  Action.mkIso (Iso.refl _) fun g => by
    ext x
    exact (LinearMap.congr_fun (FDComod.act_tensor (p g).ofConv M N) x).symm

/-- The restriction to a group of points is monoidal. -/
def pointFunctorCoreMonoidal : (pointFunctor p).CoreMonoidal where
  εIso := pointFunctorε p
  μIso := pointFunctorμ p
  μIso_hom_natural_left f Z := by
    ext : 2
    exact TensorProduct.ext' fun a b => rfl
  μIso_hom_natural_right Z f := by
    ext : 2
    exact TensorProduct.ext' fun a b => rfl
  associativity X Y Z := by
    ext : 2
    exact TensorProduct.ext_threefold fun a b c => rfl
  left_unitality X := by
    ext : 2
    exact TensorProduct.ext' fun a b => rfl
  right_unitality X := by
    ext : 2
    exact TensorProduct.ext' fun a b => rfl

instance : (pointFunctor p).Monoidal := (pointFunctorCoreMonoidal p).toMonoidal

instance : (pointFunctor p).Additive where

instance : (pointFunctor p).Linear k where

instance : (pointFunctor p).Faithful where
  map_injective h := FDComod.hom_ext (LinearMap.ext fun x =>
    LinearMap.congr_fun (congrArg (fun u => u.hom.hom.hom) h) x)

/-- The points of a Hopf algebra of finite type in characteristic zero separate comodule maps. -/
theorem pointFunctor_full [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k A]
    (hp : Function.Surjective p) : (pointFunctor p).Full where
  map_surjective {M N} f := by
    let φ : M →ₗ[k] N := f.hom.hom.hom
    refine ⟨FDComod.ofHom φ (LinearMap.ext fun x =>
      HopfAlgebra.tensor_ext_of_points fun χ => ?_), rfl⟩
    obtain ⟨g, hg⟩ := hp (toConv χ)
    have h : φ (FDComod.act (p g).ofConv.toLinearMap M x) =
        FDComod.act (p g).ofConv.toLinearMap N (φ x) :=
      LinearMap.congr_fun (congrArg (fun u => u.hom.hom) (f.comm g)) x
    rw [hg] at h
    rw [LinearMap.comp_apply, LinearMap.comp_apply, FDComod.rid_lTensor_rTensor]
    exact h.symm

omit [HopfAlgebra k A] in
/-- Finitely many distinct points of an algebra have a dual family of elements. -/
theorem exists_dual_points [Algebra k A] {ι : Type*} [Finite ι] [DecidableEq ι] {q : ι → A →ₐ[k] k}
    (hq : Function.Injective q) : ∃ e : ι → A, ∀ i j, q i (e j) = if i = j then 1 else 0 := by
  have := Fintype.ofFinite ι
  have hli : LinearIndependent k fun i => (q i).toLinearMap :=
    (linearIndependent_algHom_toLinearMap k A k).comp _ hq
  let B : A →ₗ[k] (ι → k) →ₗ[k] k := (Fintype.linearCombination k
    fun i => (q i).toLinearMap).flip
  have hB : Function.Surjective B := LinearMap.flip_injective_iff₂.1
    hli.fintypeLinearCombination_injective
  choose e he using fun j => hB (LinearMap.proj j)
  refine ⟨e, fun i j => ?_⟩
  have h := LinearMap.congr_fun (he j) (Pi.single i 1)
  simpa [B, Fintype.linearCombination_apply, Pi.single_apply, eq_comm] using h

/-- Every representation of the finite group of points comes from a comodule. -/
theorem pointFunctor_essSurj [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k A] [Finite G]
    (hp : Function.Bijective p) : (pointFunctor p).EssSurj where
  mem_essImage V := by
    classical
    have := Fintype.ofFinite G
    obtain ⟨e, he⟩ := exists_dual_points (q := fun g => (p g).ofConv)
      (WithConv.ofConv_injective.comp hp.1)
    let b := Module.finBasis k V
    let m : G → Matrix _ _ k := fun g => LinearMap.toMatrix b b (V.ρ g)
    let c : Fin (Module.finrank k V) → Fin (Module.finrank k V) → A :=
      fun i j => ∑ h, m h i j • e h
    have hc : ∀ g i j, (p g).ofConv (c i j) = m g i j := fun g i j => by
      simp [c, he]
    have hpt : ∀ a a' : A, (∀ g, (p g).ofConv a = (p g).ofConv a') → a = a' := fun a a' h => by
      refine (TensorProduct.lid k A).symm.injective (HopfAlgebra.tensor_ext_of_points fun χ => ?_)
      obtain ⟨g, hg⟩ := hp.2 (toConv χ)
      have := h g
      rw [hg] at this
      simpa using this
    have hconv : ∀ (g h : G) (t : A ⊗[k] A), (p g).ofConv (TensorProduct.rid k A
        ((p h).ofConv.toLinearMap.lTensor A t)) = LinearMap.mul' k k
          (TensorProduct.map (p g).ofConv.toLinearMap (p h).ofConv.toLinearMap t) := fun g h t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [mul_comm]
      | add x y hx hy => simp only [map_add, hx, hy]
    have hmul : ∀ (g h : G) (a : A), LinearMap.mul' k k (TensorProduct.map
        (p g).ofConv.toLinearMap (p h).ofConv.toLinearMap (Coalgebra.comul (R := k) a)) =
          (p (g * h)).ofConv a := fun g h a => by
      rw [map_mul]
      exact (LinearMap.congr_fun (congrArg ofConv (AlgHom.toLinearMap_convMul (p g) (p h))) a).symm
    have hcm : FDComod.IsComatrix (k := k) c := by
      refine ⟨fun i j => HopfAlgebra.tensor_ext_of_points fun χ => ?_, fun i j => ?_⟩
      · obtain ⟨h, hh⟩ := hp.2 (toConv χ)
        obtain rfl : (p h).ofConv = χ := by rw [hh]
        refine hpt _ _ fun g => ?_
        rw [hconv, hmul, hc, hconv, map_sum, map_sum]
        simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply, hc]
        simp only [m, map_mul]
        rw [Module.End.mul_eq_comp, LinearMap.toMatrix_comp b b b, Matrix.mul_apply]
      · have h1 : (p 1).ofConv (c i j) = Coalgebra.counit (R := k) (c i j) := by
          rw [map_one]
          rfl
        rw [← h1, hc]
        simp only [m, map_one]
        rw [Module.End.one_eq_id, LinearMap.toMatrix_id, Matrix.one_apply]
    refine ⟨FDComod.ofMatrix c hcm, ⟨Action.mkIso b.equivFun.symm.toFGModuleCatIso fun g => ?_⟩⟩
    refine FGModuleCat.hom_ext (LinearMap.ext fun (x : Fin (Module.finrank k V) → k) => ?_)
    change b.equivFun.symm (FDComod.act (p g).ofConv.toLinearMap (FDComod.ofMatrix c hcm) x) =
      V.ρ g (b.equivFun.symm x)
    refine b.equivFun.injective (funext fun i => ?_)
    rw [LinearEquiv.apply_symm_apply, FDComod.act_ofMatrix_apply]
    have h := congrFun (LinearMap.toMatrix_mulVec_repr b b (V.ρ g) (b.equivFun.symm x)) i
    rw [← b.equivFun_apply, ← b.equivFun_apply, LinearEquiv.apply_symm_apply] at h
    refine Eq.trans ?_ h
    exact Finset.sum_congr rfl fun j _ => congrArg (· * x j) (hc g i j)

end FurtherProofs.EmergentFermions

end
