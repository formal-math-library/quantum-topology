/-
Classes of a smash product from invariant functionals on the top of the tower.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.SmashStep
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.Splice

/-!
# Classes from invariant functionals

For a smash product `A` of `K` and `Γ` and a finite `Γ`-set `I` with even permutations, a
functional on the top of the tower over `K`, invariant under the group-like elements with the
permutations of the factors, is linear over `A` on the top cochains of the cube complex, so its
class is the restriction of a class of `A`.

## Main results

* `GarsideBaxter.FiniteGeneration.SmashData.exists_class_of_invariant`: the class of `A`.
-/

noncomputable section

universe u

open CategoryTheory Abelian
open Coalgebra (counit)
open Bialgebra (trivialModule trivialModuleEquiv moduleRep)
open scoped TensorProduct ModuleCat

namespace GarsideBaxter.FiniteGeneration

section GroupLike

variable {k C V : Type*} [Field k] [Ring C] [Bialgebra k C] [Coalgebra.IsCocomm k C]
  [AddCommGroup V] [Module k V] (ρ : C →ₐ[k] Module.End k V) {I : Type*} [DecidableEq I]
  {h : C} (hh : IsGroupLikeElem k h)

include hh in
/-- A group-like element acts diagonally. -/
theorem convFamily_factorAlt_of_isGroupLikeElem (j : ℕ) (s : Finset I)
    (x : (I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, V) (v : Fin j → I → k) :
    convFamily (k := k) (C := C) (A := Module.End k ((I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, V))
        (φ := factorAlt ρ (I := I) j) (commutingFamily_factorAlt ρ j) s h x v =
      PiTensorProduct.map (fun i => if i ∈ s then ρ h else LinearMap.id) (x v) := by
  induction s using Finset.induction generalizing x with
  | empty =>
    rw [convFamily_empty, AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, hh.counit_eq_one,
      map_one, Module.End.one_apply]
    simp [PiTensorProduct.map_id]
  | insert a s ha ih =>
    rw [convFamily_insert _ ha, convPair, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      hh.comul_eq_tmul_self, Algebra.TensorProduct.lift_tmul, Module.End.mul_apply]
    show factorHom k I V a (ρ h) (convFamily (k := k) (C := C)
      (A := Module.End k ((I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, V)) (φ := factorAlt ρ (I := I) j)
      (commutingFamily_factorAlt ρ j) s h x v) = _
    rw [ih]
    generalize x v = z
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r p =>
      rw [map_smul, map_smul, map_smul, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod,
        factorHom_tprod]
      refine congrArg (fun q => r • PiTensorProduct.tprod k q) (funext fun i => ?_)
      rcases eq_or_ne i a with rfl | hi
      · simp [ha]
      · simp [hi]
    | add y z hy hz => simp only [map_add, hy, hz]

variable [Fintype I] {Γ : Type*} [Group Γ] [MulAction Γ I] (π : C →ₐc[k] MonoidAlgebra k Γ)

include hh in
/-- A group-like element over a group element acts diagonally after the permutation. -/
theorem cubeRep_of_isGroupLikeElem {γ : Γ} (hπ : π h = MonoidAlgebra.single γ 1) (j : ℕ)
    (x : (I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, V) (v : Fin j → I → k) :
    cubeRep ρ I π j h x v = PiTensorProduct.map (fun _ => ρ h) (permPower k V I γ
      (x fun l => LinearMap.funLeft k k (γ • · : I → I) (v l))) := by
  rw [cubeRep, convPair, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, hh.comul_eq_tmul_self,
    Algebra.TensorProduct.lift_tmul, Module.End.mul_apply, AlgHom.comp_apply,
    show (π : C →ₐ[k] MonoidAlgebra k Γ) h = MonoidAlgebra.single γ 1 from hπ,
    MonoidAlgebra.lift_single, one_smul, convFamily_factorAlt_of_isGroupLikeElem ρ hh,
    permAlt_apply]
  simp

end GroupLike

variable {k K A Γ : Type u} [Field k] [Ring K] [HopfAlgebra k K] [Ring A] [HopfAlgebra k A]
  [Group Γ] [Fintype Γ] [Coalgebra.IsCocomm k A] [Coalgebra.IsCocomm k K]
  {I : Type u} [Fintype I] [DecidableEq I] [MulAction Γ I] (P : Augmented k A)

omit [Fintype Γ] in
/-- The top cochains read into the tower by the retraction. -/
theorem topRead_eq_towerRetract {π : A →ₐc[k] MonoidAlgebra k Γ} (ι : K →ₐc[k] A) {M : ℕ}
    (o : I ≃ Fin M) (hπ : ∀ a, π (ι a) = algebraMap k _ (counit (R := k) a)) (j : ℕ)
    (h : j + 1 ≤ M) (x : cubeObj I π P (j + 1)) :
    topRead P ι o hπ j h x = (P.restrict ι).towerRetract (j + 1)
      (positionRead P ι o (j + 1) h (cubeVal I π P (j + 1) x (positionTuple o (j + 1)))) :=
  (P.restrict ι).towerInclusion_injective (j + 1)
    ((towerInclusion_topRead P ι o hπ j h x).trans (inclusion_retract_read P ι o (j + 1) h
      fun g hg => killFactor_cubeVal P o (j + 1) h x g hg).symm)

omit [Fintype Γ] in
/-- A value at a tuple of all unit vectors does not see an even permutation. -/
theorem apply_smul_tuple {V : Type u} [AddCommGroup V] [Module k V] {M : ℕ} (τ : Fin M ≃ I) (γ : Γ)
    (hγ : Equiv.Perm.sign (MulAction.toPerm γ : Equiv.Perm I) = 1)
    (x : (I → k) [⋀^Fin M]→ₗ[k] V) :
    x (fun l => LinearMap.funLeft k k (γ • · : I → I) (unitVec k (τ l))) =
      x fun l => unitVec k (τ l) := by
  let σ : Equiv.Perm (Fin M) := τ.symm.permCongr (MulAction.toPerm γ⁻¹)
  have hv : (fun l => LinearMap.funLeft k k (γ • · : I → I) (unitVec k (τ l))) =
      (fun l => unitVec k (τ l)) ∘ σ := by
    funext l i
    simp [σ, LinearMap.funLeft_apply, Pi.single_apply, eq_inv_smul_iff]
  have hsign : Equiv.Perm.sign σ = 1 := by
    rw [Equiv.Perm.sign_permCongr,
      show (MulAction.toPerm γ⁻¹ : Equiv.Perm I) = (MulAction.toPerm γ)⁻¹ from
        Equiv.ext fun i => rfl,
      map_inv, hγ, inv_one]
  rw [hv, x.map_perm, hsign, one_smul]

/-- **The class of an invariant functional.** -/
theorem SmashData.exists_class_of_invariant (D : SmashData k K A Γ) {M : ℕ} (hM : 0 < M)
    (o : I ≃ Fin M) (hsign : ∀ γ : Γ, Equiv.Perm.sign (MulAction.toPerm γ : Equiv.Perm I) = 1)
    (φ : tower k (P.restrict D.incl).omega (trivialModule k K) M ⟶ trivialModule k K)
    (hφ : ∀ (γ : Γ) (z : ⨂[k] _ : I, P.obj),
      (∀ i, killFactor P.functional P.gen i z = 0) →
      trivialModuleEquiv k K (φ ((P.restrict D.incl).towerRetract M
        (positionRead P D.incl o M le_rfl (PiTensorProduct.map
          (fun _ => moduleRep (k := k) P.obj (D.point γ)) (permPower k P.obj I γ z))))) =
      trivialModuleEquiv k K (φ ((P.restrict D.incl).towerRetract M
        (positionRead P D.incl o M le_rfl z)))) :
    ∃ θ : Ext.{u} (trivialModule k A) (trivialModule k A) M,
      ExtAlgebra.mapToComponent k (ModuleCat.restrictScalars (ringHomOf D.incl))
        (comapTrivialIso D.incl) M θ = (P.restrict D.incl).pushClass φ := by
  obtain ⟨j, rfl⟩ : ∃ j, M = j + 1 := ⟨M - 1, by omega⟩
  let C := cubeObj I D.proj P (j + 1)
  let L := topRead P D.incl o D.proj_incl j le_rfl ≫ φ
  let val : C → k := fun x => trivialModuleEquiv k K (L x)
  have hpoint : ∀ (γ : Γ) (x : C), val (D.point γ • x) = val x := by
    intro γ x
    have hproj : D.proj (D.point γ) = MonoidAlgebra.single γ 1 := by
      simpa using D.proj_mul 1 γ
    show trivialModuleEquiv k K (φ (topRead P D.incl o D.proj_incl j le_rfl (D.point γ • x : C))) =
      trivialModuleEquiv k K (φ (topRead P D.incl o D.proj_incl j le_rfl x))
    rw [topRead_eq_towerRetract, topRead_eq_towerRetract, cubeVal_smul,
      cubeRep_of_isGroupLikeElem _ (D.isGroupLikeElem_point γ) _ hproj]
    have ht := positionTuple_eq (k := k) o (j + 1) le_rfl
    let τ : Fin (j + 1) ≃ I := Fin.revPerm.trans o.symm
    have ht' : positionTuple (k := k) o (j + 1) = fun l => unitVec k (τ l) := by
      rw [ht]
      exact funext fun l => congrArg (fun g => unitVec k (o.symm g))
        (Fin.ext (by simp [Fin.val_rev]))
    rw [ht', apply_smul_tuple τ γ (hsign γ), ← ht']
    exact hφ γ _ fun i => killFactor_cubeVal P o (j + 1) le_rfl x i (o i).isLt
  have hsmul : ∀ (a : A) (x : C), val (a • x) = counit (R := k) a * val x := by
    intro a
    induction a using D.induction_on with
    | h0 =>
      intro x
      rw [zero_smul, map_zero, zero_mul]
      exact (congrArg _ (map_zero L.hom)).trans (map_zero _)
    | hadd a b ha hb =>
      intro x
      rw [add_smul, map_add, add_mul, ← ha, ← hb]
      exact (congrArg _ (map_add L.hom _ _)).trans (map_add _ _ _)
    | hmul b γ =>
      intro x
      rw [mul_smul, Bialgebra.counit_mul, CoalgHomClass.counit_comp_apply D.incl,
        (D.isGroupLikeElem_point γ).counit_eq_one, mul_one, ← hpoint γ x]
      exact (congrArg _ (map_smul L.hom b (show (ModuleCat.restrictScalars (ringHomOf D.incl)).obj C
        from D.point γ • x))).trans
        (Bialgebra.trivialModuleEquiv_smul (k := k) b _)
  let F : C ⟶ trivialModule k A := ModuleCat.ofHom (X := C) (Y := trivialModule k A)
    { toFun := fun x => (trivialModuleEquiv k A).symm (val x)
      map_add' := fun x y => (congrArg _ ((congrArg (trivialModuleEquiv k K)
        (map_add L.hom x y)).trans (map_add _ _ _))).trans (map_add _ _ _)
      map_smul' := fun a x => (trivialModuleEquiv k A).injective
        (((LinearEquiv.apply_symm_apply _ _).trans (hsmul a x)).trans
          ((Bialgebra.trivialModuleEquiv_smul (k := k) a _).trans
            (congrArg _ (LinearEquiv.apply_symm_apply _ _))).symm) }
  have hF : (ModuleCat.restrictScalars (ringHomOf D.incl)).map F ≫
      (comapTrivialIso D.incl).hom = L :=
    ModuleCat.hom_ext (LinearMap.ext fun x => (trivialModuleEquiv k K).injective
      ((trivialModuleEquiv_comapTrivialIso D.incl _).trans (LinearEquiv.apply_symm_apply _ _)))
  have hcard : Fintype.card I = j + 1 := (Fintype.card_congr o).trans (Fintype.card_fin _)
  refine ⟨(topClass I D.proj P hcard).comp (Ext.mk₀ F) (add_zero (j + 1)), ?_⟩
  rw [ExtAlgebra.mapToComponent_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hF,
    ← Ext.comp_assoc_of_third_deg_zero, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero]
  exact congrArg (fun e => Ext.comp e (Ext.mk₀ φ) (add_zero (j + 1)))
    (restrictClass_topClass P D.incl o D.proj_incl hcard le_rfl)

end GarsideBaxter.FiniteGeneration

end
