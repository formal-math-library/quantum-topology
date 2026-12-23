/-
Johnson values on a surface whose fundamental group is marked by a free group.
-/
import Canon.Lemmas.FurtherTheory.JohnsonPush
import Canon.Lemmas.FurtherTheory.JohnsonPushValue
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv

/-!
# Johnson values through a marking

An isomorphism `μ` of the fundamental group with a free group makes the classes of the generators
a basis of the first homology. Where the form is `± 1` times the symplectic one in that basis, the
Johnson value of an endomorphism of the group of loops is unique, and that of a conjugation by `u`
modulo the loop read as the surface word is `k • [u] ∧ ∑ c aᵢ ∧ c bᵢ`.

## Main results

* `FurtherTheory.JohnsonPush.exists_basis_loopCls`: the basis.
* `FurtherTheory.JohnsonPush.eq_of_marking`: uniqueness of the value.
* `FurtherTheory.JohnsonPush.coe_eq_of_push_marking`: the value of a push.
-/

open CategoryTheory AlgebraicTopology
open scoped commutatorElement
open Surface (surfaceRelator symplecticSum IsJohnsonValue)

noncomputable section

namespace FurtherTheory.JohnsonPush

variable {X : Type} [TopologicalSpace X] {x : X}

/-- The classes of the generators of a marking form a basis of the first homology. -/
theorem exists_basis_loopCls [PathConnectedSpace X] {ι : Type}
    (μ : FundamentalGroup X x ≃* FreeGroup ι) :
    ∃ c : Module.Basis ι ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)),
      ∀ i, loopCls x (Additive.ofMul (μ.symm (FreeGroup.of i))) = c i := by
  let A : FreeAbelianGroup ι ≃+ ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X) :=
    (MulEquiv.toAdditive μ.symm.abelianizationCongr).trans
      (Hurewicz.hurewiczAddEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x)
  refine ⟨(FreeAbelianGroup.basis ι).map A.toIntLinearEquiv, fun i => ?_⟩
  rw [Module.Basis.map_apply]
  simp [FreeAbelianGroup.basis, A, FreeAbelianGroup.of]
  exact (Hurewicz.hurewiczAddEquiv_apply _ _ _).symm

variable {g : ℕ} (μ : FundamentalGroup X x ≃* FreeGroup (Fin g ⊕ Fin g))
  (c : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)))
  (hc : ∀ i, loopCls x (Additive.ofMul (μ.symm (FreeGroup.of i))) = c i)
  {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))} {k : ℤ} (hk : k * k = 1)
  (hQ : ∀ i j, Q (c i) (c j) = k * symplecticSum (Pi.single i 1) (Pi.single j 1))

/-- The class of an element of the free group read backwards: the group of loops composed as paths
is the opposite one. -/
abbrev clsFree : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) :=
  ((AddMonoidHom.toMultiplicativeRight (loopCls x)).comp μ.symm.toMonoidHom)⁻¹

include hc in
/-- It sends the generators to the negated basis. -/
theorem clsFree_of (i : Fin g ⊕ Fin g) :
    (clsFree μ (FreeGroup.of i)).toAdd = c.map (LinearEquiv.neg ℤ) i := by
  simp [clsFree, hc]

include hQ in
/-- The form takes the same values on the negated basis. -/
theorem apply_neg_basis (i j : Fin g ⊕ Fin g) :
    Q (c.map (LinearEquiv.neg ℤ) i) (c.map (LinearEquiv.neg ℤ) j) =
      k * symplecticSum (Pi.single i 1) (Pi.single j 1) := by
  simpa using hQ i j

/-- A value on the opposite group of loops is one on the free group. -/
theorem isJohnsonValue_marking_iff (F : FundamentalGroup X x →* FundamentalGroup X x)
    {t : ⋀[ℤ]^3 (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))} :
    IsJohnsonValue (fun y : (FundamentalGroup X x)ᵐᵒᵖ => loopCls x (Additive.ofMul y.unop)) Q
        (fun y => MulOpposite.op (F y.unop)) t ↔
      IsJohnsonValue (fun a => (clsFree μ a).toAdd) Q (fun a => μ (F (μ.symm a))) t :=
  Surface.isJohnsonValue_iff_of_mulEquiv ((MulEquiv.inv' (FundamentalGroup X x)).symm.trans μ)
    (fun y => by simp [clsFree]) fun y => by simp [map_inv]

include hc hk hQ in
/-- **The value is unique.** -/
theorem eq_of_marking (F : FundamentalGroup X x →* FundamentalGroup X x)
    {t t' : ⋀[ℤ]^3 (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))}
    (ht : IsJohnsonValue (fun y : (FundamentalGroup X x)ᵐᵒᵖ =>
      loopCls x (Additive.ofMul y.unop)) Q (fun y => MulOpposite.op (F y.unop)) t)
    (ht' : IsJohnsonValue (fun y : (FundamentalGroup X x)ᵐᵒᵖ =>
      loopCls x (Additive.ofMul y.unop)) Q (fun y => MulOpposite.op (F y.unop)) t') : t = t' :=
  ((isJohnsonValue_marking_iff μ F).1 ht).eq _ (clsFree_of μ c hc) hk (apply_neg_basis c hQ)
    ((isJohnsonValue_marking_iff μ F).1 ht')

include hc hk hQ in
/-- **The value of a push along `u`** is `k • [u] ∧ ∑ c aᵢ ∧ c bᵢ`. -/
theorem coe_eq_of_push_marking (F : FundamentalGroup X x →* FundamentalGroup X x)
    {ζ : FundamentalGroup X x} (hζ : μ ζ = surfaceRelator g) (u : FundamentalGroup X x)
    (hpush : ∀ w, F w * (u * w * u⁻¹)⁻¹ ∈ Subgroup.normalClosure {ζ})
    {t : ⋀[ℤ]^3 (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))}
    (ht : IsJohnsonValue (fun y : (FundamentalGroup X x)ᵐᵒᵖ =>
      loopCls x (Additive.ofMul y.unop)) Q (fun y => MulOpposite.op (F y.unop)) t) :
    (t : ExteriorAlgebra ℤ _) =
      k • (ExteriorAlgebra.ι ℤ (loopCls x (Additive.ofMul u)) * omega c) := by
  have hpush' : ∀ a, μ (F (μ.symm a)) * (μ u * a * (μ u)⁻¹)⁻¹ ∈
      Subgroup.normalClosure {surfaceRelator g} := fun a => by
    have h := Subgroup.mem_map_of_mem μ.toMonoidHom (hpush (μ.symm a))
    rw [Subgroup.map_normalClosure _ _ μ.surjective] at h
    simp only [MulEquiv.coe_toMonoidHom, Set.image_singleton] at h
    rwa [hζ, map_mul, map_inv, map_mul, map_mul, map_inv, μ.apply_symm_apply] at h
  have h := coe_eq_of_push _ (clsFree_of μ c hc) hk (apply_neg_basis c hQ) (μ u) hpush'
    ((isJohnsonValue_marking_iff μ F).1 ht)
  simpa [clsFree, omega] using h

end FurtherTheory.JohnsonPush
