import Canon.FurtherTheorems.PointedHopf.ExtModule
import Canon.RingTheory.Bialgebra.ExtAlgebra

/-!
# Invariants of a module with finite cohomology

When the cohomology `Ext^•(k, V)` of a module `V` over a bialgebra is finite over the cohomology
algebra, its part `Hom(k, V)` of degree zero is finite-dimensional.

## Main statements

* `FurtherTheorems.PointedHopf.finite_hom`: the space `Hom(k, V)` is finite-dimensional.
* `FurtherTheorems.PointedHopf.exists_not_finite_extModule`: a criterion for a cyclic module whose
  cohomology is not finite.
-/

noncomputable section

universe u

open CategoryTheory Abelian Bialgebra
open Coalgebra (counit)
open scoped ModuleCat

namespace FurtherTheorems.PointedHopf

namespace ExtModule

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C] {X Y : C}

/-- The component of degree zero. -/
def zeroPart : ExtModule X Y →+ Ext X Y 0 := DFinsupp.evalAddMonoidHom (β := fun n => Ext X Y n) 0

/-- The component of degree zero of a class of degree zero. -/
theorem zeroPart_of (x : Ext X Y 0) : zeroPart (of 0 x) = x :=
  DirectSum.of_eq_same (β := fun n => Ext X Y n) 0 x

/-- The component of degree zero of a class of another degree. -/
theorem zeroPart_of_ne {n : ℕ} (hn : n ≠ 0) (x : Ext X Y n) : zeroPart (of n x) = 0 :=
  DirectSum.of_eq_of_ne (β := fun n => Ext X Y n) _ _ _ hn.symm

end ExtModule

variable {k A : Type u} [Field k] [Ring A] [Bialgebra k A]

/-- The endomorphisms of the trivial module are scalars. -/
theorem exists_eq_smul_id (f : trivialModule k A ⟶ trivialModule k A) :
    ∃ r : k, f = r • 𝟙 (trivialModule k A) := by
  let e := trivialModuleEquiv k A
  refine ⟨e (f.hom (e.symm 1)), ModuleCat.hom_ext (LinearMap.ext fun x => e.injective ?_)⟩
  have h : x = e x • e.symm 1 := by rw [← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]
  change e (f.hom x) = e (e (f.hom (e.symm 1)) • x)
  conv_lhs => rw [h, LinearMap.map_smul_of_tower, map_smul]
  rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

/-- The cohomology classes act on the components of degree zero by scalars. -/
theorem exists_zeroPart_smul {V : ModuleCat.{u} A} (a : CohomologyAlgebra k A) : ∃ r : k,
    ∀ x : ExtModule (trivialModule k A) V,
      ExtModule.zeroPart (MulOpposite.op a • x) = r • ExtModule.zeroPart x := by
  induction a using ExtAlgebra.induction_on with
  | zero => exact ⟨0, fun x => by rw [MulOpposite.op_zero, zero_smul, zero_smul, map_zero]⟩
  | add a b ha hb =>
    obtain ⟨r, hr⟩ := ha
    obtain ⟨s, hs⟩ := hb
    exact ⟨r + s, fun x => by rw [MulOpposite.op_add, add_smul, map_add, hr, hs, add_smul]⟩
  | of' n f =>
    obtain rfl | hn := eq_or_ne n 0
    · obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 f
      obtain ⟨r, rfl⟩ := exists_eq_smul_id g
      refine ⟨r, fun x => ?_⟩
      induction x using ExtModule.induction_on with
      | zero => simp
      | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
      | of' m x =>
        rw [ExtModule.op_smul_of]
        obtain rfl | hm := eq_or_ne m 0
        · refine (ExtModule.zeroPart_of _).trans ?_
          rw [ExtModule.zeroPart_of, Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp]
        · rw [ExtModule.zeroPart_of_ne hm, ExtModule.zeroPart_of_ne (by omega), smul_zero]
    · refine ⟨0, fun x => ?_⟩
      rw [zero_smul]
      induction x using ExtModule.induction_on with
      | zero => simp
      | add x y hx hy => rw [smul_add, map_add, hx, hy, add_zero]
      | of' m x => rw [ExtModule.op_smul_of, ExtModule.zeroPart_of_ne (by omega)]

/-- When the cohomology of a module is finite over the cohomology algebra, the space of its
invariants is finite-dimensional. -/
theorem finite_hom (V : ModuleCat.{u} A)
    [h : Module.Finite (CohomologyAlgebra k A)ᵐᵒᵖ (ExtModule (trivialModule k A) V)] :
    Module.Finite k (trivialModule k A ⟶ V) := by
  obtain ⟨G, hG⟩ := Module.finite_def.1 h
  let S : Submodule k (Ext (trivialModule k A) V 0) := Submodule.span k (ExtModule.zeroPart '' G)
  have key : ∀ z : ExtModule (trivialModule k A) V,
      z ∈ Submodule.span (CohomologyAlgebra k A)ᵐᵒᵖ
        (G : Set (ExtModule (trivialModule k A) V)) → ExtModule.zeroPart z ∈ S := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul a z _ hz =>
      obtain ⟨r, hr⟩ := exists_zeroPart_smul (V := V) a.unop
      exact (hr z).symm ▸ Submodule.smul_mem _ r hz
  have : Module.Finite k (Ext (trivialModule k A) V 0) :=
    Module.finite_def.2 (Submodule.fg_def.2 ⟨_, G.finite_toSet.image _, eq_top_iff.2 fun x _ =>
      ExtModule.zeroPart_of x ▸ key _ (hG.symm ▸ Submodule.mem_top)⟩)
  exact Module.Finite.equiv (Ext.linearEquiv₀ (R := k))

/-- When the cohomology of a module is finite over the cohomology algebra, linearly independent
invariants are finitely many. -/
theorem finite_of_linearIndependent {V : ModuleCat.{u} A}
    [Module.Finite (CohomologyAlgebra k A)ᵐᵒᵖ (ExtModule (trivialModule k A) V)] {σ : Type*}
    {s : σ → V} (hs : ∀ n (b : A), b • s n = counit (R := k) b • s n) (h : LinearIndependent k s) :
    Finite σ := by
  have := finite_hom (k := k) V
  let e := trivialModuleEquiv k A
  let f (n : σ) : trivialModule k A →ₗ[A] V :=
    { toFun := fun x => e x • s n
      map_add' := fun x y => by rw [map_add, add_smul]
      map_smul' := fun b x => by
        change (counit b * e x) • s n = b • e x • s n
        rw [smul_comm b, hs, smul_smul, mul_comm] }
  let L : (trivialModule k A ⟶ V) →ₗ[k] V :=
    { toFun := fun g => g.hom (e.symm 1)
      map_add' := fun g g' => rfl
      map_smul' := fun r g => rfl }
  let g : σ → (trivialModule k A ⟶ V) := fun n =>
    ModuleCat.ofHom (X := (trivialModule k A : Type u)) (f n)
  have hL : LinearIndependent k g := LinearIndependent.of_comp L (by
    rwa [show L ∘ g = s from funext fun n =>
      (congrArg (· • s n) (e.apply_symm_apply 1)).trans (one_smul k _)])
  exact hL.finite

/-- **A cyclic module whose cohomology is not finite.**  Let a vector of a representation of `A`
have infinitely many linearly independent images that are invariant.  Then there is a cyclic
`A`-module whose cohomology is not finite over the cohomology algebra of `A`. -/
theorem exists_not_finite_extModule {E σ : Type*} [AddCommGroup E] [Module k E] [Infinite σ]
    (φ : A →ₐ[k] Module.End k E) (f : E) {a : σ → A} (h : LinearIndependent k fun n => φ (a n) f)
    (ha : ∀ n b, φ b (φ (a n) f) = counit (R := k) b • φ (a n) f) :
    ∃ M : ModuleCat.{u} A, Module.Finite A M ∧
      ¬ Module.Finite (CohomologyAlgebra k A)ᵐᵒᵖ (ExtModule (trivialModule k A) M) := by
  let J : Submodule A A :=
    { carrier := {b | φ b f = 0}
      add_mem' := fun {b c} hb hc => by
        rw [Set.mem_ofPred_eq, map_add, LinearMap.add_apply, hb, hc, add_zero]
      zero_mem' := by simp
      smul_mem' := fun b c hc => by
        rw [Set.mem_ofPred_eq, smul_eq_mul, map_mul, Module.End.mul_apply, hc, map_zero] }
  obtain ⟨M, g, hg, hJ⟩ : ∃ (M : ModuleCat.{u} A) (g : A →ₗ[A] M), Function.Surjective g ∧
      ∀ b, g b = 0 ↔ φ b f = 0 :=
    ⟨ModuleCat.of A (A ⧸ J), J.mkQ, J.mkQ_surjective, fun b => Submodule.Quotient.mk_eq_zero J⟩
  refine ⟨M, Module.Finite.of_surjective g hg, fun _ => (finite_of_linearIndependent (k := k)
    (s := fun n => g (a n)) (fun n b => ?_) ?_).false⟩
  · rw [← map_smul, ← LinearMap.map_smul_of_tower, ← sub_eq_zero, ← map_sub, hJ, map_sub,
      LinearMap.sub_apply, smul_eq_mul, map_mul, Module.End.mul_apply, map_smul,
      LinearMap.smul_apply, ha, sub_self]
  · refine linearIndependent_iff.2 fun l hl => linearIndependent_iff.1 h l ?_
    have h1 : g (Finsupp.linearCombination k a l) = 0 := by
      rw [← hl, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
        Finsupp.sum, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun n _ => LinearMap.map_smul_of_tower g _ _
    rw [← (hJ _).1 h1, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum, Finsupp.sum, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun n _ => by rw [map_smul, LinearMap.smul_apply]

end FurtherTheorems.PointedHopf

end
