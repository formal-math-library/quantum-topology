/-
The tensor product of topologically free modules of the quantum group over formal power series.
-/
import Canon.Hadic.Module
import Canon.Lemmas.Hadic.FormalSeriesComplete
import Canon.Lemmas.Links2.Proofs.QuantumGroup.FormalHopf
import Canon.Other.Proofs.Lemmas.Algebra.CompletedExtend
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.Module

/-!
# The tensor product of topologically free modules over formal power series

A topologically free module of the quantum group over formal power series of the proofs,
`Canon.FormalQuantumGroup.TopologicallyFreeModule`, is a `k`-module `V` with an action of the
symbols on `V[[ℏ]]` that satisfies the relations. The modules with free `V` are the official
topologically free modules over the `h`-adic quantum group at `v = e^{h/2}`, and their tensor
product is the official one for the coproduct of the quantum group.

## Main definitions

* `Published2.Links.FormalUh.moduleEquiv`: the modules of the proofs with free `V` are the official
  ones.

## Main statements

* `Published2.Links.FormalUh.isCompatible`: the condition for tensor products in the proofs holds.
* `Published2.Links.FormalUh.moduleEquiv_tensor`: the tensor products agree.
-/

noncomputable section

universe u

open PowerSeries Canon.FormalQuantumGroup
open QuantumGroup (CartanDatum UhB)
open QuantumGroup.UhB (halfParameter)
open scoped TensorProduct

namespace Published2.Links.FormalUh

variable {I : Type} {k : Type u} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}

/-- The action of the quantum group on a topologically free module of the proofs. -/
def actionHom (X : TopologicallyFreeModule a d) :
    Canon.FormalQuantumGroup a d →ₐ[k⟦X⟧] Hadic.FormalSeries (Module.End k X.space) where
  toRingHom := (definingIdeal a d).ringCon.lift (Canon.HAdic.extend X.action).toRingHom
    fun x y h => Canon.HAdic.extend_eq_of_sub_mem_closedSpan X.action X.rel
      ((TwoSidedIdeal.rel_iff _ _ _).1 h)
  commutes' r := by
    change Canon.HAdic.extend X.action (scalarSeries r) = _
    rw [Canon.HAdic.extend_scalarSeries]
    rfl

/-- The action of the class of a series. -/
theorem actionHom_mk (X : TopologicallyFreeModule a d) (u : PowerSeries (Free I k)) :
    actionHom X (Canon.FormalQuantumGroup.mk a d u) =
      Hadic.FormalSeries.toPowerSeries.symm (Canon.HAdic.extend X.action u) :=
  rfl

omit [Algebra ℚ k] in
/-- The variable of a ring of series as a multiple of one. -/
theorem toPowerSeries_symm_X {S : Type*} [Ring S] [Algebra k S] :
    (Hadic.FormalSeries.toPowerSeries (S := S)).symm X =
      (X : k⟦X⟧) • (1 : Hadic.FormalSeries S) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact (PowerSeries.map_X (algebraMap k S)).symm

variable {C : CartanDatum I} (hd : ∀ i, (d i : k) = C.d i)

/-- A topologically free module of the proofs with free `V` as an official one. -/
def toOfficial (X : TopologicallyFreeModule C.toOther.a d) [Module.Free k X.space] :
    Hadic.TopologicallyFreeModule k (UhB k C (halfParameter k)) where
  V := X.space
  ρ := (actionHom X).comp (equiv hd).symm.toAlgHom

/-- The symbols act on an official topologically free module. -/
def symbolAction (M : Hadic.TopologicallyFreeModule k (UhB k C (halfParameter k))) :
    Free I k →ₐ[k] PowerSeries (Module.End k M.V) where
  toRingHom := (Hadic.FormalSeries.toPowerSeries (S := Module.End k M.V)).toRingHom.comp
    (M.ρ.toRingHom.comp ((equiv hd).toRingHom.comp
      ((Canon.FormalQuantumGroup.mk C.toOther.a d).toRingHom.comp PowerSeries.C)))
  commutes' c := by
    change Hadic.FormalSeries.toPowerSeries (M.ρ (equiv hd
      (Canon.FormalQuantumGroup.mk C.toOther.a d (PowerSeries.C (algebraMap k (Free I k) c))))) = _
    rw [mk_C_algebraMap, AlgEquiv.commutes, AlgHom.commutes]
    change PowerSeries.map (algebraMap k (Module.End k M.V)) (PowerSeries.C c) = _
    rw [PowerSeries.map_C, PowerSeries.algebraMap_apply]

/-- The series of the symbols act on an official topologically free module through their classes. -/
theorem extend_symbolAction (M : Hadic.TopologicallyFreeModule k (UhB k C (halfParameter k)))
    (u : PowerSeries (Free I k)) :
    Canon.HAdic.extend (symbolAction hd M) u = Hadic.FormalSeries.toPowerSeries
      (M.ρ (equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d u))) := by
  refine Hadic.FormalSeries.toPowerSeries.symm.injective ?_
  rw [RingEquiv.symm_apply_apply]
  refine congrFun (congrArg DFunLike.coe (Hadic.ringHom_ext_of_C (X : k⟦X⟧)
    ((Hadic.FormalSeries.toPowerSeries (S := Module.End k M.V)).symm.toRingHom.comp
      (Canon.HAdic.extend (symbolAction hd M)).toRingHom)
    (M.ρ.toRingHom.comp ((equiv hd).toRingHom.comp
      (Canon.FormalQuantumGroup.mk C.toOther.a d).toRingHom)) ?_ ?_ fun x => ?_)) u
  · change Hadic.FormalSeries.toPowerSeries.symm (Canon.HAdic.extend _ X) = _
    rw [Canon.HAdic.extend_X]
    exact toPowerSeries_symm_X
  · change M.ρ (equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d X)) = _
    rw [mk_X, map_smul, map_smul, map_one, map_one]
  · change Hadic.FormalSeries.toPowerSeries.symm (Canon.HAdic.extend _ (PowerSeries.C x)) = _
    rw [Canon.HAdic.extend_apply_C]
    rfl

/-- An official topologically free module as one of the proofs. -/
def ofOfficial (M : Hadic.TopologicallyFreeModule k (UhB k C (halfParameter k))) :
    TopologicallyFreeModule C.toOther.a d where
  space := M.V
  action := symbolAction hd M
  rel x hx := by
    rw [extend_symbolAction]
    have h : Canon.FormalQuantumGroup.mk C.toOther.a d x = 0 := by
      rw [← map_zero (Canon.FormalQuantumGroup.mk C.toOther.a d), mk_eq_mk_iff, sub_zero]
      exact Canon.HAdic.subset_closedSpan _ hx
    rw [h, map_zero, map_zero, map_zero]

/-- The topologically free modules of the proofs with free `V` are the official ones, with the same
`V` and the same action of the generators. -/
def moduleEquiv : {X : TopologicallyFreeModule C.toOther.a d // Module.Free k X.space} ≃
    Hadic.TopologicallyFreeModule k (UhB k C (halfParameter k)) where
  toFun X := have := X.2; toOfficial hd X.1
  invFun M := ⟨ofOfficial hd M, M.free⟩
  left_inv X := by
    obtain ⟨@⟨V, _, _, φ, hφ⟩, hX⟩ := X
    refine Subtype.ext ?_
    change TopologicallyFreeModule.mk V _ _ = TopologicallyFreeModule.mk V φ hφ
    congr 1
    refine AlgHom.ext fun x => ?_
    change Hadic.FormalSeries.toPowerSeries (actionHom (TopologicallyFreeModule.mk V φ hφ)
      ((equiv hd).symm (equiv hd
        (Canon.FormalQuantumGroup.mk C.toOther.a d (PowerSeries.C x))))) = φ x
    rw [AlgEquiv.symm_apply_apply]
    exact Canon.HAdic.extend_apply_C φ x
  right_inv M := by
    obtain @⟨V, _, _, _, ρ⟩ := M
    change Hadic.TopologicallyFreeModule.mk V _ = Hadic.TopologicallyFreeModule.mk V ρ
    congr 1
    refine AlgHom.ext fun x => ?_
    obtain ⟨x, rfl⟩ := (equiv hd).surjective x
    obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal C.toOther.a d).ringCon) x
    change actionHom (ofOfficial hd (Hadic.TopologicallyFreeModule.mk V ρ))
      ((equiv hd).symm (equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d u))) =
        ρ (equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d u))
    rw [AlgEquiv.symm_apply_apply, actionHom_mk]
    exact extend_symbolAction hd (Hadic.TopologicallyFreeModule.mk V ρ) u

section Tensor

variable (M N : TopologicallyFreeModule C.toOther.a d) [Module.Free k M.space]
  [Module.Free k N.space]

/-- The action of the completed tensor square of the proofs on the tensor product of two modules. -/
def pairHom : TensorPower C.toOther.a d 2 →ₐ[k⟦X⟧]
    Hadic.FormalSeries (Module.End k (M.space ⊗[k] N.space)) where
  toRingHom := (relationIdeal d C.toOther.a 2).ringCon.lift
    (Canon.HAdic.extend (TopologicallyFreeModule.pairAction M N)).toRingHom fun x y h =>
      Canon.HAdic.extend_eq_of_sub_mem_closedSpan (TopologicallyFreeModule.pairAction M N)
        (fun _ hx => TopologicallyFreeModule.extend_pairAction_eq_zero M N
          (Canon.HAdic.subset_closedSpan _ hx)) ((TwoSidedIdeal.rel_iff _ _ _).1 h)
  commutes' r := by
    change Canon.HAdic.extend (TopologicallyFreeModule.pairAction M N) (scalarSeries r) = _
    rw [Canon.HAdic.extend_scalarSeries]
    rfl

/-- The two actions of the completed tensor square on the tensor product of two modules agree. -/
theorem pairHom_eq :
    pairHom M N = (Hadic.TopologicallyFreeModule.tensorAction (toOfficial hd M)
      (toOfficial hd N)).comp (square hd).symm.toAlgHom := by
  refine algHom_ext_tensorLeg fun i x => ?_
  obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal C.toOther.a d).ringCon) x
  have hi : Canon.HAdic.extend (TopologicallyFreeModule.pairAction M N)
      (Canon.legSeries (k := k) i u) =
      ![PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k M.space N.space)
          (Canon.HAdic.extend M.action u),
        PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k N.space M.space)
          (Canon.HAdic.extend N.action u)] i := by
    rw [TopologicallyFreeModule.extend_legSeries]
    have e : (TopologicallyFreeModule.pairAction M N).comp
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => Free I k) i) =
        ![(PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k M.space N.space)).comp M.action,
          (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k N.space M.space)).comp N.action] i :=
      AlgHom.ext fun x => by
        simp [TopologicallyFreeModule.pairAction, -PiTensorProduct.singleAlgHom_apply]
    rw [e]
    fin_cases i
    · exact TopologicallyFreeModule.extend_mapAlgHom _ _ u
    · exact TopologicallyFreeModule.extend_mapAlgHom _ _ u
  have hl : pairHom M N (tensorLeg C.toOther.a d i (Canon.FormalQuantumGroup.mk C.toOther.a d u)) =
      Hadic.FormalSeries.toPowerSeries.symm
        (Canon.HAdic.extend (TopologicallyFreeModule.pairAction M N)
          (Canon.legSeries (k := k) i u)) := by
    rw [tensorLeg_mk]
    rfl
  have hρ : ∀ (L : TopologicallyFreeModule C.toOther.a d) [Module.Free k L.space],
      (toOfficial hd L).ρ (equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d u)) =
        Hadic.FormalSeries.toPowerSeries.symm (Canon.HAdic.extend L.action u) := fun L _ => by
    change actionHom L ((equiv hd).symm (equiv hd
      (Canon.FormalQuantumGroup.mk C.toOther.a d u))) = _
    rw [AlgEquiv.symm_apply_apply, actionHom_mk]
  refine hl.trans ?_
  rw [hi]
  change _ = Hadic.TopologicallyFreeModule.tensorAction (toOfficial hd M) (toOfficial hd N)
    (squareInv hd (tensorLeg C.toOther.a d i (Canon.FormalQuantumGroup.mk C.toOther.a d u)))
  rw [squareInv_tensorLeg]
  fin_cases i
  · change _ = Hadic.TopologicallyFreeModule.tensorAction (toOfficial hd M) (toOfficial hd N)
      (Hadic.inl k _ _ (equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d u)))
    rw [Hadic.inl_apply, Hadic.TopologicallyFreeModule.tensorAction_tmul, map_one, map_one, mul_one,
      hρ]
    rfl
  · change _ = Hadic.TopologicallyFreeModule.tensorAction (toOfficial hd M) (toOfficial hd N)
      (Hadic.inr k _ _ (equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d u)))
    rw [Hadic.inr_apply, Hadic.TopologicallyFreeModule.tensorAction_tmul, map_one, map_one, one_mul,
      hρ]
    rfl

/-- The tensor products of two topologically free modules agree. -/
theorem toOfficial_tensor (h : IsCompatible C.toOther.a d)
    [Module.Free k (TopologicallyFreeModule.tensor h M N).space] :
    toOfficial hd (TopologicallyFreeModule.tensor h M N) =
      Hadic.TopologicallyFreeModule.tensorObj (UhB.comul k C (halfParameter k))
        (toOfficial hd M) (toOfficial hd N) := by
  have key : ((actionHom (TopologicallyFreeModule.tensor h M N)).comp (equiv hd).symm.toAlgHom) =
      (Hadic.TopologicallyFreeModule.tensorAction (toOfficial hd M) (toOfficial hd N)).comp
        (UhB.comul k C (halfParameter k)) := by
    refine AlgHom.ext fun x => ?_
    obtain ⟨x, rfl⟩ := (equiv hd).surjective x
    obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal C.toOther.a d).ringCon) x
    have h1 : UhB.comul k C (halfParameter k)
        (equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d u)) = (square hd).symm
          (tensorMk C.toOther.a d (Canon.HAdic.extend (Canon.FormalQuantumGroup.comul d) u)) := by
      rw [← square_comul_equiv_mk, AlgEquiv.symm_apply_apply]
    have h2 := DFunLike.congr_fun (pairHom_eq hd M N)
      (tensorMk C.toOther.a d (Canon.HAdic.extend (Canon.FormalQuantumGroup.comul d) u))
    change actionHom (TopologicallyFreeModule.tensor h M N) ((equiv hd).symm (equiv hd
      (Canon.FormalQuantumGroup.mk C.toOther.a d u))) = Hadic.TopologicallyFreeModule.tensorAction
        (toOfficial hd M) (toOfficial hd N) (UhB.comul k C (halfParameter k)
          (equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d u)))
    rw [AlgEquiv.symm_apply_apply, h1, actionHom_mk]
    refine Eq.trans ?_ h2
    exact congrArg Hadic.FormalSeries.toPowerSeries.symm (Canon.HAdic.extend_extend _ _ u)
  change Hadic.TopologicallyFreeModule.mk _ _ = Hadic.TopologicallyFreeModule.mk _ _
  congr 1

end Tensor

include hd in
/-- The condition under which the proofs define tensor products always holds: the coproduct and the
counit respect the relations. -/
theorem isCompatible : IsCompatible C.toOther.a d := by
  have h0 : ∀ x, Rel d C.toOther.a x → Canon.FormalQuantumGroup.mk C.toOther.a d x = 0 :=
    fun x hx => by
      rw [← map_zero (Canon.FormalQuantumGroup.mk C.toOther.a d), mk_eq_mk_iff, sub_zero]
      exact Canon.HAdic.subset_closedSpan _ hx
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have h := square_comul_equiv_mk hd x
    rw [h0 x hx, map_zero, map_zero, map_zero, ← map_zero (tensorMk C.toOther.a d),
      eq_comm, tensorMk_eq_tensorMk_iff, sub_zero] at h
    exact h
  · have h := counit_equiv_mk hd x
    rw [h0 x hx, map_zero, map_zero] at h
    exact h.symm

/-- **The tensor products agree.** Under the identification `moduleEquiv` of the topologically free
modules of the proofs with free `V` and the official ones, the tensor product of the proofs is the
official tensor product for the coproduct of the `h`-adic quantum group. -/
theorem moduleEquiv_tensor (h : IsCompatible C.toOther.a d)
    (M N : {X : TopologicallyFreeModule C.toOther.a d // Module.Free k X.space}) :
    moduleEquiv hd ⟨TopologicallyFreeModule.tensor h M.1 N.1,
        have := M.2; have := N.2; inferInstanceAs (Module.Free k (M.1.space ⊗[k] N.1.space))⟩ =
      Hadic.TopologicallyFreeModule.tensorObj (UhB.comul k C (halfParameter k))
        (moduleEquiv hd M) (moduleEquiv hd N) := by
  obtain ⟨M, hM⟩ := M
  obtain ⟨N, hN⟩ := N
  have : Module.Free k (TopologicallyFreeModule.tensor h M N).space :=
    inferInstanceAs (Module.Free k (M.space ⊗[k] N.space))
  exact toOfficial_tensor hd M N h

end Published2.Links.FormalUh
