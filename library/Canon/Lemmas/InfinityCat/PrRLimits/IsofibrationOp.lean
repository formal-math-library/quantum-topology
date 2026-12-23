import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.SSet.JoyalHorn.Dual

/-!
# Isofibrations lift invertible edges from either end

The inverse of an invertible edge lifts from the given end; the lift is coCartesian, so the
composition triangle lifts too, and its last face lifts the edge.  So the opposite of an
isofibration is one (Lurie, *Higher topos theory*, Corollary 2.4.6.5).

## Main results

* `InfinityCat.IsIsofibration.exists_lift_to`
* `InfinityCat.IsIsofibration.op`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {C D : SSet.{u}} {F : C ⟶ D}

/-- An isofibration lifts invertible edges from their targets. -/
theorem IsIsofibration.exists_lift_to (hF : IsIsofibration F) (x : C _⦋0⦌) {y : D _⦋0⦌}
    (f : Edge y (F.app _ x)) (hf : Nonempty f.InvStruct) :
    ∃ (x' : C _⦋0⦌) (e : Edge x' x), Nonempty e.InvStruct ∧ F.app _ e.edge = f.edge := by
  obtain ⟨hC, hD, hi, hlift⟩ := hF
  obtain ⟨I⟩ := hf
  obtain ⟨x', e', ⟨J⟩, he'⟩ := hlift x y I.inv ⟨
    { inv := f, homInvId := I.invHomId, invHomId := I.homInvId }⟩
  obtain ⟨σ, h₂, h₁, hσ⟩ := (isCoCartesianEdge_of_isInvertibleEdge hi e' ⟨J.ofEq rfl⟩).exists_two_simplex
    (Edge.id x).edge ((Edge.id x).src_eq.trans e'.src_eq.symm) I.invHomId.simplex
    (I.invHomId.d₂.trans he'.symm)
    (I.invHomId.d₁.trans ((σ_naturality_apply F 0 x).symm.trans rfl))
  let e : Edge x' x := Edge.mk (C.δ 0 σ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm.trans
      ((congrArg _ h₂).trans e'.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).symm.trans
      ((congrArg _ h₁).trans (Edge.id x).tgt_eq))
  have : IsIso (HomotopyCategory.homMk e'.toTruncated) := isIso_homMk_of_invStruct J
  have he : IsIso (HomotopyCategory.homMk e.toTruncated) := by
    have s : Edge.CompStruct e' e (Edge.id x) := Edge.CompStruct.mk σ h₂ rfl h₁
    have : IsIso (HomotopyCategory.homMk (Edge.id x).toTruncated) := by
      exact (HomotopyCategory.homMk_id (V := (truncation 2).obj C) x).symm ▸ inferInstanceAs (IsIso (𝟙 _))
    exact IsIso.of_isIso_fac_left (f := HomotopyCategory.homMk e'.toTruncated)
      (h := HomotopyCategory.homMk (Edge.id x).toTruncated)
      (HomotopyCategory.homMk_comp_homMk s.toTruncated)
  refine ⟨x', e, IsInvertibleEdge.nonempty_invStruct ((isInvertibleEdge_iff_edge e).2
    ((isInvertibleEdge_iff_isIso_homMk e).2 he)), ?_⟩
  change F.app _ (C.δ 0 σ) = _
  exact (δ_naturality_apply F 0 σ).trans ((congrArg (D.δ 0) hσ).trans I.invHomId.d₀)

/-- **The opposite of an isofibration is an isofibration.** -/
theorem IsIsofibration.op (hF : IsIsofibration F) : IsIsofibration (opFunctor.map F) := by
  obtain ⟨hC, hD, hi, -⟩ := id hF
  have := SSet.JoyalHorn.quasicategory_op (S := C)
  have := SSet.JoyalHorn.quasicategory_op (S := D)
  refine ⟨inferInstance, inferInstance, SSet.JoyalHorn.innerFibration_op, fun x y f hf => ?_⟩
  obtain ⟨I⟩ := hf
  obtain ⟨a, rfl⟩ := opObjEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := opObjEquiv.symm.surjective y
  let f' : Edge b (F.app _ a) := Edge.mk (opObjEquiv f.edge)
    (opObjEquiv.symm.injective ((op_δ (X := D) (i := 0) f.edge).symm.trans f.tgt_eq))
    (opObjEquiv.symm.injective ((op_δ (X := D) (i := 1) f.edge).symm.trans f.src_eq))
  have hf' : opEdge f' = f := Edge.ext (Equiv.symm_apply_apply _ _)
  obtain ⟨x', e, ⟨J⟩, he⟩ := hF.exists_lift_to a f' ((isInvertibleEdge_opEdge_iff f').1
    (hf' ▸ isInvertibleEdge_of_invStruct I)).nonempty_invStruct
  exact ⟨opObjEquiv.symm x', opEdge e,
    (isInvertibleEdge_of_invStruct J).opEdge.nonempty_invStruct,
    (congrArg opObjEquiv.symm he).trans (congrArg Edge.edge hf')⟩

end InfinityCat
