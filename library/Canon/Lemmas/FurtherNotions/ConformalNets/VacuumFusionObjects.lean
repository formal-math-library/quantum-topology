/-
The sectors between which the `1 ⊠ 1` isomorphism goes.
-/
import Canon.FieldTheoryResults.ConformalNets.Functors

/-!
# The two functors of the `1 ⊠ 1` isomorphism

The `1 ⊠ 1` isomorphism is a natural isomorphism of two functors on the composable pairs of defects.
Their values at a pair are the fusion of the two vacuum sectors and the vacuum sector of the fused
defect.

## Main results

* `FieldTheoryResults.ConformalNets.VacuumFusion.obj_eq`: the values of the two functors.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {O : Operations} {A B C : FiniteNet}

/-- The vertical identity takes a defect to its vacuum sector. -/
theorem IsVacuumFunctor.obj_eq {V : DefectObj ⥤ SectorObj} (h : IsVacuumFunctor O V)
    (D : Defect A B) : V.obj ⟨A, B, D⟩ = ⟨A, B, D, D, O.vacuum D⟩ :=
  (h.map_eq (𝟙 (⟨A, B, D⟩ : DefectObj))).choose_spec.choose

/-- The two functors of the `1 ⊠ 1` isomorphism have the fusion of the vacuum sectors and the vacuum
sector of the fused defect as values. -/
theorem VacuumFusion.obj_eq {V : DefectObj ⥤ SectorObj} {K : DefectPairs ⥤ DefectObj}
    {W : RightWhiskerPairs ⥤ SectorObj} {P : DefectPairs ⥤ RightWhiskerPairs}
    (hV : IsVacuumFunctor O V) (hK : IsDefectFusionFunctor O.fusion K)
    (hW : IsRightWhiskerFunctor O W)
    (h₁ : P ⋙ StrictPullback.π₁ _ _ = StrictPullback.π₁ _ _ ⋙ V)
    (h₂ : P ⋙ StrictPullback.π₂ _ _ = StrictPullback.π₂ _ _) (D : Defect A B) (E : Defect B C) :
    W.obj (P.obj ⟨⟨A, B, D⟩, ⟨B, C, E⟩, rfl⟩) =
        ⟨A, C, _, _, O.whiskerRight (O.vacuum D) E⟩ ∧
      V.obj (K.obj ⟨⟨A, B, D⟩, ⟨B, C, E⟩, rfl⟩) = ⟨A, C, _, _, O.vacuum (O.comp D E)⟩ := by
  let x : DefectPairs := ⟨⟨A, B, D⟩, ⟨B, C, E⟩, rfl⟩
  have hP : P.obj x = ⟨⟨A, B, D, D, O.vacuum D⟩, ⟨B, C, E⟩, rfl⟩ := by
    have e₁ : (P.obj x).fst = ⟨A, B, D, D, O.vacuum D⟩ :=
      (Functor.congr_obj h₁ x).trans (hV.obj_eq D)
    have e₂ : (P.obj x).snd = ⟨B, C, E⟩ := Functor.congr_obj h₂ x
    generalize P.obj x = y at e₁ e₂
    obtain ⟨a, b, e⟩ := y
    obtain rfl : a = _ := e₁
    obtain rfl : b = _ := e₂
    rfl
  obtain ⟨-, -, -, -, hX, -⟩ := hW.map_eq (E := E) (𝟙 (⟨A, B, D, D, O.vacuum D⟩ : SectorObj))
    (NetIso.id C.net) (DefectIsoOver.id E.net)
  obtain ⟨-, hY, -⟩ := hK.map_eq (E := E) (𝟙 (⟨A, B, D⟩ : DefectObj)) (NetIso.id C.net)
    (DefectIsoOver.id E.net)
  exact ⟨(congrArg W.obj hP).trans hX, (congrArg V.obj hY).trans (hV.obj_eq _)⟩

end FieldTheoryResults.ConformalNets

end
