import Canon.Lemmas.FurtherNotions.ComplexFamily
import Canon.Lemmas.Supergeometry.Frames
import Canon.Lemmas.Supergeometry.Line.ConstantTwist

/-!
# The sections of free families of complex vector spaces

## Main results

* `FurtherNotions.Scalars.IsFreeOn.isFrame_complex`: a family of complex vector spaces that is free on
  the even section `e` has the frame consisting of `e` and `i e`.
-/

open TopologicalSpace Supermanifold ModuleSheaf

noncomputable section

universe u

namespace FurtherNotions.Scalars

variable {S : Supermanifold.{u}} {V : ModuleSheaf S} {s : Scalars ℂ V} {e : V.sections ⊤}

/-- A family of complex vector spaces that is free on the even section `e` has the frame consisting
of `e` and `i e`: its sections are the multiples of `e` by complex functions. -/
theorem IsFreeOn.isFrame_complex (h : s.IsFreeOn e) : V.IsFrame ![e, s.app ⊤ Complex.I e] := by
  let F := (functionsSheaf S).power (Fin 2)
  let e' := (realSection (functionsSheaf S)).app ⊤ (1 : S.functions ⊤)
  have he' : (complexScalars (functionsSheaf S)).IsFreeOn e' :=
    isFreeOn_complexScalars (s := .real _) (.of_real (isFreeOn_functionsSheaf S)
      (map_one (S.functions ⊤).parity))
  let K : Operator F V := complexOperator s (smulOperator V e h.1)
  have hK : (complexScalars _).IsLinear s K := isLinear_complexOperator
  have hK' : K.app ⊤ e' = e := (complexOperator_realSection _).trans (smulOperator_one h.1)
  obtain ⟨L, ⟨hL, hL'⟩, -⟩ := h.2 F (complexScalars _) e' he'.1
  have h₁ : K.comp L = .id V := (h.2 V s e h.1).unique
    ⟨fun U c x => (congrArg (K.app U) (hL U c x)).trans (hK U c _),
      (congrArg (K.app ⊤) hL').trans hK'⟩ ⟨fun _ _ _ => rfl, rfl⟩
  have h₂ : L.comp K = .id F := (he'.2 F (complexScalars _) e' he'.1).unique
    ⟨fun U c x => (congrArg (L.app U) (hK U c x)).trans (hL U c _),
      (congrArg (L.app ⊤) hK').trans hL'⟩ ⟨fun _ _ _ => rfl, rfl⟩
  refine ⟨fun i => ?_, fun U hU => ?_⟩
  · fin_cases i
    · exact h.1
    · exact (s.app_parity ⊤ Complex.I e).symm.trans (congrArg (s.app ⊤ Complex.I) h.1)
  · let := functionsTopology S U
    have h₃ : ⇑(Fintype.linearCombination (S.functions U) fun i =>
        V.restrict hU (![e, s.app ⊤ Complex.I e] i)) = K.app U := funext fun a => by
      rw [Fintype.linearCombination_apply, Fin.sum_univ_two]
      refine congrArg (a 0 • V.restrict hU e + ·) ?_
      exact (congrArg (a 1 • ·) (s.natural hU Complex.I e).symm).trans (s.app_smul U _ _ _).symm
    rw [h₃]
    exact (Homeomorph.mk ⟨K.app U, L.app U,
      fun x => congrArg (fun L : Operator F F => L.app U x) h₂,
      fun x => congrArg (fun L : Operator V V => L.app U x) h₁⟩ (K.continuous U)
      (L.continuous U)).isHomeomorph

end FurtherNotions.Scalars

end
