import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence
import Canon.Lemmas.InfinityCat.Stable.SquarePasting
import Canon.Lemmas.InfinityCat.Stable.SquareTransfer
import Canon.Lemmas.InfinityCat.Stable.SuspensionTarget

/-!
# The suspension of a fibre is a cofibre

In a stable ∞-category let `x'' ⟶ x ⟶ y` be a null pushout square.  A null pushout square on
`x ⟶ y` completes it to a rectangle whose outer square shows that the cofibre of `x ⟶ y` is the
suspension of `x''`.  As suspension is an equivalence, `x''` is determined up to isomorphism by
this cofibre (Lurie, *Higher algebra*, Section 1.1.2).

## Main results

* `InfinityCat.exists_suspensionSquare_of_nullPushouts`,
  `InfinityCat.exists_suspensionSquare_of_nullPushout`: the outer square.
* `InfinityCat.nonempty_iso_of_suspension`: objects with isomorphic suspensions are isomorphic.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}

/-- Null pushout squares `z` and `r`, the upper edge of `r` being the right edge of `z`, compose
to a suspension square. -/
theorem exists_suspensionSquare_of_nullPushouts [Quasicategory C]
    {z r : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hz : IsZeroVertex C (z.app _ (unitSquareVertex 0 1)))
    (hpo : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (hr : r.app _ (unitSquareEdge 0 0 1 0).edge = ((unitSquareEdge 1 0 1 1).map z).edge)
    (hr₀ : IsZeroVertex C (r.app _ (unitSquareVertex 0 1)))
    (hrp : IsPushoutSquare ((unitSquareTriangle 0 1).map r) ((unitSquareTriangle 1 0).map r)) :
    ∃ s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, diagramVertex s ∈ (suspensionDiagrams C).obj (op ⦋0⦌) ∧
      s.app _ (unitSquareVertex 0 0) = z.app _ (unitSquareVertex 0 0) ∧
      s.app _ (unitSquareVertex 1 1) = r.app _ (unitSquareVertex 1 1) := by
  obtain ⟨D, hD₂, hD₀⟩ := exists_rectangle z (squareTransposition ≫ r) (by
    refine SSet.yonedaEquiv.injective (Eq.trans ?_ (hr.symm.trans ?_))
    · exact congrArg (z.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
    · exact congrArg (r.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)))
  have vert : ∀ (a b : Fin 2),
      r.app _ (unitSquareVertex a b) = (squareTransposition ≫ r).app _ (unitSquareVertex b a) :=
    fun a b => congrArg (r.app _) (Prod.ext rfl rfl)
  let s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := stdSimplex.δ 1 ▷ Δ[1] ≫ D
  have h₂ : ∀ b : Fin 2, s.app _ (unitSquareVertex 0 b) = z.app _ (unitSquareVertex 0 b) :=
    fun b => by
      refine Eq.trans ?_ (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
        φ.app _ (unitSquareVertex 0 b)) hD₂)
      exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  have h₀ : ∀ b : Fin 2, s.app _ (unitSquareVertex 1 b) = r.app _ (unitSquareVertex b 1) :=
    fun b => by
      refine Eq.trans ?_ ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
        φ.app _ (unitSquareVertex 1 b)) hD₀).trans (vert b 1).symm)
      exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  have hs : IsPushoutSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s) :=
    isPushoutSquare_outer (hD₂.symm ▸ hpo)
      (hD₀.symm ▸ (isPushoutSquare_transposition_iff r).2 hrp)
  refine ⟨s, ?_, h₂ 0, h₀ 1⟩
  rw [mem_suspensionDiagrams_iff,
    show homOfVertex (diagramVertex s) = s from (homVertexEquiv _ C).symm_apply_apply s]
  exact ⟨⟨Eq.mpr (congrArg (IsZeroVertex C) (h₂ 1)) hz, hs⟩,
    Eq.mpr (congrArg (IsZeroVertex C) (h₀ 0)) hr₀⟩

/-- **The suspension of a fibre is a cofibre.**  The cofibre of the right edge of a null pushout
square is the last corner of a suspension square on the first corner. -/
theorem exists_suspensionSquare_of_nullPushout (hC : IsStableCategory C)
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (hz : IsZeroVertex C (z.app _ (unitSquareVertex 0 1)))
    (hpo : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    ∃ r s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZeroVertex C (r.app _ (unitSquareVertex 0 1)) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map r) ((unitSquareTriangle 1 0).map r) ∧
      r.app _ (unitSquareVertex 0 0) = z.app _ (unitSquareVertex 1 0) ∧
      r.app _ (unitSquareVertex 1 0) = z.app _ (unitSquareVertex 1 1) ∧
      diagramVertex s ∈ (suspensionDiagrams C).obj (op ⦋0⦌) ∧
      s.app _ (unitSquareVertex 0 0) = z.app _ (unitSquareVertex 0 0) ∧
      s.app _ (unitSquareVertex 1 1) = r.app _ (unitSquareVertex 1 1) := by
  have := hC.quasicategory
  obtain ⟨r, hr, hr₀, hrp⟩ := exists_nullPushout hC ((unitSquareEdge 1 0 1 1).map z)
  obtain ⟨s, hs, hs₀, hs₁⟩ := exists_suspensionSquare_of_nullPushouts hz hpo hr hr₀ hrp
  refine ⟨r, s, hr₀, hrp, ?_, ?_, hs, hs₀, hs₁⟩
  · refine Eq.trans ?_ ((congrArg (C.δ 1) hr).trans ((unitSquareEdge 1 0 1 1).map z).src_eq)
    exact ((unitSquareEdge 0 0 1 0).map r).src_eq.symm
  · refine Eq.trans ?_ ((congrArg (C.δ 0) hr).trans ((unitSquareEdge 1 0 1 1).map z).tgt_eq)
    exact ((unitSquareEdge 0 0 1 0).map r).tgt_eq.symm

/-- **Objects with isomorphic suspensions are isomorphic.**  Suspension squares with isomorphic
last corners have isomorphic first corners. -/
theorem nonempty_iso_of_suspension (hC : IsStableCategory C)
    {s s' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hs : diagramVertex s ∈ (suspensionDiagrams C).obj (op ⦋0⦌))
    (hs' : diagramVertex s' ∈ (suspensionDiagrams C).obj (op ⦋0⦌))
    (e : hoObj (s.app _ (unitSquareVertex 1 1)) ≅ hoObj (s'.app _ (unitSquareVertex 1 1))) :
    Nonempty (hoObj (s.app _ (unitSquareVertex 0 0)) ≅
      hoObj (s'.app _ (unitSquareVertex 0 0))) := by
  have := hC.quasicategory
  have : Quasicategory (suspensionDiagrams C : SSet.{u}) := quasicategory_fullSubcomplex
    {F | IsCoexactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0)}
  let L := (suspensionDiagrams C).ι ≫ SSet.evalAt C (unitSquareVertex.{u} 1 1)
  obtain ⟨-, -, G, h₁, -⟩ := isEquivalence_suspensionLastCorner hC
  obtain ⟨η⟩ := h₁.nonempty_iso_hoFunctor
  let v : (suspensionDiagrams C : SSet.{u}) _⦋0⦌ := ⟨_, hs⟩
  let v' : (suspensionDiagrams C : SSet.{u}) _⦋0⦌ := ⟨_, hs'⟩
  have hv : L.app _ v = s.app _ (unitSquareVertex 1 1) := evalAt_app_diagramVertex s _
  have hv' : L.app _ v' = s'.app _ (unitSquareVertex 1 1) := evalAt_app_diagramVertex s' _
  have i : hoObj (X := (suspensionDiagrams C : SSet.{u})) v ≅ hoObj v' :=
    η.app (hoObj v) ≪≫ (hoFunctor.map G).toFunctor.mapIso
      (eqToIso (congrArg hoObj hv) ≪≫ e ≪≫ eqToIso (congrArg hoObj hv'.symm)) ≪≫
      (η.app (hoObj v')).symm
  refine ⟨eqToIso (congrArg hoObj (evalAt_app_diagramVertex s _).symm) ≪≫
    (hoFunctor.map ((suspensionDiagrams C).ι ≫
      SSet.evalAt C (unitSquareVertex.{u} 0 0))).toFunctor.mapIso i ≪≫
    eqToIso (congrArg hoObj (evalAt_app_diagramVertex s' _))⟩

end InfinityCat
