/-
The two official forms of the classical theory of a cocycle with values in the circle.
-/
import Canon.AlgebraicTopology.TQFT.FiniteGauge.ClassicalTheory
import Canon.Lemmas.Checks.FiniteGauge.ClassifyingBoundary

/-!
# The classical theory of a cocycle with values in the circle

The official line `DijkgraafWitten.classicalLine` is for cocycles with values in `ℂˣ`, the metrized
line `FiniteGauge.metrizedLine` for cocycles with values in the circle.  For a cocycle with values
in the circle they have the same elements, and the official map of lines of a bundle over a bordism
is the action `Checks.GaugeTheory.boundaryAction`.

## Main definitions

* `Published2.Links.FiniteGauge.toMetrizedLine`: the identification of the two lines.

## Main results

* `Published2.Links.FiniteGauge.toMetrizedLine_classicalAmplitude`: the maps of a bordism are the
  same.
-/

universe v

open AlgebraicTopology BordismB FiniteGauge FiniteGauge.PrincipalBundleB DijkgraafWitten
open Checks.GaugeTheory (boundaryAction boundaryAction_apply)

noncomputable section

namespace Published2.Links.FiniteGauge

variable {Γ : Type v} [Group Γ] {B : Type} [TopologicalSpace B] {d : ℕ} {E : PrincipalBundleB Γ B}
  [ContractibleSpace E.TotalSpace] {α : singularCochain B (Additive Circle) (d + 1)}
  {Y Y₀ Y₁ : ClosedOrientedManifold d}

/-- A cocycle with values in the circle is one with values in `ℂˣ`. -/
theorem coboundary_toUnits (hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0) :
    singularCoboundary ℤ B (Additive ℂˣ) (d + 1) (mapCoeff Circle.toUnits α) = 0 := by
  rw [singularCoboundary_mapCoeff, hα]
  exact funext fun _ => map_zero Circle.toUnits.toAdditive

/-- The value of a pulled back cocycle in `ℂˣ` is its value in the circle. -/
theorem val_chainValue {X : Type} [TopologicalSpace X] (g : C(X, B)) (z : singularChain X (d + 1)) :
    Units.val (chainValue (singularCochainMap ℤ (Additive ℂˣ) (d + 1) g
        (mapCoeff Circle.toUnits α)) z) =
      (chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) g α) z : ℂ) :=
  congrArg Units.val
    (chainValue_mapCoeff Circle.toUnits (singularCochainMap ℤ (Additive Circle) (d + 1) g α) z)

variable (hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0)

/-- The two official lines of a cocycle with values in the circle have the same elements. -/
theorem classicalLine_eq_classifyingLine (Q : PrincipalBundleB Γ Y.carrier) :
    classicalLine E (mapCoeff Circle.toUnits α) (coboundary_toUnits hα) Q =
      classifyingLine E α Q := by
  have h₀ : Module.finrank ℂ (classifyingLine E α Q) = 1 :=
    metrizedLine.finrank_eq_one (E := E) (α := α) (hα := hα) (Q := Q)
  have h₁ := classicalLine.finrank_eq_one (E := E) (hα := coboundary_toUnits hα) (Q := Q)
  have := Module.finite_of_finrank_pos (h₁.symm ▸ one_pos)
  exact (Submodule.eq_of_le_of_finrank_eq (fun l hl f f' h y y' c => by
    rw [val_chainValue]
    exact hl.2 f f' h y y' c) (h₀.trans h₁.symm)).symm

/-- The official line of a cocycle with values in `ℂˣ` is the metrized line, if the values lie in
the circle. -/
def toMetrizedLine (Q : PrincipalBundleB Γ Y.carrier) :
    classicalLine E (mapCoeff Circle.toUnits α) (coboundary_toUnits hα) Q ≃ₗ[ℂ]
      metrizedLine E α hα Q :=
  LinearEquiv.ofEq _ _ (classicalLine_eq_classifyingLine hα Q)

/-- The identification of the two lines changes no value. -/
@[simp]
theorem toMetrizedLine_apply {Q : PrincipalBundleB Γ Y.carrier}
    (l : classicalLine E (mapCoeff Circle.toUnits α) (coboundary_toUnits hα) Q)
    (f : ClassifyingMap E Q) (y : FundamentalCycle Y) : toMetrizedLine hα Q l f y = l.1 f y :=
  rfl

/-- **The map of lines of a bundle over a bordism**, in the official classical theory, is the action
on the metrized lines, for a cocycle with values in the circle. -/
theorem toMetrizedLine_classicalAmplitude (W : BordismB Y₀ Y₁) (P : PrincipalBundleB Γ W.carrier)
    (l : classicalLine E (mapCoeff Circle.toUnits α) (coboundary_toUnits hα)
      (P.pullback W.inEnd)) :
    toMetrizedLine hα _ (classicalAmplitude E _ (coboundary_toUnits hα) W P l) =
      boundaryAction E α hα W P (toMetrizedLine hα _ l) := by
  let f : ClassifyingMap E P := Classical.choice (ClassifyingMap.nonempty E P)
  let y₀ : FundamentalCycle Y₀ := Classical.choice (FundamentalCycle.nonempty Y₀)
  let y₁ : FundamentalCycle Y₁ := Classical.choice (FundamentalCycle.nonempty Y₁)
  let hx := W.exists_isFundamentalCycle_boundary_eq y₀.isFundamentalCycle y₁.isFundamentalCycle
  let x : W.FundamentalChain y₀ y₁ := ⟨⟨hx.choose, hx.choose_spec.2⟩, hx.choose_spec.1⟩
  refine (metrizedLine.evalEquiv (f.restrict W.outEnd) y₁).injective ?_
  refine Eq.trans ?_ (boundaryAction_apply f x (toMetrizedLine hα _ l)).symm
  refine ((classicalLine.evalEquiv (α := mapCoeff Circle.toUnits α)
    (hα := coboundary_toUnits hα) (f.restrict W.outEnd) y₁).apply_symm_apply _).trans ?_
  exact congrArg (· * l.1 (f.restrict W.inEnd) y₀) (val_chainValue f.base x.chain)

end Published2.Links.FiniteGauge

end
