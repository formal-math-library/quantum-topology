/-
A cobordism datum with a singular surface that is a complex curve.
-/
import Canon.Lemmas.TopologicalTheories.Excision.FourTorusCobordism
import Canon.Lemmas.GaugeAnalysis.ExcisionSingularTorus.Field
import Canon.Lemmas.StatementNotions.ConicalBifold

/-!
# The four-torus with a singular surface as a cobordism

The four-torus singular along a complex two-torus, with its cone metric, is a cobordism without
ends.

## Main results

* `GaugeAnalysis.Excision.SingularTorus.nonempty_singularCobordism`: the datum, with its surface.
-/

noncomputable section

namespace GaugeAnalysis.Excision.SingularTorus

open scoped Manifold ContDiff Matrix Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel InstantonWeb.EmptyModel
open FarTopology.Excision
open FarTopology.Excision.FourTorus (emptyData emptyTerm noEnd noEnd_image)

attribute [local instance] FarTopology.Excision.FourTorus.isEmpty_emptyLink

/-- The bifold is in normal coordinates along the two-torus. -/
theorem isConical_singularAtlas : ∀ p ∈ singularTorus, singularAtlas.IsConicalAt p := by
  rintro _ ⟨y, hy, rfl⟩
  exact StatementNotions.ConicalBifold.isConicalAt_of_square hy
    (_root_.Manifold.FlatTorus.isLocalDiffeomorph_proj ∞ y) (i := .inr y) rfl
    ⟨by simp, by simp, by simp [hy.1, hy.2]⟩ fun _ _ => rfl

/-- An end without points. -/
def singularEnd (T : Set ℝ) (hT : ∃ r, T = Iio r ∨ T = Ioi r) :
    CylindricalEnd singularMetric baseMetric noEnd T where
  index := nofun
  index_injective i := i.elim
  isHalfLine := hT
  injOn q := (no_point q.2).elim
  axes_index := nofun
  domain_index := nofun
  chart_index := nofun
  gram_index := nofun

/-- **The four-torus with a singular two-torus is a cobordism datum, and the surface is not
empty.** -/
theorem nonempty_singularCobordism :
    Nonempty (CobordismData (emptyData (⊥ : AddSubgroup (signClasses NoPoints)))
      (emptyData (⊥ : AddSubgroup (signClasses NoPoints))) noEnd noEnd singularTorus ∅
      (⊥ : AddSubgroup (signClasses Torus))) ∧ singularTorus.Nonempty :=
  ⟨⟨{ atlas := singularAtlas
      isConical := isConical_singularAtlas
      isOriented := isOriented_singularAtlas
      isConvex := convex_placeDomain
      metric := singularMetric
      leftEnd := singularEnd _ ⟨_, .inl rfl⟩
      rightEnd := singularEnd _ ⟨_, .inr rfl⟩
      isEndPair := FourTorus.torusCobordism.isEndPair
      isSurface := ⟨isClosed_empty, fun _ hm => hm.1.elim, fun _ hm => hm.1.elim⟩
      meetsInCurves := FourTorus.torusCobordism.meetsInCurves
      classes_left := FourTorus.torusCobordism.classes_left
      surjective_left := FourTorus.torusCobordism.surjective_left
      classes_right := FourTorus.torusCobordism.classes_right
      surjective_right := FourTorus.torusCobordism.surjective_right
      leftTerm := emptyTerm
      rightTerm := emptyTerm
      isInvariant_left := FourTorus.torusCobordism.isInvariant_left
      isInvariant_right := FourTorus.torusCobordism.isInvariant_right
      complexField := singularField
      hasField_left := fun i => i.elim
      hasField_right := fun i => i.elim }⟩, ⟨_, 0, ⟨rfl, rfl⟩, rfl⟩⟩

end GaugeAnalysis.Excision.SingularTorus

end
