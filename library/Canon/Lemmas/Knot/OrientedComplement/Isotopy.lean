/-
Ambient isotopy of subsets by a family of homeomorphisms and by a homeomorphism of the cylinder.
-/
import Canon.Knot.Ambient
import Canon.Lemmas.Port.Notions.Manifold.Isotopy
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval

/-!
# Two forms of ambient isotopy

`Port.AreAmbientIsotopic` asks for a level-preserving homeomorphism of `[0, 1] × X`, while
`Knot.AmbientIsotopic` asks for a family of homeomorphisms of `X` that is continuous in both
variables.  On compact Hausdorff spaces the two agree, since a continuous bijection of the
cylinder is then a homeomorphism.

## Main results

* `Knot.ambientIsotopic_iff_levelPreserving`
-/

open Set
open scoped unitInterval

namespace Knot

variable {X : Type*} [TopologicalSpace X] {A B : Set X}

/-- The levels of a level-preserving homeomorphism of the cylinder that starts at the identity are
an ambient isotopy. -/
theorem ambientIsotopic_of_levelPreserving (h : Port.AreAmbientIsotopic A B) :
    AmbientIsotopic A B := by
  obtain ⟨g, ⟨F, hF, hF₀, hF₁⟩, rfl⟩ := h
  have hlev : ∀ t x, F (t, x) = (t, (F (t, x)).2) := fun t x => Prod.ext (hF (t, x)) rfl
  have hlev' : ∀ t x, F.symm (t, x) = (t, (F.symm (t, x)).2) := fun t x =>
    Prod.ext (by simpa using (hF (F.symm (t, x))).symm) rfl
  refine ⟨fun t =>
    { toFun := fun x => (F (t, x)).2
      invFun := fun x => (F.symm (t, x)).2
      left_inv := fun x => by simp [← hlev]
      right_inv := fun x => by simp [← hlev']
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, continuous_snd.comp F.continuous, ?_, ?_⟩
  · exact Homeomorph.ext fun x => by simp [hF₀]
  · exact image_congr fun x _ => by simp [hF₁]

/-- In a compact Hausdorff space the two forms of ambient isotopy of subsets agree. -/
theorem ambientIsotopic_iff_levelPreserving [CompactSpace X] [T2Space X] :
    AmbientIsotopic A B ↔ Port.AreAmbientIsotopic A B := by
  refine ⟨?_, ambientIsotopic_of_levelPreserving⟩
  rintro ⟨φ, hφ, h₀, rfl⟩
  refine ⟨φ 1, ⟨Continuous.homeoOfEquivCompactToT2
    (f := (Equiv.refl I).prodShear fun t => (φ t).toEquiv) (continuous_fst.prodMk hφ),
    fun p => rfl, fun x => ?_, fun x => rfl⟩, rfl⟩
  change ((0 : I), φ 0 x) = (0, x)
  rw [h₀]
  rfl

end Knot
