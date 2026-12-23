/-
Euler classes of complex vector bundles over orbifolds.
-/
import Canon.Lemmas.GromovWitten.ChernClass.Frames.Main

/-!
# The Euler class of a complex vector bundle

The Euler class of a complex vector bundle is its top Chern class.

## Main definitions

* `IsEulerClass`: the Euler class.

## Main results

* `IsComplexOrbibundle.exists_isEulerClass`: there is one, over every Hausdorff space.
* `GromovWitten.Orbibundle.existsUnique_isEulerClass`: there is exactly one over a compact orbifold.
* `IsEulerClass.pullback`: it is natural.
-/

open GromovWitten

variable {V W B A : Type} [MulAction ℂ V] [MulAction ℂ W] [TopologicalSpace V] [TopologicalSpace W]
  [TopologicalSpace B] [TopologicalSpace A] {p : C(V, B)} {r : ℕ}

/-- The class `e` is the **Euler class** of the complex vector bundle `p : V → B` of rank `r`, over
a space or an orbifold: its top Chern class. -/
def IsEulerClass (p : C(V, B)) (r : ℕ) (e : ComplexCohomology B) : Prop :=
  ∃ c, IsChernClasses p r c ∧ e = c r

/-- Over a Hausdorff space every complex vector bundle has an Euler class. -/
theorem IsComplexOrbibundle.exists_isEulerClass [T2Space B] (hp : IsComplexOrbibundle p r) :
    ∃ e, IsEulerClass p r e :=
  hp.exists_isChernClasses.imp' (· r) fun c hc => ⟨c, hc, rfl⟩

/-- A bundle over a compact orbifold has exactly one Euler class. -/
theorem GromovWitten.Orbibundle.existsUnique_isEulerClass [CompactSpace B] [T2Space B] {D : ℕ}
    {chart : B → StableMappingClass.Moduli.OrbifoldChart D B} {w : Fin r → ℕ}
    (E : Orbibundle chart w) (hw : ∀ i, w i = 1) : ∃! e, IsEulerClass E.proj r e := by
  obtain ⟨c, hc, hu⟩ := E.existsUnique_isChernClasses hw
  exact ⟨c r, ⟨c, hc, rfl⟩, fun _ ⟨c', hc', he⟩ => he.trans (congrFun (hu c' hc') r)⟩

namespace IsEulerClass

variable {q : C(W, A)} {e : ComplexCohomology A}

/-- The Euler class has twice the rank as its degree. -/
theorem exists_eq_of (h : IsEulerClass q r e) : ∃ a, e = ComplexCohomology.of (2 * r) a := by
  obtain ⟨c, hc, rfl⟩ := h
  exact hc.2.2.2.1 r

/-- The Euler class is natural. -/
theorem pullback (h : IsEulerClass q r e) (hp : IsComplexOrbibundle p r) {F : C(V, W)} {f : C(B, A)}
    (hF : IsBundleMap p q F f) : IsEulerClass p r (ComplexCohomology.pullback f e) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨_, ComplementaryLemmas.ChernCharacter.isChernClasses_pullback hF.map_smul hF.zero_smul_eq hp
    hF.proj_eq hc, rfl⟩

end IsEulerClass
