import Canon.LanglandsStatement.ExtensionCharacter.RhoIdentification
import Canon.Lemmas.ClassicalLanglands.CanonicalBundle.Line
import Canon.Lemmas.ClassicalLanglands.CanonicalBundle.LineRoot
import Canon.Lemmas.ClassicalLanglands.TorsorPullIso

/-!
# A torus bundle `ρ(ω)` on the projective line

The canonical bundle of the projective line has a square root, so there is a torus bundle `ρ(ω)` on
the projective line.

## Main results

* `LanglandsStatement.exists_rhoIdentification_projectiveLine`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra

namespace LanglandsStatement

attribute [local instance] projectiveLine.isSmoothProjectiveCurve_hom

/-- On the projective line there is a torus bundle that can be identified with `ρ(ω)`. -/
theorem exists_rhoIdentification_projectiveLine {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (P : BorelTorus k H X) :
    ∃ F : SchemeTorsor P.torusGroup (projectiveLine k),
      Nonempty (Σ θ, RhoIdentification P θ F) := by
  obtain ⟨θ, hθ, ⟨ε⟩⟩ := exists_root_canonicalBundle_line k
  exact ⟨rhoBundle P ⟨⟨θ, hθ⟩, ε⟩, ⟨_, ⟨(SchemeTorsor.MapOver.idMap _ rfl).isoPullback⟩⟩⟩

end LanglandsStatement
