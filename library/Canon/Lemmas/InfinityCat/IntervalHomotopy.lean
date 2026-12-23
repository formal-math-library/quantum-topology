import Canon.Lemmas.InfinityCat.ConeExtension

/-!
# Ends and components of a homotopy

For a map `φ : Δ[1] ⊗ Z ⟶ Y`, with the interval as the first factor: its two ends and, at a
vertex of `Z`, its edge in `Y`.

## Main definitions

* `InfinityCat.atEnd`: an end of a homotopy.
* `InfinityCat.component`: the edge of a homotopy at a vertex.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- Restriction to an end of the first factor `Δ[1]`. -/
abbrev atEnd {Z Y : SSet.{u}} (ε : Fin 2) (φ : Δ[1] ⊗ Z ⟶ Y) : Z ⟶ Y :=
  lift (const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 Z) ≫ φ

/-- An end of a restricted homotopy is the restriction of that end. -/
theorem atEnd_whiskerLeft {Z Z' Y : SSet.{u}} (ε : Fin 2) (f : Z ⟶ Z') (φ : Δ[1] ⊗ Z' ⟶ Y) :
    atEnd ε (Δ[1] ◁ f ≫ φ) = f ≫ atEnd ε φ := by
  ext d z
  rfl

/-- The ends of a constant homotopy. -/
theorem atEnd_snd {Z Y : SSet.{u}} (ε : Fin 2) (φ : Z ⟶ Y) :
    atEnd ε (snd Δ[1] Z ≫ φ) = φ := by
  rw [atEnd, lift_snd_assoc, Category.id_comp]

/-- The component at a vertex of a map of two variables. -/
abbrev component {Z Y : SSet.{u}} (φ : Δ[1] ⊗ Z ⟶ Y) (z : Z _⦋0⦌) : Y _⦋1⦌ :=
  SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const z) ≫ φ)

/-- The components of a constant homotopy are degenerate. -/
theorem component_snd {Z Y : SSet.{u}} (φ : Z ⟶ Y) (z : Z _⦋0⦌) :
    component (snd Δ[1] Z ≫ φ) z = Y.σ 0 (φ.app _ z) := by
  rw [component, lift_snd_assoc, const_comp]
  exact congrArg (fun r => Y.map r (φ.app _ z)) (Subsingleton.elim _ _)

end InfinityCat
