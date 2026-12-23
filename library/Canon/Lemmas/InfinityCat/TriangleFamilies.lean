import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Lemmas.Supplements.AlgebrasUnder.SquareSides

/-!
# Two sides of a triangle that start at the same corner

A family of triangles in the source of a coCartesian fibration has two sides that start at its first
corner.  If the third side is coCartesian, then these two are equivalent relative to the corner.

## Main results

* `InfinityCat.areEquivalentRel_of_triangle`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- The two sides of a family of triangles that start at its first corner are equivalent relative to
it, if the third side is coCartesian. -/
theorem areEquivalentRel_of_triangle {Z Y T : SSet.{u}} {q : Y ⟶ T} (hq : IsCoCartesianFibration q)
    {b : Z ⟶ T} {P : Z ⊗ Δ[2] ⟶ Y} (hP : P ≫ q = fst _ _ ≫ b)
    (hc : ∀ z : Z _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ Z ◁ stdSimplex.δ 0 ≫ P))) :
    AreEquivalentRel q (Subcomplex.range ι₀) (Z ◁ stdSimplex.δ 2 ≫ P)
      (Z ◁ stdSimplex.δ 1 ≫ P) := by
  let m : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] :=
    mapOfPair ⟨fun x => if x.2 = 0 then x.1.castSucc else 2, by decide⟩
  have h₀ (d) (s : (Δ[1] : SSet.{u}).obj d) :
      m.app d (s, (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ _).app d s) =
        (stdSimplex.δ 2).app d s :=
    SSet.stdSimplex.ext _ _ fun j =>
      (by decide : ∀ i : Fin 2, i.castSucc = (2 : Fin 3).succAbove i) _
  have h₁ (d) (s : (Δ[1] : SSet.{u}).obj d) :
      m.app d ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ _).app d s, s) =
        (stdSimplex.δ 1).app d s :=
    SSet.stdSimplex.ext _ _ fun j => (by decide : ∀ i : Fin 2,
      (if i = 0 then (0 : Fin 2).castSucc else 2 : Fin 3) = (1 : Fin 3).succAbove i) _
  have h₂ (d) (s : (Δ[1] : SSet.{u}).obj d) :
      m.app d ((SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ _).app d s, s) =
        (stdSimplex.δ 0).app d s :=
    SSet.stdSimplex.ext _ _ fun j => (by decide : ∀ i : Fin 2,
      (if i = 0 then (1 : Fin 2).castSucc else 2 : Fin 3) = (0 : Fin 3).succAbove i) _
  let R : (Z ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y := (α_ _ _ _).hom ≫ Z ◁ m ≫ P
  have e₀ : ι₀ ≫ R = Z ◁ stdSimplex.δ 2 ≫ P := by
    ext d ⟨z, s⟩
    exact congrArg (fun x => P.app d (z, x)) (h₀ d s)
  have e₁ : ι₀ ▷ Δ[1] ≫ R = Z ◁ stdSimplex.δ 1 ≫ P := by
    ext d ⟨z, s⟩
    exact congrArg (fun x => P.app d (z, x)) (h₁ d s)
  rw [← e₀, ← e₁]
  refine areEquivalentRel_of_square hq (b := b)
    (b' := lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 2)) ≫ P) ?_ ?_ fun z => ?_
  · simp only [R, Category.assoc, hP]
    rfl
  · rfl
  · refine (congrArg (fun g => IsCoCartesianEdge q (SSet.yonedaEquiv g)) ?_).mpr (hc z)
    ext d s
    exact congrArg (fun x => P.app d ((SSet.const z : (Δ[1] : SSet.{u}) ⟶ _).app d s, x)) (h₂ d s)

end InfinityCat
