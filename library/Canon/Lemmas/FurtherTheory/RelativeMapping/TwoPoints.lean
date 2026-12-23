import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.TwoPoints

/-!
# Values in the constant prestack with two points

A map into the constant prestack with two points has a value at each vertex, and maps that are
naturally equivalent over the algebras have the same values.

## Main results

* `FurtherTheory.RelativeMapping.value F x`: the value.
* `FurtherTheory.RelativeMapping.value_eq_of_areNaturallyEquivalentOver`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet DerivedGeometry InfinityCat

noncomputable section

namespace FurtherTheory.RelativeMapping

variable {k : Type u} [CommRing k]

/-- The value at a vertex of a map into the constant prestack with two points. -/
abbrev value {T : SSet.{u + 1}} (F : T ⟶ (twoPointPrestack k).obj.left) (x : T _⦋0⦌) : Bool :=
  (nerveEquiv ((F ≫ snd (animatedAlgebras k)
    (nerve (Discrete (ULift.{u + 1} Bool)))).app _ x)).as.down

/-- A section has its point as value. -/
theorem value_sect (i : Bool) (x : (animatedAlgebras k) _⦋0⦌) :
    value (twoPointPrestack.sect k i).hom.left x = i := by
  simp only [value, twoPointPrestack.sect, ObjectProperty.homMk_hom, Over.homMk_left]
  erw [lift_snd]
  rfl

/-- Naturally equivalent maps into the two points have the same values. -/
theorem value_eq_of_areNaturallyEquivalentOver {T : SSet.{u + 1}}
    {F G : T ⟶ (twoPointPrestack k).obj.left}
    (h : AreNaturallyEquivalentOver (twoPointPrestack k).obj.hom F G) (x : T _⦋0⦌) :
    value F x = value G x := by
  obtain ⟨-, H, h₀, h₁, -, -⟩ := h
  let N := snd (animatedAlgebras k) (nerve (Discrete (ULift.{u + 1} Bool)))
  let P : (T ⊗ (Δ[1] : SSet.{u + 1})) _⦋1⦌ := (T.σ 0 x, yonedaEquiv (𝟙 Δ[1]))
  let E : ComposableArrows (Discrete (ULift.{u + 1} Bool)) 1 := (H ≫ N).app _ P
  have p₀ : (T ⊗ (Δ[1] : SSet.{u + 1})).δ 1 P = ι₀.app _ x := by
    refine Prod.ext (T.δ_comp_σ_succ_apply (0 : Fin 1) x) ?_
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i
    rfl
  have p₁ : (T ⊗ (Δ[1] : SSet.{u + 1})).δ 0 P = ι₁.app _ x := by
    refine Prod.ext (T.δ_comp_σ_self_apply (0 : Fin 1) x) ?_
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i
    rfl
  have e₀ : E.obj 0 = nerveEquiv ((F ≫ N).app _ x) := by
    rw [← h₀]
    refine Eq.trans ?_ (congrArg (fun y => nerveEquiv ((H ≫ N).app _ y)) p₀)
    rw [SSet.δ_naturality_apply]
    rfl
  have e₁ : E.obj 1 = nerveEquiv ((G ≫ N).app _ x) := by
    rw [← h₁]
    refine Eq.trans ?_ (congrArg (fun y => nerveEquiv ((H ≫ N).app _ y)) p₁)
    rw [SSet.δ_naturality_apply]
    rfl
  have := Discrete.eq_of_hom (E.map' 0 1)
  exact congrArg ULift.down ((congrArg Discrete.as e₀).symm.trans
    (this.trans (congrArg Discrete.as e₁)))

end FurtherTheory.RelativeMapping

end
