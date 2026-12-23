import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.FactorizationHomology.AssocRL.Inert
import Canon.Lemmas.InfinityCat.NerveHomotopyLift
import Canon.Lemmas.InfinityCat.TruthValuesFibration

/-!
# Algebras over `AssocRL` in truth values

In the truth values with disjunction, an algebra over `AssocRL` consists of a truth value for every
colour such that that of `M` implies the other two.

## Main definitions and results

* `ComparisonTheorems.IntervalAlgebra.AssocRL.truthFunctor`: the algebra, with
  `ComparisonTheorems.IntervalAlgebra.AssocRL.isOperadMap_truthFunctor`.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial InfinityCat

namespace ComparisonTheorems.IntervalAlgebra.AssocRL

variable {P : Colour → Prop} (hP : ∀ c, P .M → P c)

/-- The algebra over `AssocRL` with the truth value `P c` at the colour `c`. -/
def truthFunctor : Operators.{w} ⥤ PropFam.{w} where
  obj X := PropFam.of fun i => P (X.colour i)
  map {X Y} f := ⟨Operators.Hom.map f, fun i j h hi =>
    (Operators.Hom.isMultimorphism f j i ((Operators.Hom.mem_fibre f).2 h)).1.elim
      (fun e => hP _ ((congrArg P e).mp hi)) fun e => (congrArg P e).mp hi⟩

/-- These truth values are an algebra over `AssocRL`. -/
theorem isOperadMap_truthFunctor :
    IsOperadMap assocRL.2 PropFam.proj.{w} (nerveMap (truthFunctor hP)) := by
  refine ⟨rfl, fun e ⟨h₁, h₂⟩ => ⟨h₁, ?_⟩⟩
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (congrArg (IsCoCartesianEdge PropFam.proj)
    (nerveMap_app_mk₁ (truthFunctor hP) f)).mpr (PropFam.isCoCartesianEdge_of_forall_mem _ ?_)
  intro (j : Fin Y.card) hj
  obtain ⟨h, hcol⟩ := (isInertEdgeOver_assocRL_iff f).1 ⟨h₁, h₂⟩
  obtain ⟨i, hi, -⟩ := h j
  exact ⟨i, hi, (congrArg P (hcol i j hi)).mpr hj⟩

/-- Maps from a diagram of families of truth values to one truth value give a homotopy to a constant
diagram. -/
theorem exists_homotopy_truth {J : Type w} [Category.{w} J] {F : J ⥤ PropFam.{w}} {c : Prop}
    (θ : F ⟶ (Functor.const J).obj (PropFam.of fun _ : Fin 1 => c)) :
    ∃ G : nerve J ⊗ Δ[1] ⟶ nerve PropFam.{w}, SSet.ι₀ ≫ G = nerveMapLift F ∧
      SSet.ι₁ ≫ G = PropFam.lift (fun _ => c) (fun _ => id) ≫ (underlying PropFam.proj).ι ∧
      ∀ I, ∃ X : J, SSet.yonedaEquiv (lift (SSet.const I) (𝟙 Δ[1]) ≫ G) =
        ComposableArrows.mk₁ (θ.app X) := by
  refine ⟨nerveHomotopyLift θ, ι₀_nerveHomotopyLift θ, (ι₁_nerveHomotopyLift θ).trans ?_,
    fun I => ?_⟩
  · exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
      PropFam.composableArrows_ext rfl fun _ => rfl
  · obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective I
    exact ⟨X, component_nerveHomotopyLift θ X⟩

end ComparisonTheorems.IntervalAlgebra.AssocRL
