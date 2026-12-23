import Canon.Lemmas.FurtherTheory.LocallyCoCartesian.BaseChange
import Canon.Lemmas.InfinityCat.CommutativeModules.AdmissibleExistence
import Canon.Lemmas.InfinityCat.CommutativeModules.PureExtension
import Canon.Lemmas.InfinityCat.CommutativeModules.RegularEmpty

/-!
# The algebra in its modules is the trivial algebra

The algebra `A` in the modules over `A` is the unit of these modules: it sends every map of pointed
finite sets to a coCartesian edge.

See more: Lurie, *Higher algebra*, Corollary 3.2.1.9 and Theorem 4.5.2.1.

## Main results

* `InfinityCat.commutativeModulesOver.isCoCartesianEdge_regularAlgebra`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.commutativeModulesOver

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} [IsSymmetricMonoidal q]
  (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)

/-- Out of the empty set the algebra is locally coCartesian in the modules over it. -/
theorem isLocallyCoCartesianEdge_regularAlgebra (g : ComposableArrows FinPtd.{u} 1)
    (hg : IsEmpty (Fin (g.obj 0).card)) :
    IsLocallyCoCartesianEdge (proj q A) ((regularAlgebra q A).app (op ⦋1⦌) g) := by
  have := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  rw [FurtherTheory.LocallyCoCartesian.iff_of_isPullback (isPullback_proj q A),
    FurtherTheory.LocallyCoCartesian.iff_fillsHornsOverEdge]
  exact commutativeModules.fillsHornsOverEdge_of_isTransport _
    (fun _ hF => ⟨LabelledSemiInert.isRightKanExtension_isPure hF,
      LabelledSemiInert.isRightKanExtension_initialPart hF⟩)
    (fun _ => LabelledSemiInert.exists_isAdmissible) (isTransport_regularAlgebra A g hg)

/-- **The algebra is coCartesian** in the modules over it, if these form a coCartesian fibration. -/
theorem isCoCartesianEdge_regularAlgebra (h : IsCoCartesianFibration (proj q A))
    (g : NFin.{u} _⦋1⦌) : IsCoCartesianEdge (proj q A) ((regularAlgebra q A).app _ g) := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective g
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have key : ∀ g : ComposableArrows FinPtd.{u} 1, IsEmpty (Fin (g.obj 0).card) →
      IsCoCartesianEdge (proj q A) ((regularAlgebra q A).app (op ⦋1⦌) g) := fun g hg =>
    (isCoCartesianEdge_iff_isLocallyCoCartesianEdge h _).2
      (isLocallyCoCartesianEdge_regularAlgebra A g hg)
  let o : FinPtd.of.{u} 0 ⟶ a := fun i => i.elim0
  let t : NFin.{u} _⦋2⦌ := ComposableArrows.mk₂ o f
  have h₀ := IsCoCartesianEdge.second_of_triangle h.1 ((regularAlgebra q A).app _ t)
    (by
      rw [← δ_naturality_apply]
      exact key _ Fin.isEmpty')
    (by
      rw [← δ_naturality_apply]
      exact key _ Fin.isEmpty')
  rw [← δ_naturality_apply] at h₀
  exact (congrArg (fun g => IsCoCartesianEdge (proj q A) ((regularAlgebra q A).app _ g))
    (nerve.δ₀_mk₂_eq o f)).mp h₀

end InfinityCat.commutativeModulesOver
