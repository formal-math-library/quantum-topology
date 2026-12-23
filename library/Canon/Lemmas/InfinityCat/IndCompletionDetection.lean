import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.InfinityCat.FinalFibreFilling
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.IndPreservation.StronglyFinalCriterion

/-!
# The values of an Ind-completion detect final objects

If `f : C ⟶ D` exhibits an Ind-completion, an object `u` of `D` is strongly final as soon as the
spaces of morphisms to it from the values of `f` are contractible, since this passes to filtered
colimits and the values generate. In a stable category this says that the values of `f` and
their shifts detect zero objects, so they are generators of the homotopy category: if `C` has
a final object and finite colimits that `f` preserves, as for the coherent objects, it is enough
that morphisms from the values to `u` be unique in the homotopy category.

## Main results

* `InfinityCat.IsIndCompletion.isStronglyFinal_of_values`: the detection.
* `InfinityCat.IsIndCompletion.isStronglyFinal_of_subsingleton_hom`: detection in homotopy categories.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- If spheres of morphisms to `u` fill over the values of a functor exhibiting an
Ind-completion, then `u` is strongly final. -/
theorem IsIndCompletion.isStronglyFinal_of_values {C D : SSet.{u}} {f : C ⟶ D}
    (hf : IsIndCompletion.{w} f) {u : D _⦋0⦌}
    (h : ∀ (a : C _⦋0⦌) (m : ℕ)
      (s : (∂Δ[m] : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm u)),
      s ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const (f.app _ a) →
        ∃ F : Δ[m] ⟶ altSliceOver (SSet.yonedaEquiv.symm u), ∂Δ[m].ι ≫ F = s ∧
          F ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const (f.app _ a)) :
    IsStronglyFinal u := by
  obtain ⟨_, _, -, -, -, hgen⟩ := hf
  let P : Set (D _⦋0⦌) := {x | ∀ (m : ℕ)
    (s : (∂Δ[m] : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm u)),
    s ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const x →
      ∃ F : Δ[m] ⟶ altSliceOver (SSet.yonedaEquiv.symm u), ∂Δ[m].ι ≫ F = s ∧
        F ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const x}
  refine isStronglyFinal_of_forall_filler (hgen (· ∈ P) h fun K _ p c _ hc hk => ?_)
  exact exists_filler_of_isColimitCocone P (fun _ hg => hg) (isColimitCocone_of_sset hc)
    fun v => by rw [ι₀_coconeCylinder]; exact hk v

/-- If `C` has a final object `z` and colimits of boundaries that `f` preserves, there is an
edge `f z ⟶ u` and in the homotopy category the morphisms from each value of `f` to `u` are
unique, then `u` is strongly final. -/
theorem IsIndCompletion.isStronglyFinal_of_subsingleton_hom {C D : SSet.{u}} {f : C ⟶ D}
    (hf : IsIndCompletion.{w} f)
    (hC : ∀ n : ℕ, HasColimitsOfShape (∂Δ[n + 1] : SSet.{u}) C)
    (hF : ∀ n : ℕ, PreservesColimitsOfShape (∂Δ[n + 1] : SSet.{u}) f)
    {z : C _⦋0⦌} (hz : IsStronglyFinal z) {u : D _⦋0⦌} (ε : Edge (f.app _ z) u)
    (h : ∀ a : C _⦋0⦌, Subsingleton (SSet.hoObj (f.app _ a) ⟶ SSet.hoObj u)) :
    IsStronglyFinal u := by
  have : Quasicategory C := hf.fst
  have : Quasicategory D := hf.snd.fst
  exact hf.isStronglyFinal_of_values fun a m s hs =>
    exists_filler_of_homMk f hC hF hz ε (fun x δ => ⟨(hz.nonempty_edge x).some,
      (h x).elim _ _⟩) a s hs

end InfinityCat
