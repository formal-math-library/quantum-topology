import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifting singular simplices to a covering

A singular simplex `σ` of `X` lifts to a covering space `p : E → X`, and the lifts correspond to
the points of the fibre over any point of `σ`. So a covering with finite fibres has only finitely
many lifts of `σ`, and the lifts of a face of `σ` are the faces of its lifts.

## Main results

* `Published2.Covering.existsUnique_simplex_lift`: there is exactly one lift through a given point.
* `Published2.Covering.bijOn_simplex_lifts`: the lifts correspond to the points of a fibre.
* `Published2.Covering.finite_simplex_lifts`: there are finitely many lifts if the fibres are
  finite.
* `Published2.Covering.sum_simplex_lifts`: a sum over the lifts of a face of `σ` is the sum over the
  faces of the lifts of `σ`.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Published2.Covering

variable {E X : TopCat.{u}} {p : E ⟶ X}

/-- A singular simplex of the base of a covering has exactly one lift through a given point over
one of its points. -/
theorem existsUnique_simplex_lift (hp : IsCoveringMap p) {n : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj X).obj n) (a : stdSimplex ℝ (Fin (n.unop.len + 1))) (e : E)
    (he : p e = X.toSSetObjEquiv n σ a) :
    ∃! τ : (TopCat.toSSet.obj E).obj n,
      E.toSSetObjEquiv n τ a = e ∧ (TopCat.toSSet.map p).app n τ = σ := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n.unop.len + 1))) :=
    (convex_stdSimplex ℝ _).contractibleSpace ⟨_, a.2⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n.unop.len + 1))) :=
    (convex_stdSimplex ℝ _).locallyPathConnectedSpace
  obtain ⟨F, ⟨hF, hpF⟩, huniq⟩ := hp.existsUnique_continuousMap_lifts (X.toSSetObjEquiv n σ) a e he
  refine ⟨(E.toSSetObjEquiv n).symm F, ⟨by simpa using hF, ?_⟩, fun τ hτ => ?_⟩
  · apply (X.toSSetObjEquiv n).injective
    ext x
    exact congrFun hpF x
  · rw [Equiv.eq_symm_apply]
    refine huniq _ ⟨hτ.1, ?_⟩
    rw [← hτ.2]
    rfl

/-- The lifts of a singular simplex correspond to the points of the fibre over any of its points
`a`: a lift goes to its value at `a`. -/
theorem bijOn_simplex_lifts (hp : IsCoveringMap p) {n : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj X).obj n) (a : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    Set.BijOn (fun τ => E.toSSetObjEquiv n τ a) {τ | (TopCat.toSSet.map p).app n τ = σ}
      (p ⁻¹' {X.toSSetObjEquiv n σ a}) := by
  have he {τ} (hτ : (TopCat.toSSet.map p).app n τ = σ) :
      p (E.toSSetObjEquiv n τ a) = X.toSSetObjEquiv n σ a := by
    rw [← hτ]; rfl
  refine ⟨fun τ hτ => he hτ, fun τ hτ τ' hτ' h => ?_, fun e h => ?_⟩
  · exact (existsUnique_simplex_lift hp σ a _ (he hτ')).unique ⟨h, hτ⟩ ⟨rfl, hτ'⟩
  · obtain ⟨τ, ⟨h₁, h₂⟩, -⟩ := existsUnique_simplex_lift hp σ a e h
    exact ⟨τ, h₂, h₁⟩

/-- A singular simplex has only finitely many lifts to a covering with finite fibres. -/
theorem finite_simplex_lifts (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    {n : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj X).obj n) :
    {τ | (TopCat.toSSet.map p).app n τ = σ}.Finite :=
  (bijOn_simplex_lifts hp σ (stdSimplex.vertex 0)).finite_iff_finite.2 (hfin _)

/-- The lifts of a face of a singular simplex are the faces of its lifts: a sum over the former is
a sum over the latter. The face may be any simplicial operation `α`. -/
theorem sum_simplex_lifts {M : Type*} [AddCommMonoid M] (hp : IsCoveringMap p)
    (hfin : ∀ x, (p ⁻¹' {x}).Finite) {n m : SimplexCategoryᵒᵖ} (α : n ⟶ m)
    (σ : (TopCat.toSSet.obj X).obj n) (f : (TopCat.toSSet.obj E).obj m → M) :
    ∑ τ ∈ (finite_simplex_lifts hp hfin σ).toFinset, f ((TopCat.toSSet.obj E).map α τ) =
      ∑ τ ∈ (finite_simplex_lifts hp hfin ((TopCat.toSSet.obj X).map α σ)).toFinset, f τ := by
  let b : stdSimplex ℝ (Fin (m.unop.len + 1)) := stdSimplex.vertex 0
  let a : stdSimplex ℝ (Fin (n.unop.len + 1)) := stdSimplex.map α.unop.toOrderHom b
  have hσ : X.toSSetObjEquiv m ((TopCat.toSSet.obj X).map α σ) b = X.toSSetObjEquiv n σ a := rfl
  have hn := bijOn_simplex_lifts hp σ a
  have hm := hσ ▸ bijOn_simplex_lifts hp ((TopCat.toSSet.obj X).map α σ) b
  have hα : Set.MapsTo ((TopCat.toSSet.obj E).map α) {τ | (TopCat.toSSet.map p).app n τ = σ}
      {τ | (TopCat.toSSet.map p).app m τ = (TopCat.toSSet.obj X).map α σ} := by
    rintro τ rfl
    rfl
  refine Finset.sum_nbij ((TopCat.toSSet.obj E).map α) ?_ ?_ ?_ fun _ _ => rfl
  · simp only [Set.Finite.mem_toFinset]
    exact fun τ hτ => hα hτ
  · rw [Set.Finite.coe_toFinset]
    exact fun τ hτ τ' hτ' h =>
      hn.injOn hτ hτ' (congrArg (fun τ => E.toSSetObjEquiv m τ b) h)
  · rw [Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
    intro τ hτ
    obtain ⟨τ', hτ', h⟩ := hn.surjOn (hm.mapsTo hτ)
    exact ⟨τ', hτ', hm.injOn (hα hτ') hτ h⟩

end Published2.Covering
