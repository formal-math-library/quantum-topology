import Canon.Lemmas.FurtherTheory.AlgebraLocus.Stack
import Canon.Lemmas.FurtherNotions.DerivedSchemes.SmoothCharts

/-!
# Two opens without gluing

Two basic opens of an affine scheme that cover it form a prestack before they are glued: the
algebras over one of the opens.  Smooth affine opens cover it, but it is not a derived stack.

## Main results

* `FurtherNotions.unglued`: the algebras in which `x` or `1 - x` is invertible.
* `FurtherNotions.exists_smooth_cover_unglued`, `FurtherNotions.not_isDerivedStack_unglued`
-/

universe u

open CategoryTheory Simplicial SSet DerivedGeometry

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k]

/-- The algebras in which `x` or `1 - x` is invertible: two opens that cover `Spec k`, not glued. -/
def unglued (x : k) : Prestack k :=
  algebraLocus (fun R => IsUnit (algebraMap k R x) ∨ IsUnit (algebraMap k R (1 - x)))
    fun R S g => by
      rw [← g.hom.commutes, ← g.hom.commutes]
      exact Or.imp (fun h => h.map g.hom) fun h => h.map g.hom

/-- **The two opens are smooth affine opens and cover.** -/
theorem exists_smooth_cover_unglued [Algebra ℚ k] (x : k) :
    ∃ y : ULift.{u} Bool → (unglued x).points _⦋0⦌,
      (∀ i, (unglued x).IsAffineOpenPoint (y i) ∧
        animatedAlgebras.IsSmoothOverBase ((unglued x).proj.app _ (y i))) ∧
          ∀ v, IsField (pointRing (animatedAlgebras.piZero k) (unglued x).proj v) →
            ∃ i, Nonempty (SSet.Edge (y i) v) := by
  obtain ⟨y₁, h₁, h₁', h₁''⟩ := exists_smooth_chart (k := k) (f := x) fun R => Or.inl
  obtain ⟨y₂, h₂, h₂', h₂''⟩ := exists_smooth_chart (k := k) (f := 1 - x) fun R => Or.inr
  refine ⟨fun b => cond b.down y₁ y₂, ?_, fun v _ => ?_⟩
  · rintro ⟨_ | _⟩
    · exact ⟨h₂, h₂'⟩
    · exact ⟨h₁, h₁'⟩
  · exact ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 v.2).elim (fun h => ⟨⟨true⟩, h₁'' v h⟩)
      fun h => ⟨⟨false⟩, h₂'' v h⟩

/-- **Two opens without gluing are no derived stack**, if neither is everything. -/
theorem not_isDerivedStack_unglued {x : k} (hx : ¬ IsUnit x) (hx' : ¬ IsUnit (1 - x)) :
    ¬ IsDerivedStack (unglued x).obj := fun h => by
  have h0 (y : k) : algebraMap k (k ⧸ Ideal.span {y}) y = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self y)
  have key {y : k} (hy : ¬ IsUnit y) :
      ¬ IsUnit (algebraMap k (k ⧸ Ideal.span {y}) y) := fun hu => by
    rw [h0, isUnit_zero_iff] at hu
    exact hy (Ideal.span_singleton_eq_top.1 (Ideal.Quotient.subsingleton_iff.1
      (subsingleton_of_zero_eq_one hu)))
  have h₀ : IsUnit (algebraMap k (k ⧸ Ideal.span {x}) (1 - x)) := by simp
  have h₁ : IsUnit (algebraMap k (k ⧸ Ideal.span {1 - x}) x) := by
    rw [← sub_eq_zero.1 ((map_sub _ _ _).symm.trans (h0 (1 - x))), map_one]
    exact isUnit_one
  let B : Fin 2 → CommAlgCat.{u} k := ![CommAlgCat.of k (k ⧸ Ideal.span {x}),
    CommAlgCat.of k (k ⧸ Ideal.span {1 - x})]
  rcases FurtherTheory.AlgebraLocus.property_pi_of_preservesFiniteProductsOfPoints h.2.1 B
    (Fin.forall_fin_two.2 ⟨Or.inr h₀, Or.inl h₁⟩) with h | h
  · exact key hx (h.map (Pi.evalRingHom (fun i => B i) 0))
  · exact key hx' (h.map (Pi.evalRingHom (fun i => B i) 1))

end FurtherNotions

end
