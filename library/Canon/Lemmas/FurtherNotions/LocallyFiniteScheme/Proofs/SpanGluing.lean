import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.Binary

/-!
# Finitary points along functions that generate the unit ideal

The functions whose inversion makes a point of a derived stack finitary form an ideal, so it is
enough to invert generators of the unit ideal one at a time.

## Main results

* `FurtherNotions.LocallyFiniteScheme.isFinitaryAt_of_span`
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace FurtherNotions.LocallyFiniteScheme

open DerivedGeometry DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A point of a derived stack is finitary when its pushforwards inverting one of two functions with
invertible sum are. -/
theorem isFinitaryAt_of_isUnit_add (hT : InfinityCat.IsEquivalence (toAnimated k)) {Y : Prestack k}
    (hY : IsDerivedStack Y.obj) {n : ℕ} {y : Y.points _⦋0⦌}
    {f g : pointRing (animatedAlgebras.piZero k) Y.proj y} (hfg : IsUnit (f + g))
    (hf : ∀ {y' : Y.points _⦋0⦌} (d : SSet.Edge y y'),
      IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj d).hom f) → IsFinitaryAt n Y.proj y')
    (hg : ∀ {y' : Y.points _⦋0⦌} (d : SSet.Edge y y'),
      IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj d).hom g) → IsFinitaryAt n Y.proj y') :
    IsFinitaryAt n Y.proj y := by
  obtain ⟨w, hw⟩ := hfg
  have hw' : 1 - f * ↑w⁻¹ = g * ↑w⁻¹ := by
    rw [sub_eq_iff_eq_add', ← add_mul, ← hw, Units.mul_inv]
  refine isFinitaryAt_of_binary hT hY (f * ↑w⁻¹) (fun e he => hf e ?_) fun e he => hg e ?_
  · rw [map_mul] at he
    exact isUnit_of_mul_isUnit_left he
  · rw [hw', map_mul] at he
    exact isUnit_of_mul_isUnit_left he

/-- **Gluing along functions that generate the unit ideal.** A point of a derived stack is finitary
when its pushforwards inverting one of them are. -/
theorem isFinitaryAt_of_span (hT : InfinityCat.IsEquivalence (toAnimated k)) {Y : Prestack k}
    (hY : IsDerivedStack Y.obj) {n : ℕ} {y : Y.points _⦋0⦌}
    {F : Set (pointRing (animatedAlgebras.piZero k) Y.proj y)} (hF : F.Nonempty)
    (hF' : Ideal.span F = ⊤)
    (h : ∀ f ∈ F, ∀ {y' : Y.points _⦋0⦌} (d : SSet.Edge y y'),
      IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj d).hom f) → IsFinitaryAt n Y.proj y') :
    IsFinitaryAt n Y.proj y := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have key : ∀ f ∈ Ideal.span F, ∀ (y' : Y.points _⦋0⦌) (d : SSet.Edge y y'),
      IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj d).hom f) →
        IsFinitaryAt n Y.proj y' := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf => exact fun y' d => h f hf d
    | zero =>
      intro y' d hd
      obtain ⟨f, hf⟩ := hF
      rw [map_zero, isUnit_zero_iff] at hd
      have := subsingleton_of_zero_eq_one hd
      exact h f hf d (isUnit_of_subsingleton _)
    | add f g _ _ hf hg =>
      intro y' d hd
      rw [map_add] at hd
      refine isFinitaryAt_of_isUnit_add hT hY hd (fun {y''} e he => ?_) fun {y''} e he => ?_
      · obtain ⟨c, hc⟩ := exists_comp_edge (animatedAlgebras.piZero k) Y.proj d e
        exact hf y'' c (by rw [hc]; exact he)
      · obtain ⟨c, hc⟩ := exists_comp_edge (animatedAlgebras.piZero k) Y.proj d e
        exact hg y'' c (by rw [hc]; exact he)
    | smul a f _ hf =>
      intro y' d hd
      rw [smul_eq_mul, map_mul] at hd
      exact hf y' d (isUnit_of_mul_isUnit_right hd)
  exact key 1 (hF' ▸ trivial) y (SSet.Edge.id y) (by rw [map_one]; exact isUnit_one)

end FurtherNotions.LocallyFiniteScheme
