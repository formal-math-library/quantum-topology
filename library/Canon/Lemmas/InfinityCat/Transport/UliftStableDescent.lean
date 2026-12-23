import Canon.Lemmas.InfinityCat.Transport.UliftStable

/-!
# Stability descends from a larger universe

A quasicategory whose lift to a larger universe is stable is stable, as zero objects and null
squares of the lift are lifted ones.

## Main results

* `InfinityCat.isZeroVertex_of_ulift`: zero objects.
* `InfinityCat.isStableCategory_of_ulift`: stability.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X : SSet.{u}}

/-- A simplicial set is contractible when its lift is. -/
theorem trivialFibrations_toUnit_of_ulift {K : SSet.{u}} {K' : SSet.{max u v}}
    (e : uliftFunctor.{v}.obj K ≅ K') (h : trivialFibrations (toUnit K')) :
    trivialFibrations (toUnit K) := by
  rw [trivialFibrations_toUnit_iff_boundary] at h ⊢
  intro n s
  obtain ⟨g, hg⟩ := (Ulift.forall_exists_extension_iff (X := K) (Ulift.boundaryArrowIso.{v} n)).1
    (fun f => by
      obtain ⟨d, hd⟩ := h n (f ≫ e.hom)
      exact ⟨d ≫ e.inv, by rw [← Category.assoc, hd, Category.assoc, e.hom_inv_id,
        Category.comp_id]⟩) s
  exact ⟨g, hg.symm⟩

/-- An object whose lift is a zero object is one. -/
theorem isZeroVertex_of_ulift {z : X _⦋0⦌}
    (hz : IsZeroVertex (uliftFunctor.{v}.obj X) (ULift.up z)) : IsZeroVertex X z := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · obtain ⟨e⟩ := Ulift.nonempty_homSpace_iso.{v} z w
    exact trivialFibrations_toUnit_of_ulift e (hz.1 ⟨w⟩)
  · obtain ⟨e⟩ := Ulift.nonempty_homSpace_iso.{v} w z
    exact trivialFibrations_toUnit_of_ulift e (hz.2 ⟨w⟩)

/-- **A quasicategory with stable lift is stable.** -/
theorem isStableCategory_of_ulift [Quasicategory X]
    (hX : IsStableCategory (uliftFunctor.{v}.obj X)) : IsStableCategory X := by
  obtain ⟨⟨v₀⟩, hv⟩ := hX.exists_zero
  have hzero : ∀ {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X},
      IsZeroVertex _ ((uliftSquare.{v} z).app _ (unitSquareVertex 0 1)) →
        IsZeroVertex X (z.app _ (unitSquareVertex 0 1)) := fun h => by
    rw [uliftSquare_app_vertex] at h
    exact isZeroVertex_of_ulift h
  refine isStableCategory_of_squares ⟨_, isZeroVertex_of_ulift hv⟩ (fun {x y} f => ?_)
    (fun {x'' x} g => ?_) fun z hz => ?_
  · obtain ⟨x', y'', g', f', g'', h, τ₁, τ₂, hy, hpb'⟩ := hX.exists_fiber
      (x := ULift.up x) (y := ULift.up y)
      (Edge.mk (ULift.up f.edge) (congrArg ULift.up f.src_eq) (congrArg ULift.up f.tgt_eq))
    obtain ⟨w', h₁, h₂⟩ := exists_square_map τ₁ τ₂
    obtain ⟨-, hw, -⟩ := NerveSquare.isPushoutSquare_congr
      (τ₁ := (unitSquareTriangle 0 1).map w') (τ₂ := (unitSquareTriangle 1 0).map w') h₁ h₂
    obtain ⟨w, rfl⟩ := exists_uliftSquare_eq w'
    refine ⟨w, ULift.up_injective ?_, hzero (hw.symm ▸ hy),
      (isPullbackSquare_ulift_iff w).1 ((NerveSquare.isPullbackSquare_congr
        (τ₁ := (unitSquareTriangle 0 1).map (uliftSquare.{v} w))
        (τ₂ := (unitSquareTriangle 1 0).map (uliftSquare.{v} w)) h₁ h₂).2 hpb')⟩
    rw [← uliftSquare_app_edge]
    refine Eq.trans ?_ (τ₂.d₀)
    rw [← h₂]
    exact ((unitSquareTriangle 1 0).map (uliftSquare.{v} w)).d₀.symm
  · obtain ⟨w', hg, hw, hpo'⟩ := exists_nullPushout hX (x'' := ULift.up x'') (x := ULift.up x)
      (Edge.mk (ULift.up g.edge) (congrArg ULift.up g.src_eq) (congrArg ULift.up g.tgt_eq))
    obtain ⟨w, rfl⟩ := exists_uliftSquare_eq w'
    refine ⟨w, ULift.up_injective ?_, hzero hw, (isPushoutSquare_ulift_iff w).1 hpo'⟩
    rw [← uliftSquare_app_edge]
    exact hg
  · rw [← isPullbackSquare_ulift_iff.{v}, ← isPushoutSquare_ulift_iff.{v}]
    exact isPullbackSquare_iff_isPushoutSquare_of_stable hX _

end InfinityCat
