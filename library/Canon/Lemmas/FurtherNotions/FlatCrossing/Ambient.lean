/-
Isotopies of a manifold given in tubes.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Position.Implant
import Canon.Lemmas.FurtherNotions.FlatCrossing.Beside
import Canon.Lemmas.FurtherNotions.FlatCrossing.Tubes

/-!
# Isotopies in tubes

Supported families of the model of finitely many tubes make one isotopy of the manifold.

## Main results

* `FurtherNotions.FlatCrossing.exists_ambient`: its last stage, and the framed links it moves.
-/

open Set Function Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.FlatCrossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}
  {O : Set (ℂ × ℝ)} {e : ι → ℂ × ℝ → M}

/-- The points of the tubes are interior points. -/
theorem IsTubes.isInteriorPoint (he : IsTubes I O e) (i : ι) {q : ℂ × ℝ} (hq : q ∈ O) :
    I.IsInteriorPoint (e i q) := by
  have h := he.isLocalDiffeomorphAt i q hq
  exact (h.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
    (h.mfderivToContinuousLinearEquiv (by simp)).surjective BoundarylessManifold.isInteriorPoint

/-- Every tube is embedded. -/
theorem IsTubes.injOn (he : IsTubes I O e) (i : ι) : InjOn (e i) O :=
  fun _ hq _ hq' h => (he.eq_of_eq i i _ hq _ hq' h).2

/-- **Isotopies in tubes.**  Families of the model supported in the tubes make a diffeomorphism of
the manifold, which moves framed links by isotopies in a compact part of the tubes. -/
theorem exists_ambient [T2Space M] [Finite ι] (hO : IsOpen O) (he : IsTubes I O e)
    {Θ : ι → ℝ → ℂ × ℝ → ℂ × ℝ} (hΘ : ∀ i, Manifold.IsSupportedFamily O (Θ i)) :
    ∃ (C : Set (ℂ × ℝ)) (G : M ≃ₘ^∞⟮I, I⟯ M), IsCompact C ∧ C ⊆ O ∧
      (∀ i, ∀ q ∈ O, G (e i q) = e i (Θ i 1 q)) ∧
      ∀ L L' : FramedLink I M, (L' : Set M) = G '' (L : Set M) → MovesIn (⋃ i, e i '' C) L L' := by
  choose θ hθ hoff hon using fun i => (hΘ i).exists_isFixingIsotopy hO (he.isLocalDiffeomorphAt i)
    (he.injOn i) fun q hq => he.isInteriorPoint i hq
  choose C hC hCO hid using fun i => (hΘ i).2.2.2
  obtain ⟨ψ, h1, h2, h3⟩ := Lasagna.exists_isFixingIsotopy_combine (fun i => e i '' O)
    (fun i j hij => disjoint_left.2 fun y hy hy' => by
      obtain ⟨q, hq, rfl⟩ := hy
      obtain ⟨q', hq', h⟩ := hy'
      exact hij (he.eq_of_eq j i q' hq' q hq h).1.symm) θ hθ hoff
  have hψ : ∀ i t, ∀ q ∈ O, ψ t (e i q) = e i (Θ i t q) := fun i t q hq => by
    rw [h3 i t _ (mem_image_of_mem _ hq), hon i t q hq]
  refine ⟨⋃ i, C i, ψ 1, isCompact_iUnion hC, iUnion_subset hCO, fun i => hψ i 1,
    fun L L' hL' => movesIn_of_isFixingIsotopy h1 (fun t x hx => ?_) hL'⟩
  by_cases hxO : ∃ i, x ∈ e i '' O
  · obtain ⟨i, q, hq, rfl⟩ := hxO
    rw [hψ i t q hq, hid i t q fun h => hx
      (mem_iUnion.2 ⟨i, mem_image_of_mem _ (mem_iUnion.2 ⟨i, h⟩)⟩)]
  · exact h2 t x fun i hi => hxO ⟨i, hi⟩

end FurtherNotions.FlatCrossing
