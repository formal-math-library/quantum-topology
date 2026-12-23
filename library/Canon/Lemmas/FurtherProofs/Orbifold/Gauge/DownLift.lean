/-
Isomorphisms of bundles over orbifolds which are given over the manifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.MeasurableMap

/-!
# Isomorphisms given over the manifolds

An isomorphism of bundles over the manifolds over two orbifolds is one over the orbifolds, if it
does not depend on the point over a regular point.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.exists_isCovered_of_isLift`
-/

open Set

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}

/-- **Isomorphisms over the manifolds** which do not depend on the point over a regular point. -/
theorem MetricBundle.exists_isCovered_of_isLift {j : OpenPartialHomeomorph X X'} {x : X}
    {e : OpenPartialHomeomorph (Cover I X) (Cover I' X')} (he : OrbifoldSpace.IsLift j x e)
    {S : Set (Cover I X)} (hS : IsOpen S) (hxS : lift x ∈ S) (hSe : S ⊆ e.source)
    {W : Cover I X → V ≃ₗᵢ[ℝ] V} (hW : F.cover.IsCovered F'.cover (e.restrOpen S hS) W)
    (hWS : ∀ y ∈ S, y ∈ regular → ∀ z ∈ S, proj z = proj y → W z = W y) :
    ∃ U : X → V ≃ₗᵢ[ℝ] V, F.IsCovered F' (j.restrOpen (proj '' S) (isOpenMap_proj S hS)) U ∧
      (∀ a, ∃ y, U a = W y) ∧ ∀ y ∈ S, y ∈ regular → U (proj y) = W y := by
  classical
  have hζ (a : X) : ∃ y : Cover I X, a ∈ proj '' S → y ∈ S ∧ proj y = a ∧ (a = x → y = lift x) := by
    rcases eq_or_ne a x with rfl | hax
    · exact ⟨lift a, fun _ => ⟨hxS, proj_lift a, fun _ => rfl⟩⟩
    · by_cases ha : a ∈ proj '' S
      · obtain ⟨y, hy, rfl⟩ := ha
        exact ⟨y, fun _ => ⟨hy, rfl, fun h => absurd h hax⟩⟩
      · exact ⟨lift a, fun h => absurd h ha⟩
  choose ζ hζ using hζ
  have hr {y} (hy : y ∈ S) (hyr : y ∈ regular) : W (ζ (proj y)) = W y := by
    have h1 := hζ (proj y) ⟨y, hy, rfl⟩
    exact hWS y hy hyr _ h1.1 h1.2.1
  have h1 : F.IsCoveredLift F' (j.restrOpen (proj '' S) (isOpenMap_proj S hS)) (fun a => W (ζ a)) x
      (e.restrOpen S hS) W := by
    refine ⟨(he.restr hS hxS).congr fun y hy => ⟨⟨he.proj_mem_source hy.1, y, hy.2, rfl⟩, rfl⟩, hW,
      fun {y} hy hy' => ?_⟩
    obtain rfl | hyr := hy'
    · rw [proj_lift, (hζ x ⟨_, hxS, proj_lift x⟩).2.2 rfl]
    · exact (hr hy.2 hyr).symm
  refine ⟨fun a => W (ζ a), fun a ha => ?_, fun a => ⟨_, rfl⟩, fun y => hr⟩
  have h2 := hζ a ha.2
  obtain ⟨e₁, W₁, h3, -⟩ := h1.exists_isCoveredLift (y := ζ a) ⟨hSe h2.1, h2.1⟩
    (fun _ _ _ => rfl) (by rw [h2.2.1])
  rw [h2.2.1] at h3
  exact ⟨e₁, W₁, h3⟩

end FurtherProofs.Orbifold
