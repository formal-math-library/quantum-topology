/-
Closed three-orbifolds which consist of open slices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Timed

/-!
# Closed three-orbifolds which consist of open slices

## Main result

* `FurtherProofs.Orbifold.IsDivision.of_agreesAlong`
-/

open scoped Manifold Quaternion
open Set Function

namespace FurtherProofs.Orbifold

open SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {Y : Type} [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y]
  {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T} {ι : Type} {N : ι → 𝒮}
  {p : ∀ i, OpenPartialHomeomorph (datum (N i)).Slice Y}

/-- **A closed three-orbifold consists of slices** if they are identified with disjoint open sets
which cover it. -/
theorem IsDivision.of_agreesAlong (hp : ∀ i, (p i).source = univ)
    (hd : Pairwise (onFun Disjoint fun i => (p i).target)) (hu : ⋃ i, (p i).target = univ)
    (hF : ∀ i, (datum (N i)).bundle.AgreesAlong F.toMetricBundle (p i)) :
    IsDivision N F (fun i x => p i x) fun _ _ => .refl ℝ ℍ[ℝ] := by
  have h0 (i) (x : (datum (N i)).Slice) : x ∈ (p i).source := hp i ▸ mem_univ x
  refine ⟨fun i x => ((hF i).agreesAt (h0 i x)).isCoveredAt, fun _ _ _ _ => rfl, ?_, fun y => ?_⟩
  · rintro ⟨i, x⟩ ⟨i', x'⟩ (h1 : p i x = p i' x')
    obtain rfl : i = i' := by
      by_contra hi
      exact (hd hi).notMem_of_mem_left ((p i).map_source (h0 i x))
        (h1 ▸ (p i').map_source (h0 i' x'))
    exact Sigma.ext rfl (heq_of_eq ((p i).injOn (h0 i x) (h0 i x') h1))
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hu.ge (mem_univ y))
    exact ⟨⟨i, (p i).symm y⟩, (p i).right_inv hi⟩

end FurtherProofs.Orbifold
