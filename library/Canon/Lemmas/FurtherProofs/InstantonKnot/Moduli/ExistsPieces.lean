/-
Parametrised pieces from injective charts.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Pieces

/-!
# Parametrised pieces from injective charts

Countably many continuous injective charts of subsets of a Hausdorff space cover the union of these
subsets once, after their domains have been cut down to measurable parts.

## Main results

* `FurtherProofs.InstantonKnot.exists_isPieces`
-/

open MeasureTheory Set Topology

namespace FurtherProofs.InstantonKnot

/-- **Countably many injective charts cover their union once** by measurable parts. -/
theorem exists_isPieces {k : ℕ} {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {V : ℕ → Set (EuclideanSpace ℝ (Fin k))} {φ : ℕ → EuclideanSpace ℝ (Fin k) → Z}
    (hV : ∀ n, IsOpen (V n)) (hφ : ∀ n, ContinuousOn (φ n) (V n)) (hi : ∀ n, InjOn (φ n) (V n)) :
    ∃ K, IsPieces (⋃ n, φ n '' V n) V K φ := by
  classical
  borelize Z
  refine ⟨fun n => V n ∩ φ n ⁻¹' (⋃ m < n, φ m '' V m)ᶜ, hV, fun n => inter_subset_left,
    fun n => ?_, hi, fun n s hs => mem_iUnion.2 ⟨n, s, hs, rfl⟩, fun x hx => ?_⟩
  · have h1 : MeasurableSet (⋃ m < n, φ m '' V m)ᶜ :=
      .compl (.biUnion (to_countable _) fun m _ =>
        (hV m).measurableSet.image_of_continuousOn_injOn (hφ m) (hi m))
    have h2 := (hφ n).domRestrict.measurable h1
    rw [← Subtype.image_preimage_coe]
    exact (hV n).measurableSet.subtype_image h2
  have hx' : ∃ n, ∃ s ∈ V n, φ n s = x := mem_iUnion.1 hx
  obtain ⟨s, hs, hsx⟩ := Nat.find_spec hx'
  refine ⟨(_, s), ⟨⟨hs, fun h => ?_⟩, hsx⟩, ?_⟩
  · obtain ⟨m, hm, h⟩ := mem_iUnion₂.1 h
    exact Nat.find_min hx' hm (hsx ▸ h)
  · rintro ⟨m, t⟩ ⟨⟨ht, hm⟩, htx⟩
    obtain rfl : m = Nat.find hx' := le_antisymm
      (le_of_not_gt fun h => hm (mem_biUnion h ⟨s, hs, hsx.trans htx.symm⟩))
      (Nat.find_min' hx' ⟨t, ht, htx⟩)
    exact congrArg _ (hi _ ht hs (htx.trans hsx.symm))

end FurtherProofs.InstantonKnot
