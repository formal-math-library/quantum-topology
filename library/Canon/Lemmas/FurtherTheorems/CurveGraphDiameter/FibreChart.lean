/-
Homeomorphisms between the images of two open maps with the same fibres.
-/
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Charts from maps with the same fibres

Two open maps that identify the same points of an open set differ there by a homeomorphism of the
images.  So the image of a disc under a map that identifies opposite points is a disc, with the
square of the coordinate as coordinate.

## Main results

* `FurtherTheorems.CurveGraphDiameter.exists_openPartialHomeomorph_of_fibres`
-/

open Function Set

namespace FurtherTheorems.CurveGraphDiameter

/-- Let `f` and `s` be continuous open maps that identify the same points of an open set `V`.
Then `f a ↦ s a` is a homeomorphism from the image of `V` under `f` to that under `s`. -/
theorem exists_openPartialHomeomorph_of_fibres {A X Y : Type*} [TopologicalSpace A]
    [TopologicalSpace X] [TopologicalSpace Y] [Nonempty A] {f : A → X} {s : A → Y}
    (hf : Continuous f) (hfo : IsOpenMap f) (hs : Continuous s) (hso : IsOpenMap s) {V : Set A}
    (hV : IsOpen V) (h : ∀ a ∈ V, ∀ b ∈ V, f a = f b ↔ s a = s b) :
    ∃ k : OpenPartialHomeomorph X Y, k.source = f '' V ∧ k.target = s '' V ∧
      ∀ a ∈ V, k (f a) = s a := by
  have hfs : ∀ a ∈ V, s (invFunOn f V (f a)) = s a := fun a ha =>
    (h _ (invFunOn_mem ⟨a, ha, rfl⟩) a ha).1 (invFunOn_eq ⟨a, ha, rfl⟩)
  have hsf : ∀ a ∈ V, f (invFunOn s V (s a)) = f a := fun a ha =>
    (h _ (invFunOn_mem ⟨a, ha, rfl⟩) a ha).2 (invFunOn_eq ⟨a, ha, rfl⟩)
  refine ⟨{
    toFun := s ∘ invFunOn f V
    invFun := f ∘ invFunOn s V
    source := f '' V
    target := s '' V
    map_source' := fun _ hx => ⟨_, invFunOn_mem hx, rfl⟩
    map_target' := fun _ hy => ⟨_, invFunOn_mem hy, rfl⟩
    left_inv' := ?_
    right_inv' := ?_
    open_source := hfo V hV
    open_target := hso V hV
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_ }, rfl, rfl, hfs⟩
  · rintro _ ⟨a, ha, rfl⟩
    show f (invFunOn s V (s (invFunOn f V (f a)))) = f a
    rw [hfs a ha, hsf a ha]
  · rintro _ ⟨a, ha, rfl⟩
    show s (invFunOn f V (f (invFunOn s V (s a)))) = s a
    rw [hsf a ha, hfs a ha]
  · refine (continuousOn_open_iff (hfo V hV)).2 fun O hO => ?_
    convert hfo _ (hV.inter (hO.preimage hs)) using 1
    ext x
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hx⟩
      exact ⟨a, ⟨ha, by rw [mem_preimage, ← hfs a ha]; exact hx⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hx⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, by rw [mem_preimage, comp_apply, hfs a ha]; exact hx⟩
  · refine (continuousOn_open_iff (hso V hV)).2 fun O hO => ?_
    convert hso _ (hV.inter (hO.preimage hf)) using 1
    ext x
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hx⟩
      exact ⟨a, ⟨ha, by rw [mem_preimage, ← hsf a ha]; exact hx⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hx⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, by rw [mem_preimage, comp_apply, hsf a ha]; exact hx⟩

end FurtherTheorems.CurveGraphDiameter
