/-
Measurable sections of the projection to an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Space

/-!
# Measurable sections of the projection to an orbifold

Over a compact set the points of the manifold over an orbifold can be chosen in a compact set, in a
measurable way.  So functions on the orbifold are compared with functions on the manifold.

## Main result

* `FurtherProofs.Orbifold.OrbifoldSpace.exists_measurable_section`
-/

open Set Manifold

namespace FurtherProofs.Orbifold.OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X]

/-- A measurable section with values in an open set over the image of this set. -/
private theorem exists_section_mem {O : Set (Cover I X)} (hO : IsOpen O) :
    ∃ s : X → Cover I X, Measurable s ∧ (∀ x, proj (s x) = x) ∧ ∀ x ∈ proj '' O, s x ∈ O := by
  classical
  obtain hX | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty X
  · exact ⟨fun x => hX.elim x, measurable_of_empty _, fun x => hX.elim x, fun x => hX.elim x⟩
  have : Nonempty (Move I X) := ⟨base (lift x₀)⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Move I X)
  let D (n : ℕ) : Set (Cover I X) := (move (e n)).source ∩ move (e n) ⁻¹' O
  have hD (n : ℕ) : MeasurableSet (D n) := ((move (e n)).isOpen_inter_preimage hO).measurableSet
  have hm (n : ℕ) : Measurable ((D n).piecewise (move (e n)) id) :=
    ((move (e n)).continuousOn.mono inter_subset_left).measurable_piecewise continuousOn_id (hD n)
  have hl : Measurable (lift : X → Cover I X) := measurable_lift
  have hex (x : X) : ∃ n, lift x ∈ D n ∨ x ∉ proj '' O := by
    by_cases hx : x ∈ proj '' O
    · obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨n, hn⟩ := he (base y)
      refine ⟨n, .inl ⟨?_, ?_⟩⟩
      · rw [hn]
        exact lift_mem_source y
      · rwa [mem_preimage, hn, move_base]
    · exact ⟨0, .inr hx⟩
  let f (n : ℕ) (x : X) : Cover I X := (D n).piecewise (move (e n)) id (lift x)
  have hf (n : ℕ) (x : X) (h : lift x ∈ D n) : f n x = move (e n) (lift x) :=
    piecewise_eq_of_mem _ _ _ h
  have hp (n : ℕ) (x : X) : proj (f n x) = x := by
    by_cases h : lift x ∈ D n
    · rw [hf n x h, proj_move _ h.1, proj_lift]
    · exact (congrArg proj (piecewise_eq_of_notMem (D n) (move (e n)) id h)).trans (proj_lift x)
  refine ⟨fun x => f (Nat.find (hex x)) x, Measurable.find
    (p := fun n x => lift x ∈ D n ∨ x ∉ proj '' O) (fun n => (hm n).comp hl)
    (fun n => ((hD n).preimage hl).union (isOpenMap_proj O hO).measurableSet.compl) hex,
    fun x => hp _ x, fun x hx => ?_⟩
  have h := (Nat.find_spec (hex x)).resolve_right (not_not.2 hx)
  exact (congrArg (· ∈ O) (hf _ x h)).mpr h.2

/-- **A measurable section** of the projection which carries a given compact set to a compact
set. -/
theorem exists_measurable_section {K : Set X} (hK : IsCompact K) :
    ∃ s : X → Cover I X, Measurable s ∧ (∀ x, proj (s x) = x) ∧
      ∃ L, IsCompact L ∧ MapsTo s K L := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := Cover I X)
  choose C hC hCx using fun x : X => exists_compact_mem_nhds (lift x : Cover I X)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x => proj '' interior (C x))
    (fun x => isOpenMap_proj _ isOpen_interior) fun x _ => mem_iUnion.2
      ⟨x, lift x, mem_interior_iff_mem_nhds.2 (hCx x), proj_lift x⟩
  obtain ⟨s, hs, hs', h⟩ := exists_section_mem (I := I) (X := X)
    (isOpen_biUnion fun x (_ : x ∈ t) => isOpen_interior (s := C x))
  refine ⟨s, hs, hs', ⋃ x ∈ t, C x, t.isCompact_biUnion fun x _ => hC x, fun x hx => ?_⟩
  refine iUnion₂_mono (fun x _ => interior_subset) (h x ?_)
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_iUnion₂.1 (ht hx)
  exact mem_image_of_mem _ (mem_iUnion₂.2 ⟨y, hy, hz⟩)

end FurtherProofs.Orbifold.OrbifoldSpace
