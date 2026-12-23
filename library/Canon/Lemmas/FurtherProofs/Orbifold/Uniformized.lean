/-
Sets of the manifold over an orbifold on which finitely many moves act.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Space

/-!
# Uniformised sets

Each point of the manifold over an orbifold has a neighbourhood which finitely many moves map to
itself, so that the orbifold is there the quotient by these moves.

## Main definition

* `FurtherProofs.Orbifold.OrbifoldSpace.IsUniformized`: such sets, with their moves.

## Main result

* `FurtherProofs.Orbifold.OrbifoldSpace.exists_isUniformized_subset`: small neighbourhoods.
-/

open scoped Manifold ContDiff Topology
open Set

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

namespace OrbifoldSpace

instance secondCountableTopology_cover : SecondCountableTopology (Cover I X) :=
  have := I.secondCountableTopology
  ChartedSpace.secondCountable_of_sigmaCompact H (Cover I X)

theorem secondCountableTopology_quotient (I : ModelWithCorners ℝ E H) (X : Type*)
    [TopologicalSpace X] [OrbifoldSpace I X] : SecondCountableTopology X :=
  (IsOpenMap.isQuotientMap isOpenMap_proj continuous_proj fun x : X =>
    ⟨(lift x : Cover I X), proj_lift x⟩).secondCountableTopology isOpenMap_proj

/-- The moves `s` map the open set `W` to itself and give all of its points over the same point. -/
structure IsUniformized (W : Set (Cover I X)) (s : Finset (Move I X)) : Prop where
  isOpen : IsOpen W
  subset_source {m : Move I X} : m ∈ s → W ⊆ (move m).source
  mapsTo {m : Move I X} : m ∈ s → MapsTo (move m) W W
  surjOn {u : Cover I X} : u ∈ W → SurjOn (fun m => move m u) s (W ∩ proj ⁻¹' {proj u})
  injOn {u : Cover I X} : u ∈ W → u ∈ regular → InjOn (fun m => move m u) s

theorem exists_isUniformized (y : Cover I X) : ∃ W s, y ∈ W ∧ IsUniformized W s := by
  obtain ⟨W, hW, hy, s, h1, h2, h3⟩ := exists_orbit y
  exact ⟨W, s, hy, hW, fun hm => (h1 _ hm).1, fun hm => (h1 _ hm).2, fun hu => h2 _ hu,
    fun hu hu' => h3 _ ⟨hu, hu'⟩⟩

/-- **Small uniformised neighbourhoods** whose moves keep the point. -/
theorem exists_isUniformized_centred {y : Cover I X} {O : Set (Cover I X)} (hO : O ∈ 𝓝 y) :
    ∃ W s, y ∈ W ∧ W ⊆ O ∧ IsUniformized W s ∧ ∀ m ∈ s, move m y = y := by
  classical
  obtain ⟨W, a, hy, h⟩ := exists_isUniformized y
  -- the moves which keep the point, and neighbourhoods of the point and of its other images
  obtain ⟨N, N', hN, hN', hyN, haN', hd⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x := y)) ((a.filter fun m => move m y ≠ y).finite_toSet.image
      fun m => move m y).isCompact (disjoint_singleton_left.2 fun ⟨m, hm, hmy⟩ =>
        (Finset.mem_filter.1 hm).2 hmy)
  have hNO : N ∩ interior O ∈ 𝓝 y :=
    Filter.inter_mem (hN.mem_nhds (hyN rfl)) (interior_mem_nhds.2 hO)
  have hc {m : Move I X} (hm : m ∈ a) : ContinuousAt (move m) y :=
    (move m).continuousAt (h.subset_source hm hy)
  have h1 : ∀ᶠ u in 𝓝 y, ∀ m ∈ a, if move m y = y then move m u ∈ N ∩ interior O
      else move m u ∈ N' := by
    refine (Filter.eventually_all_finset a).2 fun m hm => ?_
    split_ifs with hmy
    · exact (hc hm).eventually (by rwa [hmy])
    · exact (hc hm).eventually (hN'.mem_nhds (haN' ⟨m, Finset.mem_filter.2 ⟨hm, hmy⟩, rfl⟩))
  have h2 : ∀ᶠ u in 𝓝 y, ∀ m ∈ a, move m y = y → ∀ m' ∈ a, if move m' y = y
      then move m' (move m u) ∈ N ∩ interior O else move m' (move m u) ∈ N' := by
    refine (Filter.eventually_all_finset a).2 fun m hm => Filter.eventually_imp_distrib_left.2
      fun hmy => (hc hm).eventually (by rwa [hmy])
  obtain ⟨P, hP, hPo, hyP⟩ := eventually_nhds_iff.1 (h1.and (h2.and (h.isOpen.mem_nhds hy)))
  have hgood {w : Cover I X} (hw : w ∈ W ∩ (N ∩ interior O) ∩ proj ⁻¹' (proj '' P)) :
      ∀ m ∈ a, if move m y = y then move m w ∈ N ∩ interior O else move m w ∈ N' := by
    obtain ⟨⟨hwW, hwN⟩, u, hu, huw⟩ := hw
    obtain ⟨m, hm, rfl⟩ := h.surjOn (hP u hu).2.2 ⟨hwW, huw.symm⟩
    refine (hP u hu).2.1 m hm ?_
    by_contra hmy
    have h3 := (hP u hu).1 m hm
    rw [if_neg hmy] at h3
    exact disjoint_left.1 hd hwN.1 h3
  refine ⟨W ∩ (N ∩ interior O) ∩ proj ⁻¹' (proj '' P), a.filter fun m => move m y = y,
    ⟨⟨hy, mem_of_mem_nhds hNO⟩, y, hyP, rfl⟩, fun w hw => interior_subset hw.1.2.2,
    ⟨(h.isOpen.inter (hN.inter isOpen_interior)).inter ((isOpenMap_proj P hPo).preimage
      continuous_proj), fun hm w hw => h.subset_source (Finset.mem_filter.1 hm).1 hw.1.1,
    fun hm w hw => ?_, fun hw w' hw' => ?_, fun hw hw' => (h.injOn hw.1.1 hw').mono ?_⟩,
    fun m hm => (Finset.mem_filter.1 hm).2⟩
  · obtain ⟨hm, hmy⟩ := Finset.mem_filter.1 hm
    have h3 := hgood hw _ hm
    rw [if_pos hmy] at h3
    refine ⟨⟨h.mapsTo hm hw.1.1, h3⟩, ?_⟩
    rw [mem_preimage, proj_move _ (h.subset_source hm hw.1.1)]
    exact hw.2
  · obtain ⟨m, hm, rfl⟩ := h.surjOn hw.1.1 ⟨hw'.1.1.1, hw'.2⟩
    refine ⟨m, Finset.mem_filter.2 ⟨hm, ?_⟩, rfl⟩
    by_contra hmy
    have h3 := hgood hw m hm
    rw [if_neg hmy] at h3
    exact disjoint_left.1 hd hw'.1.1.2.1 h3
  · exact Finset.coe_subset.2 (Finset.filter_subset _ _)

/-- **Small uniformised neighbourhoods.** -/
theorem exists_isUniformized_subset {y : Cover I X} {O : Set (Cover I X)} (hO : O ∈ 𝓝 y) :
    ∃ W s, y ∈ W ∧ W ⊆ O ∧ IsUniformized W s := by
  obtain ⟨W, s, h1, h2, h3, -⟩ := exists_isUniformized_centred hO
  exact ⟨W, s, h1, h2, h3⟩

/-- The part of the set over an open set of the orbifold. -/
theorem IsUniformized.inter_preimage {W : Set (Cover I X)} {s : Finset (Move I X)}
    (h : IsUniformized W s) {U : Set X} (hU : IsOpen U) : IsUniformized (W ∩ proj ⁻¹' U) s where
  isOpen := h.isOpen.inter (hU.preimage continuous_proj)
  subset_source hm := inter_subset_left.trans (h.subset_source hm)
  mapsTo hm u hu := ⟨h.mapsTo hm hu.1, by
    rw [mem_preimage, proj_move _ (h.subset_source hm hu.1)]
    exact hu.2⟩
  surjOn hu := SurjOn.mono le_rfl (inter_subset_inter_left _ inter_subset_left) (h.surjOn hu.1)
  injOn hu hu' := h.injOn hu.1 hu'

/-- The regular fibres in the set have as many points as there are moves. -/
theorem IsUniformized.encard_eq {W : Set (Cover I X)} {s : Finset (Move I X)}
    (h : IsUniformized W s) {u : Cover I X} (hu : u ∈ W) (hu' : u ∈ regular) :
    (W ∩ proj ⁻¹' {proj u}).encard = s.card := by
  have h1 : (fun m => move m u) '' s = W ∩ proj ⁻¹' {proj u} := by
    refine subset_antisymm ?_ (h.surjOn hu)
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨h.mapsTo hm hu, proj_move m (h.subset_source hm hu)⟩
  rw [← h1, (h.injOn hu hu').encard_image, encard_coe_eq_coe_finsetCard]

/-- The regular points are those over the images of regular points. -/
theorem lift_mem_regular_iff {y : Cover I X} : lift (proj y) ∈ (regular : Set (Cover I X)) ↔
    y ∈ regular := by
  rw [← move_mem_regular_iff (base y) (lift_mem_source y), move_base]

end OrbifoldSpace

end FurtherProofs.Orbifold
