/-
Sets which are open and closed in the strata of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Lift
import Canon.Lemmas.FurtherProofs.Orbifold.Product
import Canon.Lemmas.FurtherProofs.Orbifold.Uniformized

/-!
# Sets which are open and closed in the strata

Near each of its points, the points of an orbifold with the same local group form a manifold, a
stratum.  Many properties of points are constant on the components of the strata.  If each of these
components has an end, then such a property holds everywhere as soon as it holds far out.

## Main definition

* `FurtherProofs.Orbifold.IsClopenOnStrata I U`: the set `U` is open and closed in each stratum.

## Main results

* `FurtherProofs.Orbifold.isClopenOnStrata`: sets which are open and closed.
* `FurtherProofs.Orbifold.IsClopenOnStrata.mem_iff`: the lines in a cylinder lie in strata.
* `FurtherProofs.Orbifold.IsClopenOnStrata.preimage`: open parts of an orbifold.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {U : Set X}

/-- Of the points near `x` which all moves keep that keep `x`, the set `U` contains all or none. -/
abbrev IsClopenOnStratumAt (I : ModelWithCorners ℝ E H) [OrbifoldSpace I X] (U : Set X) (x : X) :
    Prop :=
  ∃ (W : Set (Cover I X)) (s : Finset (Move I X)), lift x ∈ W ∧ IsUniformized W s ∧
    (∀ m ∈ s, move m (lift x) = lift x) ∧
      ∀ u ∈ W, (∀ m ∈ s, move m u = u) → (proj u ∈ U ↔ x ∈ U)

/-- The set `U` is open and closed in each stratum. -/
def IsClopenOnStrata (I : ModelWithCorners ℝ E H) [OrbifoldSpace I X] (U : Set X) : Prop :=
  ∀ x : X, IsClopenOnStratumAt I U x

/-- A set which contains all points near `x` or none. -/
theorem isClopenOnStratumAt {x : X} (h : ∀ᶠ y in 𝓝 x, (y ∈ U ↔ x ∈ U)) :
    IsClopenOnStratumAt I U x := by
  have hc := (continuous_proj (I := I) (X := X)).continuousAt (x := lift x)
  rw [ContinuousAt, proj_lift] at hc
  obtain ⟨W, s, h1, h2, h3, h4⟩ := exists_isUniformized_centred (hc.eventually h)
  exact ⟨W, s, h1, h3, h4, fun u hu _ => h2 hu⟩

/-- Sets which agree near `x`. -/
theorem IsClopenOnStratumAt.congr {U' : Set X} {x : X} (hU : IsClopenOnStratumAt I U x)
    (h : ∀ᶠ y in 𝓝 x, (y ∈ U ↔ y ∈ U')) : IsClopenOnStratumAt I U' x := by
  obtain ⟨W, s, h1, h2, h3, h4⟩ := hU
  obtain ⟨Q, hQ, hQo, hxQ⟩ := eventually_nhds_iff.1 h
  refine ⟨W ∩ proj ⁻¹' Q, s, ⟨h1, by rwa [mem_preimage, proj_lift]⟩, h2.inter_preimage hQo, h3,
    fun u hu hm => ?_⟩
  rw [← hQ _ hu.2, ← hQ _ hxQ, h4 u hu.1 hm]

/-- **Sets which are open and closed.** -/
theorem isClopenOnStrata (hU : IsClopen U) : IsClopenOnStrata I U := fun x => by
  refine isClopenOnStratumAt ?_
  by_cases hx : x ∈ U
  · exact (hU.isOpen.eventually_mem hx).mono fun y hy => iff_of_true hy hx
  · exact (hU.compl.isOpen.eventually_mem hx).mono fun y hy => iff_of_false hy hx

/-- Segments in a cylinder lie in strata. -/
theorem mem_iff_of_isClopenOnStratumAt {U : Set (ℝ × X)} {S : Set ℝ} (hS : IsPreconnected S) {x : X}
    (hU : ∀ t ∈ S, IsClopenOnStratumAt (𝓘(ℝ, ℝ).prod I) U (t, x)) {s t : ℝ} (hs : s ∈ S)
    (ht : t ∈ S) : (s, x) ∈ U ↔ (t, x) ∈ U := by
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have h1 (t : S) : ∀ᶠ t' : S in 𝓝 t, ((t'.1, x) ∈ U ↔ (t.1, x) ∈ U) := by
    obtain ⟨W, s, h1, h2, h3, h4⟩ := hU t t.2
    have h5 : Tendsto (fun t' : S => ((t'.1, lift x) : ℝ × Cover I X)) (𝓝 t) (𝓝 (t.1, lift x)) :=
      (continuous_subtype_val.prodMk continuous_const).continuousAt
    filter_upwards [h5 (h2.isOpen.mem_nhds h1)] with t' ht'
    have h6 : (t'.1, proj (lift x : Cover I X)) ∈ U ↔ (t.1, x) ∈ U :=
      h4 (t'.1, lift x) ht' fun m hm => Prod.ext rfl (congrArg Prod.snd (h3 m hm) :)
    rwa [proj_lift] at h6
  have h : IsClopen {t : S | (t.1, x) ∈ U} := by
    refine ⟨isClosed_iff_frequently.2 fun t ht => ?_, isOpen_iff_eventually.2 fun t ht => ?_⟩
    · obtain ⟨t', h2, h3⟩ := (ht.and_eventually (h1 t)).exists
      exact h3.1 h2
    · exact (h1 t).mono fun t' h2 => h2.2 ht
  rcases isClopen_iff.1 h with h | h
  · exact iff_of_false (fun h1 => (h.le h1 : (⟨s, hs⟩ : S) ∈ (∅ : Set S)))
      fun h1 => (h.le h1 : (⟨t, ht⟩ : S) ∈ (∅ : Set S))
  · exact iff_of_true (h.ge (mem_univ (⟨s, hs⟩ : S))) (h.ge (mem_univ (⟨t, ht⟩ : S)))

section

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {j : OpenPartialHomeomorph X' X}

/-- Open parts of an orbifold have its strata. -/
theorem IsClopenOnStratumAt.preimage {x : X'} {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)}
    (hU : IsClopenOnStratumAt I U (j x)) (he : IsLift j x e) :
    IsClopenOnStratumAt I' (j ⁻¹' U) x := by
  obtain ⟨W, s, h1, h2, h3, h4⟩ := hU
  obtain ⟨W', s', h5, h6, h7, h8⟩ := exists_isUniformized_centred (inter_mem
    (e.open_source.mem_nhds he.lift_mem_source) (he.tendsto_lift (h2.isOpen.mem_nhds h1)))
  -- the moves `s` keep the points near `lift x` in `W'`
  have h9 : ∀ᶠ u in 𝓝 (lift x), ∀ m ∈ s, move m (e u) ∈ e.target ∧ e.symm (move m (e u)) ∈ W' := by
    refine (eventually_all_finset s).2 fun m hm => ?_
    have hm' : Tendsto (fun u => move m (e u)) (𝓝 (lift x)) (𝓝 (lift (j x))) := by
      have := ((move m).continuousAt (h2.subset_source hm h1)).tendsto
      rw [h3 m hm] at this
      exact this.comp he.tendsto_lift
    have ht : lift (j x) ∈ e.target := he.symm.lift_mem_source
    have hW : e.symm (lift (j x)) ∈ W' := by rwa [← he.apply_lift, e.left_inv he.lift_mem_source]
    exact hm' (inter_mem (e.open_target.mem_nhds ht)
      ((e.symm.continuousAt ht).preimage_mem_nhds (h7.isOpen.mem_nhds hW)))
  obtain ⟨Q, hQ, hQo, hxQ⟩ := eventually_nhds_iff.1 (h9.and (h7.isOpen.mem_nhds h5))
  refine ⟨W' ∩ proj ⁻¹' (proj '' Q), s', ⟨h5, lift x, hxQ, rfl⟩,
    h7.inter_preimage (isOpenMap_proj Q hQo), h8, ?_⟩
  rintro u ⟨hu, q, hq, hqu⟩ hs
  have hfix {v : Cover I' X'} (hv : v ∈ W') (hvu : proj v = proj u) : v = u := by
    obtain ⟨m, hm, rfl⟩ := h7.surjOn hu ⟨hv, hvu⟩
    exact hs m hm
  obtain rfl := hfix (hQ q hq).2 hqu
  have h10 := h4 (e q) (h6 hu).2 fun m hm => by
    obtain ⟨h11, h12⟩ := (hQ q hq).1 m hm
    have h13 := he.proj_apply (h6 h12).1
    rw [e.right_inv h11, proj_move _ (h2.subset_source hm (h6 hu).2), he.proj_apply (h6 hu).1]
      at h13
    have h14 := hfix h12 (j.injOn (he.proj_mem_source (h6 hu).1) (he.proj_mem_source (h6 h12).1)
      h13).symm
    exact (e.right_inv h11).symm.trans (congrArg e h14)
  rwa [he.proj_apply (h6 hu).1] at h10

end

namespace IsClopenOnStrata

theorem compl (hU : IsClopenOnStrata I U) : IsClopenOnStrata I Uᶜ := fun x => by
  obtain ⟨W, s, h1, h2, h3, h4⟩ := hU x
  exact ⟨W, s, h1, h2, h3, fun u hu hm => not_congr (h4 u hu hm)⟩

/-- **The lines in a cylinder** lie in strata. -/
theorem mem_iff {U : Set (ℝ × X)} (hU : IsClopenOnStrata (𝓘(ℝ, ℝ).prod I) U) (x : X) (s t : ℝ) :
    (s, x) ∈ U ↔ (t, x) ∈ U :=
  mem_iff_of_isClopenOnStratumAt isPreconnected_univ (fun t _ => hU (t, x)) trivial trivial

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {j : OpenPartialHomeomorph X' X}

/-- **Open parts of an orbifold.** -/
theorem preimage (hU : IsClopenOnStrata I U) (hj : ∀ x, ∃ e, IsLift (I := I) (I' := I') j x e) :
    IsClopenOnStrata I' (j ⁻¹' U) := fun x => by
  obtain ⟨e, he⟩ := hj x
  exact (hU (j x)).preimage he

end IsClopenOnStrata

end FurtherProofs.Orbifold
