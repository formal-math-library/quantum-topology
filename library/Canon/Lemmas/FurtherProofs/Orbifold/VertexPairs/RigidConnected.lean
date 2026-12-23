/-
Parts of orbifolds over which flat connections are rigid are connected.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.RigidFamily
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.RigidParts

/-!
# Rigid parts are connected

Locally constant real functions are parallel sections for each connection.  So a part over which the
parallel sections of a flat connection are constant is connected.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsRigidOver.isPreconnected`
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasRigidParts.exists_mem_connectedComponentIn`: on
  four-orbifolds with a static part each component of the rest reaches an end.
-/

open scoped Manifold Quaternion Topology
open Set Filter Function

namespace FurtherProofs.Orbifold.QuaternionBundle

/-- **Rigid parts are connected** if they have a flat connection. -/
theorem IsRigidOver.isPreconnected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ}
    {T : MetricFrame I X n} {F : QuaternionBundle T} {S : Set X} (h : F.IsRigidOver S)
    {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsFlatOver S A) : IsPreconnected S := by
  classical
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv hS huv => ?_
  have h1 (x : X) (hx : x ∈ S) : ∃ c : ℝ, u.indicator (1 : X → ℍ[ℝ]) =ᶠ[𝓝 x] fun _ => c := by
    by_cases hxu : x ∈ u
    · exact ⟨1, by filter_upwards [hu.mem_nhds hxu] with y hy using by simp [hy]⟩
    · refine ⟨0, ?_⟩
      filter_upwards [h.isOpen.mem_nhds hx, hv.mem_nhds ((hS hx).resolve_left hxu)] with y hy hy'
      have h2 : y ∉ u := fun h2 => huv.le ⟨hy, h2, hy'⟩
      simp [h2]
  obtain ⟨r, hr⟩ := h.exists_eq_const (f := u.indicator 1) hA fun x hx => by
    obtain ⟨c, hc⟩ := h1 x hx
    have h2 : u.indicator (1 : X → ℍ[ℝ]) =ᶠ[𝓝 x] c • fun _ => (1 : ℍ[ℝ]) := hc.mono fun y hy => by
      rw [hy, Pi.smul_apply, ← Quaternion.coe_one, Quaternion.smul_coe, mul_one]
    refine ⟨(isSmooth_one.const_smul c |>.isSmoothAt x).congr_of_eventuallyEq h2, ?_⟩
    have h3 : F.covForm A (fun _ => 1) x = 0 := PiLp.ext fun i => by
      rw [covForm_apply, deriv_one, Ring.lie_def, mul_one, one_mul, sub_self, add_zero]
      rfl
    rw [covForm_congr rfl h2, covForm_smul A isSmooth_one, Pi.smul_apply, h3, smul_zero]
  by_cases h2 : (S ∩ u).Nonempty
  · obtain ⟨x, hx, hxu⟩ := h2
    refine .inl fun y hy => ?_
    by_contra h3
    have h4 := (hr x hx).trans (hr y hy).symm
    simp [hxu, h3] at h4
  · exact .inr fun y hy => (hS hy).resolve_left fun h3 => h2 ⟨y, hy, h3⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {Y : SliceDatum J}
  {j : OpenPartialHomeomorph (ℝ × Y.Slice) M} {K : Set Y.Slice} {k : κ} {μ : Type*}
  {Z : μ → Set M}

/-- **The rest reaches an end** if it has flat connections and each component of the four-orbifold
does. -/
theorem Ends.HasRigidParts.exists_mem_connectedComponentIn (h : W.HasRigidParts j K k Z)
    (hK : univ ×ˢ K ⊆ j.source) (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hA : ∀ m, F.IsFlatOver (Z m) A) {x : M}
    (hx : x ∉ j '' (univ ×ˢ K)) :
    ∃ y ∈ connectedComponentIn (j '' (univ ×ˢ K))ᶜ x, 0 < W.time y := by
  obtain ⟨m, hm⟩ := mem_iUnion.1 (h.iUnion_eq.superset hx)
  have h1 : Z m ⊆ connectedComponentIn (j '' (univ ×ˢ K))ᶜ x :=
    ((h.isRigidOver m).isPreconnected (hA m)).subset_connectedComponentIn hm
      ((subset_iUnion Z m).trans h.iUnion_eq.subset)
  suffices h2 : ∃ y ∈ Z m, 0 < W.time y from h2.imp fun y hy => ⟨h1 hy.1, hy.2⟩
  by_cases h2 : (Z m ∩ j.target).Nonempty
  · obtain ⟨Q, -, hQ, h3⟩ := h.exists_isRigidOver m
    obtain ⟨z, hz⟩ := h2
    obtain ⟨P, -, -, -, y, -, hy⟩ := h3 z hz
    obtain ⟨h4, p, hp, rfl⟩ := hQ hy
    exact ⟨_, h4, (zero_lt_one.trans hp).trans_eq (W.isEndSystem.apply_map k p
      (((W.endAt k).mem_source_map p).2 (zero_lt_one.trans hp))).symm⟩
  · refine hW _ ⟨?_, (h.isRigidOver m).isOpen⟩ ⟨x, hm⟩
    have h3 : (Z m)ᶜ = j.target ∪ ⋃ m' ∈ {m' | m' ≠ m}, Z m' := by
      refine Subset.antisymm (fun y hy => ?_) (union_subset (fun y hy hy' => h2 ⟨y, hy', hy⟩)
        (iUnion₂_subset fun m' hm' y hy hy' => (h.pairwise_disjoint hm').le_bot ⟨hy, hy'⟩))
      by_cases h4 : y ∈ j '' (univ ×ˢ K)
      · exact .inl (image_subset_iff.2 (fun p hp => j.map_source (hK hp)) h4)
      · obtain ⟨m', hm'⟩ := mem_iUnion.1 (h.iUnion_eq.superset h4)
        exact .inr (mem_iUnion₂.2 ⟨m', fun h5 => hy (h5 ▸ hm'), hm'⟩)
    exact isOpen_compl_iff.1 (h3 ▸ j.open_target.union
      (isOpen_biUnion fun m' _ => (h.isRigidOver m').isOpen))

end FurtherProofs.Orbifold.QuaternionBundle
