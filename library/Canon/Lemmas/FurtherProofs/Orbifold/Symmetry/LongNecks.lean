/-
Automorphisms which do not depend on the time on long necks.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Pasted
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SlicePath
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JoinedBundle

/-!
# Automorphisms on long necks

An orbifold is joined from two parts, and an automorphism of a bundle over it does not depend on the
time on the ends of the parts which are joined.  Then it is the same on the halves of a long neck
which lies along the parts.

## Main results

* `FurtherProofs.Orbifold.IsJoin.apply_left_eq`, `FurtherProofs.Orbifold.IsJoin.apply_right_eq`:
  the two halves.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.Orbifold.IsJoin

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L] {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R]
  {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {a : OpenPartialHomeomorph L M}
  {a' : OpenPartialHomeomorph R M} {c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Slice) M}
  (h : IsJoin F W' W'' a a' c) {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → PropertyP.FormSpace}
  (hU : F.IsBundleMap F (.refl M) U (fun _ => 1) b)

include h hU in
/-- The limit of automorphisms which do not depend on the time on one side of a neck. -/
private theorem apply_neck_eq {k : η} {y : (K k).Slice} (hy : lift y ∈ (regular : Set (Cover J _)))
    {τ : ℝ → ℝ} (hτ : Tendsto τ atTop (𝓝 0)) {v : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hv : ∀ᶠ t in atTop, U (c k (τ t, y)) = v) : U (c k (0, y)) = v := by
  have hp := h.mem_source_neck k y
  have hc := (h.agreesAlong_neck k).isCovered
  refine LinearIsometryEquiv.ext fun q => Eq.symm ((LinearIsometryEquiv.symm_apply_eq _).1 ?_)
  -- a section which does not depend on the time
  obtain ⟨φ, hφ, h1⟩ := (K k).bundle.exists_read_eventuallyEq hy
    ((K k).frame.cover.mem_source_index _)
    ((K k).bundle.cover.turn ((K k).frame.cover.index (lift y)) (lift y) (v q))
  have h2 : φ y = v q := by
    have h3 := ((K k).bundle.cover.turn _ _).injective h1.self_of_nhds
    rwa [Function.comp_apply, proj_lift] at h3
  let f : M → ℍ[ℝ] := fun z => φ ((c k).symm z).2
  have h3 : f ∘ c k =ᶠ[𝓝 (0, y)] fun p => φ p.2 := by
    filter_upwards [(c k).open_source.mem_nhds hp] with p hp
      using congrArg (fun p => φ p.2) ((c k).left_inv hp)
  have h4 : (K k).bundle.toMetricBundle.cylinder.IsSmoothAt (fun p => φ p.2) (0, y) :=
    hφ.comp_snd.isSmoothAt _
  have hf : F.IsSmoothAt f (c k (0, y)) :=
    (hc.isSmoothAt_comp_iff hp).1 (h4.congr_of_eventuallyEq h3)
  have h5 : F.IsSmoothAt (fun z => (U z).symm (f z)) (c k (0, y)) :=
    hU.isSmoothAt_comp (x := c k (0, y)) trivial hf
  have h6 := MetricBundle.hasDerivAt_cylinder ((hc.isSmoothAt_comp_iff hp).2 h5).isDiffAt
  have h7 : f (c k (0, y)) = v q := h3.self_of_nhds.trans h2
  rw [← h7]
  refine tendsto_nhds_unique (h6.continuousAt.tendsto.comp hτ)
    ((tendsto_const_nhds (x := q)).congr' ?_)
  filter_upwards [hv, (hτ.prodMk_nhds (tendsto_const_nhds (x := y))).eventually h3] with t ht ht'
  show q = (U (c k (τ t, y))).symm ((f ∘ c k) (τ t, y))
  rw [ht, ht', h2, LinearIsometryEquiv.symm_apply_apply]

variable (hl : ∀ k (y : (K k).Slice), ∃ v, ∀ t > 0, U (a ((W'.endAt (.inl k)).map (t, y))) = v)
  (hr : ∀ k (y : (K k).Slice), ∃ v, ∀ t > 0, U (a' ((W''.endAt (.inl k)).map (-t, y))) = v)
include h hU hl hr

/-- On the joined ends of both parts the automorphisms are those in the middle of the neck. -/
private theorem apply_map_eq {k : η} {y : (K k).Slice} (hy : lift y ∈ (regular : Set (Cover J _)))
    {t : ℝ} (ht : 0 < t) : U (a ((W'.endAt (.inl k)).map (t, y))) = U (c k (0, y)) ∧
      U (a' ((W''.endAt (.inl k)).map (-t, y))) = U (c k (0, y)) := by
  have h0 : Tendsto (fun t : ℝ => (1 + t)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_left _ _ tendsto_id).inv_tendsto_atTop
  constructor
  · obtain ⟨v, hv⟩ := hl k y
    obtain ⟨r, h1⟩ := h.exists_neck_left k
    refine (hv t ht).trans (apply_neck_eq h hU hy (neg_zero (G := ℝ) ▸ h0.neg) ?_).symm
    filter_upwards [eventually_gt_atTop r, eventually_gt_atTop 0] with t h2 h3
    rw [h1 t h2, hv t h3]
  · obtain ⟨v, hv⟩ := hr k y
    obtain ⟨r, h1⟩ := h.exists_neck_right k
    refine (hv t ht).trans (apply_neck_eq h hU hy h0 ?_).symm
    filter_upwards [eventually_gt_atTop r, eventually_gt_atTop 0] with t h2 h3
    rw [h1 t h2, hv t h3]

/-- Along a neck the automorphisms do not change. -/
private theorem apply_neckMap {k : η} {y : (K k).Slice} (hy : lift y ∈ (regular : Set (Cover J _)))
    {u : ℝ} (hu : |u| < 1) : U (neckMap W' W'' a a' (fun k => c k) k (u, y)) = U (c k (0, y)) := by
  obtain ⟨hu1, hu2⟩ := abs_lt.1 hu
  rcases lt_trichotomy u 0 with h0 | rfl | h0
  · have h1 := (one_lt_inv₀ (neg_pos.2 h0)).2 (by linarith)
    rw [inv_neg] at h1
    rw [neckMap_of_neg h0]
    exact (apply_map_eq h hU hl hr hy (by linarith)).1
  · rw [neckMap_zero]
  · have h1 := (one_lt_inv₀ h0).2 hu2
    rw [neckMap_of_pos h0, ← neg_sub]
    exact (apply_map_eq h hU hl hr hy (by linarith)).2

variable {T₁ : MetricFrame I M 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {X : LongNeck T' s T'' s' T₁ r}
  (hX : X.LiesAlong W' W'' a a' fun k => c k)
include hX

/-- **The first half of a long neck** lies where the automorphisms are those of the first part. -/
theorem apply_left_eq {x : L} (hx : x ∈ X.left.source)
    (hx' : lift x ∈ (regular : Set (Cover I₁ L))) : U (X.left x) = U (a x) := by
  by_cases hxe : x ∈ ⋃ k, (W'.endAt (.inl k)).map.target
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hxe
    obtain ⟨⟨t, y⟩, hp, rfl⟩ := (W'.endAt (.inl k)).map.image_source_eq_target.superset hk
    have ht : 0 < t := (((W'.endAt (.inl k)).mem_source_map _).1 hp).trans_eq (one_mul t)
    have hy := (((W'.endAt (.inl k)).isIdentification.toIsIdentification.isPositive
      ).lift_mem_regular_iff hp).1 hx'
    obtain ⟨u, hu, h1⟩ := hX.exists_left_eq ht hx
    rw [h1]
    exact (apply_neckMap h hU hl hr hy.2 hu).trans (apply_map_eq h hU hl hr hy.2 ht).1.symm
  · rw [hX.left_eq fun k hk => (hxe (mem_iUnion.2 ⟨k, hk⟩)).elim]

/-- **The second half of a long neck** lies where the automorphisms are those of the second part. -/
theorem apply_right_eq {x : R} (hx : x ∈ X.right.source)
    (hx' : lift x ∈ (regular : Set (Cover I₂ R))) : U (X.right x) = U (a' x) := by
  by_cases hxe : x ∈ ⋃ k, (W''.endAt (.inl k)).map.target
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hxe
    obtain ⟨⟨t, y⟩, hp, rfl⟩ := (W''.endAt (.inl k)).map.image_source_eq_target.superset hk
    have ht : 0 < -t := (((W''.endAt (.inl k)).mem_source_map _).1 hp).trans_eq (neg_one_mul t)
    have hy := (((W''.endAt (.inl k)).isIdentification.toIsIdentification.isPositive
      ).lift_mem_regular_iff hp).1 hx'
    obtain ⟨t, rfl⟩ : ∃ s, -s = t := ⟨-t, neg_neg t⟩
    rw [neg_neg] at ht
    obtain ⟨u, hu, h1⟩ := hX.exists_right_eq ht hx
    rw [h1]
    exact (apply_neckMap h hU hl hr hy.2 hu).trans (apply_map_eq h hU hl hr hy.2 ht).2.symm
  · rw [hX.right_eq fun k hk => (hxe (mem_iUnion.2 ⟨k, hk⟩)).elim]

end FurtherProofs.Orbifold.IsJoin
