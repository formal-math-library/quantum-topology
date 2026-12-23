/-
The two sides of a sum along a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Core
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.TubeBox
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The sides of a sum along a circle

In a sum of a cylinder and a closed four-manifold `L` along a thin tube about a circle, the points
of the cylinder up to the distance `s` from the circle in `L` are an open set.  Its complement is
compact, and it is connected if the cylinder is.

## Main definition

* `FurtherProofs.InstantonKnot.CircleSum.outside S s`.

## Main results

* `FurtherProofs.InstantonKnot.CircleSum.isOpen_outside`,
  `FurtherProofs.InstantonKnot.CircleSum.isPreconnected_outside`.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The complement of a closed set is connected if it is near its frontier. -/
theorem isPreconnected_compl_of_frontier_subset {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {C O : Set X} (hC : IsClosed C) (hO : IsOpen O) (hCO : frontier C ⊆ O)
    (h : IsPreconnected (O \ C)) : IsPreconnected Cᶜ := by
  have key (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hUV : Cᶜ ∩ (U ∩ V) = ∅)
      (hc : Cᶜ ⊆ U ∪ V) (hOU : O \ C ⊆ U) : Cᶜ ⊆ U ∨ Cᶜ ⊆ V := by
    have hd {x : X} (hx : x ∉ C) (hxU : x ∈ U) (hxV : x ∈ V) : False :=
      (hUV ▸ ⟨hx, hxU, hxV⟩ : x ∈ (∅ : Set X))
    have h1 : (Cᶜ ∩ V)ᶜ = interior C ∪ (Cᶜ ∩ U) ∪ O := by
      ext x
      constructor
      · intro hx
        by_cases hxC : x ∈ C
        · by_cases hxi : x ∈ interior C
          · exact .inl (.inl hxi)
          · exact .inr (hCO ⟨subset_closure hxC, hxi⟩)
        · exact .inl (.inr ⟨hxC, (hc hxC).resolve_right fun h => hx ⟨hxC, h⟩⟩)
      · rintro ((hx | hx) | hx) ⟨hxC, hxV⟩
        · exact hxC (interior_subset hx)
        · exact hd hxC hx.2 hxV
        · exact hd hxC (hOU ⟨hx, hxC⟩) hxV
    have h2 : IsClopen (Cᶜ ∩ V) := ⟨isOpen_compl_iff.1 (h1 ▸
      (isOpen_interior.union (hC.isOpen_compl.inter hU)).union hO), hC.isOpen_compl.inter hV⟩
    rcases isClopen_iff.1 h2 with h3 | h3
    · exact .inl fun x hx => (hc hx).resolve_right fun h => (h3 ▸ ⟨hx, h⟩ : x ∈ (∅ : Set X))
    · exact .inr fun x _ => (h3.ge (mem_univ x)).2
  refine isPreconnected_iff_subset_of_disjoint.2 fun U V hU hV hc hUV => ?_
  rcases isPreconnected_iff_subset_of_disjoint.1 h U V hU hV (fun x hx => hc hx.2)
    (subset_empty_iff.1 fun x hx => hUV ▸ ⟨hx.1.2, hx.2⟩) with h1 | h1
  · exact key U V hU hV hUV hc h1
  · exact (key V U hV hU (inter_comm U V ▸ hUV) (union_comm U V ▸ hc) h1).symm

/-- A shell about a circle is connected. -/
theorem isPreconnected_tubeDomain {r s : ℝ} (hr : 0 ≤ r) : IsPreconnected (tubeDomain r s) := by
  have h1 : tubeDomain r s = (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) => (q.1, q.2.1 • q.2.2)) ''
      (univ ×ˢ Ioo r s ×ˢ Metric.sphere 0 1) := by
    ext v
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : ‖v.2‖ ≠ 0 := (hr.trans_lt h1).ne'
      exact ⟨(v.1, ‖v.2‖, ‖v.2‖⁻¹ • v.2), ⟨mem_univ _, ⟨h1, h2⟩, by simp [norm_smul, h3]⟩,
        Prod.ext rfl (smul_inv_smul₀ h3 _)⟩
    · rintro ⟨⟨t, ρ, w⟩, ⟨-, hρ, hw⟩, rfl⟩
      have h1 : ‖ρ • w‖ = ρ := by
        rw [norm_smul, mem_sphere_zero_iff_norm.1 hw, mul_one,
          Real.norm_of_nonneg (hr.trans hρ.1.le)]
      exact ⟨hρ.1.trans_eq h1.symm, h1.trans_lt hρ.2⟩
  rw [h1]
  refine (isPreconnected_univ.prod (isPreconnected_Ioo.prod (isPreconnected_sphere ?_ _ _))).image _
    (by fun_prop)
  rw [← Module.finrank_eq_rank]
  simp

/-- Open sets in the coordinates of a flat tube are open. -/
theorem FlatTube.isOpen_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
    {ℓ c σ ρ : ℝ} (U : FlatTube T ℓ c σ ρ) (hc : c ≠ 0)
    {O : Set (ℝ × EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O) (h : O ⊆ tubeDomain σ ρ) :
    IsOpen (U.map '' O) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨v, hv, rfl⟩
  rw [← U.map_nhds hc (h hv)]
  exact Filter.image_mem_map (hO.mem_nhds hv)

theorem tubeBox_mono {Y : Type*} {τ : Circle × ℂ → Y} {a b : ℝ} (h : a ≤ b) :
    tubeBox τ a ⊆ tubeBox τ b :=
  fun _ hq => ⟨hq.1.trans h, hq.2.imp fun _ hp => ⟨hp.1.trans h, hp.2⟩⟩

namespace CircleSum

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : Type*} [TopologicalSpace L] {M : Type*} [TopologicalSpace M]

/-- The points of the cylinder which are nearer to the circle than `s`, if they lie in `L`. -/
def outside {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ : ℝ} (S : CircleSum Y L M u ℓ) (s : ℝ) :
    Set (ℝ × Y) :=
  {q | q ∈ S.outer.source ∧ S.outer q ∉ S.inner '' (u '' {v | ‖v.2‖ < s})ᶜ}

/-- The points of the cylinder between the distances `r` and `s` from the circle. -/
def shell {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ : ℝ} (S : CircleSum Y L M u ℓ) (r s : ℝ) :
    Set (ℝ × Y) :=
  {q | q ∈ S.outer.source ∧ S.outer q ∈ S.inner '' (u '' tubeDomain r s)}

variable [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L] [IsManifold (𝓡 4) ∞ L]
  {T : MetricFrame (𝓡 4) L 4} {ℓ c ρ r s : ℝ} {U : FlatTube T ℓ c (-1) ρ}
  (S : CircleSum Y L M U.map ℓ) {q : ℝ × Y} {v : ℝ × EuclideanSpace ℝ (Fin 3)}

variable {S}

theorem compl_subset_source_inner (hs : S.radius 0 < s) :
    (U.map '' {v | ‖v.2‖ < s})ᶜ ⊆ S.inner.source := fun p hp => by
  rw [S.source_inner]
  exact fun h => hp (image_mono (fun v hv => lt_of_le_of_lt hv hs) h)

theorem mem_source_outer (h : q ∉ tubeBox S.tube (S.size 0)) : q ∈ S.outer.source := by
  rwa [S.source_outer]

/-- The complement is near the core of the tube in the cylinder. -/
theorem compl_outside_subset (hs : S.radius 0 < s) :
    (S.outside s)ᶜ ⊆ tubeBox S.tube (S.size 2) := fun q hq => by
  by_contra h
  refine hq ⟨mem_source_outer fun h1 => h (tubeBox_mono (S.strictMono_size.monotone
    (Fin.zero_le _)) h1), fun h2 => S.outer_notMem h ?_⟩
  obtain ⟨p, hp, h2⟩ := h2
  exact h2 ▸ S.inner.map_source (compl_subset_source_inner hs hp)

/-- It contains a neighbourhood of the core. -/
theorem tubeBox_subset_compl_outside (hs : s ≤ S.radius 1) :
    tubeBox S.tube (S.size 1) ⊆ (S.outside s)ᶜ := fun q hq h => by
  rcases S.exists_eq (S.outer q) with ⟨q', hq', h1⟩ | ⟨p, hp, h1⟩
  · have h2 := S.outer.injOn (mem_source_outer fun h2 => hq' (tubeBox_mono
      (S.strictMono_size.monotone (Fin.zero_le _)) h2)) h.1 h1
    exact hq' (h2 ▸ hq)
  · exact h.2 ⟨p, fun h2 => hp (image_mono (fun v hv => (lt_of_lt_of_le hv hs).le) h2), h1⟩

private theorem mem_tubeDomain (h : ‖v.2‖ < ρ) : v ∈ tubeDomain (-1) ρ :=
  ⟨neg_one_lt_zero.trans_le (norm_nonneg _), h⟩

private theorem image_subset_core (U : FlatTube T ℓ c (-1) ρ) (s : ℝ) :
    U.map '' {v | ‖v.2‖ < s} ⊆ U.core s :=
  image_mono fun v (hv : ‖v.2‖ < s) => hv.le

private theorem map_mem_image_iff (hs : s ≤ ρ) (hv : ‖v.2‖ < ρ) :
    U.map v ∈ U.map '' {v | ‖v.2‖ < s} ↔ ‖v.2‖ < s := by
  refine ⟨?_, fun h => mem_image_of_mem _ h⟩
  rintro ⟨w, hw, h⟩
  rw [← ((U.map_eq_iff (mem_tubeDomain (lt_of_lt_of_le hw hs)) (mem_tubeDomain hv)).1 h).1]
  exact hw

theorem map_mem_source_inner (h0 : S.radius 0 < ‖v.2‖) (hv : ‖v.2‖ < ρ) :
    U.map v ∈ S.inner.source := by
  rw [S.source_inner]
  exact fun h => ((U.map_mem_core_iff neg_one_lt_zero (h0.trans hv) (mem_tubeDomain hv)).1 h).not_gt
    h0

/-- The points near the circle lie in the cylinder. -/
theorem exists_outer_eq (hρ : S.radius 1 < ρ) (h0 : S.radius 0 < ‖v.2‖) (h1 : ‖v.2‖ ≤ S.radius 1) :
    ∃ q ∉ tubeBox S.tube (S.size 1), S.outer q = S.inner (U.map v) := by
  refine (S.exists_eq (S.inner (U.map v))).resolve_right ?_
  rintro ⟨p, hp, h2⟩
  refine hp (S.inner.injOn ?_ (map_mem_source_inner h0 (h1.trans_lt hρ)) h2 ▸
    mem_image_of_mem _ h1)
  rw [S.source_inner]
  exact fun h => hp (image_mono (fun v hv => le_trans hv (S.strictMono_radius.monotone
    (Fin.zero_le _))) h)

theorem inner_map_mem_target (hρ : S.radius 1 < ρ) (h0 : S.radius 0 < ‖v.2‖)
    (h1 : ‖v.2‖ ≤ S.radius 1) : S.inner (U.map v) ∈ S.outer.target := by
  obtain ⟨q, hq, h2⟩ := exists_outer_eq hρ h0 h1
  exact h2 ▸ S.outer.map_source (mem_source_outer fun h => hq (tubeBox_mono
    (S.strictMono_size.monotone (Fin.zero_le _)) h))

/-- The shells are open. -/
theorem isOpen_shell (hc : c ≠ 0) (hr : S.radius 0 ≤ r) (hs : s ≤ ρ) : IsOpen (S.shell r s) := by
  refine S.outer.isOpen_inter_preimage (S.inner.isOpen_image_of_subset_source
    (U.isOpen_image hc (isOpen_tubeDomain r s) fun v hv => ?_) ?_)
  · exact mem_tubeDomain (hv.2.trans_le hs)
  · rintro _ ⟨v, hv, rfl⟩
    exact map_mem_source_inner (hr.trans_lt hv.1) (hv.2.trans_le hs)

/-- The points beyond the distance `s` are not outside. -/
theorem shell_subset_compl_outside (hr : r ≤ ρ) : S.shell s r ⊆ (S.outside s)ᶜ := by
  rintro q ⟨-, _, ⟨v, hv, rfl⟩, h⟩ hq
  exact hq.2 ⟨U.map v, fun h1 => hv.1.not_gt ((map_mem_image_iff (hv.1.le.trans (hv.2.le.trans hr))
    (hv.2.trans_le hr)).1 h1), h⟩

/-- The points which are not outside lie in the shell or deep in the other side. -/
theorem mem_shell_of_mem_outside (hrs : r < s) (hq : q ∈ S.outside (S.radius 1))
    (hqs : q ∉ S.outside s) : q ∈ S.shell r (S.radius 1) := by
  obtain ⟨p, hp, h⟩ : S.outer q ∈ S.inner '' (U.map '' {v | ‖v.2‖ < s})ᶜ :=
    not_not.1 fun h => hqs ⟨hq.1, h⟩
  obtain ⟨v, hv, rfl⟩ : p ∈ U.map '' {v | ‖v.2‖ < S.radius 1} :=
    not_not.1 fun h1 => hq.2 ⟨p, h1, h⟩
  exact ⟨hq.1, _, ⟨v, ⟨hrs.trans_le (not_lt.1 fun h1 => hp (mem_image_of_mem _ h1)), hv⟩, rfl⟩, h⟩

/-- The shells are connected. -/
theorem isPreconnected_shell (hρ : S.radius 1 < ρ) (hr : S.radius 0 ≤ r) (hs : s ≤ S.radius 1) :
    IsPreconnected (S.shell r s) := by
  have h1 : S.shell r s = (fun v => S.outer.symm (S.inner (U.map v))) '' tubeDomain r s := by
    ext q
    constructor
    · rintro ⟨hq, _, ⟨v, hv, rfl⟩, h⟩
      exact ⟨v, hv, (congrArg S.outer.symm h).trans (S.outer.left_inv hq)⟩
    · rintro ⟨v, hv, rfl⟩
      have h1 := inner_map_mem_target hρ (hr.trans_lt hv.1) (hv.2.le.trans hs)
      exact ⟨S.outer.map_target h1, U.map v, mem_image_of_mem _ hv, (S.outer.right_inv h1).symm⟩
  rw [h1]
  refine (isPreconnected_tubeDomain (S.radius_pos.le.trans hr)).image _ ?_
  refine S.outer.continuousOn_symm.comp (S.inner.continuousOn.comp
    (U.contMDiffOn_map.continuousOn.mono fun v hv => mem_tubeDomain ((hv.2.trans_le hs).trans hρ))
      fun v hv => ?_) fun v hv => ?_
  · exact map_mem_source_inner (hr.trans_lt hv.1) ((hv.2.trans_le hs).trans hρ)
  · exact inner_map_mem_target hρ (hr.trans_lt hv.1) (hv.2.le.trans hs)

/-- The points far from the core of the tube in the cylinder are outside. -/
theorem closure_compl_tubeBox_subset (hs : S.radius 0 < s) :
    closure (tubeBox S.tube (S.size 2))ᶜ ⊆ S.outside s := fun q hq => by
  rw [closure_compl] at hq
  have hq0 : q ∈ S.outer.source := mem_source_outer fun h =>
    hq (S.isTube.tubeBox_subset_interior (S.strictMono_size (by decide : (0 : Fin 3) < 2)) h)
  refine ⟨hq0, fun h => hq (mem_interior.2 ⟨_, fun q' hq' => ?_, S.outer.isOpen_inter_preimage
    S.inner.open_target, hq0, ?_⟩)⟩
  · exact not_not.1 fun h1 => S.outer_notMem h1 hq'.2
  · obtain ⟨p, hp, h⟩ := h
    exact mem_preimage.2 (h ▸ S.inner.map_source (compl_subset_source_inner hs hp))

variable [CompactSpace L] [T2Space M]

/-- The points outside are an open set. -/
theorem isOpen_outside (hc : c ≠ 0) (hs : S.radius 0 < s) (hsρ : s ≤ ρ) : IsOpen (S.outside s) := by
  have h1 : IsOpen (U.map '' {v | ‖v.2‖ < s}) := U.isOpen_image hc
    (isOpen_lt continuous_snd.norm continuous_const) fun v hv =>
      ⟨neg_one_lt_zero.trans_le (norm_nonneg _), lt_of_lt_of_le hv hsρ⟩
  exact S.outer.isOpen_inter_preimage ((h1.isClosed_compl.isCompact.image_of_continuousOn
    (S.inner.continuousOn.mono (compl_subset_source_inner hs))).isClosed.isOpen_compl)

variable [T2Space L] (hℓ : 0 < ℓ) (hc : c ≠ 0) (hρ : S.radius 1 < ρ) (hr : S.radius 0 ≤ r)
  (hrs : r < s) (hs : s < S.radius 1)
include hρ hr hrs hs

include hℓ hc in
/-- The frontier lies in a shell. -/
theorem frontier_compl_outside_subset : frontier (S.outside s)ᶜ ⊆ S.shell r (S.radius 1) := by
  have h0 : S.radius 0 < s := hr.trans_lt hrs
  have hsρ : s < ρ := hs.trans hρ
  intro q hq
  rw [frontier_compl, (isOpen_outside hc h0 hsρ.le).frontier_eq] at hq
  have hq1 : q ∈ S.outer.source := mem_source_outer fun h => by
    obtain ⟨q', hq', hq''⟩ := mem_closure_iff.1 hq.1 _ isOpen_interior
      (S.isTube.tubeBox_subset_interior (S.strictMono_size (by decide : (0 : Fin 3) < 1)) h)
    exact tubeBox_subset_compl_outside hs.le (interior_subset hq') hq''
  obtain ⟨p, hp, h1⟩ : S.outer q ∈ S.inner '' (U.map '' {v | ‖v.2‖ < s})ᶜ :=
    not_not.1 fun h => hq.2 ⟨hq1, h⟩
  have h2 : p ∈ U.core s := by
    by_contra h2
    have h3 : IsOpen (S.inner '' (U.core s)ᶜ) := S.inner.isOpen_image_of_subset_source
      (U.isCompact_core hℓ neg_one_lt_zero hsρ).isClosed.isOpen_compl fun p hp =>
        compl_subset_source_inner h0 fun h => hp (image_subset_core U s h)
    obtain ⟨q', hq', hq''⟩ := mem_closure_iff.1 hq.1 _ (S.outer.isOpen_inter_preimage h3)
      ⟨hq1, p, h2, h1⟩
    exact hq''.2 (image_mono (compl_subset_compl.2 (image_subset_core U s)) hq'.2)
  obtain ⟨v, hv, rfl⟩ := h2
  refine ⟨hq1, U.map v, ⟨v, ⟨hrs.trans_le ?_, lt_of_le_of_lt hv hs⟩, rfl⟩, h1⟩
  exact not_lt.1 fun h => hp (mem_image_of_mem _ h)

omit [CompactSpace L] [T2Space M] [T2Space L] in
theorem shell_diff_compl_outside : S.shell r (S.radius 1) \ (S.outside s)ᶜ = S.shell r s := by
  have h0 : S.radius 0 < s := hr.trans_lt hrs
  have hsρ : s < ρ := hs.trans hρ
  ext q
  constructor
  · rintro ⟨⟨hq, _, ⟨v, hv, rfl⟩, h⟩, h1⟩
    refine ⟨hq, U.map v, ⟨v, ⟨hv.1, ?_⟩, rfl⟩, h⟩
    exact (map_mem_image_iff hsρ.le (hv.2.trans hρ)).1 (not_not.1 fun h2 =>
      (not_not.1 h1).2 ⟨U.map v, h2, h⟩)
  · rintro ⟨hq, _, ⟨v, hv, rfl⟩, h⟩
    refine ⟨⟨hq, _, ⟨v, ⟨hv.1, hv.2.trans hs⟩, rfl⟩, h⟩, not_not.2 ⟨hq, ?_⟩⟩
    rintro ⟨p, hp, h1⟩
    have h2 := S.inner.injOn (compl_subset_source_inner h0 hp)
      (map_mem_source_inner (hr.trans_lt hv.1) (hv.2.trans hsρ)) (h1.trans h.symm)
    exact hp (h2 ▸ mem_image_of_mem _ hv.2)

include hℓ hc in
/-- **The points outside are connected** if the cylinder is. -/
theorem isPreconnected_outside [ConnectedSpace Y] : IsPreconnected (S.outside s) := by
  have h0 : S.radius 0 < s := hr.trans_lt hrs
  have h := isPreconnected_compl_of_frontier_subset
    (isOpen_outside hc h0 (hs.trans hρ).le).isClosed_compl
    (isOpen_shell hc hr hρ.le) (frontier_compl_outside_subset hℓ hc hρ hr hrs hs)
    ((shell_diff_compl_outside hρ hr hrs hs).symm ▸ isPreconnected_shell hρ hr hs.le)
  rwa [compl_compl] at h

end CircleSum

end FurtherProofs.InstantonKnot
