/-
Paths along the boundary arcs of a punctured disc.
-/
import Canon.Lemmas.KnotContact.DiscWeight.EndpointPaths
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Paths along boundary arcs

The boundary of a punctured disc on the conormal lift is a family of open arcs.  A path runs along
such an arc when it is the arc in an increasing parametrisation and its ends are the limits.  The
change of the coordinates along it is that of a lift of the arc to the coordinates.

## Main definitions

* `KnotContact.arcBetween x j`: the open interval that follows `j` of the points `x i`.
* `KnotContact.RunsAlong u S γ`: the path `γ` runs along the boundary of `u` over `S`.

## Main results

* `KnotContact.exists_runsAlong`: such a path exists where the arc has limits.
* `KnotContact.RunsAlong.changesBy`: the change of the coordinates.
-/

open Set Filter Topology
open scoped unitInterval

noncomputable section

namespace KnotContact

/-! ### The intervals between the punctures -/

section Intervals

variable {k : ℕ} (x : Fin k → ℝ) (j : Fin (k + 1))

/-- The open interval that follows `j` of the points `x i`. -/
def arcBetween : Set ℝ :=
  {s | ∀ i : Fin k, ((i : ℕ) < j → x i < s) ∧ ((j : ℕ) ≤ i → s < x i)}

/-- The lower end of the interval: the right of the point before it, or `-∞`. -/
def lowerEnd : Filter ℝ :=
  (Fin.cons atBot fun i => 𝓝[>] x i : Fin (k + 1) → Filter ℝ) j

/-- The upper end of the interval: the left of the point after it, or `+∞`. -/
def upperEnd : Filter ℝ :=
  (Fin.snoc (fun i => 𝓝[<] x i) atTop : Fin (k + 1) → Filter ℝ) j

theorem isOpen_arcBetween : IsOpen (arcBetween x j) := by
  simp only [arcBetween, ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  by_cases h : (i : ℕ) < j
  · simpa [h] using isOpen_lt' (x i)
  · simpa [h, not_lt.1 h] using isOpen_gt' (x i)

theorem ordConnected_arcBetween : (arcBetween x j).OrdConnected :=
  ⟨fun _ ha _ hb _ hc i =>
    ⟨fun hi => ((ha i).1 hi).trans_le hc.1, fun hi => hc.2.trans_lt ((hb i).2 hi)⟩⟩

variable {x} (hx : StrictMono x) {j}

include hx

/-- The lower end of the interval consists of its initial segments. -/
theorem exists_inter_Iio_subset {U : Set ℝ} (hU : U ∈ lowerEnd x j) :
    ∃ s ∈ arcBetween x j, arcBetween x j ∩ Iio s ⊆ U := by
  induction j using Fin.cases with
  | zero =>
    have h : ∀ᶠ s in atBot, s ∈ arcBetween x 0 := eventually_all.2 fun i =>
      (eventually_lt_atBot (x i)).mono fun s hs => ⟨fun h => absurd h (by simp), fun _ => hs⟩
    obtain ⟨s, hs⟩ := mem_atBot_sets.1 (inter_mem (by simpa [lowerEnd] using hU) h)
    exact ⟨s, (hs s le_rfl).2, fun t ht => (hs t ht.2.le).1⟩
  | succ i =>
    have h : ∀ᶠ s in 𝓝[>] x i, s ∈ arcBetween x i.succ := eventually_all.2 fun l => by
      by_cases hl : (l : ℕ) < i.succ
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact ⟨fun _ => (hx.monotone (Nat.lt_succ_iff.1 (by simpa using hl))).trans_lt hs,
          fun h => absurd h (not_le.2 hl)⟩
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hx (show i < l from
          Nat.lt_of_succ_le (by simpa using hl))))] with s hs
        exact ⟨fun h => absurd h hl, fun _ => hs⟩
    obtain ⟨r, hr, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (inter_mem (by simpa [lowerEnd] using hU) h)
    obtain ⟨s, hs1, hs2⟩ := exists_between (mem_Ioi.1 hr)
    exact ⟨s, (hs ⟨hs1, hs2⟩).2, fun t ht => (hs ⟨(ht.1 i).1 (by simp), ht.2.trans hs2⟩).1⟩

/-- The upper end of the interval consists of its final segments. -/
theorem exists_inter_Ioi_subset {U : Set ℝ} (hU : U ∈ upperEnd x j) :
    ∃ s ∈ arcBetween x j, arcBetween x j ∩ Ioi s ⊆ U := by
  induction j using Fin.lastCases with
  | last =>
    have h : ∀ᶠ s in atTop, s ∈ arcBetween x (Fin.last k) := eventually_all.2 fun i =>
      (eventually_gt_atTop (x i)).mono fun s hs =>
        ⟨fun _ => hs, fun h => absurd h (by simp)⟩
    obtain ⟨s, hs⟩ := mem_atTop_sets.1 (inter_mem (by simpa [upperEnd] using hU) h)
    exact ⟨s, (hs s le_rfl).2, fun t ht => (hs t ht.2.le).1⟩
  | cast i =>
    have h : ∀ᶠ s in 𝓝[<] x i, s ∈ arcBetween x i.castSucc := eventually_all.2 fun l => by
      by_cases hl : (l : ℕ) < i.castSucc
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (hx (show l < i from
          by simpa using hl)))] with s hs
        exact ⟨fun _ => hs, fun h => absurd h (not_le.2 hl)⟩
      · filter_upwards [self_mem_nhdsWithin] with s (hs : s < x i)
        exact ⟨fun h => absurd h hl, fun _ => hs.trans_le (hx.monotone (by simpa using hl))⟩
    obtain ⟨r, hr, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
      (inter_mem (by simpa [upperEnd] using hU) h)
    obtain ⟨s, hs1, hs2⟩ := exists_between (mem_Iio.1 hr)
    exact ⟨s, (hs ⟨hs1, hs2⟩).2, fun t ht => (hs ⟨hs1.trans ht.2, (ht.1 i).2 (by simp)⟩).1⟩

end Intervals

/-- A nonempty open interval has an increasing parametrisation over `(0, 1)`. -/
theorem exists_strictMonoOn_image_eq {S : Set ℝ} (ho : IsOpen S) (hc : S.OrdConnected)
    (hne : S.Nonempty) : ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ioo 0 1) ∧ τ '' Ioo 0 1 = S := by
  let φ := orderIsoIooNegOneOne ℝ
  let T : Set ℝ := (fun s => (φ s : ℝ)) '' S
  have hφ : StrictMono fun s => (φ s : ℝ) := fun _ _ h => φ.lt_iff_lt.2 h
  have hT : IsConnected T := ⟨hne.image _, hc.isPreconnected.image _
    (continuous_subtype_val.comp φ.continuous).continuousOn⟩
  have hb : BddBelow T := ⟨-1, by rintro _ ⟨s, -, rfl⟩; exact (φ s).2.1.le⟩
  have ha : BddAbove T := ⟨1, by rintro _ ⟨s, -, rfl⟩; exact (φ s).2.2.le⟩
  have hIoo : T = Ioo (sInf T) (sSup T) := by
    refine Subset.antisymm ?_ (hT.Ioo_csInf_csSup_subset hb ha)
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨l, r, ⟨hl, hr⟩, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.1 (ho.mem_nhds hs)
    obtain ⟨l', h1, h2⟩ := exists_between hl
    obtain ⟨r', h3, h4⟩ := exists_between hr
    exact ⟨(csInf_le hb ⟨l', hlr ⟨h1, h2.trans hr⟩, rfl⟩).trans_lt (hφ h2),
      (hφ h3).trans_le (le_csSup ha ⟨r', hlr ⟨hl.trans h3, h4⟩, rfl⟩)⟩
  set p := sInf T
  set q := sSup T
  have hpq : p < q := by
    obtain ⟨t, ht⟩ := hT.nonempty
    rw [hIoo] at ht
    exact ht.1.trans ht.2
  have key : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ s ∈ S, (φ s : ℝ) = p + t * (q - p) := fun t ht => by
    have : p + t * (q - p) ∈ T := by
      rw [hIoo]
      constructor <;> nlinarith [ht.1, ht.2]
    exact this
  choose! τ hτ hτφ using key
  refine ⟨τ, fun s hs t ht hst => hφ.lt_iff_lt.1 ?_, Subset.antisymm
    (image_subset_iff.2 hτ) fun s hs => ?_⟩
  · show (φ (τ s) : ℝ) < φ (τ t)
    rw [hτφ s hs, hτφ t ht]
    nlinarith
  · have h : (φ s : ℝ) ∈ Ioo p q := hIoo ▸ ⟨s, hs, rfl⟩
    have ht : ((φ s : ℝ) - p) / (q - p) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (sub_pos.2 h.1) (sub_pos.2 hpq), (div_lt_one (sub_pos.2 hpq)).2
        (sub_lt_sub_right h.2 p)⟩
    refine ⟨_, ht, hφ.injective ?_⟩
    show (φ (τ _) : ℝ) = φ s
    rw [hτφ _ ht, div_mul_cancel₀ _ (sub_pos.2 hpq).ne']
    ring

/-! ### Paths along an arc -/

variable {K : SpaceKnot} {N : ℝ → Space} {x y : unitConormal K} {u : ℂ → Phase} {S : Set ℝ}

/-- The path `γ` on the lift *runs along* the boundary of the map `u` over the open interval `S`:
between its ends it is the boundary, projected to the lift, in an increasing parametrisation
of `S`. -/
def RunsAlong (u : ℂ → Phase) (S : Set ℝ) (γ : Path x y) : Prop :=
  ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ioo 0 1) ∧ τ '' Ioo 0 1 = S ∧
    ∀ t : I, (t : ℝ) ∈ Ioo (0 : ℝ) 1 → (γ t : Phase) = ((u (τ t)).1, direction (u (τ t)))

/-- An increasing parametrisation of an open interval is continuous and tends to its two ends. -/
theorem continuousOn_and_tendsto {τ : ℝ → ℝ} (hτ : StrictMonoOn τ (Ioo 0 1))
    (himg : τ '' Ioo 0 1 = S) (hS : IsOpen S) {F G : Filter ℝ}
    (hF : ∀ U ∈ F, ∃ s ∈ S, S ∩ Iio s ⊆ U) (hG : ∀ U ∈ G, ∃ s ∈ S, S ∩ Ioi s ⊆ U) :
    ContinuousOn τ (Ioo 0 1) ∧ Tendsto τ (𝓝[>] 0) F ∧ Tendsto τ (𝓝[<] 1) G := by
  subst himg
  refine ⟨fun t ht => (hτ.continuousAt_of_image_mem_nhds (Ioo_mem_nhds ht.1 ht.2)
    (hS.mem_nhds ⟨t, ht, rfl⟩)).continuousWithinAt, fun U hU => ?_, fun U hU => ?_⟩
  · obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := hF U hU
    refine mem_map.2 ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    exact h ⟨⟨s, hs', rfl⟩, hτ hs' ht hs.2⟩
  · obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := hG U hU
    refine mem_map.2 ?_
    filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
    have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.trans hs.1, hs.2⟩
    exact h ⟨⟨s, hs', rfl⟩, hτ ht hs' hs.1⟩

/-- A function on the open interval with limits at its ends is a path between the limits. -/
theorem exists_path_of_tendsto {X : Type*} [TopologicalSpace X] [T3Space X] {g : ℝ → X} {a b : X}
    (hg : ContinuousOn g (Ioo 0 1)) (h0 : Tendsto g (𝓝[>] 0) (𝓝 a))
    (h1 : Tendsto g (𝓝[<] 1) (𝓝 b)) :
    ∃ γ : Path a b, ∀ t : I, (t : ℝ) ∈ Ioo (0 : ℝ) 1 → γ t = g t :=
  ⟨⟨⟨fun t => extendFrom (Ioo 0 1) g t, continuousOn_iff_continuous_domRestrict.1
    (continuousOn_Icc_extendFrom_Ioo hg h0 h1)⟩, eq_lim_at_left_extendFrom_Ioo zero_lt_one h0,
    eq_lim_at_right_extendFrom_Ioo zero_lt_one h1⟩, fun t ht =>
      extendFrom_eq (subset_closure ht) (hg t ht)⟩

/-- **An arc with limits at its ends is run along by a path** between the limits. -/
theorem exists_runsAlong (hS : IsOpen S) (hc : S.OrdConnected) (hne : S.Nonempty) {F G : Filter ℝ}
    (hF : ∀ U ∈ F, ∃ s ∈ S, S ∩ Iio s ⊆ U) (hG : ∀ U ∈ G, ∃ s ∈ S, S ∩ Ioi s ⊆ U)
    {f : ℝ → Phase} (hf : ∀ s, f s = ((u s).1, direction (u s))) (hcont : ContinuousOn f S)
    (hmem : ∀ s ∈ S, f s ∈ unitConormal K) (h0 : Tendsto f F (𝓝 x)) (h1 : Tendsto f G (𝓝 y)) :
    ∃ γ : Path x y, RunsAlong u S γ := by
  obtain ⟨τ, hτ, himg⟩ := exists_strictMonoOn_image_eq hS hc hne
  obtain ⟨hτc, hτ0, hτ1⟩ := continuousOn_and_tendsto hτ himg hS hF hG
  have hm : MapsTo τ (Ioo 0 1) S := himg ▸ mapsTo_image τ _
  classical
  let g : ℝ → unitConormal K := fun t => if h : f (τ t) ∈ unitConormal K then ⟨f (τ t), h⟩ else x
  have hg : ∀ t ∈ Ioo (0 : ℝ) 1, (g t : Phase) = f (τ t) := fun t ht => by
    simp [g, hmem _ (hm ht)]
  have hlim {l : Filter ℝ} (hl : Ioo 0 1 ∈ l) {z : unitConormal K}
      (h : Tendsto (f ∘ τ) l (𝓝 z)) : Tendsto g l (𝓝 z) :=
    tendsto_subtype_rng.2 (h.congr' (mem_of_superset hl fun t ht => (hg t ht).symm))
  obtain ⟨γ, hγ⟩ := exists_path_of_tendsto (g := g)
    (IsInducing.subtypeVal.continuousOn_iff.2 ((hcont.comp hτc hm).congr hg))
    (hlim (Ioo_mem_nhdsGT zero_lt_one) (h0.comp hτ0))
    (hlim (Ioo_mem_nhdsLT zero_lt_one) (h1.comp hτ1))
  exact ⟨γ, τ, hτ, himg, fun t ht => by rw [hγ t ht, hg t ht, hf]⟩

/-- **The coordinates change along the path as on a lift of the arc.** -/
theorem RunsAlong.changesBy {γ : Path x y} (h : RunsAlong u S γ) (hN : IsSeifertNormal K N)
    (hS : IsOpen S) {F G : Filter ℝ} (hF : ∀ U ∈ F, ∃ s ∈ S, S ∩ Iio s ⊆ U)
    (hG : ∀ U ∈ G, ∃ s ∈ S, S ∩ Ioi s ⊆ U) {L : ℝ → Fin 2 → ℝ} (hL : ContinuousOn L S)
    (hl : ∀ s ∈ S, torusPoint K N (L s 0) (L s 1) = ((u s).1, direction (u s)))
    {v w : Fin 2 → ℝ} (hv : Tendsto L F (𝓝 v)) (hw : Tendsto L G (𝓝 w)) :
    ChangesBy N γ (w - v) := by
  obtain ⟨τ, hτ, himg, hγ⟩ := h
  obtain ⟨hτc, hτ0, hτ1⟩ := continuousOn_and_tendsto hτ himg hS hF hG
  have hm : MapsTo τ (Ioo 0 1) S := himg ▸ mapsTo_image τ _
  obtain ⟨a, ha⟩ := exists_path_of_tendsto (g := L ∘ τ) (hL.comp hτc hm) (hv.comp hτ0) (hw.comp hτ1)
  refine ⟨a, fun t => ?_, by simp⟩
  have hΦ := (ConeDisc.isAngleMap_torusPoint hN).continuous
  have key : EqOn (fun t => torusPoint K N (a (projIcc 0 1 zero_le_one t) 0)
      (a (projIcc 0 1 zero_le_one t) 1)) (fun t => (γ (projIcc 0 1 zero_le_one t) : Phase))
      (Icc 0 1) := by
    refine EqOn.of_subset_closure (s := Ioo 0 1) (fun t ht => ?_)
      (hΦ.comp (a.continuous.comp continuous_projIcc)).continuousOn
      (continuous_subtype_val.comp (γ.continuous.comp continuous_projIcc)).continuousOn
      Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])
    have e : projIcc 0 1 zero_le_one t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
      projIcc_of_mem _ _
    simp only [e]
    rw [ha _ ht, hγ _ ht]
    exact hl _ (hm ht)
  simpa using key t.2

/-! ### Composites -/

/-- The change along the reversed path. -/
theorem ChangesBy.symm {γ : Path x y} {v : Fin 2 → ℝ} (h : ChangesBy N γ v) :
    ChangesBy N γ.symm (-v) := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a.comp ⟨unitInterval.symm, by fun_prop⟩, fun t => ha _, by simp⟩

/-- The changes along two paths add up. -/
theorem ChangesBy.trans (hN : IsSeifertNormal K N) {z : unitConormal K} {γ : Path x y}
    {δ : Path y z} {v w : Fin 2 → ℝ} (h : ChangesBy N γ v) (h' : ChangesBy N δ w) :
    ChangesBy N (γ.trans δ) (v + w) := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  have hΦ := ConeDisc.isAngleMap_torusPoint hN
  have hd : a 1 - b 0 ∈ ConeDisc.turnPairs := hΦ.eq_iff.1
    ((hb 0).trans (by rw [δ.source, ← γ.target]; exact (ha 1).symm))
  let P : Path (a 0) (a 1) := ⟨a, rfl, rfl⟩
  let Q : Path (a 1) (b 1 + (a 1 - b 0)) :=
    ⟨⟨fun t => b t + (a 1 - b 0), by fun_prop⟩, by simp, rfl⟩
  refine ⟨P.trans Q, fun t => ?_, by simp; abel⟩
  simp only [ContinuousMap.coe_coe, Path.trans_apply]
  split_ifs
  · exact ha _
  · exact (hΦ.eq_iff.2 (by simpa [Q] using neg_mem hd)).trans (hb _)

end KnotContact
