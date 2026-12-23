import Canon.Lemmas.HigherFusion.Ribbon.Bun.ConicalRestrictions
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Isomorphisms
import Canon.Lemmas.HigherFusion.Ribbon.Bun.OpenSets

/-!
# Charts of families of manifolds with walls

A constructible bundle over the `0`-simplex has, near every point, three coordinates, which with the
parameters are those of an open part of a standard manifold with a wall.  Its smooth maps are those
with smooth coordinates.  In a conically smooth family these maps stay, near every point, on one
side of the wall.

## Main definitions

* `HigherFusion.SmoothSpace.IsChart`: the conditions on the coordinates.

## Main results

* `HigherFusion.SmoothSpace.IsConicallySmooth.exists_isCharts`: conically smooth families have
  coordinates.
* `HigherFusion.SmoothSpace.IsChart.bend`: the coordinates are also those of the conically smooth
  structure.
* `HigherFusion.SmoothSpace.IsChart.eq_of_mem_wall`: the sides of a wall.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion.SmoothSpace

open ParameterSpace (cube)
open Place (position position_mk)

variable {P : ParameterSpace} {X Y : SmoothSpace P 0} {e : Prop} {m : Set ℝ × Set ℝ}
  {O : Set (P.Places 0)} {t : P.Places 0 → Fin 3 → ℝ}
  {κ : (Fin 3 → ℝ) × P.Point → P.Places 0} {x : P.Places 0}

/-- With the parameters, the functions `t` are coordinates on the open part `O` of the space, with
values in the standard manifold with the wall `m`, and `κ` leads back.  The smooth maps to `O` are
those with smooth coordinates; if `e`, then they also stay on one side near every point. -/
structure IsChart (X : SmoothSpace P 0) (e : Prop) (m : Set ℝ × Set ℝ) (O : Set (P.Places 0))
    (t : P.Places 0 → Fin 3 → ℝ) (κ : (Fin 3 → ℝ) × P.Point → P.Places 0) : Prop where
  isOpen : X.IsOpen O
  subset : O ⊆ X.space
  left_inv : ∀ x ∈ O, t x 2 ∈ m.1 ∧ κ (t x, x.1.1) = x
  right_inv : ∀ x ∈ O, ∀ᶠ z in 𝓝 (t x, x.1.1), z.1 2 ∈ m.1 →
    κ z ∈ O ∧ t (κ z) = z.1 ∧ (κ z).1.1 = z.2
  mem_wall : ∀ x ∈ O, x ∈ X.wall ↔ t x 2 ∈ m.2
  mem_smooth : ∀ k (c : Plot P (0 : Fin 1) k), (∀ v ∈ c.domain, c.point v ∈ O) →
    (c ∈ X.smooth 0 k ↔ ContDiffOn ℝ ∞ (fun v => t (c.point v)) c.domain ∧
      (e → m.2.Nonempty → ∀ v ∈ c.domain, ∃ s : ℤˣ, ∀ᶠ w in 𝓝[c.domain] v,
        0 ≤ (s : ℤ) * t (c.point w) 2))

/-- The coordinates of a smooth map are smooth. -/
theorem IsChart.contDiffWithinAt (h : X.IsChart e m O t κ) {k : ℕ} {c : Plot P (0 : Fin 1) k}
    (hc : c ∈ X.smooth 0 k) {v : Fin k → ℝ} (hv : v ∈ c.domain) (hvO : c.point v ∈ O) :
    ContDiffWithinAt ℝ ∞ (fun w => t (c.point w)) c.domain v :=
  (((h.mem_smooth k ⟨c.domain ∩ {w | c.point w ∈ O}, c.base, c.place, _⟩ fun _ hw => hw.2).1
    (restrict_mem_smooth hc inter_subset_left)).1 v ⟨hv, hvO⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (h.isOpen 0 k c hc v hv hvO))

/-- The coordinates are continuous. -/
theorem IsChart.isOpen_inter_preimage (h : X.IsChart e m O t κ)
    {N : Set ((Fin 3 → ℝ) × P.Point)} (hN : _root_.IsOpen N) :
    X.IsOpen (O ∩ {x | (t x, x.1.1) ∈ N}) := by
  intro j k c hc v hv hvO
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  exact (h.isOpen 0 k c hc v hv hvO.1).and
    (((h.contDiffWithinAt hc hv hvO.1).continuousWithinAt.prodMk (continuous_fst.continuousAt
      |>.comp_continuousWithinAt (c.continuousOn_point v hv))).eventually (hN.mem_nhds hvO.2))

/-- The basics have coordinates. -/
theorem isChart_basic : (basic P m).IsChart True m (basic P m).space (fun x => position 3 x.2)
    fun z => ((z.2, default), ⟨3, z.1⟩) where
  isOpen j k c hc _ _ _ := eventually_mem_nhdsWithin.mono ((basic P m).mem_space j k c hc)
  subset := subset_rfl
  left_inv := by
    rintro ⟨⟨p, s⟩, _⟩ ⟨y, rfl, hy⟩
    rw [position_mk]
    exact ⟨hy, Prod.ext (Prod.ext rfl (Subsingleton.elim _ _)) rfl⟩
  right_inv x _ := .of_forall fun z hz => ⟨⟨z.1, rfl, hz⟩, position_mk z.1, rfl⟩
  mem_wall := by
    rintro ⟨b, _⟩ ⟨y, rfl, hy⟩
    rw [position_mk]
    refine ⟨?_, fun h => ⟨y, rfl, hy, h⟩⟩
    rintro ⟨y', e, h⟩
    obtain rfl : y = y' := by simpa using e
    exact h.2
  mem_smooth k c hc := by
    have hp v (hv : v ∈ c.domain) : c.place v = ⟨3, position 3 (c.place v)⟩ ∧
        position 3 (c.place v) 2 ∈ m.1 := by
      obtain ⟨y, e, h⟩ := hc v hv
      have e : c.place v = ⟨3, y⟩ := e
      rw [e, position_mk]
      exact ⟨rfl, h⟩
    refine ⟨fun h => ⟨fun v hv => ?_, fun _ hm v hv => ?_⟩, fun ⟨hF, h⟩ v hv => ?_⟩
    · obtain ⟨F, U, hU, hF, h, -⟩ := h v hv
      have e w (hw : w ∈ U) : position 3 (c.place w) = F w := by rw [(h w hw).1, position_mk]
      have hv := mem_of_mem_nhdsWithin hv hU
      exact ((hF v hv).mono_of_mem_nhdsWithin hU).congr_of_eventuallyEq
        (by filter_upwards [hU] using e) (e v hv)
    · obtain ⟨F, U, hU, -, h, hs⟩ := h v hv
      obtain ⟨s, hs⟩ := hs hm
      refine ⟨s, ?_⟩
      filter_upwards [hU] with w hw
      rw [Plot.point, (h w hw).1, position_mk]
      exact hs w hw
    · by_cases hm : m.2.Nonempty
      · obtain ⟨s, hs⟩ := h trivial hm v hv
        exact ⟨_, _, inter_mem self_mem_nhdsWithin hs, hF.mono inter_subset_left,
          fun w hw => hp w hw.1, fun _ => ⟨s, fun w hw => hw.2⟩⟩
      · exact ⟨_, _, self_mem_nhdsWithin, hF, hp, fun h => absurd h hm⟩

/-- A continuous function on a collar that vanishes at most at height zero has one sign near a point
of this height. -/
theorem exists_sign {E : Type*} [TopologicalSpace E] {D : Set E} {v : E} (hv : v ∈ D)
    {H : E × ℝ → ℝ} {A : Set (E × ℝ)} (hA : A ∈ 𝓝[D] v ×ˢ 𝓝[≥] (0 : ℝ)) (hH : ContinuousOn H A)
    (h0 : ∀ z ∈ A, H z = 0 → z.2 = 0) :
    ∃ s : ℤˣ, ∀ᶠ w in 𝓝[D] v, (w, 0) ∈ A ∧ 0 ≤ ((s : ℤ) : ℝ) * H (w, 0) := by
  obtain ⟨D', hD', T, hT, hA⟩ := mem_prod_iff.1 hA
  obtain ⟨ε, hε, hεT⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hT
  have hε : 0 < ε := hε
  have hmem {w t} (hw : w ∈ D') (ht : t ∈ Icc 0 ε) : (w, t) ∈ A := hA ⟨hw, hεT ht⟩
  have hv' := mem_of_mem_nhdsWithin hv hD'
  have hne : H (v, ε) ≠ 0 := fun h => hε.ne' (h0 _ (hmem hv' ⟨hε.le, le_rfl⟩) h)
  obtain ⟨s, hs⟩ : ∃ s : ℤˣ, 0 < ((s : ℤ) : ℝ) * H (v, ε) := by
    rcases hne.lt_or_gt with h | h
    · exact ⟨-1, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  refine ⟨s, ?_⟩
  have hc : ContinuousWithinAt (fun w => ((s : ℤ) : ℝ) * H (w, ε)) D' v :=
    continuousWithinAt_const.mul ((hH _ (hmem hv' ⟨hε.le, le_rfl⟩)).comp
      (f := fun w => (w, ε)) (by fun_prop) fun w hw => hmem hw ⟨hε.le, le_rfl⟩)
  have hle : 𝓝[D] v ≤ 𝓝[D'] v := nhdsWithin_le_iff.2 hD'
  filter_upwards [hle (hc.eventually (lt_mem_nhds hs)), hD'] with w hw hwD
  refine ⟨hmem hwD ⟨le_rfl, hε.le⟩, ?_⟩
  by_contra! hw'
  have hcw : ContinuousOn (fun t => ((s : ℤ) : ℝ) * H (w, t)) (Icc 0 ε) :=
    continuousOn_const.mul (hH.comp (by fun_prop) fun t ht => hmem hwD ht)
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc hε.le hcw ⟨hw'.le, hw.le⟩
  have h : H (w, t) = 0 := by simpa using h
  have := h0 _ (hmem hwD ht) h
  simp only at this
  subst this
  simp [h] at hw'

/-- In a standard manifold with a wall the points on one side can be pushed further to this side, or
they lie in the wall. -/
theorem push_or_mem_wall {m : Set ℝ × Set ℝ} (hm : m ∈ wallModels) (s : ℤˣ) :
    (∀ h ∈ m.1, (m.2.Nonempty → 0 ≤ ((s : ℤ) : ℝ) * h) → ∀ t, 0 ≤ t →
      h + (s : ℤ) * t ∈ m.1 ∧ (h + (s : ℤ) * t ∈ m.2 → t = 0)) ∨
    ∀ h ∈ m.1, (m.2.Nonempty → 0 ≤ ((s : ℤ) : ℝ) * h) → h ∈ m.2 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases hm with rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_univ, notMem_empty, mem_singleton_iff, Set.singleton_nonempty,
      Set.not_nonempty_empty, mem_Ici, mem_Iic, Units.val_one, Units.val_neg, Int.cast_one,
      Int.cast_neg, one_mul, neg_mul, forall_const, IsEmpty.forall_iff, true_and, implies_true,
      true_or]
  all_goals first
    | exact .inr fun h _ _ => by linarith
    | exact .inr fun h h' _ => h'
    | exact .inl fun h _ t _ e => by linarith
    | exact .inl fun h _ _ t _ => ⟨by linarith, fun e => by linarith⟩

/-- Coordinates of a space that is smooth across its walls are also coordinates for its conically
smooth structure. -/
theorem IsChart.bend (h : X.IsChart False m O t κ) (hm : m ∈ wallModels) :
    X.bend.IsChart True m O t κ where
  isOpen j k c hc := h.isOpen j k c hc.1
  subset := h.subset
  left_inv := h.left_inv
  right_inv := h.right_inv
  mem_wall := h.mem_wall
  mem_smooth k c hc := by
    refine ⟨fun ⟨h₁, h₂⟩ => ⟨((h.mem_smooth k c hc).1 h₁).1, fun _ hm' v hv => ?_⟩,
      fun ⟨h₁, h₂⟩ => ⟨(h.mem_smooth k c hc).2 ⟨h₁, False.elim⟩, fun v hv => ?_⟩⟩
    · have hm' : m.2 = {0} := by
        rcases hm with rfl | rfl | rfl | rfl | rfl
        exacts [absurd hm' Set.not_nonempty_empty, rfl, rfl, rfl, rfl]
      have hw {x} (hx : x ∈ O) : x ∈ X.wall ↔ t x 2 = 0 := by
        rw [h.mem_wall x hx, hm', mem_singleton_iff]
      rcases h₂ v hv with H | ⟨d, hd, H⟩
      · refine ⟨1, ?_⟩
        filter_upwards [H, self_mem_nhdsWithin] with w hww hwc
        simp [(hw (hc w hwc)).1 hww]
      let σ (z : (Fin k → ℝ) × ℝ) : Fin (k + 1) → ℝ := Fin.snoc z.1 z.2
      have hσ : Continuous σ := continuous_fst.finSnoc (A := fun _ => ℝ) continuous_snd
      have hd' := ((h.mem_smooth (k + 1) ⟨d.domain ∩ {w | d.point w ∈ O}, d.base, d.place, _⟩
        fun w hw => hw.2).1 (restrict_mem_smooth hd inter_subset_left)).1.continuousOn
      have hdc {z : (Fin k → ℝ) × ℝ} (hb : d.base (σ z) = c.base z.1)
          (hp : d.place (σ z) = c.place z.1) :
          d.point (n := 0) (j := 0) (σ z) = c.point (n := 0) (j := 0) z.1 :=
        Prod.ext (congrArg (overSimplex 0) hb) hp
      have hO : ∀ᶠ z in 𝓝[c.domain] v ×ˢ 𝓝[≥] (0 : ℝ), d.point (n := 0) (j := 0) (σ z) ∈ O := by
        rw [← nhdsWithin_prod_eq] at H ⊢
        obtain ⟨h₃, h₄, h₅, -⟩ := H.self_of_nhdsWithin (mk_mem_prod hv (mem_Ici.2 le_rfl))
        exact (tendsto_nhdsWithin_iff.2 ⟨hσ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          H.mono fun z hz => hz.1⟩).eventually
            (h.isOpen 0 (k + 1) d hd _ h₃ ((hdc (z := (v, 0)) h₄ (h₅ rfl)).symm ▸ hc v hv))
      obtain ⟨s, hs⟩ := exists_sign (H := fun z => t (d.point (n := 0) (j := 0) (σ z)) 2) hv
        (H.and hO) ((continuous_apply 2).comp_continuousOn (hd'.comp hσ.continuousOn
          fun z hz => ⟨hz.1.1, hz.2⟩)) fun z hz hz' => hz.1.2.2.2 ((hw hz.2).2 hz')
      refine ⟨s, hs.mono fun w hw => ?_⟩
      exact hdc (z := (w, 0)) hw.1.1.2.1 (hw.1.1.2.2.1 rfl) ▸ hw.2
    · obtain ⟨s, hs⟩ : ∃ s : ℤˣ, ∀ᶠ w in 𝓝[c.domain] v, m.2.Nonempty →
          0 ≤ ((s : ℤ) : ℝ) * t (c.point w) 2 := by
        by_cases hm' : m.2.Nonempty
        · exact (h₂ trivial hm' v hv).imp fun s hs => hs.mono fun w hw _ => hw
        · exact ⟨1, .of_forall fun w h => absurd h hm'⟩
      rcases push_or_mem_wall hm s with hw | hw
      swap
      · refine .inl ?_
        filter_upwards [hs, self_mem_nhdsWithin] with w hsw hwc
        exact (h.mem_wall _ (hc w hwc)).2 (hw _ (h.left_inv _ (hc w hwc)).1 hsw)
      -- the map, pushed off the wall
      let q (z : (Fin k → ℝ) × ℝ) : (Fin 3 → ℝ) × P.Point :=
        (t (c.point z.1) + Pi.single 2 (((s : ℤ) : ℝ) * z.2), (c.base z.1).1.1)
      have hq₂ z : (q z).1 2 = t (c.point z.1) 2 + (s : ℤ) * z.2 := by simp [q]
      let D : Set ((Fin k → ℝ) × ℝ) := {z | z.1 ∈ c.domain ∧ 0 ≤ z.2 ∧
        (m.2.Nonempty → 0 ≤ ((s : ℤ) : ℝ) * t (c.point z.1) 2) ∧
          κ (q z) ∈ O ∧ t (κ (q z)) = (q z).1 ∧ (κ (q z)).1.1 = (q z).2}
      have hqm (z : (Fin k → ℝ) × ℝ) (hz : z.1 ∈ c.domain) (hz₂ : 0 ≤ z.2)
          (hzs : m.2.Nonempty → 0 ≤ ((s : ℤ) : ℝ) * t (c.point z.1) 2) :=
        hw _ (h.left_inv _ (hc z.1 hz)).1 hzs z.2 hz₂
      let r (w : Fin (k + 1) → ℝ) : (Fin k → ℝ) × ℝ := (Fin.init w, w (Fin.last k))
      have hr z : r (Fin.snoc z.1 z.2) = z := Prod.ext (Fin.init_snoc (α := fun _ => ℝ) _ _)
        (Fin.snoc_last (α := fun _ => ℝ) _ _)
      have hin : ContDiff ℝ ∞ (Fin.init : (Fin (k + 1) → ℝ) → Fin k → ℝ) := by
        unfold Fin.init
        fun_prop
      have hl : ContDiff ℝ ∞ fun t : ℝ => (Pi.single 2 (((s : ℤ) : ℝ) * t) : Fin 3 → ℝ) :=
        (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) 2).contDiff.comp (by fun_prop)
      let d : Plot P 0 (k + 1) := ⟨r ⁻¹' D, fun w => c.base (r w).1, fun w => (κ (q (r w))).2,
        c.contDiffOn.comp hin.contDiffOn fun w hw => hw.1⟩
      have hd w (hw : w ∈ d.domain) : d.point (n := 0) (j := 0) w = κ (q (r w)) :=
        Prod.ext (Prod.ext hw.2.2.2.2.2.symm (Subsingleton.elim _ _)) rfl
      refine .inr ⟨d, (h.mem_smooth (k + 1) d fun w hw => hd w hw ▸ hw.2.2.2.1).2
        ⟨?_, False.elim⟩, ?_⟩
      · refine ContDiffOn.congr (f := fun w => (q (r w)).1) ?_ fun w hw =>
          (congrArg t (hd w hw)).trans hw.2.2.2.2.1
        exact (h₁.comp hin.contDiffOn fun w hw => hw.1).add
          (hl.comp (contDiff_apply ℝ ℝ (Fin.last k))).contDiffOn
      have hq : Tendsto q (𝓝[c.domain] v ×ˢ 𝓝[≥] (0 : ℝ))
          (𝓝 (t (c.point v) + 0, (c.base v).1.1)) := by
        refine .prodMk_nhds (.add ((h₁.continuousOn v hv).tendsto.comp tendsto_fst) ?_) ?_
        · exact (hl.continuous.tendsto' 0 0 (by simp)).comp
            (tendsto_snd.mono_right nhdsWithin_le_nhds)
        · exact ((continuous_fst.comp continuous_subtype_val).comp_continuousOn
            c.continuousOn_base v hv).tendsto.comp tendsto_fst
      rw [add_zero] at hq
      filter_upwards [(eventually_mem_nhdsWithin (a := v) (s := c.domain)).prod_inl _,
        (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ici 0)).prod_inr _, hs.prod_inl _,
        hq.eventually (h.right_inv _ (hc v hv))] with z h₃ h₄ h₅ h₆
      have hz : Fin.snoc z.1 z.2 ∈ d.domain :=
        (congrArg (· ∈ D) (hr z)).mpr ⟨h₃, h₄, h₅, h₆ (hq₂ z ▸ (hqm z h₃ h₄ h₅).1)⟩
      refine ⟨hz, congrArg (fun z => c.base z.1) (hr z), fun h₀ => ?_, fun hzw => ?_⟩
      · have e : q z = (t (c.point z.1), (c.point (n := 0) (j := 0) z.1).1.1) := by
          simp only [q, h₀, mul_zero, Pi.single_zero, add_zero]
          rfl
        exact congrArg Prod.snd ((congrArg (fun z => κ (q z)) (hr z)).trans
          ((congrArg κ e).trans (h.left_inv _ (hc z.1 h₃)).2))
      · rw [hd _ hz, hr, h.mem_wall _ (h₆ (hq₂ z ▸ (hqm z h₃ h₄ h₅).1)).1,
          (h₆ (hq₂ z ▸ (hqm z h₃ h₄ h₅).1)).2.1, hq₂] at hzw
        exact (hqm z h₃ h₄ h₅).2 hzw

/-- Two points with the same parameter are joined by a path off the wall if their coordinates lie in
a convex set of coordinates of points with this parameter on one side of the wall. -/
theorem IsChart.exists_path (h : X.IsChart e m O t κ) {s : P.Point} {N : Set (Fin 3 → ℝ)}
    (hN : Convex ℝ N) (hκ : ∀ y ∈ N, κ (y, s) ∈ O ∧ t (κ (y, s)) = y ∧ (κ (y, s)).1.1 = s)
    {σ : ℤˣ} (hσ : ∀ y ∈ N, 0 < (σ : ℤ) * y 2) {p q : P.Places 0} (hp : p ∈ O) (hq : q ∈ O)
    (hps : p.1.1 = s) (hqs : q.1.1 = s) (hpN : t p ∈ N) (hqN : t q ∈ N) :
    ∃ c ∈ X.smooth 0 1, (∀ v ∈ c.domain, ∃ y ∈ N, c.point v = κ (y, s)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (fun _ => u) ∈ c.domain) ∧
        c.point (fun _ => 0) = p ∧ c.point (fun _ => 1) = q := by
  have hmem : ∀ v : Fin 1 → ℝ, v 0 ∈ Icc (0 : ℝ) 1 → AffineMap.lineMap (t p) (t q) (v 0) ∈ N :=
    fun v hv => hN.segment_subset hpN hqN (segment_eq_image_lineMap ℝ (t p) (t q) ▸ ⟨_, hv, rfl⟩)
  let c : Plot P (0 : Fin 1) 1 :=
    { domain := {v | v 0 ∈ Icc (0 : ℝ) 1}
      base := fun _ => ⟨(s, fun i => i.elim0), fun i => i.elim0⟩
      place := fun v => (κ (AffineMap.lineMap (t p) (t q) (v 0), s)).2
      contDiffOn := contDiffOn_const }
  have hpt : ∀ v, v 0 ∈ Icc (0 : ℝ) 1 →
      c.point v = κ (AffineMap.lineMap (t p) (t q) (v 0), s) := fun v hv =>
    Prod.ext (Prod.ext (hκ _ (hmem v hv)).2.2.symm (Subsingleton.elim _ _)) rfl
  have hO : ∀ v ∈ c.domain, c.point v ∈ O := fun v hv => by
    rw [hpt v hv]
    exact (hκ _ (hmem v hv)).1
  refine ⟨c, (h.mem_smooth 1 c hO).2 ⟨?_, fun _ _ v hv => ⟨σ, ?_⟩⟩,
    fun v hv => ⟨_, hmem v hv, hpt v hv⟩, fun u hu => hu, ?_, ?_⟩
  · refine ContDiffOn.congr (f := fun v : Fin 1 → ℝ => AffineMap.lineMap (t p) (t q) (v 0)) ?_
      fun v hv => by rw [hpt v hv, (hκ _ (hmem v hv)).2.1]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    exact (((contDiff_apply ℝ ℝ (0 : Fin 1)).smul contDiff_const).add contDiff_const).contDiffOn
  · filter_upwards [self_mem_nhdsWithin] with w hw
    rw [hpt w hw, (hκ _ (hmem w hw)).2.1]
    exact (hσ _ (hmem w hw)).le
  · rw [hpt _ ⟨le_rfl, zero_le_one⟩, AffineMap.lineMap_apply_zero, ← hps, (h.left_inv p hp).2]
  · rw [hpt _ ⟨zero_le_one, le_rfl⟩, AffineMap.lineMap_apply_one, ← hqs, (h.left_inv q hq).2]

variable [FiniteDimensional ℝ P.Vec]

/-- The points on one side of the wall, with their coordinates, are a smooth map. -/
theorem IsChart.exists_side (h : X.IsChart e m O t κ) (s : ℤˣ) : ∃ k, ∃ c ∈ X.smooth 0 k,
    ∃ σ : (Fin 3 → ℝ) × P.Point → Fin k → ℝ, Continuous σ ∧ ∀ z, 0 ≤ ((s : ℤ) : ℝ) * z.1 2 →
      κ z ∈ O ∧ t (κ z) = z.1 ∧ (κ z).1.1 = z.2 → σ z ∈ c.domain ∧ c.point (σ z) = κ z := by
  let S : Set ((P.prod (cube 0)).Points 3) := {w | 0 ≤ ((s : ℤ) : ℝ) * w.1 2 ∧
    κ (w.1, w.2.1) ∈ O ∧ t (κ (w.1, w.2.1)) = w.1 ∧ (κ (w.1, w.2.1)).1.1 = w.2.1}
  obtain ⟨k, E, c, hd, hc⟩ := exists_plot (S := S) (j := (0 : Fin 1)) (fun w _ i => i.elim0)
    fun w => (κ (w.1, w.2.1)).2
  have hS v (hv : v ∈ c.domain) : (P.prod (cube 0)).ofVec (E v) ∈ S := by rwa [hd] at hv
  have hp v (hv : v ∈ c.domain) :
      κ ((E v).1, ((P.prod (cube 0)).ofVec (E v)).2.1) = c.point (n := 0) (j := 0) v :=
    Prod.ext (Prod.ext ((hS v hv).2.2.2.trans (congrArg Prod.fst (hc v hv).1).symm)
      (Subsingleton.elim _ _)) (hc v hv).2.symm
  refine ⟨k, c, (h.mem_smooth k c fun v hv => hp v hv ▸ (hS v hv).2.1).2
    ⟨(contDiff_fst.comp E.contDiff).contDiffOn.congr fun v hv => hp v hv ▸ (hS v hv).2.2.1,
      fun _ _ v hv => ⟨s, ?_⟩⟩, fun z => E.symm ((P.prod (cube 0)).toVec (z.1, (z.2, 0))),
        E.symm.continuous.comp (ParameterSpace.continuous_toVec.comp (by fun_prop)),
          fun z h₁ h₂ => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact (congrArg (fun y => 0 ≤ ((s : ℤ) : ℝ) * y 2)
      ((congrArg t (hp w hw)).symm.trans (hS w hw).2.2.1)).mpr (hS w hw).1
  · have hz : (P.prod (cube 0)).ofVec (E (E.symm ((P.prod (cube 0)).toVec (z.1, (z.2, 0))))) =
        (z.1, (z.2, 0)) := by rw [E.apply_symm_apply, ParameterSpace.ofVec_toVec]
    have hzd := (congrArg (_ ∈ ·) hd).mpr ((congrArg (· ∈ S) hz).mpr ⟨h₁, h₂⟩)
    exact ⟨hzd, .trans (hp _ hzd).symm (congrArg (fun w => κ (w.1, w.2.1)) hz)⟩

/-- The points of the space depend continuously on their coordinates. -/
theorem IsChart.eventually_mem (h : X.IsChart e m O t κ) (hx : x ∈ O) {O' : Set (P.Places 0)}
    (hO' : X.IsOpen O') (hxO' : x ∈ O') :
    ∀ᶠ z in 𝓝 (t x, x.1.1), z.1 2 ∈ m.1 → κ z ∈ O' := by
  have H (s : ℤˣ) : ∀ᶠ z in 𝓝 (t x, x.1.1), 0 ≤ ((s : ℤ) : ℝ) * z.1 2 → z.1 2 ∈ m.1 →
      κ z ∈ O' := by
    rcases lt_or_ge (((s : ℤ) : ℝ) * t x 2) 0 with hs | hs
    · have : Continuous fun z : (Fin 3 → ℝ) × P.Point => ((s : ℤ) : ℝ) * z.1 2 := by fun_prop
      filter_upwards [this.continuousAt.eventually (gt_mem_nhds hs)] with z h h'
      exact absurd h h'.not_gt
    obtain ⟨k, c, hc, σ, hσ, H⟩ := h.exists_side s
    obtain ⟨hxd, hxc⟩ := H (t x, x.1.1) hs
      (by simpa only [(h.left_inv x hx).2, and_true] using hx)
    rw [(h.left_inv x hx).2] at hxc
    filter_upwards [h.right_inv x hx, hσ.continuousAt.eventually (eventually_nhdsWithin_iff.1
      (hO' 0 k c hc _ hxd ((congrArg (· ∈ O') hxc).mpr hxO')))] with z h₁ h₂ h₃ hm
    obtain ⟨hzd, hzc⟩ := H z h₃ (h₁ hm)
    exact hzc ▸ h₂ hzd
  filter_upwards [H 1, H (-1)] with z h₁ h₂ hz
  rcases le_total 0 (z.1 2) with h | h
  · exact h₁ (by simpa using h) hz
  · exact h₂ (by simpa using h) hz

/-- Coordinates are coordinates on every smaller open part. -/
theorem IsChart.inter (h : X.IsChart e m O t κ) {O' : Set (P.Places 0)} (hO' : X.IsOpen O') :
    X.IsChart e m (O ∩ O') t κ where
  isOpen j k c hc v hv hvO := (h.isOpen j k c hc v hv hvO.1).and (hO' j k c hc v hv hvO.2)
  subset := inter_subset_left.trans h.subset
  left_inv x hx := h.left_inv x hx.1
  right_inv x hx := by
    filter_upwards [h.right_inv x hx.1, h.eventually_mem hx.1 hO' hx.2] with z hz hz' hm
    exact ⟨⟨(hz hm).1, hz' hm⟩, (hz hm).2⟩
  mem_wall x hx := h.mem_wall x hx.1
  mem_smooth k c hc := h.mem_smooth k c fun v hv => (hc v hv).1

/-- Coordinates of a space give coordinates of the spaces with an isomorphic open part. -/
theorem IsChart.comp (h : X.IsChart e m O t κ) {O₁ O₂ : Set (P.Places 0)} (h₁ : Y.IsOpen O₁)
    (h₂ : X.IsOpen O₂) {f g : P.Places 0 → Place} (hf : (Y.inter O₁).IsSmoothMap (X.inter O₂) f)
    (hg : (X.inter O₂).IsSmoothMap (Y.inter O₁) g)
    (hgf : ∀ y ∈ (Y.inter O₁).space, g (y.1, f y) = y.2)
    (hfg : ∀ x ∈ (X.inter O₂).space, f (x.1, g x) = x.2) :
    Y.IsChart e m {y ∈ (Y.inter O₁).space | (y.1, f y) ∈ O} (fun y => t (y.1, f y))
      fun z => ((κ z).1, g (κ z)) where
  isOpen j k c hc v hv hvO := by
    filter_upwards [hf.isOpen_inter_preimage h₁ (fun j k c hc => h.isOpen j k c hc.1) j k c hc v hv
      ⟨hvO.1.2, hvO.2⟩, self_mem_nhdsWithin] with w hw hwc
    exact ⟨⟨Y.mem_space j k c hc w hwc, hw.1⟩, hw.2⟩
  subset y hy := hy.1.1
  left_inv y hy := by
    obtain ⟨h₃, h₄⟩ := h.left_inv _ hy.2
    exact ⟨h₃, h₄.symm ▸ Prod.ext rfl (hgf y hy.1)⟩
  right_inv y hy := by
    filter_upwards [h.right_inv _ hy.2, h.eventually_mem hy.2 h₂ (hf.mapsTo y hy.1).2]
      with z h₃ h₄ hz
    obtain ⟨h₅, h₆, h₇⟩ := h₃ hz
    have hκ : κ z ∈ (X.inter O₂).space := ⟨h.subset h₅, h₄ hz⟩
    have e : ((κ z).1, f ((κ z).1, g (κ z))) = κ z := Prod.ext rfl (hfg _ hκ)
    exact ⟨⟨hg.mapsTo _ hκ, e.symm ▸ h₅⟩, (congrArg t e).trans h₆, h₇⟩
  mem_wall y hy := by
    have H := hf.map_mem_wall_iff hg hgf hy.1
    exact .trans ⟨fun hw => (H.2 ⟨hw, hy.1.2⟩).1, fun hw => (H.1 ⟨hw, (hf.mapsTo y hy.1).2⟩).1⟩
      (h.mem_wall _ hy.2)
  mem_smooth k c hc := by
    have H := hf.map_mem_smooth_iff (c := c) hg hgf fun v hv => (hc v hv).1
    exact .trans ⟨fun hs => (H.2 ⟨hs, fun v hv => (hc v hv).1.2⟩).1,
      fun hs => (H.1 ⟨hs, fun v hv => (hf.mapsTo _ (hc v hv).1).2⟩).1⟩
        (h.mem_smooth k (c.map f) fun v hv => (hc v hv).2)

/-- **Conically smooth families have coordinates**, countably many systems of them. -/
theorem IsConicallySmooth.exists_isCharts (hY : Y.IsConicallySmooth) :
    ∃ O : ℕ → Set (P.Places 0), Y.space ⊆ ⋃ i, O i ∧
      ∀ i, ∃ m ∈ wallModels, ∃ t κ, Y.IsChart True m (O i) t κ := by
  obtain ⟨O, hO, H⟩ := hY.exists_charts
  choose h₁ m hm O' h₂ f g hf hg hgf hfg using H
  refine ⟨_, fun x hx => ?_, fun i => ⟨m i, hm i, _, _,
    isChart_basic.comp (h₁ i) (h₂ i) (hf i) (hg i) (hgf i) (hfg i)⟩⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hO hx)
  exact mem_iUnion.2 ⟨i, ⟨hx, hi⟩, ((hf i).mapsTo x ⟨hx, hi⟩).1⟩

/-- Every point of a conically smooth family has coordinates. -/
theorem IsConicallySmooth.exists_isChart (hY : Y.IsConicallySmooth) (hx : x ∈ Y.space) :
    ∃ m ∈ wallModels, ∃ O t κ, x ∈ O ∧ Y.IsChart True m O t κ := by
  obtain ⟨O, hO, H⟩ := hY.exists_isCharts
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hO hx)
  obtain ⟨m, hm, t, κ, h⟩ := H i
  exact ⟨m, hm, O i, t, κ, hi, h⟩

/-- The heights of the standard manifold near a point of the wall do not depend on the
coordinates. -/
theorem IsChart.eq_of_mem_wall (h : X.IsChart True m O t κ) (hm : m ∈ wallModels) (hx : x ∈ O)
    (hxw : x ∈ X.wall) {O' : Set (P.Places 0)} {t' : P.Places 0 → Fin 3 → ℝ}
    {κ' : (Fin 3 → ℝ) × P.Point → P.Places 0} (h' : X.IsChart True (univ, {0}) O' t' κ')
    (hx' : x ∈ O') : m = (univ, {0}) := by
  by_contra hne
  obtain ⟨hm₂, hm₁, σ, hσ⟩ :
      m.2 = {0} ∧ Convex ℝ m.1 ∧ ∃ σ : ℤˣ, ∀ a ∈ m.1, a ≠ 0 → 0 < (σ : ℤ) * a := by
    simp only [wallModels, mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact absurd ((h.mem_wall x hx).1 hxw) (notMem_empty _)
    · exact absurd rfl hne
    · exact ⟨rfl, convex_Ici 0, 1, fun a ha ha' => by simpa using lt_of_le_of_ne ha ha'.symm⟩
    · exact ⟨rfl, convex_Iic 0, -1, fun a ha ha' => by simpa using lt_of_le_of_ne ha ha'⟩
    · exact ⟨rfl, convex_singleton 0, 1, fun a ha ha' => absurd ha ha'⟩
  obtain ⟨r, hr, H⟩ : ∃ r > 0, ∀ y ∈ Metric.ball (t x) r, y 2 ∈ m.1 →
      κ (y, x.1.1) ∈ O' ∧ κ (y, x.1.1) ∈ O ∧ t (κ (y, x.1.1)) = y ∧ (κ (y, x.1.1)).1.1 = x.1.1 := by
    have h₁ := (h.eventually_mem hx h'.isOpen hx').and (h.right_inv x hx)
    rw [nhds_prod_eq] at h₁
    obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.1 h₁.curry
    exact ⟨r, hr, fun y hy hym => ⟨(H y hy).self_of_nhds.1 hym, (H y hy).self_of_nhds.2 hym⟩⟩
  -- near `x` there are points on both sides of the wall
  have hx₀ : t' x 2 = 0 := (h'.mem_wall x hx').1 hxw
  have h₂ : ∀ᶠ u in 𝓝 (0 : ℝ), ∃ p ∈ O, p ∈ O' ∧ t p ∈ Metric.ball (t x) r ∧ p.1.1 = x.1.1 ∧
      t' p 2 = u := by
    have h₁ := (h'.eventually_mem hx' (h.isOpen_inter_preimage
      (Metric.isOpen_ball.prod isOpen_univ : _root_.IsOpen (Metric.ball (t x) r ×ˢ univ)))
        ⟨hx, Metric.mem_ball_self hr, mem_univ _⟩).and (h'.right_inv x hx')
    have hg : Tendsto (fun u : ℝ => (Function.update (t' x) 2 u, x.1.1)) (𝓝 0)
        (𝓝 (t' x, x.1.1)) := by
      have : Continuous fun u : ℝ => (Function.update (t' x) 2 u, x.1.1) := by fun_prop
      simpa only [← hx₀, Function.update_eq_self] using this.tendsto (t' x 2)
    filter_upwards [hg.eventually h₁] with u hu
    have hu' := hu.2 (mem_univ _)
    exact ⟨_, (hu.1 (mem_univ _)).1, hu'.1, (hu.1 (mem_univ _)).2.1, hu'.2.2, by
      rw [hu'.2.1, Function.update_self]⟩
  obtain ⟨δ, hδ, H'⟩ := Metric.eventually_nhds_iff_ball.1 h₂
  have hδ' : δ / 2 ∈ Metric.ball (0 : ℝ) δ ∧ -(δ / 2) ∈ Metric.ball (0 : ℝ) δ := by
    simp [abs_of_pos hδ, hδ]
  obtain ⟨p, hp, hp', hpr, hps, hpt⟩ := H' _ hδ'.2
  obtain ⟨q, hq, hq', hqr, hqs, hqt⟩ := H' _ hδ'.1
  -- a path from one to the other off the wall
  have hoff {y : P.Places 0} (hy : y ∈ O) (hy' : y ∈ O') (h0 : t' y 2 ≠ 0) :
      t y 2 ∈ m.1 ∧ 0 < (σ : ℤ) * t y 2 := by
    refine ⟨(h.left_inv y hy).1, hσ _ (h.left_inv y hy).1 fun h₀ => h0 ?_⟩
    exact (h'.mem_wall y hy').1 ((h.mem_wall y hy).2 (hm₂ ▸ h₀))
  let pr : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 2
  obtain ⟨c, hc, hcN, hcI, hc₀, hc₁⟩ := h.exists_path (s := x.1.1) (σ := σ) (p := p) (q := q)
    (N := Metric.ball (t x) r ∩ {y | y 2 ∈ m.1 ∧ 0 < (σ : ℤ) * y 2})
    ((convex_ball _ _).inter ((hm₁.linear_preimage pr).inter
      ((convex_Ioi (0 : ℝ)).linear_preimage (((σ : ℤ) : ℝ) • pr))))
    (fun y hy => (H y hy.1 hy.2.1).2) (fun y hy => hy.2.2) hp hq hps hqs
    ⟨hpr, hoff hp hp' (by rw [hpt]; linarith)⟩ ⟨hqr, hoff hq hq' (by rw [hqt]; linarith)⟩
  have hcO' : ∀ v ∈ c.domain, c.point v ∈ O' := fun v hv => by
    obtain ⟨y, hy, e⟩ := hcN v hv
    exact e ▸ (H y hy.1 hy.2.1).1
  have hcont : ContinuousOn (fun u : ℝ => t' (c.point fun _ => u) 2) (Icc 0 1) := by
    have h₀ := ((h'.mem_smooth 1 c hcO').1 hc).1.continuousOn
    exact (continuous_apply 2).comp_continuousOn (h₀.comp (by fun_prop) hcI)
  obtain ⟨u, hu, hu₀⟩ := intermediate_value_Icc zero_le_one hcont (by
    rw [hc₀, hc₁, hpt, hqt]
    constructor <;> linarith : (0 : ℝ) ∈ _)
  obtain ⟨y, hy, e⟩ := hcN _ (hcI u hu)
  have h₃ := (h'.mem_wall _ (hcO' _ (hcI u hu))).2 hu₀
  rw [e] at h₃
  have h₄ := (h.mem_wall _ (H y hy.1 hy.2.1).2.1).1 h₃
  rw [hm₂, (H y hy.1 hy.2.1).2.2.1] at h₄
  exact hy.2.2.ne' (by rw [h₄, mul_zero])

end HigherFusion.SmoothSpace

end
