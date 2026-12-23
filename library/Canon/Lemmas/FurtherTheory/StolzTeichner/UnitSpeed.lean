import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Closed curves of unit speed

A compact Hausdorff space with charts to the real line that differ by translations consists of
finitely many closed curves of unit speed.

## Main results

* `FurtherTheory.DifferByTranslations.exists_closedCurves`
-/

open Set Filter Topology

namespace FurtherTheory

variable {X ι : Type*} [TopologicalSpace X] {e : ι → OpenPartialHomeomorph X ℝ}

/-- The charts `e i` to the real line differ by translations. -/
def DifferByTranslations (e : ι → OpenPartialHomeomorph X ℝ) : Prop :=
  ∀ i j x, x ∈ (e i).source → x ∈ (e j).source → ∀ᶠ y in 𝓝 x, e j y - e i y = e j x - e i x

/-- The curve `γ` has unit speed at `t` in the charts `e i`. -/
def IsUnitSpeed (e : ι → OpenPartialHomeomorph X ℝ) (γ : ℝ → X) (t : ℝ) : Prop :=
  ∀ i, γ t ∈ (e i).source → ∀ᶠ r in 𝓝 t, γ r ∈ (e i).source ∧ e i (γ r) = e i (γ t) + (r - t)

/-- A curve of unit speed maps neighbourhoods to neighbourhoods. -/
theorem map_nhds_eq_of_eventually {γ : ℝ → X} {t : ℝ} {i : ι} (hi : γ t ∈ (e i).source)
    (h : ∀ᶠ r in 𝓝 t, γ r ∈ (e i).source ∧ e i (γ r) = e i (γ t) + (r - t)) :
    map γ (𝓝 t) = 𝓝 (γ t) := by
  let τ : ℝ ≃ₜ ℝ := (Homeomorph.subRight t).trans (Homeomorph.addLeft (e i (γ t)))
  have h' : γ =ᶠ[𝓝 t] (e i).symm ∘ τ := h.mono fun r hr => by
    rw [Function.comp_apply, show τ r = _ from hr.2.symm, (e i).left_inv hr.1]
  have hτ : τ t = e i (γ t) := (congrArg (e i (γ t) + ·) (sub_self t)).trans (add_zero _)
  rw [map_congr h', ← map_map, τ.map_nhds_eq, hτ, (e i).symm_map_nhds_eq hi]

/-- It suffices to see in one chart that a curve has unit speed. -/
theorem DifferByTranslations.isUnitSpeed (he : DifferByTranslations e) {γ : ℝ → X} {t : ℝ} {i : ι}
    (hi : γ t ∈ (e i).source)
    (h : ∀ᶠ r in 𝓝 t, γ r ∈ (e i).source ∧ e i (γ r) = e i (γ t) + (r - t)) :
    IsUnitSpeed e γ t := fun j hj => by
  have hγ : Tendsto γ (𝓝 t) (𝓝 (γ t)) := (map_nhds_eq_of_eventually hi h).le
  filter_upwards [h, hγ.eventually ((e j).open_source.mem_nhds hj), hγ.eventually (he i j _ hi hj)]
    with r h₁ h₂ h₃
  exact ⟨h₂, by linarith⟩

/-- Two curves of unit speed that meet agree. -/
theorem eqOn_of_isUnitSpeed [T2Space X] (hX : ∀ x, ∃ i, x ∈ (e i).source) {γ γ' : ℝ → X}
    {I : Set ℝ} (hI : IsPreconnected I) (h : ∀ t ∈ I, IsUnitSpeed e γ t)
    (h' : ∀ t ∈ I, IsUnitSpeed e γ' t) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : γ s = γ' s) :
    γ t = γ' t := by
  refine (hI.induction₂ (fun s t => γ s = γ' s ↔ γ t = γ' t) (fun s hs => ?_)
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hs ht).1 hst
  refine eventually_nhdsWithin_of_eventually_nhds ?_
  obtain ⟨i, hi⟩ := hX (γ s)
  obtain ⟨j, hj⟩ := hX (γ' s)
  by_cases hst : γ s = γ' s
  · filter_upwards [h s hs i hi, h' s hs i (hst ▸ hi)] with t h₁ h₂
    exact iff_of_true hst ((e i).injOn h₁.1 h₂.1 (by rw [h₁.2, h₂.2, hst]))
  · obtain ⟨U, V, hU, hV, hsU, hsV, hUV⟩ := t2_separation hst
    have hγ : Tendsto γ (𝓝 s) (𝓝 (γ s)) := (map_nhds_eq_of_eventually hi (h s hs i hi)).le
    have hγ' : Tendsto γ' (𝓝 s) (𝓝 (γ' s)) := (map_nhds_eq_of_eventually hj (h' s hs j hj)).le
    filter_upwards [hγ (hU.mem_nhds hsU), hγ' (hV.mem_nhds hsV)] with t h₁ h₂
    exact iff_of_false hst fun h => disjoint_left.1 hUV h₁ (h ▸ h₂)

theorem continuous_of_isUnitSpeed (hX : ∀ x, ∃ i, x ∈ (e i).source) {γ : ℝ → X}
    (h : ∀ t, IsUnitSpeed e γ t) : Continuous γ := continuous_iff_continuousAt.2 fun t => by
  obtain ⟨i, hi⟩ := hX (γ t)
  exact (map_nhds_eq_of_eventually hi (h t i hi)).le

/-- On a compact space all charts contain intervals of the same length. -/
theorem exists_ball_subset_target [CompactSpace X] (hX : ∀ x, ∃ i, x ∈ (e i).source) :
    ∃ δ > 0, ∀ x, ∃ i, x ∈ (e i).source ∧ Metric.ball (e i x) δ ⊆ (e i).target := by
  have h : ∃ δ > 0, ∀ x ∈ (univ : Set X), ∃ i, x ∈ (e i).source ∧
      Metric.ball (e i x) δ ⊆ (e i).target := by
    refine isCompact_univ.induction_on ⟨1, one_pos, fun _ h => h.elim⟩
      (fun s t hst ⟨δ, hδ, h⟩ => ⟨δ, hδ, fun x hx => h x (hst hx)⟩)
      (fun s t ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩ => ⟨min δ δ', lt_min hδ hδ', ?_⟩) fun x _ => ?_
    · rintro x (hx | hx)
      · exact (h x hx).imp fun i hi =>
          ⟨hi.1, (Metric.ball_subset_ball (min_le_left _ _)).trans hi.2⟩
      · exact (h' x hx).imp fun i hi =>
          ⟨hi.1, (Metric.ball_subset_ball (min_le_right _ _)).trans hi.2⟩
    · obtain ⟨i, hi⟩ := hX x
      obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 (e i).open_target _ ((e i).map_source hi)
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (inter_mem ((e i).open_source.mem_nhds hi)
        ((e i).continuousAt hi (Metric.ball_mem_nhds _ (half_pos hδ)))), δ / 2, half_pos hδ, ?_⟩
      rintro y ⟨hy, hy'⟩
      refine ⟨i, hy, (Metric.ball_subset_ball' ?_).trans h⟩
      linarith [Metric.mem_ball.1 (show e i y ∈ Metric.ball _ _ from hy')]
  exact h.imp fun δ hδ => ⟨hδ.1, fun x => hδ.2 x trivial⟩

/-- On a compact Hausdorff space with charts to the line that differ by translations the line acts
with unit speed. -/
theorem DifferByTranslations.exists_addAction [CompactSpace X] [T2Space X]
    (he : DifferByTranslations e) (hX : ∀ x, ∃ i, x ∈ (e i).source) :
    ∃ _ : AddAction ℝ X, ∀ (x : X) (t : ℝ), IsUnitSpeed e (· +ᵥ x) t := by
  obtain ⟨δ, hδ, hδX⟩ := exists_ball_subset_target hX
  choose i hi hiδ using hδX
  let c (x : X) (t : ℝ) : X := (e (i x)).symm (e (i x) x + t)
  have hct {x t} (ht : |t| < δ) : e (i x) x + t ∈ (e (i x)).target :=
    hiδ x (by rwa [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left])
  have hc0 (x) : c x 0 = x := by
    simp only [c, add_zero, (e (i x)).left_inv (hi x)]
  have hc {x t} (ht : |t| < δ) : IsUnitSpeed e (c x) t := by
    refine he.isUnitSpeed ((e (i x)).map_target (hct ht)) ?_
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht)] with r hr
    refine ⟨(e (i x)).map_target (hct hr), ?_⟩
    simp only [c, (e (i x)).right_inv (hct hr), (e (i x)).right_inv (hct ht)]
    ring
  have hshift {γ : ℝ → X} {s t : ℝ} (h : IsUnitSpeed e γ (s + t)) :
      IsUnitSpeed e (fun t => γ (s + t)) t := fun j hj => by
    filter_upwards [(continuous_const_add s).continuousAt.eventually (h j hj)] with r hr
    exact ⟨hr.1, hr.2.trans (by ring)⟩
  have hcadd {x s t} (hs : |s| < δ) (ht : |t| < δ) (hst : |s + t| < δ) :
      c (c x s) t = c x (s + t) := by
    have hI := (ordConnected_Ioo (a := -δ) (b := δ)).inter
      (ordConnected_Ioo (a := -δ - s) (b := δ - s))
    refine eqOn_of_isUnitSpeed hX hI.isPreconnected (fun r hr => hc (abs_lt.2 hr.1))
      (fun r hr => hshift (hc (abs_lt.2 ⟨by linarith [hr.2.1], by linarith [hr.2.2]⟩)))
      (s := 0) ⟨abs_lt.1 (by rwa [abs_zero]), ?_⟩ ⟨abs_lt.1 ht, ?_⟩ (by rw [hc0, add_zero])
    · constructor <;> linarith [abs_lt.1 hs]
    · constructor <;> linarith [abs_lt.1 hst]
  let h := δ / 2
  have hh : 0 < h := half_pos hδ
  have hhδ : |h| < δ := by rw [abs_of_pos hh]; exact half_lt_self hδ
  have hhδ' : |-h| < δ := by rwa [abs_neg]
  let σ : Equiv.Perm X :=
    { toFun := fun x => c x h
      invFun := fun x => c x (-h)
      left_inv := fun x =>
        (hcadd hhδ hhδ' (by simpa using hδ)).trans (by rw [add_neg_cancel, hc0])
      right_inv := fun x =>
        (hcadd hhδ' hhδ (by simpa using hδ)).trans (by rw [neg_add_cancel, hc0]) }
  let γ (x : X) (t : ℝ) : X := c ((σ ^ ⌊t / h⌋) x) (-(⌊t / h⌋ * h) + t)
  have hfloor (t : ℝ) : |-(⌊t / h⌋ * h) + t| < h := by
    have h₁ := (le_div_iff₀ hh).1 (Int.floor_le (t / h))
    have h₂ := (div_lt_iff₀ hh).1 (Int.lt_floor_add_one (t / h))
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have key (x : X) {t : ℝ} {n : ℤ} (hn : |-(n * h) + t| < h) :
      γ x t = c ((σ ^ n) x) (-(n * h) + t) := by
    have h₁ := (le_div_iff₀ hh).1 (Int.floor_le (t / h))
    have h₂ := (div_lt_iff₀ hh).1 (Int.lt_floor_add_one (t / h))
    obtain ⟨h₃, h₄⟩ := abs_lt.1 hn
    have h₅ : (n : ℝ) < ⌊t / h⌋ + 2 := lt_of_mul_lt_mul_right (by linarith) hh.le
    have h₆ : (⌊t / h⌋ : ℝ) < n + 1 := lt_of_mul_lt_mul_right (by linarith) hh.le
    norm_cast at h₅ h₆
    obtain rfl | hm : n = ⌊t / h⌋ ∨ n = 1 + ⌊t / h⌋ := by omega
    · rfl
    · have hm' : h + (-(n * h) + t) = -(⌊t / h⌋ * h) + t := by rw [hm]; push_cast; ring
      refine Eq.trans ?_ ((hcadd (x := (σ ^ ⌊t / h⌋) x) hhδ (hn.trans (half_lt_self hδ))
        (hm' ▸ (hfloor t).trans (half_lt_self hδ))).symm.trans ?_)
      · rw [hm']
      · rw [hm, zpow_one_add]
        rfl
  have hγ (x : X) (t : ℝ) : IsUnitSpeed e (γ x) t := by
    have h₁ : IsUnitSpeed e (fun r => c ((σ ^ ⌊t / h⌋) x) (-(⌊t / h⌋ * h) + r)) t :=
      hshift (hc ((hfloor t).trans (half_lt_self hδ)))
    have h₂ : ∀ᶠ r in 𝓝 t, |-(⌊t / h⌋ * h) + r| < h :=
      (continuous_const_add _).abs.continuousAt.eventually (gt_mem_nhds (hfloor t))
    intro j hj
    filter_upwards [h₁ j hj, h₂] with r h₁ h₂
    rw [key x h₂]
    exact h₁
  have hγ0 (x : X) : γ x 0 = x := by
    simp [γ, hc0]
  exact ⟨{
    vadd := fun t x => γ x t
    zero_vadd := hγ0
    add_vadd := fun s t x => (congrArg (γ x) (add_comm s t)).trans (eqOn_of_isUnitSpeed hX
      isPreconnected_univ (fun r _ => hshift (hγ x (t + r))) (fun r _ => hγ (γ x t) r)
        (mem_univ 0) (mem_univ s) (by rw [add_zero, hγ0])) }, hγ⟩

/-- A compact Hausdorff space with charts to the line that differ by translations consists of
finitely many closed curves of unit speed. -/
theorem DifferByTranslations.exists_closedCurves [CompactSpace X] [T2Space X]
    (he : DifferByTranslations e) (hX : ∀ x, ∃ i, x ∈ (e i).source) :
    ∃ (k : ℕ) (ℓ : Fin k → ℝ) (γ : Fin k → ℝ → X), (∀ i, 0 < ℓ i ∧ ∀ t, γ i (t + ℓ i) = γ i t) ∧
      BijOn (fun p : Fin k × ℝ => γ p.1 p.2) {p | p.2 ∈ Ico 0 (ℓ p.1)} univ ∧
        ∀ i t, IsUnitSpeed e (γ i) t := by
  obtain ⟨_, hγ⟩ := he.exists_addAction hX
  have hopen (x : X) : IsOpenMap ((· +ᵥ x) : ℝ → X) := isOpenMap_iff_nhds_le.2 fun t => by
    obtain ⟨i, hi⟩ := hX (t +ᵥ x)
    exact (map_nhds_eq_of_eventually hi (hγ x t i hi)).ge
  have hclosed (x : X) : IsClosed (AddAction.orbit ℝ x) := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
    filter_upwards [(hopen y).isOpen_range.mem_nhds ⟨0, zero_vadd ℝ y⟩] with z hz hz'
    exact hy (AddAction.orbit_eq_iff.1 ((AddAction.orbit_eq_iff.2 hz).symm.trans
      (AddAction.orbit_eq_iff.2 hz')))
  have hleast (x : X) : ∃ ℓ, IsLeast {t | t ∈ AddAction.stabilizer ℝ x ∧ 0 < t} ℓ := by
    obtain ⟨i, hi⟩ := hX ((0 : ℝ) +ᵥ x)
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (hγ x 0 i hi)
    refine AddSubgroup.exists_isLeast_pos (fun hbot => ?_) hε (disjoint_left.2 fun t ht ht' => ?_)
    · have hinj : Function.Injective ((· +ᵥ x) : ℝ → X) := fun s t hst => by
        have : -t + s ∈ AddAction.stabilizer ℝ x := by
          rw [AddAction.mem_stabilizer_iff, add_vadd, show s +ᵥ x = t +ᵥ x from hst, neg_vadd_vadd]
        rw [hbot, AddSubgroup.mem_bot] at this
        linarith
      exact not_compactSpace_iff.2 inferInstance (Topology.IsClosedEmbedding.compactSpace
        ⟨(IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_of_isUnitSpeed hX (hγ x))
          hinj (hopen x)).isEmbedding,
          hclosed x⟩)
    · have h' : e i (t +ᵥ x) = e i ((0 : ℝ) +ᵥ x) + (t - 0) :=
        (h (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht'.1]; exact ht'.2)).2
      rw [show t +ᵥ x = x from ht, zero_vadd, sub_zero, left_eq_add] at h'
      exact ht'.1.ne' h'
  have hfin : Finite (AddAction.orbitRel.Quotient ℝ X) := by
    let := AddAction.orbitRel ℝ X
    have : DiscreteTopology (Quotient (AddAction.orbitRel ℝ X)) := by
      refine discreteTopology_iff_isOpen_singleton.2 (Quotient.ind fun x => ?_)
      refine isOpen_coinduced.2 ((congrArg IsOpen ?_).mpr (hopen x).isOpen_range)
      ext y
      exact Quotient.eq.trans AddAction.orbitRel_apply
    exact finite_of_compact_of_discrete
  choose ℓ hℓ using hleast
  let q := (Finite.equivFin (AddAction.orbitRel.Quotient ℝ X)).symm
  have hlt {x : X} {s t : ℝ} (hs : 0 ≤ s) (ht : t < ℓ x) (hst : s < t) :
      s +ᵥ x ≠ t +ᵥ x := fun h => by
    have h' : -s + t ∈ AddAction.stabilizer ℝ x := by
      rw [AddAction.mem_stabilizer_iff, add_vadd, ← h, neg_vadd_vadd]
    linarith [(hℓ x).2 ⟨h', by linarith⟩]
  refine ⟨_, fun i => ℓ (q i).out, fun i t => t +ᵥ (q i).out, fun i => ⟨(hℓ _).1.2, fun t => ?_⟩,
    ⟨mapsTo_univ _ _, ?_, fun y _ => ?_⟩, fun i t => hγ _ t⟩
  · exact (add_vadd _ _ _).trans (congrArg (t +ᵥ ·) (hℓ (q i).out).1.1)
  · rintro ⟨i, s⟩ hs ⟨j, t⟩ ht (h : s +ᵥ (q i).out = t +ᵥ (q j).out)
    have h' : AddAction.orbitRel ℝ X (q i).out (q j).out :=
      ⟨-s + t, (add_vadd _ _ _).trans (by rw [← h, neg_vadd_vadd])⟩
    obtain rfl : i = j := q.injective
      ((q i).out_eq.symm.trans ((Quotient.sound h').trans (q j).out_eq))
    rcases lt_trichotomy s t with hst | rfl | hst
    exacts [(hlt hs.1 ht.2 hst h).elim, rfl, (hlt ht.1 hs.2 hst h.symm).elim]
  · obtain ⟨i, hi⟩ := q.surjective (Quotient.mk _ y)
    obtain ⟨t, ht⟩ : AddAction.orbitRel ℝ X y (q i).out :=
      Quotient.exact (hi.symm.trans (q i).out_eq.symm)
    have hℓi := hℓ (q i).out
    refine ⟨(i, toIcoMod hℓi.1.2 0 t), toIcoMod_mem_Ico' _ t, ?_⟩
    rw [← toIcoMod_add_toIcoDiv_zsmul hℓi.1.2 0 t] at ht
    refine Eq.trans ?_ ht
    exact (congrArg (_ +ᵥ ·) (zsmul_mem hℓi.1.1 _)).symm.trans (add_vadd _ _ _).symm

end FurtherTheory
