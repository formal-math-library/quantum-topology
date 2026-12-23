/-
The space of local geodesics from a point and the lifting of paths to it.
-/
import Canon.Lemmas.Geometry.Metric.HypConvex.LocalGeodesic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.IsLocalHomeomorph

/-!
# The endpoint map of the local geodesics from a point

In a complete space with hyperbolically convex balls the local geodesics from a point `p`, with
the uniform distance, form a complete space whose endpoint map is a local isometry, and through
this map every path lifts.

## Main results

* `HypConvex.GeoFrom.exists_chart`: the endpoint map is isometric near each local geodesic.
* `HypConvex.GeoFrom.completeSpace`.
* `HypConvex.GeoFrom.exists_lift_path`: every path lifts.
-/

open Real Set Metric Filter
open scoped Topology unitInterval

namespace HypConvex

variable {X : Type*} [MetricSpace X]

/-- The local geodesics from `p`, parametrised by `[0, 1]`. -/
abbrev GeoFrom (p : X) :=
  {c : C(I, X) // IsGeoOn (IccExtend zero_le_one c) 0 1 ∧ c 0 = p}

namespace GeoFrom

variable {p : X}

/-- The other end of a local geodesic. -/
def endPt (c : GeoFrom p) : X :=
  c.1 1

/-- A local geodesic as a function on the reals. -/
noncomputable def toFun (c : GeoFrom p) : ℝ → X :=
  IccExtend zero_le_one c.1

theorem toFun_coe (c : GeoFrom p) (t : I) : c.toFun t = c.1 t :=
  IccExtend_val _ _ t

theorem toFun_zero (c : GeoFrom p) : c.toFun 0 = p :=
  (c.toFun_coe 0).trans c.2.2

theorem toFun_one (c : GeoFrom p) : c.toFun 1 = c.endPt :=
  c.toFun_coe 1

theorem isGeoOn (c : GeoFrom p) : IsGeoOn c.toFun 0 1 :=
  c.2.1

theorem continuous_endPt : Continuous (endPt (p := p)) :=
  (continuous_eval_const (1 : I)).comp continuous_subtype_val

/-- A local geodesic on `[0, 1]` from `p` as a point of the space. -/
noncomputable def mk (γ : ℝ → X) (h : IsGeoOn γ 0 1) (h0 : γ 0 = p) : GeoFrom p :=
  ⟨⟨fun t => γ t, continuousOn_iff_continuous_domRestrict.1 h.continuousOn⟩,
    let ⟨L, hL, hc⟩ := h
    ⟨⟨L, hL, hc.congr fun _ ht => (IccExtend_of_mem (f := fun t : I => γ t) _ ht).symm⟩, h0⟩⟩

theorem mk_toFun {γ : ℝ → X} (h : IsGeoOn γ 0 1) (h0 : γ 0 = p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (mk γ h h0).toFun t = γ t :=
  IccExtend_of_mem _ _ ht

variable (hloc : ∀ x : X, ∃ r, IsHypBall x r) [CompleteSpace X]
include hloc

/-- Near each local geodesic the endpoint map is an isometry onto a ball, and the distance to each
fraction of the time is at most that fraction of the distance of the ends. -/
theorem exists_chart (c : GeoFrom p) :
    ∃ ρ > 0, (∀ c' ∈ ball c ρ, ∀ c'' ∈ ball c ρ, dist c' c'' = dist c'.endPt c''.endPt ∧
        ∀ t ∈ Icc (0 : ℝ) 1, dist (c'.toFun t) (c''.toFun t) ≤ t * dist c'.endPt c''.endPt) ∧
      ∀ q ∈ ball c.endPt ρ, ∃ c' ∈ ball c ρ, c'.endPt = q := by
  obtain ⟨ρ, hρ, hball⟩ := exists_uniform_isHypBall hloc
    (isCompact_Icc.image_of_continuousOn c.isGeoOn.continuousOn)
  have hB : ∀ t ∈ Icc (0 : ℝ) 1, IsHypBall (c.toFun t) ρ := fun t ht =>
    hball _ (mem_image_of_mem _ ht)
  have hnear : ∀ c' ∈ ball c (ρ / 4), ∀ t ∈ Ioo (0 : ℝ) 1, c'.toFun t ∈ ball (c.toFun t) ρ :=
    fun c' hc' t ht => by
      have h : dist c'.1 c.1 < ρ / 4 := hc'
      have := ((ContinuousMap.dist_apply_le_dist (f := c'.1) (g := c.1)
        ⟨t, Ioo_subset_Icc_self ht⟩).trans_lt h)
      rw [← toFun_coe, ← toFun_coe] at this
      exact mem_ball.2 (this.trans (by linarith))
  refine ⟨ρ / 4, by positivity, fun c' hc' c'' hc'' => ?_, fun q hq => ?_⟩
  · have hle : ∀ t ∈ Icc (0 : ℝ) 1,
        dist (c'.toFun t) (c''.toFun t) ≤ t * dist c'.endPt c''.endPt := fun t ht => by
      have := c'.isGeoOn.dist_le_chord c''.isGeoOn zero_lt_one (fun s hs => ⟨_, ρ,
        hB s (Ioo_subset_Icc_self hs), hnear c' hc' s hs, hnear c'' hc'' s hs⟩) ht
      simpa [toFun_zero, toFun_one] using this
    refine ⟨le_antisymm ((ContinuousMap.dist_le dist_nonneg).2 fun t => ?_) ?_, hle⟩
    · rw [← toFun_coe, ← toFun_coe]
      exact (hle t t.2).trans (mul_le_of_le_one_left dist_nonneg t.2.2)
    · exact ContinuousMap.dist_apply_le_dist (f := c'.1) (g := c''.1) 1
  · obtain ⟨γ, hγ, h0, h1, hd⟩ := c.isGeoOn.exists_near zero_lt_one hB (x := p) (y := q)
      (by rw [toFun_zero, dist_self]; positivity) (by rw [toFun_one]; exact hq)
    refine ⟨mk γ hγ h0, ?_, h1⟩
    show dist (mk γ hγ h0).1 c.1 < ρ / 4
    refine (ContinuousMap.dist_lt_iff (by positivity)).2 fun t => ?_
    rw [← toFun_coe, ← toFun_coe, mk_toFun hγ h0 t.2]
    exact hd t t.2

/-- The endpoint map is a local homeomorphism. -/
theorem isLocalHomeomorph_endPt : IsLocalHomeomorph (endPt (p := p)) := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun c => ?_
  obtain ⟨ρ, hρ, hiso, hsurj⟩ := exists_chart hloc c
  refine ⟨ball c ρ, ball_mem_nhds c hρ, ⟨(Isometry.of_dist_eq
    (f := (ball c ρ).domRestrict (endPt (p := p))) fun a b => (hiso a a.2 b b.2).1.symm).isEmbedding, ?_⟩⟩
  have : range ((ball c ρ).domRestrict (endPt (p := p))) = ball c.endPt ρ := by
    refine subset_antisymm ?_ fun q hq => ?_
    · rintro _ ⟨⟨a, ha⟩, rfl⟩
      rw [mem_ball, domRestrict_apply, ← (hiso a ha c (mem_ball_self hρ)).1]
      exact ha
    · obtain ⟨a, ha, e⟩ := hsurj q hq
      exact ⟨⟨a, ha⟩, e⟩
  rw [this]
  exact isOpen_ball

/-- The space of local geodesics from a point is complete. -/
theorem completeSpace : CompleteSpace (GeoFrom p) := by
  refine IsClosed.completeSpace_coe (hs := ?_)
  refine IsSeqClosed.isClosed fun u c hu hlim => ⟨?_, ?_⟩
  swap
  · exact tendsto_nhds_unique (((continuous_eval_const (0 : I)).tendsto c).comp hlim)
      (tendsto_const_nhds.congr fun n => ((hu n).2).symm)
  have happ : ∀ t : ℝ, Tendsto (fun n => IccExtend zero_le_one (u n) t) atTop
      (𝓝 (IccExtend zero_le_one c t)) := fun t =>
    ((continuous_eval_const (projIcc 0 1 zero_le_one t)).tendsto c).comp hlim
  choose L hL hsp using fun n => (hu n).1
  -- on a short interval the approximants are segments in one ball
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ᶠ n in atTop,
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, |s - t| ≤ δ → |s' - t| ≤ δ →
        dist (IccExtend zero_le_one (u n) s) (IccExtend zero_le_one (u n) s') = L n * |s - s'| := by
    intro t ht
    obtain ⟨r, hr⟩ := hloc (IccExtend zero_le_one c t)
    have hc : Continuous (IccExtend zero_le_one c) := c.continuous.Icc_extend'
    obtain ⟨η, hη, hηd⟩ := Metric.continuous_iff.1 hc t (r / 2) (half_pos hr.pos)
    refine ⟨η / 2, half_pos hη, ?_⟩
    filter_upwards [Metric.tendsto_nhds.1 hlim (r / 2) (half_pos hr.pos)] with n hn
    set a := max 0 (t - η / 2) with ha
    set b := min 1 (t + η / 2) with hb
    have hab : a < b := max_lt (lt_min zero_lt_one (by linarith [ht.1]))
      (lt_min (by linarith [ht.2]) (by linarith))
    have hm : MapsTo (IccExtend zero_le_one (u n)) (Icc a b)
        (ball (IccExtend zero_le_one c t) r) := fun s hs => by
      have h1 : dist (IccExtend zero_le_one (u n) s) (IccExtend zero_le_one c s) < r / 2 :=
        (ContinuousMap.dist_apply_le_dist _).trans_lt hn
      have h2 := hηd s (by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right 0 (t - η / 2), hs.1],
          by linarith [min_le_right 1 (t + η / 2), hs.2]⟩)
      have h3 := dist_triangle (IccExtend zero_le_one (u n) s) (IccExtend zero_le_one c s)
        (IccExtend zero_le_one c t)
      exact mem_ball.2 (by linarith)
    have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    obtain ⟨hs, hlen⟩ := ((hsp n).mono hsub).isSegment hab hr hm
    intro s hs0 s' hs0' hst hst'
    have hin : ∀ τ ∈ Icc (0 : ℝ) 1, |τ - t| ≤ η / 2 → τ ∈ Icc a b := fun τ hτ hτt =>
      ⟨max_le hτ.1 (by linarith [(abs_le.1 hτt).1]), le_min hτ.2 (by linarith [(abs_le.1 hτt).2])⟩
    have hdiv : ∀ τ ∈ Icc a b, (τ - a) / (b - a) ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
      ⟨div_nonneg (sub_nonneg.2 hτ.1) (sub_nonneg.2 hab.le),
        (div_le_one (sub_pos.2 hab)).2 (sub_le_sub_right hτ.2 a)⟩
    have e := hs.dist_eq _ (hdiv s (hin s hs0 hst)) _ (hdiv s' (hin s' hs0' hst'))
    simp only [div_mul_cancel₀ _ (sub_pos.2 hab).ne', add_sub_cancel] at e
    rw [e, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (sub_pos.2 hab), ← hlen]
    field_simp [(sub_pos.2 hab).ne']
  -- the speeds converge
  obtain ⟨δ, hδ, hev⟩ := hseg 0 ⟨le_rfl, zero_le_one⟩
  set d := min δ 1 with hd
  have hd0 : 0 < d := lt_min hδ one_pos
  set L₀ := dist (IccExtend zero_le_one c 0) (IccExtend zero_le_one c d) / d with hL₀
  have hLlim : Tendsto L atTop (𝓝 L₀) := by
    refine (((happ 0).dist (happ d)).div_const d).congr' (hev.mono fun n h => ?_)
    have e := h 0 ⟨le_rfl, zero_le_one⟩ d ⟨hd0.le, min_le_right _ _⟩ (by simpa using hδ.le)
      (by rw [sub_zero, abs_of_pos hd0]; exact min_le_left _ _)
    rw [zero_sub, abs_neg, abs_of_pos hd0] at e
    rw [e, mul_div_cancel_right₀ _ hd0.ne']
  refine ⟨L₀, div_nonneg dist_nonneg hd0.le, fun t ht => ?_⟩
  obtain ⟨δ', hδ', hev'⟩ := hseg t ht
  refine ⟨δ', hδ', fun s hs s' hs' h1 h2 => ?_⟩
  exact tendsto_nhds_unique ((happ s).dist (happ s'))
    ((hLlim.mul_const _).congr' (hev'.mono fun n h => (h s hs s' hs' h1.le h2.le).symm))

/-- Lifts of a path on a preconnected set agree if they agree at one point. -/
theorem eqOn_of_lifts {A : Type*} [TopologicalSpace A] {S : Set A} (hS : IsPreconnected S)
    {g g' : A → GeoFrom p} (hg : ContinuousOn g S) (hg' : ContinuousOn g' S)
    (he : EqOn (endPt ∘ g) (endPt ∘ g') S) {a : A} (ha : a ∈ S) (haa : g a = g' a) :
    EqOn g g' S :=
  (T2Space.isSeparatedMap _).eqOn_of_comp_eqOn (isLocalHomeomorph_endPt hloc).isLocallyInjective
    hS hg hg' he ha haa

/-- A Lipschitz path lifts from every local geodesic to its start. -/
theorem exists_lift_lipschitz {γ : ℝ → X} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, dist (γ s) (γ s') ≤ K * |s - s'|)
    (e : GeoFrom p) (he : e.endPt = γ 0) :
    ∃ Γ : ℝ → GeoFrom p, ContinuousOn Γ (Icc 0 1) ∧ Γ 0 = e ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (Γ s).endPt = γ s := by
  set S := {s ∈ Icc (0 : ℝ) 1 | ∃ Γ : ℝ → GeoFrom p, Γ 0 = e ∧
    (∀ u ∈ Icc 0 s, (Γ u).endPt = γ u) ∧
      ∀ u ∈ Icc 0 s, ∀ u' ∈ Icc 0 s, dist (Γ u) (Γ u') ≤ K * |u - u'|} with hS
  have hlip : ∀ {Γ : ℝ → GeoFrom p} {s : ℝ},
      (∀ u ∈ Icc 0 s, ∀ u' ∈ Icc 0 s, dist (Γ u) (Γ u') ≤ K * |u - u'|) →
      ContinuousOn Γ (Icc 0 s) := fun {Γ s} h =>
    (LipschitzOnWith.of_dist_le_mul (K := K.toNNReal) fun u hu u' hu' => by
      rw [Real.coe_toNNReal _ hK0, Real.dist_eq]; exact h u hu u' hu').continuousOn
  have h0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, fun _ => e, rfl,
    fun u hu => by rw [le_antisymm hu.2 hu.1]; exact he,
    fun u _ u' _ => by simpa using mul_nonneg hK0 (abs_nonneg _)⟩
  have hbdd : BddAbove S := ⟨1, fun s hs => hs.1.2⟩
  obtain ⟨v, hv, hvlim, hvS⟩ := exists_seq_tendsto_sSup ⟨0, h0⟩ hbdd
  set T := sSup S with hT
  have hT1 : T ≤ 1 := csSup_le ⟨0, h0⟩ fun s hs => hs.1.2
  have hT0 : 0 ≤ T := le_csSup hbdd h0
  choose Γ hΓ0 hΓe hΓd using fun n => (hvS n).2
  have hcoh : ∀ {n m}, n ≤ m → EqOn (Γ n) (Γ m) (Icc 0 (v n)) := fun {n m} h =>
    eqOn_of_lifts hloc isPreconnected_Icc (hlip (hΓd n))
      ((hlip (hΓd m)).mono (Icc_subset_Icc le_rfl (hv h)))
      (fun u hu => (hΓe n u hu).trans (hΓe m u ⟨hu.1, hu.2.trans (hv h)⟩).symm)
      ⟨le_rfl, (hvS n).1.1⟩ (by rw [hΓ0, hΓ0])
  have hcauchy : CauchySeq fun n => Γ n (v n) := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hvlim.cauchySeq (ε / (K + 1)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    rw [show Γ N (v N) = Γ n (v N) from hcoh hn ⟨(hvS N).1.1, le_rfl⟩]
    refine (hΓd n _ ⟨(hvS n).1.1, le_rfl⟩ _ ⟨(hvS N).1.1, hv hn⟩).trans_lt ?_
    have := hN n hn
    rw [Real.dist_eq, lt_div_iff₀ (by positivity)] at this
    linarith [abs_nonneg (v n - v N)]
  have := completeSpace (p := p) hloc
  obtain ⟨e', he'⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hend : e'.endPt = γ T := by
    refine tendsto_nhds_unique ((continuous_endPt.tendsto e').comp he') ?_
    refine (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => ?_) (?_ : Tendsto (fun n => K * |v n - T|) atTop (𝓝 0))))
    · show dist ((Γ n (v n)).endPt) (γ T) ≤ _
      rw [hΓe n _ ⟨(hvS n).1.1, le_rfl⟩]
      exact hK _ (hvS n).1 T ⟨hT0, hT1⟩
    · have h := ((hvlim.sub_const T).abs.const_mul K)
      simpa using h
  obtain ⟨ρ, hρ, hiso, hsurj⟩ := exists_chart hloc e'
  set η := ρ / (K + 1) with hη
  have hη0 : 0 < η := by positivity
  have hKη : K * η < ρ := by
    rw [hη, mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨n, hn, hn'⟩ := ((Metric.tendsto_nhds.1 hvlim η hη0).and
    (Metric.tendsto_nhds.1 he' ρ hρ)).exists
  set s' := min 1 (T + η) with hs'
  have hs'0 : 0 ≤ s' := le_min zero_le_one (by linarith)
  have hvT : v n ≤ T := le_csSup hbdd (hvS n)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hvT)] at hn
  have hin : ∀ u ∈ Icc (v n) s', u ∈ Icc (0 : ℝ) 1 ∧ γ u ∈ ball e'.endPt ρ := fun u hu => by
    have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨(hvS n).1.1.trans hu.1, hu.2.trans (min_le_left _ _)⟩
    refine ⟨hu01, ?_⟩
    rw [hend, mem_ball]
    refine (hK u hu01 T ⟨hT0, hT1⟩).trans_lt ((mul_le_mul_of_nonneg_left ?_ hK0).trans_lt hKη)
    rw [abs_le]
    constructor
    · linarith [hu.1]
    · linarith [hu.2, min_le_right 1 (T + η)]
  have hlft : ∀ u, ∃ c : GeoFrom p, u ∈ Icc (v n) s' → c ∈ ball e' ρ ∧ c.endPt = γ u := fun u => by
    by_cases hu : u ∈ Icc (v n) s'
    · obtain ⟨c, hc, hce⟩ := hsurj _ (hin u hu).2
      exact ⟨c, fun _ => ⟨hc, hce⟩⟩
    · exact ⟨e, fun h => absurd h hu⟩
  choose lft hlft using hlft
  set Γ' : ℝ → GeoFrom p := fun u => if u ≤ v n then Γ n u else lft u with hΓ'
  have hhigh : ∀ u ∈ Icc (v n) s', Γ' u = lft u := fun u hu => by
    simp only [hΓ']
    split_ifs with h
    · obtain rfl : u = v n := le_antisymm h hu.1
      refine dist_eq_zero.1 ?_
      rw [(hiso _ hn' _ (hlft _ hu).1).1, hΓe n _ ⟨(hvS n).1.1, le_rfl⟩, (hlft _ hu).2, dist_self]
    · rfl
  have hmem : s' ∈ S := by
    refine ⟨⟨hs'0, min_le_left _ _⟩, Γ', ?_, fun u hu => ?_, ?_⟩
    · simp [hΓ', (hvS n).1.1, hΓ0]
    · simp only [hΓ']
      split_ifs with h
      · exact hΓe n u ⟨hu.1, h⟩
      · exact (hlft u ⟨(not_le.1 h).le, hu.2⟩).2
    · have hhh : ∀ u ∈ Icc (v n) s', ∀ u' ∈ Icc (v n) s',
          dist (Γ' u) (Γ' u') ≤ K * |u - u'| := fun u hu u' hu' => by
        rw [hhigh u hu, hhigh u' hu', (hiso _ (hlft u hu).1 _ (hlft u' hu').1).1, (hlft u hu).2,
          (hlft u' hu').2]
        exact hK u (hin u hu).1 u' (hin u' hu').1
      have hmix : ∀ u u', u ∈ Icc 0 (v n) → u' ∈ Icc (v n) s' →
          dist (Γ' u) (Γ' u') ≤ K * |u - u'| := fun u u' hu hu' => by
        have h1 : dist (Γ' u) (Γ' (v n)) ≤ K * |u - v n| := by
          simp only [hΓ', if_pos hu.2, if_pos le_rfl]
          exact hΓd n u hu _ ⟨(hvS n).1.1, le_rfl⟩
        have h2 := hhh (v n) ⟨le_rfl, hu'.1.trans hu'.2⟩ u' hu'
        refine (dist_triangle _ _ _).trans ((add_le_add h1 h2).trans_eq ?_)
        rw [← mul_add, abs_of_nonpos (sub_nonpos.2 hu.2), abs_of_nonpos (sub_nonpos.2 hu'.1),
          abs_of_nonpos (sub_nonpos.2 (hu.2.trans hu'.1))]
        ring
      intro u hu u' hu'
      rcases le_total u (v n) with h | h <;> rcases le_total u' (v n) with h' | h'
      · simp only [hΓ', if_pos h, if_pos h']
        exact hΓd n u ⟨hu.1, h⟩ u' ⟨hu'.1, h'⟩
      · exact hmix u u' ⟨hu.1, h⟩ ⟨h', hu'.2⟩
      · rw [dist_comm, abs_sub_comm]
        exact hmix u' u ⟨hu'.1, h'⟩ ⟨h, hu.2⟩
      · exact hhh u ⟨h, hu.2⟩ u' ⟨h', hu'.2⟩
  have hle : s' ≤ T := le_csSup hbdd hmem
  have hone : s' = 1 := by
    rcases min_choice 1 (T + η) with h | h
    · exact h
    · rw [hs', h] at hle; linarith
  obtain ⟨-, F, hF0, hFe, hFd⟩ := hone ▸ hmem
  exact ⟨F, hlip hFd, hF0, hFe⟩

/-- A path in a convex ball lifts. -/
theorem exists_lift_ball {x : X} {r : ℝ} (hB : IsHypBall x r) {γ : ℝ → X} {u v : ℝ} (huv : u ≤ v)
    (hγ : ContinuousOn γ (Icc u v)) (hm : MapsTo γ (Icc u v) (ball x r)) (e : GeoFrom p)
    (he : e.endPt = γ u) :
    ∃ Γ : ℝ → GeoFrom p, ContinuousOn Γ (Icc u v) ∧ Γ u = e ∧
      ∀ s ∈ Icc u v, (Γ s).endPt = γ s := by
  have hu : γ u ∈ ball x r := hm ⟨le_rfl, huv⟩
  choose w hw hwm using fun a : Icc u v => hB.segment (γ u) hu (γ a) (hm a.2)
  have hjoint : Continuous fun q : I × Icc u v => w q.2 q.1 := by
    refine continuous_iff_continuousAt.2 fun ⟨s₀, a₀⟩ => ?_
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (g := fun q =>
      dist (γ q.2) (γ a₀) + |(q.1 : ℝ) - s₀| * dist (γ u) (γ a₀)) (fun q => ?_) ?_)
    · refine (dist_triangle _ (w a₀ q.1) _).trans (add_le_add ?_ ?_)
      · refine (hB.dist_le_interp (hw q.2) (hw a₀) (hwm _) (hwm _) q.1.2).trans ?_
        rw [dist_self, mul_zero, zero_add]
        exact mul_le_of_le_one_left dist_nonneg q.1.2.2
      · exact ((hw a₀).dist_eq _ q.1.2 _ s₀.2).le
    · have hγ' : Continuous fun a : Icc u v => γ a := continuousOn_iff_continuous_domRestrict.1 hγ
      refine Continuous.tendsto' (Continuous.add ((hγ'.comp continuous_snd).dist continuous_const)
        (by fun_prop)) _ _ (by simp)
  have hlift : ∀ a : Icc u v, ∃ Γ : ℝ → GeoFrom p, ContinuousOn Γ (Icc 0 1) ∧ Γ 0 = e ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (Γ s).endPt = w a s := fun a =>
    exists_lift_lipschitz hloc (dist_nonneg (x := γ u) (y := γ a))
      (fun s hs s' hs' => ((hw a).dist_eq s hs s' hs').trans_le (le_of_eq (mul_comm _ _)))
      e (he.trans (hw a).zero.symm)
  choose Γ hΓc hΓ0 hΓe using hlift
  have hg := (isLocalHomeomorph_endPt hloc).continuous_lift (T2Space.isSeparatedMap _)
    ⟨fun q : I × Icc u v => w q.2 q.1, hjoint⟩ (g := fun q => Γ q.2 q.1)
    (funext fun q => hΓe q.2 q.1 q.1.2)
    (by simp only [Icc.coe_zero, hΓ0]; exact continuous_const)
    (fun a => continuousOn_iff_continuous_domRestrict.1 (hΓc a))
  refine ⟨IccExtend huv fun a => Γ a 1, ?_, ?_, fun s hs => ?_⟩
  · refine (Continuous.Icc_extend' ?_).continuousOn
    exact hg.comp (Continuous.prodMk_right (1 : I))
  · rw [IccExtend_left]
    rw [show Γ ⟨u, le_rfl, huv⟩ 1 = Γ ⟨u, le_rfl, huv⟩ 0 from ?_, hΓ0]
    refine eqOn_of_lifts hloc isPreconnected_Icc (hΓc _) continuousOn_const (fun s hs => ?_)
      (left_mem_Icc.2 zero_le_one) rfl (right_mem_Icc.2 zero_le_one)
    simp only [Function.comp_apply, hΓ0, he, hΓe _ s hs]
    have := (hw ⟨u, le_rfl, huv⟩).dist_left hs
    rw [dist_self, mul_zero, dist_eq_zero] at this
    exact this.symm
  · rw [IccExtend_of_mem _ _ hs, hΓe _ 1 (right_mem_Icc.2 zero_le_one), (hw _).one]

/-- **Every path lifts** to the space of local geodesics from a point. -/
theorem exists_lift_path (γ : C(I, X)) (e : GeoFrom p) (he : e.endPt = γ 0) :
    ∃ Γ : C(I, GeoFrom p), Γ 0 = e ∧ endPt ∘ Γ = γ := by
  choose r hr using hloc
  obtain ⟨t, t0, tmono, ⟨N, hN⟩, tsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun x => isOpen_ball.preimage γ.continuous (t := ball x (r x))) fun s _ =>
      mem_iUnion.2 ⟨γ s, mem_ball_self (hr _).pos⟩
  set g := IccExtend zero_le_one γ with hgdef
  have hgc : Continuous g := γ.continuous.Icc_extend'
  suffices ∀ n, ∃ Γ : ℝ → GeoFrom p, ContinuousOn Γ (Icc 0 (t n)) ∧ Γ 0 = e ∧
      ∀ s ∈ Icc (0 : ℝ) (t n), (Γ s).endPt = g s by
    obtain ⟨Γ, hc, h0, he⟩ := this N
    rw [hN N le_rfl] at hc he
    refine ⟨⟨fun s => Γ s, continuousOn_iff_continuous_domRestrict.1 hc⟩, h0, funext fun s => ?_⟩
    exact (he s s.2).trans (IccExtend_val _ _ s)
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ => e, continuousOn_const, rfl, fun s hs => ?_⟩
    rw [t0] at hs
    rw [le_antisymm hs.2 hs.1, he, hgdef]
    exact (IccExtend_val _ _ (0 : I)).symm
  | succ n ih =>
    obtain ⟨Γ, hc, h0, hle⟩ := ih
    obtain ⟨x, hx⟩ := tsub n
    have htn : (t n : ℝ) ≤ t (n + 1) := tmono n.le_succ
    obtain ⟨Δ, hΔc, hΔ0, hΔe⟩ := exists_lift_ball (fun y => ⟨r y, hr y⟩) (hr x) htn
      hgc.continuousOn (fun s hs => by
        have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨(t n).2.1.trans hs.1, hs.2.trans (t (n + 1)).2.2⟩
        rw [hgdef, IccExtend_of_mem _ _ hs']
        exact hx (show (⟨s, hs'⟩ : I) ∈ Icc (t n) (t (n + 1)) from hs))
      (Γ (t n)) (hle _ ⟨(t n).2.1, le_rfl⟩)
    refine ⟨fun s => if s ≤ t n then Γ s else Δ s, ?_, by simp [(t n).2.1, h0], fun s hs => ?_⟩
    · refine ContinuousOn.if (fun s hs => ?_) (hc.mono fun s hs => ?_) (hΔc.mono fun s hs => ?_)
      · have : s = t n := frontier_Iic_subset _ hs.2
        rw [this, hΔ0]
      · rw [closure_le_eq continuous_id' continuous_const] at hs
        exact ⟨hs.1.1, hs.2⟩
      · simp only [not_le] at hs
        exact ⟨closure_lt_subset_le continuous_const continuous_id' hs.2, hs.1.2⟩
    · dsimp only
      split_ifs with h
      exacts [hle s ⟨hs.1, h⟩, hΔe s ⟨(not_le.1 h).le, hs.2⟩]

end GeoFrom

end HypConvex
