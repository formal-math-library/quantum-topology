/-
Domains that a flow crosses outwards, and their diffeomorphisms along the orbits.
-/
import Canon.Lemmas.Manifold.SmoothRoot
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Order.IntermediateValue

/-!
# Domains crossed outwards by a flow

A closed set with smooth boundary that the orbits of a flow cross transversally outwards has a
smooth time of exit on the orbits that cross it.  Of two such domains with the first inside the
second and the same orbits crossing both, the first is carried onto the second by a diffeomorphism
of a neighbourhood that slides along the orbits and is the identity deep inside.

## Main definitions

* `HandleCalculus.IsOutwardDomain`: such a domain.

## Main results

* `HandleCalculus.IsOutwardDomain.contMDiffAt_exitTime`.
* `HandleCalculus.IsOutwardDomain.exists_partialDiffeomorph`.
-/

open Filter Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The flow `φ` crosses the closed set `D` transversally outwards: near each frontier point it is
the sublevel of a smooth function with positive derivative along the orbit. -/
structure IsOutwardDomain (I : ModelWithCorners ℝ F H) (φ : ℝ → M → M) (D : Set M) : Prop where
  /-- The domain is closed. -/
  isClosed : IsClosed D
  /-- It has defining functions that increase along the orbits. -/
  exists_defining : ∀ x ∈ frontier D, ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) ∞ g x ∧ g x = 0 ∧
    (∀ᶠ y in 𝓝 x, ContinuousAt g y ∧ (y ∈ D ↔ g y ≤ 0)) ∧ ∃ d > 0, HasDerivAt (fun t => g (φ t x)) d 0

/-- The points whose orbit crosses the frontier of `D`. -/
def exitReach (φ : ℝ → M → M) (D : Set M) : Set M :=
  {x | (∃ t, φ t x ∈ D) ∧ ∃ t, φ t x ∉ D}

/-- The last time at which the orbit is in `D`. -/
def exitTime (φ : ℝ → M → M) (D : Set M) (x : M) : ℝ :=
  sSup {t | φ t x ∈ D}

namespace IsOutwardDomain

variable {φ : ℝ → M → M} {D E : Set M} {x : M} {s t : ℝ}
  (hc : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => φ p.1 p.2)
  (h0 : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
  (hD : IsOutwardDomain I φ D)

include hc in
private theorem continuous_time (x : M) : Continuous fun t : ℝ => φ t x :=
  hc.continuous.comp (continuous_id.prodMk continuous_const)

include hc in
private theorem continuous_point (t : ℝ) : Continuous fun x : M => φ t x :=
  hc.continuous.comp (continuous_const.prodMk continuous_id)

include hc h0 hD in
/-- Just before a point of the domain the orbit is in its interior, and just after a point of the
frontier it is outside. -/
theorem eventually_cross (hx : x ∈ D) :
    (∀ᶠ t in 𝓝[<] (0 : ℝ), φ t x ∈ interior D) ∧
      (x ∈ frontier D → ∀ᶠ t in 𝓝[>] (0 : ℝ), φ t x ∉ D) := by
  have horb : Tendsto (fun t => φ t x) (𝓝 0) (𝓝 x) := by
    simpa [h0] using (continuous_time hc x).tendsto 0
  by_cases hxi : x ∈ interior D
  · refine ⟨(horb.eventually (isOpen_interior.mem_nhds hxi)).filter_mono nhdsWithin_le_nhds,
      fun hf => absurd hxi hf.2⟩
  have hxf : x ∈ frontier D := ⟨subset_closure hx, hxi⟩
  obtain ⟨g, hg, hg0, hgD, d, hd, hder⟩ := hD.exists_defining x hxf
  have hev := hder.tendsto_slope.eventually (eventually_gt_nhds hd)
  have hint : ∀ᶠ y in 𝓝 x, g y < 0 → y ∈ interior D := by
    filter_upwards [hgD.eventually_nhds] with y hy h
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hy, hy.self_of_nhds.1.eventually (eventually_lt_nhds h)] with z hz hz'
      using hz.2.2 hz'.le
  constructor
  · filter_upwards [hev.filter_mono (nhdsLT_le_nhdsNE 0), self_mem_nhdsWithin,
      (horb.eventually hint).filter_mono nhdsWithin_le_nhds] with t h1 (h2 : t < 0) h3
    rw [slope_def_field, sub_zero, h0, hg0, sub_zero] at h1
    refine h3 ?_
    rcases div_pos_iff.1 h1 with h4 | h4
    · linarith [h4.2]
    · exact h4.1
  · intro _
    filter_upwards [hev.filter_mono (nhdsGT_le_nhdsNE 0), self_mem_nhdsWithin,
      (horb.eventually hgD).filter_mono nhdsWithin_le_nhds] with t h1 (h2 : 0 < t) ⟨_, h3⟩
    rw [slope_def_field, sub_zero, h0, hg0, sub_zero] at h1
    rw [h3, not_le]
    rcases div_pos_iff.1 h1 with h4 | h4
    · exact h4.1
    · linarith [h4.2]

include hc h0 hadd hD in
/-- Negative times carry the domain into its interior. -/
theorem flow_mem_interior (hx : x ∈ D) (ht : t < 0) : φ t x ∈ interior D := by
  have hcont : Continuous fun s : ℝ => φ (-s) x :=
    (continuous_time hc x).comp continuous_neg
  have hall : Icc 0 (-t) ⊆ (fun s : ℝ => φ (-s) x) ⁻¹' D := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      ((hD.isClosed.preimage hcont).inter isClosed_Icc) (by simpa [h0] using hx) fun s hs => ?_
    have hmap : Tendsto (fun u : ℝ => s - u) (𝓝[>] s) (𝓝[<] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hsub : Continuous fun u : ℝ => s - u := continuous_const.sub continuous_id
        simpa using (hsub.tendsto s).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u (hu : s < u)
        exact sub_neg.2 hu
    filter_upwards [hmap.eventually (hD.eventually_cross hc h0 hs.1).1] with u hu
    rw [← hadd, show s - u + -s = -u by ring] at hu
    exact (interior_subset hu : φ (-u) x ∈ D)
  have hmem : φ t x ∈ D := by simpa using hall (show -t ∈ Icc 0 (-t) from ⟨by linarith, le_rfl⟩)
  by_contra hno
  obtain ⟨u, hu, hu'⟩ := (((hD.eventually_cross hc h0 hmem).2 ⟨subset_closure hmem, hno⟩).and
    (Ioo_mem_nhdsGT (neg_pos.2 ht))).exists
  refine hu ?_
  rw [← hadd]
  simpa using hall (show -(u + t) ∈ Icc 0 (-t) from ⟨by linarith [hu'.2], by linarith [hu'.1]⟩)

include hc h0 hadd hD in
/-- Earlier times are in the interior. -/
theorem flow_mem_interior_of_lt (hs : φ s x ∈ D) (ht : t < s) : φ t x ∈ interior D := by
  have h := hD.flow_mem_interior hc h0 hadd hs (sub_neg.2 ht)
  rwa [← hadd, sub_add_cancel] at h

include hc h0 hadd hD in
/-- The times in the domain are those up to the time of exit. -/
theorem mem_iff (hx : x ∈ exitReach φ D) :
    (φ t x ∈ D ↔ t ≤ exitTime φ D x) ∧ (φ t x ∈ interior D ↔ t < exitTime φ D x) := by
  obtain ⟨⟨t₀, ht₀⟩, t₁, ht₁⟩ := hx
  set S := {t | φ t x ∈ D}
  have hbdd : BddAbove S := ⟨t₁, fun s hs => le_of_not_gt fun h =>
    ht₁ (interior_subset (hD.flow_mem_interior_of_lt hc h0 hadd hs h))⟩
  have hS : exitTime φ D x ∈ S :=
    (hD.isClosed.preimage (continuous_time hc x)).csSup_mem ⟨t₀, ht₀⟩ hbdd
  refine ⟨⟨fun h => le_csSup hbdd h, fun h => ?_⟩,
    ⟨fun h => ?_, fun h => hD.flow_mem_interior_of_lt hc h0 hadd hS h⟩⟩
  · rcases h.eq_or_lt with rfl | h
    · exact hS
    · exact interior_subset (hD.flow_mem_interior_of_lt hc h0 hadd hS h)
  · obtain ⟨u, hu, hu'⟩ := Metric.mem_nhds_iff.1
      ((isOpen_interior.preimage (continuous_time hc x)).mem_nhds h)
    have hin : φ (t + u / 2) x ∈ interior D := hu' (show t + u / 2 ∈ Metric.ball t u by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have := le_csSup hbdd (interior_subset hin : φ (t + u / 2) x ∈ D)
    show t < sSup S
    linarith

include hc h0 hadd hD in
/-- The points of the domain whose orbit crosses it have non-negative time of exit. -/
theorem mem_iff_nonneg (hx : x ∈ exitReach φ D) :
    (x ∈ D ↔ 0 ≤ exitTime φ D x) ∧ (x ∈ interior D ↔ 0 < exitTime φ D x) := by
  simpa only [h0] using hD.mem_iff hc h0 hadd hx (t := 0)

omit [TopologicalSpace M] [ChartedSpace H M] in
include hadd in
/-- The crossed orbits form an invariant set. -/
theorem flow_mem_exitReach (hx : x ∈ exitReach φ D) (t : ℝ) : φ t x ∈ exitReach φ D := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hx
  exact ⟨⟨a - t, by rwa [← hadd, sub_add_cancel]⟩, b - t, by rwa [← hadd, sub_add_cancel]⟩

omit [TopologicalSpace M] [ChartedSpace H M] in
include h0 hadd in
/-- A point off the crossed orbits has its whole orbit off them. -/
theorem flow_notMem_exitReach (hx : x ∉ exitReach φ D) (t : ℝ) : φ t x ∉ exitReach φ D :=
  fun h => hx (by
    have := flow_mem_exitReach hadd h (-t)
    rwa [← hadd, neg_add_cancel, h0] at this)

include hc h0 hadd hD in
/-- The time of exit along an orbit. -/
theorem exitTime_flow (hx : x ∈ exitReach φ D) (t : ℝ) :
    exitTime φ D (φ t x) = exitTime φ D x - t := by
  have hy := flow_mem_exitReach hadd hx t
  have key : ∀ s, s ≤ exitTime φ D (φ t x) ↔ s + t ≤ exitTime φ D x := fun s => by
    rw [← (hD.mem_iff hc h0 hadd hy).1, ← (hD.mem_iff hc h0 hadd hx).1, hadd]
  linarith [(key (exitTime φ D (φ t x))).1 le_rfl,
    (key (exitTime φ D x - t)).2 (by linarith)]

include hc h0 hadd hD in
/-- The crossed orbits form an open set. -/
theorem isOpen_exitReach : IsOpen (exitReach φ D) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hx
  filter_upwards [(isOpen_interior.preimage (continuous_point hc (a - 1))).mem_nhds
      (hD.flow_mem_interior_of_lt hc h0 hadd ha (by linarith)),
    (hD.isClosed.isOpen_compl.preimage (continuous_point hc b)).mem_nhds hb] with y h1 h2
  exact ⟨⟨a - 1, interior_subset h1⟩, b, h2⟩

include hc h0 hadd hD in
/-- The time of exit is continuous. -/
theorem continuousAt_exitTime (hx : x ∈ exitReach φ D) : ContinuousAt (exitTime φ D) x := by
  refine Metric.tendsto_nhds.2 fun e he => ?_
  set σ := exitTime φ D x
  have h1 : φ (σ - e / 2) x ∈ interior D := (hD.mem_iff hc h0 hadd hx).2.2 (by linarith)
  have h2 : φ (σ + e / 2) x ∉ D := fun h => by
    linarith [(hD.mem_iff hc h0 hadd hx).1.1 h]
  filter_upwards [(hD.isOpen_exitReach hc h0 hadd).mem_nhds hx,
    (isOpen_interior.preimage (continuous_point hc (σ - e / 2))).mem_nhds h1,
    (hD.isClosed.isOpen_compl.preimage (continuous_point hc (σ + e / 2))).mem_nhds h2]
    with y hy g1 g2
  have a1 := (hD.mem_iff hc h0 hadd hy).2.1 g1
  have a2 : exitTime φ D y < σ + e / 2 := not_le.1 fun h =>
    g2 ((hD.mem_iff hc h0 hadd hy).1.2 h)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

variable [FiniteDimensional ℝ F] [I.Boundaryless] [IsManifold I ∞ M]

include hc h0 hadd hD in
/-- The time of exit is smooth. -/
theorem contMDiffAt_exitTime (hx : x ∈ exitReach φ D) :
    ContMDiffAt I 𝓘(ℝ) ∞ (exitTime φ D) x := by
  set σ := exitTime φ D x
  have hp : φ σ x ∈ frontier D := ⟨subset_closure ((hD.mem_iff hc h0 hadd hx).1.2 le_rfl),
    fun h => lt_irrefl _ ((hD.mem_iff hc h0 hadd hx).2.1 h)⟩
  obtain ⟨g, hg, hg0, hgD, d, hd, hder⟩ := hD.exists_defining _ hp
  have hder' : HasDerivAt (fun t => g (φ t x)) d σ := by
    have h := HasDerivAt.comp_sub_const σ σ
      (show HasDerivAt (fun t => g (φ t (φ σ x))) d (σ - σ) by rwa [sub_self])
    refine h.congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp [← hadd]
  have hcσ : ContinuousAt (fun y => φ (exitTime φ D y) y) x :=
    hc.continuous.continuousAt.comp₂ (hD.continuousAt_exitTime hc h0 hadd hx) continuousAt_id
  refine Manifold.contMDiffAt_root (F := fun t y => g (φ t y)) (d := d)
    (hg.comp (σ, x) hc.contMDiffAt) hder' hd.ne' (hD.continuousAt_exitTime hc h0 hadd hx) ?_
  filter_upwards [(hD.isOpen_exitReach hc h0 hadd).mem_nhds hx,
    hcσ.eventually hgD.eventually_nhds] with y hy hy'
  refine le_antisymm (hy'.self_of_nhds.2.1 ((hD.mem_iff hc h0 hadd hy).1.2 le_rfl)) ?_
  by_contra hlt
  refine lt_irrefl (exitTime φ D y) ((hD.mem_iff hc h0 hadd hy).2.1 ?_)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hy', hy'.self_of_nhds.1.eventually (eventually_lt_nhds (not_le.1 hlt))]
    with z hz hz' using hz.2.2 hz'.le

omit [FiniteDimensional ℝ F] [I.Boundaryless] [IsManifold I ∞ M] [TopologicalSpace H]
  [NormedSpace ℝ F] [NormedAddCommGroup F] in
/-- The reparametrisation: zero up to time `-1`, one from time zero on. -/
private theorem blend_spec (l : ℝ) (hl : 0 ≤ l) (s : ℝ) :
    StrictMono (fun u => u + Real.smoothTransition (u + s) * l) ∧
      ∃ u, u + Real.smoothTransition (u + s) * l = 0 := by
  refine ⟨fun a b hab => ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right (Real.smoothTransition.monotone
      (show a + s ≤ b + s by linarith)) hl
    show a + _ < b + _
    linarith
  · have hcont : Continuous fun u => u + Real.smoothTransition (u + s) * l :=
      continuous_id.add ((Real.smoothTransition.continuous.comp
        (continuous_id.add continuous_const)).mul continuous_const)
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc (show -l ≤ 0 by linarith) hcont.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from
        ⟨by nlinarith [Real.smoothTransition.le_one (-l + s)],
          by simpa using mul_nonneg (Real.smoothTransition.nonneg s) hl⟩)
    exact ⟨u, hu⟩

open Classical in
include hc h0 hadd hD in
/-- A domain inside another, the same orbits crossing both, is carried onto it by a
diffeomorphism of a neighbourhood along the orbits, the identity on an open set inside. -/
theorem exists_partialDiffeomorph (hE : IsOutwardDomain I φ E) (hsub : D ⊆ interior E)
    (hback : ∀ x ∈ E, ∃ t, φ t x ∈ interior D)
    (hexit : ∀ x ∈ frontier D, ∃ t, φ t x ∉ E) :
    ∃ G : PartialDiffeomorph I I M M ∞, D ⊆ G.source ∧ G '' D = E ∧
      ∀ x, (∀ t ≤ (2 : ℝ), φ t x ∈ interior D) → x ∈ G.source ∧ ∀ᶠ y in 𝓝 x, G y = y := by
  have hRE : ∀ x, x ∈ (exitReach φ D) ↔ x ∈ exitReach φ E := fun x => by
    constructor
    · intro hx
      have hp : φ (exitTime φ D x) x ∈ frontier D :=
        ⟨subset_closure ((hD.mem_iff hc h0 hadd hx).1.2 le_rfl),
          fun h => lt_irrefl _ ((hD.mem_iff hc h0 hadd hx).2.1 h)⟩
      obtain ⟨t, ht⟩ := hexit _ hp
      exact ⟨⟨exitTime φ D x, interior_subset (hsub ((hD.mem_iff hc h0 hadd hx).1.2 le_rfl))⟩,
        t + exitTime φ D x, by rwa [hadd]⟩
    · rintro ⟨⟨a, ha⟩, b, hb⟩
      obtain ⟨t, ht⟩ := hback _ ha
      exact ⟨⟨t + a, by rw [hadd]; exact interior_subset ht⟩, b,
        fun h => hb (interior_subset (hsub h))⟩
  set L : M → ℝ := fun x => exitTime φ E x - exitTime φ D x with hLdef
  have hLpos : ∀ x ∈ (exitReach φ D), 0 < L x := fun x hx => sub_pos.2
    ((hE.mem_iff hc h0 hadd ((hRE x).1 hx)).2.1 (hsub ((hD.mem_iff hc h0 hadd hx).1.2 le_rfl)))
  have hLflow : ∀ x ∈ (exitReach φ D), ∀ t, L (φ t x) = L x := fun x hx t => by
    simp only [hLdef, hE.exitTime_flow hc h0 hadd ((hRE x).1 hx),
      hD.exitTime_flow hc h0 hadd hx]
    ring
  set β : M → ℝ := fun x =>
    if x ∈ (exitReach φ D) then Real.smoothTransition (1 - exitTime φ D x) * L x else 0 with hβ
  -- the time of the way back
  have hroot : ∀ y, ∃ u, y ∈ (exitReach φ D) → u + Real.smoothTransition (u + (1 - exitTime φ D y)) * L y = 0 :=
    fun y => if hy : y ∈ (exitReach φ D) then
      let ⟨u, hu⟩ := (blend_spec (L y) (hLpos y hy).le (1 - exitTime φ D y)).2; ⟨u, fun _ => hu⟩
    else ⟨0, fun h => absurd h hy⟩
  choose v hv using hroot
  set γ : M → ℝ := fun y => if y ∈ (exitReach φ D) then v y else 0 with hγ
  set G : M → M := fun x => φ (β x) x with hG
  set G' : M → M := fun x => φ (γ x) x with hG'
  have hmono : ∀ y ∈ (exitReach φ D), StrictMono fun u =>
      u + Real.smoothTransition (u + (1 - exitTime φ D y)) * L y :=
    fun y hy => (blend_spec (L y) (hLpos y hy).le _).1
  have hleft : ∀ x, G' (G x) = x := fun x => by
    by_cases hx : x ∈ (exitReach φ D)
    · have hy := flow_mem_exitReach hadd hx (β x)
      simp only [hG', hγ, hG, if_pos hy]
      rw [← hadd]
      have : v (φ (β x) x) = -β x := (hmono _ hy).injective (a₂ := -β x) (by
        rw [hv _ hy, hD.exitTime_flow hc h0 hadd hx, hLflow x hx,
          show -β x + (1 - (exitTime φ D x - β x)) = 1 - exitTime φ D x by ring]
        simp [hβ, hx])
      rw [this, neg_add_cancel, h0]
    · simp [hG', hG, hγ, hβ, hx, h0]
  have hright : ∀ y, G (G' y) = y := fun y => by
    by_cases hy : y ∈ (exitReach φ D)
    · have hx := flow_mem_exitReach hadd hy (v y)
      simp only [hG, hG', hβ, hγ, if_pos hy, if_pos hx, hD.exitTime_flow hc h0 hadd hy,
        hLflow y hy]
      rw [← hadd, show 1 - (exitTime φ D y - v y) = v y + (1 - exitTime φ D y) by ring,
        add_comm, hv y hy, h0]
    · simp [hG', hG, hγ, hβ, hy, h0]
  have hGR : ∀ x, (G x ∈ (exitReach φ D) ↔ x ∈ (exitReach φ D)) ∧ (G' x ∈ (exitReach φ D) ↔ x ∈ (exitReach φ D)) := fun x =>
    ⟨⟨fun h => by_contra fun h' => flow_notMem_exitReach h0 hadd h' _ h,
        fun h => flow_mem_exitReach hadd h _⟩,
      ⟨fun h => by_contra fun h' => flow_notMem_exitReach h0 hadd h' _ h,
        fun h => flow_mem_exitReach hadd h _⟩⟩
  -- off the crossed orbits the domains agree
  have hoff : ∀ x ∉ (exitReach φ D), ∀ t, φ t x ∈ D → φ t x ∈ interior D ∧ ∀ u, φ u x ∈ interior D := by
    intro x hx t ht
    have hall : ∀ u, φ u x ∈ D := fun u => by_contra fun h => hx ⟨⟨t, ht⟩, u, h⟩
    have : ∀ u, φ u x ∈ interior D := fun u =>
      hD.flow_mem_interior_of_lt hc h0 hadd (hall (u + 1)) (by linarith)
    exact ⟨this t, this⟩
  set V := interior D ∪ (exitReach φ D)
  have hV : ∀ x, x ∉ (exitReach φ D) → x ∈ V → ∀ u, φ u x ∈ interior D := fun x hx hxV =>
    (hoff x hx 0 (by rw [h0]; exact interior_subset (hxV.resolve_right hx))).2
  have hmaps : ∀ x ∈ V, G x ∈ V ∧ G' x ∈ V := fun x hx => by
    by_cases hxR : x ∈ (exitReach φ D)
    · exact ⟨Or.inr ((hGR x).1.2 hxR), Or.inr ((hGR x).2.2 hxR)⟩
    · exact ⟨Or.inl (hV x hxR hx _), Or.inl (hV x hxR hx _)⟩
  -- where nothing moves
  have hstill : ∀ x, (∀ t ≤ (2 : ℝ), φ t x ∈ interior D) →
      ∀ᶠ y in 𝓝 x, β y = 0 ∧ γ y = 0 := fun x hx => by
    filter_upwards [(isOpen_interior.preimage (continuous_point hc 1)).mem_nhds
      (hx 1 one_le_two)] with y hy
    by_cases hyR : y ∈ (exitReach φ D)
    · have h1 : 1 < exitTime φ D y := (hD.mem_iff hc h0 hadd hyR).2.1 hy
      have hz : Real.smoothTransition (1 - exitTime φ D y) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      refine ⟨by simp [hβ, hyR, hz], ?_⟩
      simp only [hγ, if_pos hyR]
      exact (hmono y hyR).injective (a₁ := v y) (a₂ := 0)
        ((hv y hyR).trans (by simp [hz]))
    · exact ⟨if_neg hyR, if_neg hyR⟩
  have hσ : ∀ x ∈ (exitReach φ D), ContMDiffAt I 𝓘(ℝ) ∞ (exitTime φ D) x ∧ ContMDiffAt I 𝓘(ℝ) ∞ L x :=
    fun x hx => ⟨hD.contMDiffAt_exitTime hc h0 hadd hx,
      (hE.contMDiffAt_exitTime hc h0 hadd ((hRE x).1 hx)).sub
        (hD.contMDiffAt_exitTime hc h0 hadd hx)⟩
  have hst : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ Real.smoothTransition :=
    Real.smoothTransition.contDiff.contMDiff
  have hsmooth : ∀ x ∈ V, ContMDiffAt I I ∞ G x ∧ ContMDiffAt I I ∞ G' x := fun x hx => by
    by_cases hxR : x ∈ (exitReach φ D)
    · have hRn := (hD.isOpen_exitReach hc h0 hadd).mem_nhds hxR
      have hβs : ContMDiffAt I 𝓘(ℝ) ∞ β x := by
        refine ((hst.contMDiffAt.comp x ((contMDiffAt_const (c := (1 : ℝ))).sub (hσ x hxR).1)).mul
          (hσ x hxR).2).congr_of_eventuallyEq ?_
        filter_upwards [hRn] with y hy
        simp [hβ, hy]
      have hγc : ContinuousAt γ x := by
        refine Metric.tendsto_nhds.2 fun e he => ?_
        set Φ : ℝ → M → ℝ :=
          fun u y => u + Real.smoothTransition (u + (1 - exitTime φ D y)) * L y
        have hΦc : ∀ u, ContinuousAt (Φ u) x := fun u =>
          continuousAt_const.add ((Real.smoothTransition.continuous.continuousAt.comp
            (continuousAt_const.add (continuousAt_const.sub (hσ x hxR).1.continuousAt))).mul
              (hσ x hxR).2.continuousAt)
        have h1 : Φ (v x - e / 2) x < 0 :=
          (hmono x hxR (show v x - e / 2 < v x by linarith)).trans_eq (hv x hxR)
        have h2 : 0 < Φ (v x + e / 2) x :=
          (hv x hxR).symm.trans_lt (hmono x hxR (show v x < v x + e / 2 by linarith))
        filter_upwards [hRn, (hΦc _).eventually (eventually_lt_nhds h1),
          (hΦc _).eventually (eventually_gt_nhds h2)] with y hy g1 g2
        simp only [hγ, if_pos hy, if_pos hxR, Real.dist_eq, abs_lt]
        constructor
        · by_contra hle
          exact absurd (((hv y hy).symm.le.trans
            ((hmono y hy).monotone (show v y ≤ v x - e / 2 by linarith))).trans_lt g1) (lt_irrefl _)
        · by_contra hle
          exact absurd ((g2.trans_le
            ((hmono y hy).monotone (show v x + e / 2 ≤ v y by linarith))).trans_eq (hv y hy))
            (lt_irrefl _)
      have hγs : ContMDiffAt I 𝓘(ℝ) ∞ γ x := by
        have hst' := (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
          (γ x + (1 - exitTime φ D x))
        refine Manifold.contMDiffAt_root
          (F := fun u y => u + Real.smoothTransition (u + (1 - exitTime φ D y)) * L y)
          (d := 1 + deriv Real.smoothTransition (γ x + (1 - exitTime φ D x)) * L x) ?_ ?_ ?_ hγc ?_
        · have hsnd := contMDiffAt_snd (I := 𝓘(ℝ)) (J := I) (n := ∞) (p := (γ x, x))
          have hfst := contMDiffAt_fst (I := 𝓘(ℝ)) (J := I) (n := ∞) (p := (γ x, x))
          have e1 := (hσ x hxR).1.comp (γ x, x) hsnd
          have e2 := (hσ x hxR).2.comp (γ x, x) hsnd
          exact hfst.add ((hst.contMDiffAt.comp (γ x, x)
            (hfst.add ((contMDiffAt_const (c := (1 : ℝ))).sub e1))).mul e2)
        · exact (hasDerivAt_id _).add ((hst'.hasDerivAt.comp_add_const (γ x) _).mul_const _)
        · have := mul_nonneg (Real.smoothTransition.monotone.deriv_nonneg
            (x := γ x + (1 - exitTime φ D x))) (hLpos x hxR).le
          linarith
        · filter_upwards [hRn] with y hy
          simp [hγ, hy, hv y hy]
      exact ⟨hc.contMDiffAt.comp x (hβs.prodMk contMDiffAt_id),
        hc.contMDiffAt.comp x (hγs.prodMk contMDiffAt_id)⟩
    · have h := hstill x fun t _ => hV x hxR hx t
      constructor <;> refine contMDiffAt_id.congr_of_eventuallyEq ?_ <;>
        filter_upwards [h] with y hy <;> simp [hG, hG', hy, h0]
  refine ⟨{
    toFun := G
    invFun := G'
    source := V
    target := V
    map_source' := fun x hx => (hmaps x hx).1
    map_target' := fun x hx => (hmaps x hx).2
    left_inv' := fun x _ => hleft x
    right_inv' := fun x _ => hright x
    open_source := isOpen_interior.union (hD.isOpen_exitReach hc h0 hadd)
    open_target := isOpen_interior.union (hD.isOpen_exitReach hc h0 hadd)
    contMDiffOn_toFun := fun x hx => (hsmooth x hx).1.contMDiffWithinAt
    contMDiffOn_invFun := fun x hx => (hsmooth x hx).2.contMDiffWithinAt }, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxR : x ∈ (exitReach φ D)
    · exact Or.inr hxR
    · exact Or.inl (by simpa [h0] using (hoff x hxR 0 (by rwa [h0])).2 0)
  · show G '' D = E
    have hiff : ∀ x, x ∈ D ↔ G x ∈ E := fun x => by
      by_cases hx : x ∈ (exitReach φ D)
      · rw [(hD.mem_iff_nonneg hc h0 hadd hx).1]
        simp only [hG]
        rw [(hE.mem_iff hc h0 hadd ((hRE x).1 hx)).1]
        simp only [hβ, if_pos hx]
        set σ := exitTime φ D x with hσdef
        have hm := hmono x hx
        rw [← hσdef] at hm
        have e : Real.smoothTransition (1 - σ) * L x ≤ exitTime φ E x ↔
            (fun u => u + Real.smoothTransition (u + (1 - σ)) * L x) 0 ≤
              (fun u => u + Real.smoothTransition (u + (1 - σ)) * L x) σ := by
          simp [hLdef, ← hσdef]
        rw [e, hm.le_iff_le]
      · rw [show G x = x by simp [hG, hβ, hx, h0]]
        refine ⟨fun h => interior_subset (hsub h), fun h => ?_⟩
        obtain ⟨t, ht⟩ := hback x h
        simpa [h0] using interior_subset ((hoff x hx t (interior_subset ht)).2 0)
    refine Subset.antisymm (image_subset_iff.2 fun x hx => (hiff x).1 hx) fun y hy => ?_
    exact ⟨G' y, (hiff _).2 (by rwa [hright]), hright y⟩
  · intro x hx
    refine ⟨Or.inl (by simpa [h0] using hx 0 zero_le_two), ?_⟩
    filter_upwards [hstill x hx] with y hy
    show G y = y
    simp [hG, hy, h0]

end IsOutwardDomain

end HandleCalculus
