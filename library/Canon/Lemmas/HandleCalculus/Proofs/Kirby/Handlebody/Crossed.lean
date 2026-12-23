/-
Compact sets crossed by one flow correspond along the orbits.
-/
import Canon.Lemmas.HandleCalculus.Flow.Domain

/-!
# Sets crossed by a flow

A closed set which every negative time of a flow carries into its interior has a continuous time
of exit, with no smoothness of its boundary.  If two compact ones are carried into each other by
some negative time, a homeomorphism of the space that slides along the orbits carries one onto the
other.

## Main definitions

* `HandleCalculus.IsStrictDomain`: such a set.

## Main results

* `HandleCalculus.IsStrictDomain.exists_homeomorph`: the homeomorphism.
-/

open Filter Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {M : Type*} [TopologicalSpace M]

/-- Every negative time of the flow carries the closed set into its interior. -/
structure IsStrictDomain (φ : ℝ → M → M) (D : Set M) : Prop where
  isClosed : IsClosed D
  mem_interior : ∀ t < 0, ∀ x ∈ D, φ t x ∈ interior D

namespace IsStrictDomain

variable {φ : ℝ → M → M} {D E : Set M} {x : M} {t : ℝ}
  (hc : Continuous fun p : ℝ × M => φ p.1 p.2)
  (h0 : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
  (hD : IsStrictDomain φ D)

include hc hadd hD

/-- The times in the set are those up to the time of exit, the earlier ones in the interior. -/
theorem mem_iff (hx : x ∈ exitReach φ D) :
    (φ t x ∈ D ↔ t ≤ exitTime φ D x) ∧ (φ t x ∈ interior D ↔ t < exitTime φ D x) := by
  obtain ⟨⟨t₀, ht₀⟩, t₁, ht₁⟩ := hx
  have hlt : ∀ s u, φ s x ∈ D → u < s → φ u x ∈ interior D := fun s u hs hu => by
    have h := hD.mem_interior _ (sub_neg.2 hu) _ hs
    rwa [← hadd, sub_add_cancel] at h
  have hpath : Continuous fun s : ℝ => φ s x := hc.comp (continuous_id.prodMk continuous_const)
  set S := {s | φ s x ∈ D}
  have hbdd : BddAbove S :=
    ⟨t₁, fun s hs => le_of_not_gt fun h => ht₁ (interior_subset (hlt s t₁ hs h))⟩
  have hS : exitTime φ D x ∈ S := (hD.isClosed.preimage hpath).csSup_mem ⟨t₀, ht₀⟩ hbdd
  refine ⟨⟨fun h => le_csSup hbdd h, fun h => ?_⟩, ⟨fun h => ?_, fun h => hlt _ _ hS h⟩⟩
  · rcases h.eq_or_lt with rfl | h
    · exact hS
    · exact interior_subset (hlt _ _ hS h)
  · obtain ⟨u, hu, hus⟩ := (((hpath.tendsto t).eventually
      (isOpen_interior.mem_nhds h)).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Ioi t))).exists
    exact lt_of_lt_of_le hus (le_csSup hbdd (interior_subset hu : φ u x ∈ D))

/-- The time of exit along an orbit. -/
theorem exitTime_flow (hx : x ∈ exitReach φ D) (t : ℝ) :
    exitTime φ D (φ t x) = exitTime φ D x - t := by
  have hy := IsOutwardDomain.flow_mem_exitReach hadd hx t
  have key : ∀ s, s ≤ exitTime φ D (φ t x) ↔ s + t ≤ exitTime φ D x := fun s => by
    rw [← (hD.mem_iff hc hadd hy).1, ← (hD.mem_iff hc hadd hx).1, hadd]
  linarith [(key (exitTime φ D (φ t x))).1 le_rfl,
    (key (exitTime φ D x - t)).2 (by linarith)]

/-- The orbits that cross the set form an open set, on which the time of exit is continuous. -/
theorem continuousAt_exitTime (hx : x ∈ exitReach φ D) :
    exitReach φ D ∈ 𝓝 x ∧ ContinuousAt (exitTime φ D) x := by
  have key : ∀ e > 0, ∀ᶠ y in 𝓝 x, φ (exitTime φ D x - e) y ∈ interior D ∧
      φ (exitTime φ D x + e) y ∉ D := fun e he => by
    have hp : ∀ t, Continuous fun y : M => φ t y := fun t =>
      hc.comp (continuous_const.prodMk continuous_id)
    filter_upwards [(isOpen_interior.preimage (hp _)).mem_nhds
        ((hD.mem_iff hc hadd hx).2.2 (show exitTime φ D x - e < exitTime φ D x by linarith)),
      (hD.isClosed.isOpen_compl.preimage (hp _)).mem_nhds
        (show φ (exitTime φ D x + e) x ∉ D from fun h => by
          linarith [(hD.mem_iff hc hadd hx).1.1 h])] with y h1 h2
    exact ⟨h1, h2⟩
  refine ⟨(key 1 one_pos).mono fun y hy => ⟨⟨_, interior_subset hy.1⟩, _, hy.2⟩,
    Metric.tendsto_nhds.2 fun e he => ?_⟩
  filter_upwards [key (e / 2) (half_pos he)] with y hy
  have hyR : y ∈ exitReach φ D := ⟨⟨_, interior_subset hy.1⟩, _, hy.2⟩
  have a1 := (hD.mem_iff hc hadd hyR).2.1 hy.1
  have a2 : exitTime φ D y < exitTime φ D x + e / 2 := not_le.1 fun h =>
    hy.2 ((hD.mem_iff hc hadd hyR).1.2 h)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

omit hc hadd hD in
/-- A tent of height one and half width `N` has slope at most `1 / N`. -/
private theorem abs_tent_sub_le {N : ℝ} (hN : 0 < N) (a b : ℝ) :
    |max 0 (1 - |a| / N) - max 0 (1 - |b| / N)| ≤ |a - b| / N := by
  refine (abs_max_sub_max_le_max 0 _ 0 _).trans (max_le ?_ ?_)
  · rw [sub_zero, abs_zero]
    positivity
  · rw [show 1 - |a| / N - (1 - |b| / N) = (|b| - |a|) / N by ring, abs_div, abs_of_pos hN]
    exact div_le_div_of_nonneg_right
      ((abs_abs_sub_abs_le_abs_sub b a).trans_eq (abs_sub_comm b a)) hN.le

include h0 in
/-- **Two compact strict domains carried into each other correspond**: some homeomorphism of the
space carries one onto the other. -/
theorem exists_homeomorph [T2Space M] (hDc : IsCompact D) (hE : IsStrictDomain φ E) {T : ℝ}
    (hT : 0 ≤ T) (hDE : MapsTo (φ (-T)) D E) (hED : MapsTo (φ (-T)) E D) :
    ∃ G : M ≃ₜ M, G '' D = E := by
  classical
  have hp : ∀ t, Continuous fun y : M => φ t y := fun t =>
    hc.comp (continuous_const.prodMk continuous_id)
  have hback : ∀ s z, φ (-s) (φ s z) = z := fun s z => by rw [← hadd, neg_add_cancel, h0]
  have hRE : ∀ y, y ∈ exitReach φ D ↔ y ∈ exitReach φ E := fun y => by
    constructor <;> rintro ⟨⟨a, ha⟩, b, hb⟩
    · exact ⟨⟨-T + a, hadd _ _ y ▸ hDE ha⟩, T + b, fun h => hb (by
        have h' := hED h
        rwa [← hadd, neg_add_cancel_left] at h')⟩
    · exact ⟨⟨-T + a, hadd _ _ y ▸ hED ha⟩, T + b, fun h => hb (by
        have h' := hDE h
        rwa [← hadd, neg_add_cancel_left] at h')⟩
  set σ : M → ℝ := exitTime φ D with hσ
  set L : M → ℝ := fun y => exitTime φ E y - σ y with hL
  have hLT : ∀ y ∈ exitReach φ D, |L y| ≤ T := fun y hy => by
    have h1 := hDE ((hD.mem_iff hc hadd hy).1.2 le_rfl)
    have h2 := hED ((hE.mem_iff hc hadd ((hRE y).1 hy)).1.2 le_rfl)
    rw [← hadd] at h1 h2
    have h1' := (hE.mem_iff hc hadd ((hRE y).1 hy)).1.1 h1
    have h2' := (hD.mem_iff hc hadd hy).1.1 h2
    rw [abs_le]
    constructor <;> simp only [hL, hσ] at * <;> linarith
  have hLflow : ∀ y ∈ exitReach φ D, ∀ s, L (φ s y) = L y := fun y hy s => by
    simp only [hL, hσ, hE.exitTime_flow hc hadd ((hRE y).1 hy), hD.exitTime_flow hc hadd hy]
    ring
  set N := 2 * T + 1
  have hN : 0 < N := by positivity
  let tent : ℝ → ℝ := fun s => max 0 (1 - |s| / N)
  have htent : ∀ s, N ≤ |s| → tent s = 0 := fun s hs =>
    max_eq_left (sub_nonpos.2 ((one_le_div hN).2 hs))
  -- the moves are monotone along the orbits
  have hmono : ∀ l, |l| ≤ T → ∀ σ₀ : ℝ,
      StrictMono fun s => s + tent (σ₀ - s) * l := fun l hl σ₀ a b hab => by
    have h := abs_tent_sub_le hN (σ₀ - a) (σ₀ - b)
    rw [show σ₀ - a - (σ₀ - b) = b - a by ring, abs_of_pos (sub_pos.2 hab)] at h
    have h' : |(tent (σ₀ - a) - tent (σ₀ - b)) * l| < b - a := by
      rw [abs_mul]
      refine lt_of_le_of_lt (mul_le_mul h hl (abs_nonneg _) (by positivity)) ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ hN]
      nlinarith
    show a + tent (σ₀ - a) * l < b + tent (σ₀ - b) * l
    linarith [(abs_lt.1 h').2]
  let β : M → ℝ := fun y => if y ∈ exitReach φ D then tent (σ y) * L y else 0
  let G : M → M := fun y => φ (β y) y
  have hGR : ∀ y, G y ∈ exitReach φ D ↔ y ∈ exitReach φ D := fun y =>
    ⟨fun h => by_contra fun h' => IsOutwardDomain.flow_notMem_exitReach h0 hadd h' _ h,
      fun h => IsOutwardDomain.flow_mem_exitReach hadd h _⟩
  have hGoff : ∀ y ∉ exitReach φ D, G y = y := fun y hy => by simp [G, β, hy, h0]
  have hGflow : ∀ y ∈ exitReach φ D, ∀ s, G (φ s y) = φ (s + tent (σ y - s) * L y) y :=
    fun y hy s => by
      simp only [G, β, if_pos (IsOutwardDomain.flow_mem_exitReach hadd hy s), hσ,
        hD.exitTime_flow hc hadd hy, hLflow y hy]
      rw [← hadd, add_comm]
  have htime : ∀ y ∈ exitReach φ D, ∀ a b, φ a y = φ b y → a = b := fun y hy a b h => by
    have h' := congrArg σ h
    simp only [hσ, hD.exitTime_flow hc hadd hy] at h'
    linarith
  have hinj : Function.Injective G := fun y z h => by
    by_cases hy : y ∈ exitReach φ D
    · have hz : z ∈ exitReach φ D := (hGR z).1 (h ▸ (hGR y).2 hy)
      have hzy : z = φ (-β z + β y) y := by
        rw [hadd, show φ (β y) y = φ (β z) z from h, hback]
      have e := hGflow y hy (-β z + β y)
      rw [← hzy, ← h] at e
      have e' := htime y hy _ _ ((hGflow y hy 0).symm.trans ((congrArg G (h0 y)).trans e))
      rw [hzy, ← (hmono (L y) (hLT y hy) (σ y)).injective e', h0]
    · have hz : z ∉ exitReach φ D := fun hz => hy ((hGR y).1 (h.symm ▸ (hGR z).2 hz))
      rwa [hGoff y hy, hGoff z hz] at h
  have hsurj : Function.Surjective G := fun z => by
    by_cases hz : z ∈ exitReach φ D
    swap
    · exact ⟨z, hGoff z hz⟩
    have hb : ∀ s, |tent (σ z - s) * L z| ≤ T := fun s => by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hLT z hz)
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (sub_le_self _ (by positivity))
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (show -T ≤ T by linarith)
      (show Continuous fun s => s + tent (σ z - s) * L z by fun_prop).continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from
        ⟨by linarith [(abs_le.1 (hb (-T))).2], by linarith [(abs_le.1 (hb T)).1]⟩)
    exact ⟨φ s z, by rw [hGflow z hz s, show s + tent (σ z - s) * L z = 0 from hs, h0]⟩
  have hfar : ∀ y, y ∈ exitReach φ D → (φ N y ∈ D ∨ φ (-N) y ∉ D) → β y = 0 := fun y hy h => by
    simp only [β, if_pos hy]
    rw [htent, zero_mul]
    rcases h with h | h
    · exact ((hD.mem_iff hc hadd hy).1.1 h).trans (le_abs_self _)
    · have : σ y < -N := not_le.1 fun h' => h ((hD.mem_iff hc hadd hy).1.2 h')
      linarith [neg_le_abs (σ y)]
  have hcont : Continuous G := continuous_iff_continuousAt.2 fun y => by
    refine ContinuousAt.comp (g := fun p : ℝ × M => φ p.1 p.2) hc.continuousAt
      (ContinuousAt.prodMk ?_ continuousAt_id)
    by_cases hy : y ∈ exitReach φ D
    · obtain ⟨hn, hcD⟩ := hD.continuousAt_exitTime hc hadd hy
      refine ContinuousAt.congr (f := fun y => tent (σ y) * L y) ?_
        (eventually_of_mem hn fun z hz => (if_pos hz).symm)
      exact ((show Continuous tent by fun_prop).continuousAt.comp hcD).mul
        ((hE.continuousAt_exitTime hc hadd ((hRE y).1 hy)).2.sub hcD)
    · refine continuousAt_const.congr (?_ : (fun _ => (0 : ℝ)) =ᶠ[𝓝 y] β)
      have hside : (∀ s, φ s y ∈ D) ∨ ∀ s, φ s y ∉ D := by
        by_contra h
        push Not at h
        obtain ⟨⟨a, ha⟩, b, hb⟩ := h
        exact hy ⟨⟨b, hb⟩, a, ha⟩
      rcases hside with hside | hside
      · have hi : φ N y ∈ interior D := by
          have h := hD.mem_interior (-1) (by norm_num) _ (hside (1 + N))
          rwa [← hadd, neg_add_cancel_left] at h
        filter_upwards [(isOpen_interior.preimage (hp N)).mem_nhds hi] with z hz
        by_cases hzR : z ∈ exitReach φ D
        · exact (hfar z hzR (Or.inl (interior_subset hz))).symm
        · exact (if_neg hzR).symm
      · filter_upwards [(hD.isClosed.isOpen_compl.preimage (hp (-N))).mem_nhds (hside (-N))]
          with z hz
        by_cases hzR : z ∈ exitReach φ D
        · exact (hfar z hzR (Or.inr hz)).symm
        · exact (if_neg hzR).symm
  -- outside a compact set nothing moves
  set K := φ N '' D \ φ N ⁻¹' interior D
  have hK : IsCompact K := (hDc.image (hp N)).diff (isOpen_interior.preimage (hp N))
  have hid : ∀ y ∉ K, G y = y := fun y hy => by
    by_cases hyR : y ∈ exitReach φ D
    · have hb : β y = 0 := hfar y hyR (by
        by_cases h1 : φ (-N) y ∈ D
        · refine Or.inl (interior_subset (s := D) (by_contra fun h2 => hy ⟨⟨_, h1, ?_⟩, h2⟩))
          rw [← hadd, add_neg_cancel, h0]
        · exact Or.inr h1)
      simp only [G, hb, h0]
    · exact hGoff y hyR
  have hclosed : IsClosedMap G := fun A hA => by
    have hid' : ∀ y ∈ closure Kᶜ, G y = y := fun y hy =>
      closure_minimal (fun z hz => hid z hz) (isClosed_eq hcont continuous_id) hy
    have e1 : G '' A = G '' (A ∩ K) ∪ A ∩ closure Kᶜ := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        by_cases hyK : y ∈ K
        · exact Or.inl ⟨y, ⟨hy, hyK⟩, rfl⟩
        · rw [hid y hyK]
          exact Or.inr ⟨hy, subset_closure hyK⟩
      · rintro (⟨y, hy, rfl⟩ | ⟨hz, hz'⟩)
        · exact mem_image_of_mem G hy.1
        · exact ⟨z, hz, hid' z hz'⟩
    rw [e1]
    exact ((hK.inter_left hA).image hcont).isClosed.union (hA.inter isClosed_closure)
  have hmem : ∀ y, y ∈ D ↔ G y ∈ E := fun y => by
    by_cases hy : y ∈ exitReach φ D
    · have hyE := (hRE y).1 hy
      have hl := hmono (L y) (hLT y hy) 0
      have e1 : y ∈ D ↔ 0 ≤ σ y := by simpa [h0] using (hD.mem_iff hc hadd hy (t := 0)).1
      rw [e1, show G y = φ (β y) y from rfl, (hE.mem_iff hc hadd hyE).1]
      simp only [β, if_pos hy]
      rw [show exitTime φ E y = σ y + L y by simp [hL]]
      have h0' : tent 0 = 1 := by simp [tent]
      have hts : tent (0 - -σ y) = tent (σ y) := by simp
      have := hl.le_iff_le (a := -σ y) (b := 0)
      simp only [hts, zero_add, sub_zero, h0', one_mul, Left.neg_nonpos_iff] at this
      rw [← this]
      constructor <;> intro h <;> linarith
    · rw [hGoff y hy]
      have hyE : y ∉ exitReach φ E := fun h => hy ((hRE y).2 h)
      constructor
      · intro h
        have hall : φ T y ∈ D := by_contra fun h' => hy ⟨⟨0, by rwa [h0]⟩, T, h'⟩
        simpa [hback] using hDE hall
      · intro h
        have hall : φ T y ∈ E := by_contra fun h' => hyE ⟨⟨0, by rwa [h0]⟩, T, h'⟩
        simpa [hback] using hED hall
  refine ⟨(Equiv.ofBijective G ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hcont hclosed, ?_⟩
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hmem y).1 hy
  · intro hz
    obtain ⟨y, rfl⟩ := hsurj z
    exact ⟨y, (hmem y).2 hz, rfl⟩

end IsStrictDomain

end HandleCalculus

end
