/-
Levels that cut loops over a page so that the legs which leave them there run to the binding.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.LegLevels
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.LoopLegs

/-!
# Levels for loops

Finitely many Legendrian loops at a point near a page of an open book, in general position, are cut
by levels such that they have clear legs.  This stays so if the heights of the loops are changed
near the point.

## Main results

* `FurtherProofs.ContactClass.IsLegFlow.exists_isLoopLegs`: the levels.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- A function with isolated critical points takes other values on both sides of a point. -/
theorem frequently_ne_of_isolated {f : ℝ → ℝ} {a : ℝ} (h : ∀ᶠ r in 𝓝[≠] a, deriv f r ≠ 0) (c : ℝ) :
    (∃ᶠ x in 𝓝[>] a, f x ≠ c) ∧ ∃ᶠ x in 𝓝[<] a, f x ≠ c := by
  have key : ∀ {s : Set ℝ} {x : ℝ}, IsOpen s → (∀ y ∈ s, f y = c) → x ∈ s → deriv f x = 0 :=
    fun {s x} hs h hx => by
      have h1 : f =ᶠ[𝓝 x] fun _ => c := mem_of_superset (hs.mem_nhds hx) h
      rw [h1.deriv_eq, deriv_const]
  constructor
  · intro hcon
    simp only [ne_eq, not_not] at hcon
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hcon
    have h1 : ∀ᶠ x in 𝓝[>] a, deriv f x ≠ 0 :=
      h.filter_mono (nhdsWithin_mono _ fun _ hx => ne_of_gt hx)
    obtain ⟨x, h1, hx⟩ := (h1.and (Ioo_mem_nhdsGT hu)).exists
    exact h1 (key isOpen_Ioo (fun y hy => hsub hy) hx)
  · intro hcon
    simp only [ne_eq, not_not] at hcon
    obtain ⟨u, hu, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hcon
    have h1 : ∀ᶠ x in 𝓝[<] a, deriv f x ≠ 0 :=
      h.filter_mono (nhdsWithin_mono _ fun _ hx => ne_of_lt hx)
    obtain ⟨x, h1, hx⟩ := (h1.and (Ioo_mem_nhdsLT hu)).exists
    exact h1 (key isOpen_Ioo (fun y hy => hsub hy) hx)

/-- Levels of small mesh meet each long interval between the first and the last level. -/
theorem exists_level_mem_uIcc {l : ℕ → ℝ} {N : ℕ} {ε a b : ℝ} (hl : ∀ i < N, l (i + 1) < l i + ε)
    (ha : a ∈ Ioo (l 0) (l N)) (hb : b ∈ Ioo (l 0) (l N)) (hab : ε ≤ |b - a|) :
    ∃ i ≤ N, l i ∈ uIcc a b := by
  classical
  have h1 : min a b ∈ Ioo (l 0) (l N) := min_rec (fun _ => ha) fun _ => hb
  have hN : ∃ i, min a b ≤ l i := ⟨N, h1.2.le⟩
  have h2 := Nat.find_min' hN h1.2.le
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero fun h3 : Nat.find hN = 0 =>
    (h3 ▸ Nat.find_spec hN).not_gt h1.1
  have h3 := not_le.1 (Nat.find_min hN (hm ▸ Nat.lt_succ_self m))
  refine ⟨_, h2, Nat.find_spec hN, ?_⟩
  have h4 := max_sub_min_eq_abs a b
  rw [hm] at h2 ⊢
  linarith [hl m h2]

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) M} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}
  {V : (x : M) → TangentSpace (𝓡 3) x} {Φ : ℝ → M → M} {S : Set M} {w : M} {r c : ℝ}

/-- **Levels for loops.**  Finitely many Legendrian loops at the point `w` of a page, in general
position, are cut by levels such that they have clear legs, also after a change of the heights near
`w` towards this page.  In the slab of the page the loops and their legs miss a part `G` of the
skeleton, if the loops do not pass over it at small heights. -/
theorem IsLegFlow.exists_isLoopLegs [T2Space M] (hΦ : IsLegFlow π T j B lam φ V Φ S r c)
    (h : IsBookPage o π T H j B lam φ) {κ : Type} [Finite κ] {C η : ℝ} (hC : 0 < C) (hη : 0 < η)
    {p : κ → ℝ → P} (hp : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (p k)) {t : κ → ℝ → ℝ}
    (hpt : IsGenericSystem B lam C η (fun k => φ ∘ p k) t 0 1)
    (hS : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, j (p k u) ∈ S ∧ π (j (p k u)) = -1)
    (himm : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (j ∘ p k) u ≠ 0)
    (h0 : ∀ k, j (p k 0) = w ∧ t k 0 = 0) (h1 : ∀ k, j (p k 1) = w ∧ t k 1 = 0) {U : Set M}
    (hU : ∀ k, ∀ᶠ u in 𝓝[≥] (0 : ℝ), j (p k u) ∈ U ∧ j (p k (1 - u)) ∈ U) {G : Set M}
    (hG : ∀ x ∈ G, ∃ p', j p' = x ∧ x ∈ S ∧ φ p' ∈ B.skeleton) {μ : ℝ} (hμ : 0 < μ)
    (hGμ : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, j (p k u) ∈ G → |t k u| < μ → u = 0 ∨ u = 1) :
    ∃ (N : ℕ) (l : ℕ → ℝ) (δ s₀ ε : ℝ), 0 < δ ∧ 0 ≤ s₀ ∧ 0 < ε ∧ ∀ t' : κ → ℝ → ℝ,
      (∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (t' k) u) →
      (∀ k, ∀ u ∈ Icc (0 : ℝ) 1, t' k u ∈ uIcc 0 (t k u) ∧
        (t' k u ≠ t k u → u < ε ∨ 1 - ε < u)) →
      IsLoopLegs π T V Φ w (fun k => j ∘ p k) t' N l δ r s₀ ∧
        (∀ i < N, (0 : ℝ) ∈ Icc (l i - δ) (l (i + 1) + δ) → ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s,
          t' k u ∈ Icc (l i - δ) (l (i + 1) + δ) → 0 ≤ s → (s ≠ 0 → ∃ m ≤ N, |t' k u - l m| ≤ δ) →
            Φ s (j (p k u)) ∈ G → u = 0 ∨ u = 1) ∧
        ∀ k, (∃ i ≤ N, ∃ u ∈ Ioo (0 : ℝ) 1, t' k u = l i) ∧ ∃ x ∈ Ioo (0 : ℝ) 1, ∃ x' ∈ Ioo x 1,
          (∀ u ∈ Icc 0 x ∪ Icc x' 1, j (p k u) ∈ U) ∧
          ∀ i < N, (0 : ℝ) ∈ Icc (l i - δ) (l (i + 1) + δ) →
            t' k x ∉ Icc (l i - δ) (l (i + 1) + δ) ∧ t' k x' ∉ Icc (l i - δ) (l (i + 1) + δ) := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · refine ⟨0, fun _ => 2, 1, 0, 1, one_pos, le_rfl, one_pos, fun t' _ _ => ⟨⟨isEmptyElim,
      isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
      fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => by norm_num, isEmptyElim, ?_, ?_, ?_,
      ?_⟩, fun _ _ _ => isEmptyElim, isEmptyElim⟩⟩ <;> exact fun _ _ => isEmptyElim
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hq := fun k => h.contMDiff_page.comp (hp k)
  -- points near the ends, not in the page
  have hx : ∀ k, ∃ x ∈ Ioo (0 : ℝ) (1 / 2), t k x ≠ 0 ∧ ∀ u ∈ Icc 0 x, j (p k u) ∈ U := fun k => by
    obtain ⟨b, hb, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (hU k)
    obtain ⟨x, hx, hx2⟩ := ((frequently_ne_of_isolated (hpt.isolated k 0 hI0) 0).1.and_eventually
      (Ioo_mem_nhdsGT (lt_min hb one_half_pos))).exists
    exact ⟨x, ⟨hx2.1, hx2.2.trans_le (min_le_right _ _)⟩, hx, fun u hu =>
      (hsub ⟨hu.1, hu.2.trans_lt (hx2.2.trans_le (min_le_left _ _))⟩).1⟩
  have hx' : ∀ k, ∃ x ∈ Ioo (1 / 2 : ℝ) 1, t k x ≠ 0 ∧ ∀ u ∈ Icc x 1, j (p k u) ∈ U := fun k => by
    obtain ⟨b, hb, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (hU k)
    obtain ⟨x, hx, hx2⟩ := ((frequently_ne_of_isolated (hpt.isolated k 1 hI1) 0).2.and_eventually
      (Ioo_mem_nhdsLT (max_lt (sub_lt_self 1 hb) one_half_lt_one))).exists
    refine ⟨x, ⟨(le_max_right _ _).trans_lt hx2.1, hx2.2⟩, hx, fun u hu => ?_⟩
    have h2 := (hsub (show 1 - u ∈ Ico 0 b from ⟨sub_nonneg.2 hu.2,
      by linarith [(le_max_left (1 - b) (1 / 2)).trans_lt (hx2.1.trans_le hu.1)]⟩)).2
    rwa [sub_sub_cancel] at h2
  choose x hx hxt hxU using hx
  choose x' hx' hxt' hxU' using hx'
  -- the mesh of the levels
  obtain ⟨ε₁, hε₁, hε₁t, hε₁μ⟩ := ((eventually_all.2 fun k =>
    (eventually_lt_nhds (half_pos (abs_pos.2 (hxt k)))).and
      (eventually_lt_nhds (half_pos (abs_pos.2 (hxt' k))))).and
        (eventually_lt_nhds (half_pos hμ))).exists_gt
  obtain ⟨N, l, δ, s₀, hδ, hs₀, hlt, hl, hnear, hclear, hskel, hfoot⟩ := hΦ.exists_levels h hC hη hp
    zero_le_one hpt (fun k u hu => (hS k u hu).1) hε₁
  have hlδ : ∀ i ≤ N, δ < |l i| := fun i hi => by
    by_contra! h2
    refine lt_irrefl (0 : ℝ) (hnear i hi k₀ 0 hI0 ?_).1.1
    rwa [(h0 k₀).2, zero_sub, abs_neg]
  -- the intervals near the ends on which the heights may change
  have key : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, t k u = 0 → ∀ i ∈ Iic N,
      {v | |t k v| + δ < |l i|} ∈ 𝓝 u := fun k u hu h2 i hi =>
    ((hpt.contDiffAt k u hu).continuousAt.abs.add continuousAt_const).eventually_lt
      continuousAt_const (by simpa [h2] using hlδ i hi)
  obtain ⟨ε, hε, hεt⟩ := (eventually_all.2 fun k => ((eventually_lt_nhds (hx k).1).and
    (eventually_lt_nhds (sub_pos.2 (hx' k).2))).and ((eventually_all_finite (finite_Iic N)).2
      fun i hi => (eventually_closedBall_subset (key k 0 hI0 (h0 k).2 i hi)).and
        (eventually_closedBall_subset (key k 1 hI1 (h1 k).2 i hi)))).exists_gt
  have hend : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, u ≤ ε ∨ 1 - ε ≤ u → ∀ i ≤ N, |t k u| + δ < |l i| :=
    fun k u hu h2 i hi => h2.elim
      (fun h2 => ((hεt k).2 i hi).1 (by
        rwa [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_of_nonneg hu.1])) fun h2 =>
          ((hεt k).2 i hi).2 (by
            rw [Metric.mem_closedBall, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu.2)]
            linarith)
  refine ⟨N, l, δ, s₀, ε, hδ, hs₀, hε, fun t' ht' htt => ?_⟩
  have habs : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, |t' k u| ≤ |t k u| := fun k u hu => by
    simpa using abs_sub_left_of_mem_uIcc (htt k u hu).1
  have heq : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ε ≤ u → u ≤ 1 - ε → t' k u = t k u := fun k u hu h2 h3 => by
    by_contra! h4
    exact ((htt k u hu).2 h4).elim h2.not_gt h3.not_gt
  have h0' : ∀ k, t' k 0 = 0 := fun k => by simpa [(h0 k).2] using habs k 0 hI0
  have h1' : ∀ k, t' k 1 = 0 := fun k => by simpa [(h1 k).2] using habs k 1 hI1
  -- near the levels the heights do not change
  have hnear' : ∀ i ≤ N, ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, |t' k u - l i| ≤ δ → t' k =ᶠ[𝓝 u] t k := by
    intro i hi k u hu h2
    have h3 : ε < u ∧ u < 1 - ε := by
      by_contra! h3
      have h4 := hend k u hu (by by_contra! h4; exact absurd (h3 h4.1) h4.2.not_ge) i hi
      have h5 := abs_sub_abs_le_abs_sub (l i) (t' k u)
      rw [abs_sub_comm] at h5
      linarith [habs k u hu]
    filter_upwards [Ioo_mem_nhds h3.1 h3.2] with v hv
    exact heq k v ⟨(hε.trans hv.1).le, by linarith [hv.2]⟩ hv.1.le hv.2.le
  have hdist : ∀ i ≤ N, ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, |t' k u - l i| ≤ δ → |t k u - l i| ≤ δ :=
    fun i hi k u hu h2 => (hnear' i hi k u hu h2).eq_of_nhds ▸ h2
  -- the heights do not enter other slabs
  have hslab : ∀ i < N, ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, t' k u ∈ Icc (l i - δ) (l (i + 1) + δ) →
      t k u ∈ Icc (l i - δ) (l (i + 1) + δ) := by
    intro i hi k u hu h2
    by_cases h3 : t' k u = t k u
    · rwa [h3] at h2
    have h4 := hend k u hu (((htt k u hu).2 h3).imp le_of_lt le_of_lt)
    have h5 := abs_le.1 (habs k u hu)
    have h6 := abs_le.1 (le_refl |t k u|)
    constructor
    · rcases abs_cases (l i) with h7 | h7 <;> linarith [h4 i hi.le, h2.1]
    · rcases abs_cases (l (i + 1)) with h7 | h7 <;> linarith [h4 (i + 1) hi, h2.2]
  have hmem0 : (0 : ℝ) ∈ Ioo (l 0 + δ) (l N - δ) := (h0 k₀).2 ▸ hl k₀ 0 hI0
  have hxI := fun k => (⟨(hx k).1.le, by linarith [(hx k).2]⟩ : x k ∈ Icc (0 : ℝ) 1)
  have hxI' := fun k => (⟨by linarith [(hx' k).1], (hx' k).2.le⟩ : x' k ∈ Icc (0 : ℝ) 1)
  have hxe := fun k => heq k (x k) (hxI k) (hεt k).1.1.le
    (by linarith [(hx k).2, (hx' k).1, (hεt k).1.2])
  have hxe' := fun k => heq k (x' k) (hxI' k) (by linarith [(hx k).2, (hx' k).1, (hεt k).1.1])
    (by linarith [(hεt k).1.2])
  refine ⟨⟨fun k u _ => hq k u, himm,
    fun k u hu => ⟨hΦ.notMem_binding (hS k u hu).1, (hS k u hu).2⟩,
    fun k u hu i y hy => hΦ.lt_norm i y (hy ▸ (hS k u hu).1), fun k => (h0 k).1, fun k => (h1 k).1,
    ht', fun k => ⟨h0' k, h1' k⟩, fun i hi => (hlt i hi).1, hlδ,
    fun k u hu => ordConnected_Ioo.uIcc_subset hmem0 (hl k u hu) (htt k u hu).1,
    fun i hi k u hu h2 => (hnear' i hi k u hu h2).deriv_eq ▸ (hnear i hi k u hu
      (hdist i hi k u hu h2)).2.1,
    fun i hi k u hu h2 => (hnear i hi k u hu (hdist i hi k u hu h2)).2.2,
    fun i hi k k' u hu u' hu' s h2 h3 hs hsm hjq => ?_, fun i hi k a b hab hsub hu => ?_⟩,
    fun i hi h2 k u hu s h3 hs hsm hm => ?_, fun k => ⟨?_, x k,
      ⟨(hx k).1, by linarith [(hx k).2]⟩, x' k, ⟨by linarith [(hx k).2, (hx' k).1], (hx' k).2⟩,
      fun u hu => hu.elim (hxU k u) (hxU' k u), fun i hi h2 => ?_⟩⟩
  · obtain ⟨rfl, h4⟩ := hclear i hi k k' u hu u' hu' s (hslab i hi k u hu h2)
      (hslab i hi k' u' hu' h3) hs (fun h4 => (hsm h4).imp fun m hm =>
        ⟨hm.1, hdist m hm.1 k u hu hm.2⟩) hjq
    have h5 := congrArg φ (h.injective_page ((hΦ.zero _).symm.trans hjq))
    refine ⟨rfl, ?_⟩
    rcases or_assoc.2 (eq_endpoints_or_mem_Ioo_of_mem_Icc hu) with h6 | h6
    · rcases or_assoc.2 (eq_endpoints_or_mem_Ioo_of_mem_Icc hu') with h7 | h7
      · exact Or.inr ⟨h6, h7⟩
      · exact Or.inl ((hpt.eq_of_mem k' k u' h7 u hu h5.symm h4.symm).imp Eq.symm Eq.symm)
    · exact Or.inl (hpt.eq_of_mem k k' u h6 u' hu' h5 h4)
  · obtain ⟨m, E, R, hER⟩ := hfoot i hi k a b hab fun u hu' =>
      ⟨hsub hu', hdist i hi k u (hsub hu') (hu u hu')⟩
    refine ⟨m, E, R, fun u hu' => ?_⟩
    rw [(hnear' i hi k u (hsub hu') (hu u hu')).deriv_eq]
    exact hER u hu'
  · by_cases hs0 : s = 0
    · rw [hs0, hΦ.zero] at hm
      have h4 := hslab i hi k u hu h3
      refine hGμ k u hu hm (abs_lt.2 ?_)
      constructor <;> linarith [h2.1, h2.2, h4.1, h4.2, (hlt i hi).1, (hlt i hi).2]
    · obtain ⟨m, hm', hd⟩ := hsm hs0
      obtain ⟨p', hp', hpS, hpB⟩ := hG _ hm
      exact absurd hpB (hskel m hm' k u hu (hdist m hm' k u hu hd) s hs p' (hp' ▸ hpS) hp'.symm)
  · have h2 : Ioo (l 0 + δ) (l N - δ) ⊆ Ioo (l 0) (l N) :=
      Ioo_subset_Ioo (by linarith) (by linarith)
    obtain ⟨i, hi, hli⟩ := exists_level_mem_uIcc (fun i hi => (hlt i hi).2) (h2 hmem0)
      (h2 (hl k _ (hxI k))) (by linarith [sub_zero (t k (x k)) ▸ (hε₁t k).1])
    obtain ⟨u, hu, hul⟩ := intermediate_value_uIcc (f := t' k) (a := 0) (b := x k)
      (fun u hu => (ht' k u (uIcc_subset_Icc hI0 (hxI k) hu)).continuousAt.continuousWithinAt)
      (by rwa [h0' k, hxe k])
    rw [uIcc_of_le (hx k).1.le] at hu
    refine ⟨i, hi, u, ⟨hu.1.lt_of_ne' fun h2 => ?_, by linarith [hu.2, (hx k).2]⟩, hul⟩
    have h3 := hlδ i hi
    rw [← hul, h2, h0' k, abs_zero] at h3
    exact hδ.not_gt h3
  · have h3 : ∀ y, ε₁ < |y| / 2 → y ∉ Icc (l i - δ) (l (i + 1) + δ) := fun y hy h3 => by
      rcases abs_cases y with h4 | h4 <;>
        linarith [h2.1, h2.2, h3.1, h3.2, (hlt i hi).1, (hlt i hi).2]
    exact ⟨hxe k ▸ h3 _ (hε₁t k).1, hxe' k ▸ h3 _ (hε₁t k).2⟩

end FurtherProofs.ContactClass
