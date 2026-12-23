/-
Trajectories for perturbations that converge stay near the pairs where they end.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.FollowsTrajectories
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.NearPairs

/-!
# Trajectories which end near given pairs

Let trajectories for perturbations that converge end near finitely many nondegenerate stationary
pairs.  If the trajectories of the limit perturbation which end at these pairs begin there, too,
then the given trajectories are near these pairs at all times at which they hardly move.

## Main result

* `FurtherProofs.MonopoleKnot.FollowsTrajectories.exists_eventually_isNearPair`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {G : Type*} {x : G → MonopoleFloer.Field Y} (hx : ∀ m, IsStationary he u q (x m))
  {ρ₀ : ℝ} (hρ₀ : ∀ y, IsStationary he u q y → ∀ m,
    IsNearPair he u 0 ρ₀ y (x m) → ∃ g ∈ gaugeGroup Y, gaugeField he u g y = x m)
  {ρ : ℝ} (hρ : 0 < ρ) (hρρ : 3 * ρ ≤ ρ₀)
include hu hu0 hx hρ₀ hρ hρρ

omit [T2Space Y] [ConnectedSpace Y] in
/-- Paths which are near some stationary pairs stay near the pairs `x m`. -/
theorem exists_isNearPair_of_forall {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    {I : Set ℝ} (hI : I.OrdConnected)
    (h : ∀ s ∈ I, ∃ y ∈ {y | IsStationary he u q y}, IsNearPair he u 0 ρ (z s) y) {s s' : ℝ}
    (hs : s ∈ I) (hs' : s' ∈ I) (hsx : ∃ m, IsNearPair he u 0 ρ (z s) (x m)) :
    ∃ m, IsNearPair he u 0 ρ (z s') (x m) := by
  obtain ⟨m, hm⟩ := hsx
  obtain ⟨y, hy, hsy⟩ := h s' hs'
  have h0 {y y' : MonopoleFloer.Field Y} {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
      (h : gaugeField he u g y = y') : IsNearPair he u 0 0 y y' :=
    ⟨g, hg, by rw [h, sub_self, fieldNorm_zero_right]⟩
  let L (y : MonopoleFloer.Field Y) : Prop := ∃ m, ∃ g ∈ gaugeGroup Y, gaugeField he u g y = x m
  have h1 {y y' : MonopoleFloer.Field Y} (hy : IsStationary he u q y) (hy' : IsStationary he u q y')
      (hyy : IsNearPair he u 0 (3 * ρ) y y') (h : L y) : L y' := by
    obtain ⟨m, g, hg, h⟩ := h
    exact ⟨m, hρ₀ _ hy' m ((hyy.trans hu hu0 (h0 hg h) hy.smooth hy'.smooth (hx m).smooth).mono
      le_rfl (by linarith))⟩
  have h3 := eq_of_forall_isNearPair hu hu0 hz hρ hI (fun y hy => hy.smooth) h
    (L := L) (fun y hy y' hy' hyy => propext ⟨h1 hy hy' hyy,
      h1 hy' hy (hyy.symm hu hu0 hy.smooth hy'.smooth)⟩) hs hs' (hx m) hy hm hsy
  obtain ⟨m', g, hg, h4⟩ := h3.mp ⟨m, _, const_mem_gaugeGroup norm_one, gaugeField_one _⟩
  have hz' := isSmoothField_slice hz s'
  exact ⟨m', ((hsy.symm hu hu0 hz' hy.smooth).trans hu hu0 (h0 hg h4) hy.smooth hz'
    (hx m').smooth).mono le_rfl (add_zero ρ).le⟩

include hq

/-- **Trajectories which end near given pairs** are near these pairs at all times at which they
hardly move, if the limits which end there begin there. -/
theorem FollowsTrajectories.exists_eventually_isNearPair
    (hM : IsMorse he u q (nearPairs he u x ρ)) {N : ℕ} {τ : Fin N → ℕ → ℝ}
    {z : ℕ → ℝ → MonopoleFloer.Field Y} {w : Fin N → ℝ → MonopoleFloer.Field Y}
    (h : FollowsTrajectories he u q {y | IsStationary he u q y} 0 ρ (fun _ => univ) τ z w)
    (hz : ∀ n, IsSmoothFamily (z n)) {E : ℝ}
    (hE : ∀ i a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (w i) t) ^ 2 ≤ E)
    (hlast : ∀ᶠ n in atTop, ∃ᶠ s in atTop, ∃ m, IsNearPair he u 0 ρ (z n s) (x m))
    (hend : ∀ i m, ∀ g ∈ gaugeGroup Y, TendsToField e atTop (w i) (gaugeField he u g (x m)) →
      ∃ m', ∃ g ∈ gaugeGroup Y, TendsToField e atBot (w i) (gaugeField he u g (x m'))) :
    ∃ R, ∀ᶠ n in atTop, ∀ s, (∀ i, R ≤ |s - τ i n|) → ∃ m, IsNearPair he u 0 ρ (z n s) (x m) := by
  obtain ⟨R, hR⟩ := h.exists_isNearPair
  have hR0 := abs_nonneg R
  let Q (n : ℕ) (s : ℝ) : Prop := ∀ i, |R| ≤ |s - τ i n|
  let P (n : ℕ) (s : ℝ) : Prop := ∃ m, IsNearPair he u 0 ρ (z n s) (x m)
  have hττ : ∀ᶠ n in atTop, ∀ i j, i < j → 2 * |R| < τ j n - τ i n :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : i < j
      · exact ((h.tendsto_sub i j hij).eventually_gt_atTop _).mono fun n hn _ => hn
      · exact .of_forall fun n hn => absurd hn hij
  -- quiet intervals
  have hJ : ∀ᶠ n in atTop, ∀ J : Set ℝ, J.OrdConnected → (∀ s ∈ J, Q n s) → ∀ s ∈ J, ∀ s' ∈ J,
      P n s → P n s' := by
    filter_upwards [hR] with n hn J hJ hJQ s hs s' hs' hP
    exact exists_isNearPair_of_forall hu hu0 hx hρ₀ hρ hρρ (hz n) hJ
      (fun s hs => hn s (subset_univ _) fun i => (le_abs_self R).trans (hJQ s hs i)) hs hs' hP
  -- from the next mark to the left
  have hK : ∀ᶠ n in atTop, ∀ s, Q n s → (∀ j, s ≤ τ j n → P n (τ j n - |R|)) → P n s := by
    filter_upwards [hJ, hττ, hlast] with n h1 h2 h3 s hs h4
    by_cases h5 : ∃ j, s ≤ τ j n
    · obtain ⟨j, hj, hmin⟩ := wellFounded_lt.has_min {j | s ≤ τ j n} h5
      have h6 := hs j
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hj)] at h6
      have h7 : s ≤ τ j n - |R| := by linarith
      refine h1 (Icc s (τ j n - |R|)) ordConnected_Icc (fun r hr i => ?_) _ ⟨h7, le_rfl⟩ _
        ⟨le_rfl, h7⟩ (h4 j hj)
      rcases lt_trichotomy i j with hij | rfl | hij
      · have h8 := hs i
        have h9 : τ i n < s := not_le.1 fun h => hmin i h hij
        rw [abs_of_pos (sub_pos.2 h9)] at h8
        exact (by linarith [hr.1] : |R| ≤ r - τ i n).trans (le_abs_self _)
      · exact (by linarith [hr.2] : |R| ≤ -(r - τ i n)).trans (neg_le_abs _)
      · exact (by linarith [hr.2, h2 j i hij] : |R| ≤ -(r - τ i n)).trans (neg_le_abs _)
    · push Not at h5
      obtain ⟨r, hr, hr'⟩ := (h3.and_eventually (eventually_ge_atTop s)).exists
      refine h1 (Ici s) ordConnected_Ici (fun r hr i => ?_) r hr' _ self_mem_Ici hr
      have h8 := hs i
      rw [abs_of_pos (sub_pos.2 (h5 i))] at h8
      exact (by linarith [mem_Ici.1 hr] : |R| ≤ r - τ i n).trans (le_abs_self _)
  -- across a mark
  have hM' (i : Fin N) : ∀ᶠ n in atTop, (∀ s, Q n s → τ i n < s → P n s) → P n (τ i n - |R|) := by
    obtain ⟨g, hg, hlim⟩ := h.exists_tendsToPath i
    have hw := (h.isFlowOn i).1
    have hnear (t : ℝ) {r : ℝ} (hr : 0 < r) := hlim.eventually_isNearPair hu hu0 hg hz hw 0 hr t
    have hfar (B : ℝ) : ∀ᶠ n in atTop, ∀ j, (i < j → τ i n + B ≤ τ j n) ∧
        (j < i → τ j n + B ≤ τ i n) := eventually_all.2 fun j => by
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact ((h.tendsto_sub i j hij).eventually_ge_atTop B).mono fun n hn =>
          ⟨fun _ => by linarith, fun h => absurd h hij.not_gt⟩
      · exact .of_forall fun n => ⟨fun h => absurd h (lt_irrefl i), fun h => absurd h (lt_irrefl i)⟩
      · exact ((h.tendsto_sub j i hij).eventually_ge_atTop B).mono fun n hn =>
          ⟨fun h => absurd h hij.not_gt, fun _ => by linarith⟩
    by_contra hf
    simp only [not_eventually, Classical.not_imp] at hf
    -- the limit ends near the pairs
    have h1 : ∀ᶠ t in atTop, w i t ∈ nearPairs he u x ρ := by
      filter_upwards [eventually_gt_atTop |R|] with t ht r hr
      obtain ⟨n, ⟨h1, -⟩, h2, h3⟩ := (hf.and_eventually ((hnear t (sub_pos.2 hr)).and
        (hfar (t + |R|)))).exists
      have h4 (j : Fin N) : |R| ≤ |τ i n + t - τ j n| := by
        rcases lt_trichotomy i j with hij | rfl | hij
        · exact (by linarith [(h3 j).1 hij] : |R| ≤ -(τ i n + t - τ j n)).trans (neg_le_abs _)
        · exact (by linarith : |R| ≤ τ i n + t - τ i n).trans (le_abs_self _)
        · exact (by linarith [(h3 j).2 hij] : |R| ≤ τ i n + t - τ j n).trans (le_abs_self _)
      obtain ⟨m, hm⟩ := h1 (τ i n + t) h4 (by linarith)
      exact ⟨m, (h2.trans hu hu0 hm (isSmoothField_slice (hz n) _) (isSmoothField_slice hw t)
        (hx m).smooth).mono le_rfl (by linarith)⟩
    obtain ⟨m, g₁, hg₁, h2⟩ := exists_tendsToField_of_mem_nearPairs hu hu0 hq hρ₀ (by linarith) hM
      (h.isFlowOn i) (hE i) (.inr rfl) univ_mem h1
    -- so it begins there
    obtain ⟨m', g₂, hg₂, h3⟩ := hend i m g₁ hg₁ h2
    have hn := SeibergWitten.contMDiff_direction he u hu hu0
    have hx' := isSmoothField_gaugeField (he := he) hn hg₂ (hx m').smooth
    obtain ⟨t, ht, ht'⟩ := ((((tendsToField_iff he (isSmoothField_slice hw) hx').1 h3
      0).eventually_le_const (half_pos hρ)).and (eventually_le_atBot (-|R|))).exists
    have h4 : IsNearPair he u 0 (ρ / 2) (x m') (w i t) :=
      ⟨g₂, hg₂, by rwa [fieldNorm_sub_comm he hx' (isSmoothField_slice hw t)]⟩
    obtain ⟨n, ⟨-, h5⟩, h6, h7, h8⟩ := (hf.and_eventually ((hnear t (half_pos hρ)).and
      (hJ.and (hfar (|R| - t))))).exists
    have hzs := isSmoothField_slice (hz n) (τ i n + t)
    refine h5 (h7 (Icc (τ i n + t) (τ i n - |R|)) ordConnected_Icc (fun s hs j => ?_) (τ i n + t)
      ⟨le_rfl, by linarith⟩ _ ⟨by linarith, le_rfl⟩ ⟨m', ?_⟩)
    · rcases lt_trichotomy i j with hij | rfl | hij
      · exact (by linarith [(h8 j).1 hij, hs.2] : |R| ≤ -(s - τ j n)).trans (neg_le_abs _)
      · exact (by linarith [hs.2] : |R| ≤ -(s - τ i n)).trans (neg_le_abs _)
      · exact (by linarith [(h8 j).2 hij, hs.1] : |R| ≤ s - τ j n).trans (le_abs_self _)
    · exact ((h6.symm hu hu0 hzs (isSmoothField_slice hw t)).trans hu hu0
        (h4.symm hu hu0 (hx m').smooth (isSmoothField_slice hw t)) (isSmoothField_slice hw t) hzs
          (hx m').smooth).mono le_rfl (add_halves ρ).le
  refine ⟨|R|, ?_⟩
  filter_upwards [hK, eventually_all.2 hM', hττ] with n h1 h2 h3
  have h4 (i : Fin N) : P n (τ i n - |R|) := by
    induction i using WellFoundedGT.induction with
    | _ i ih =>
      refine h2 i fun s hs hsi => h1 s hs fun j hj => ih j ?_
      by_contra! hji
      rcases hji.eq_or_lt with rfl | hji
      · exact (hsi.trans_le hj).false
      · linarith [h3 j i hji]
  exact fun s hs => h1 s hs fun j _ => h4 j

end FurtherProofs.MonopoleKnot
