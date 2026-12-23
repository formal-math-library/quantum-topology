/-
Maps of a disc are pushed off a two-sided disc.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Discs pushed off a disc

Let `A` be a subset of a space and let `e` be a chart of a neighbourhood of a disc in `A`, in which
`A` is the product of the closed unit disc and the line. A map of a disc into `A` whose rim misses a
neighbourhood of the disc can be changed inside so that it misses the disc, with the same rim.

The map is cut off along the part of the preimage of the disc that bounds the outer region, and the
outer region is contracted in the neighbourhood of the disc to an arc from one side of the disc to
the other. If the region reaches both sides, then they are joined off the disc.

## Main results

* `Published2.Links.EmbeddedDiagram.exists_pushOff`.
-/

open Filter Metric Set Topology

namespace Published2.Links.EmbeddedDiagram

/-- The plane without the open unit disc is connected. -/
theorem isPreconnected_one_le_norm : IsPreconnected {z : ℂ | 1 ≤ ‖z‖} := by
  have h1 : IsPreconnected (sphere (0 : ℂ) 1 ×ˢ Ici (1 : ℝ)) :=
    (isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0 1).prod
      isPreconnected_Ici
  convert h1.image (fun p : ℂ × ℝ => p.2 • p.1) (by fun_prop) using 1
  ext z
  constructor
  · intro hz
    have h0 : ‖z‖ ≠ 0 := (one_pos.trans_le hz).ne'
    exact ⟨((‖z‖⁻¹ : ℝ) • z, ‖z‖), ⟨by simp [h0], hz⟩, smul_inv_smul₀ h0 z⟩
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
    have h3 : (1 : ℝ) ≤ p.2 := h2
    simp only [mem_ofPred_eq, norm_smul, mem_sphere_zero_iff_norm.1 h1, mul_one,
      Real.norm_of_nonneg (zero_le_one.trans h3), h3]

variable {X : Type*} [TopologicalSpace X] [T2Space X] {e : OpenPartialHomeomorph (ℂ × ℝ) X}
  {A : Set X} {f : ℂ → X}

/-- **A map of a disc is pushed off a disc.** In the chart `e` the set `A` is the product of the
closed unit disc and an interval. A map of the plane into `A` which at the points of norm at least
one misses the part of this product with heights between `-1` and `1` agrees there with a map into
`A` that misses the disc at height zero. -/
theorem exists_pushOff (he : closedBall 0 1 ×ˢ Icc (-1) 1 ⊆ e.source)
    (hA : ∀ p ∈ e.source, e p ∈ A ↔ ‖p.1‖ ≤ 1) (hf : Continuous f) (hfA : ∀ z, f z ∈ A)
    (hrim : ∀ z, 1 ≤ ‖z‖ → f z ∉ e '' (closedBall 0 1 ×ˢ Icc (-1) 1)) :
    ∃ g : ℂ → X, Continuous g ∧ (∀ z, g z ∈ A \ e '' (closedBall 0 1 ×ˢ {0})) ∧
      ∀ z, 1 ≤ ‖z‖ → g z = f z := by
  classical
  set N := e '' (closedBall 0 1 ×ˢ Icc (-1) 1)
  set D := e '' (closedBall 0 1 ×ˢ {0})
  have hN : IsClosed N := (((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn
    (e.continuousOn.mono he)).isClosed
  have hD₀ : closedBall (0 : ℂ) 1 ×ˢ {(0 : ℝ)} ⊆ closedBall 0 1 ×ˢ Icc (-1) 1 :=
    prod_mono_right (singleton_subset_iff.2 ⟨by norm_num, by norm_num⟩)
  have hDN : D ⊆ N := image_mono hD₀
  have hD : IsClosed D := (((isCompact_closedBall _ _).prod
    isCompact_singleton).image_of_continuousOn (e.continuousOn.mono (hD₀.trans he))).isClosed
  have hNt : N ⊆ e.target := image_subset_iff.2 fun p hp => e.map_source (he hp)
  -- the coordinates of the map
  set p : ℂ → ℂ × ℝ := fun z => e.symm (f z)
  have hp : ∀ z, f z ∈ e.target → p z ∈ e.source ∧ e (p z) = f z ∧ ‖(p z).1‖ ≤ 1 := fun z hz =>
    ⟨e.map_target hz, e.right_inv hz,
      (hA _ (e.map_target hz)).1 ((e.right_inv hz).symm ▸ hfA z)⟩
  have hpc : ∀ z, f z ∈ e.target → ContinuousAt p z := fun z hz =>
    (e.continuousAt_symm hz).comp hf.continuousAt
  have hpN : ∀ z, f z ∈ e.target → |(p z).2| ≤ 1 → f z ∈ N := fun z hz h =>
    ⟨p z, ⟨mem_closedBall_zero_iff.2 (hp z hz).2.2, abs_le.1 h⟩, (hp z hz).2.1⟩
  have hpD : ∀ z, f z ∈ D → (p z).2 = 0 := by
    rintro z ⟨q, hq, hqz⟩
    have : p z = q := by
      change e.symm (f z) = q
      rw [← hqz, e.left_inv (he (hD₀ hq))]
    exact this ▸ hq.2
  have hmemA : ∀ (w : ℂ) (s : ℝ), ‖w‖ ≤ 1 → s ≠ 0 → (w, s) ∈ e.source → e (w, s) ∈ A \ D :=
    fun w s hw hs hws => ⟨(hA _ hws).2 hw, fun ⟨q, hq, h⟩ => hs (by
      rw [← show q.2 = s from congrArg Prod.snd (e.injOn (he (hD₀ hq)) hws h)]
      exact hq.2)⟩
  have hsrc : ∀ (w : ℂ) (s : ℝ), ‖w‖ ≤ 1 → |s| ≤ 1 → (w, s) ∈ e.source := fun w s hw hs =>
    he ⟨mem_closedBall_zero_iff.2 hw, abs_le.1 hs⟩
  -- the outer region
  have hZ : IsClosed (f ⁻¹' D) := hD.preimage hf
  set Q := connectedComponentIn (f ⁻¹' D)ᶜ 1
  have hQ : IsOpen Q := hZ.isOpen_compl.connectedComponentIn
  have hQD : ∀ z ∈ Q, f z ∉ D := fun z hz => connectedComponentIn_subset _ _ hz
  have hout : ∀ z : ℂ, 1 ≤ ‖z‖ → z ∈ Q := fun z hz =>
    isPreconnected_one_le_norm.subset_connectedComponentIn (by simp)
      (fun y hy h => hrim y hy (hDN h)) hz
  have hQc : IsPathConnected Q := (hQ.isConnected_iff_isPathConnected).1
    ⟨⟨1, hout 1 (by simp)⟩, isPreconnected_connectedComponentIn⟩
  -- the arc through which the region passes the disc
  have hjoin : ∀ z, f z ∈ e.target → |(p z).2| = 1 / 2 →
      JoinedIn (A \ D) (f z) (e (0, (p z).2)) := fun z hz h => by
    obtain ⟨-, h2, h3⟩ := hp z hz
    have hs : (p z).2 ≠ 0 := fun h0 => by norm_num [h0] at h
    have hn : ∀ r ∈ Icc (0 : ℝ) 1, ‖r • (p z).1‖ ≤ 1 := fun r hr => by
      rw [norm_smul, Real.norm_of_nonneg hr.1]
      exact mul_le_one₀ hr.2 (norm_nonneg _) h3
    have hs1 : |(p z).2| ≤ 1 := by rw [h]; norm_num
    have hc : ContinuousOn (fun r : ℝ => e ((1 - r) • (p z).1, (p z).2)) (Icc 0 1) :=
      e.continuousOn.comp (by fun_prop) fun r hr =>
        hsrc _ _ (hn _ ⟨by linarith [hr.2], by linarith [hr.1]⟩) hs1
    refine JoinedIn.ofLine hc (by simpa using h2) (by simp) ?_
    rintro _ ⟨r, hr, rfl⟩
    have hr' : 1 - r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    exact hmemA _ _ (hn _ hr') hs (hsrc _ _ (hn _ hr') hs1)
  obtain ⟨α, hα, hαA, hαe⟩ : ∃ α : ℝ → X, Continuous α ∧ (∀ s, α s ∈ A \ D) ∧
      ∀ z ∈ Q, f z ∈ e.target → |(p z).2| = 1 / 2 → α (p z).2 = e (0, (p z).2) := by
    have hc : ∀ s : ℝ, |s| = 1 / 2 → e (0, s) ∈ A \ D := fun s hs =>
      hmemA 0 s (by simp) (fun h0 => by norm_num [h0] at hs) (hsrc 0 s (by simp) (by
        rw [hs]; norm_num))
    by_cases h1 : ∃ z ∈ Q, f z ∈ e.target ∧ (p z).2 = 1 / 2
    · by_cases h2 : ∃ z ∈ Q, f z ∈ e.target ∧ (p z).2 = -(1 / 2)
      · obtain ⟨z, hz, hze, hzs⟩ := h1
        obtain ⟨y, hy, hye, hys⟩ := h2
        have hzy : JoinedIn (A \ D) (f y) (f z) :=
          ((hQc.joinedIn y hy z hz).map hf).mono
            (image_subset_iff.2 fun x hx => ⟨hfA x, hQD x hx⟩)
        have h3 := (hjoin y hye (by rw [hys]; norm_num)).symm.trans
          (hzy.trans (hjoin z hze (by rw [hzs]; norm_num)))
        rw [hzs, hys] at h3
        refine ⟨fun s => h3.somePath.extend (s + 1 / 2), by fun_prop, fun s => ?_,
          fun x _ _ hx => ?_⟩
        · exact h3.somePath_mem _
        · rcases eq_or_eq_neg_of_abs_eq hx with h | h <;> rw [h] <;> norm_num
      · exact ⟨fun _ => e (0, 1 / 2), continuous_const, fun _ => hc _ (by norm_num),
          fun x hx hxe h => (eq_or_eq_neg_of_abs_eq h).elim (fun h => by rw [h])
            fun h => absurd ⟨x, hx, hxe, h⟩ h2⟩
    · exact ⟨fun _ => e (0, -(1 / 2)), continuous_const, fun _ => hc _ (by norm_num),
        fun x hx hxe h => (eq_or_eq_neg_of_abs_eq h).elim (fun h => absurd ⟨x, hx, hxe, h⟩ h1)
          fun h => by rw [h]⟩
  -- the contraction
  set G : ℂ × ℝ → X := fun q => e (min 1 (2 * |q.2| - 1) • q.1, q.2)
  set E : ℂ × ℝ → X := fun q => if |q.2| ≤ 1 / 2 then α q.2 else G q
  have hsm : ∀ q ∈ e.source, ‖q.1‖ ≤ 1 → 1 / 2 ≤ |q.2| →
      ‖min 1 (2 * |q.2| - 1) • q.1‖ ≤ 1 ∧ (min 1 (2 * |q.2| - 1) • q.1, q.2) ∈ e.source :=
    fun q hq hq1 hq2 => by
      have h0 : 0 ≤ min 1 (2 * |q.2| - 1) := le_min zero_le_one (by linarith)
      have h1 : ‖min 1 (2 * |q.2| - 1) • q.1‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg h0]
        exact mul_le_one₀ (min_le_left _ _) (norm_nonneg _) hq1
      refine ⟨h1, ?_⟩
      rcases le_total |q.2| 1 with h | h
      · exact hsrc _ _ h1 h
      · rwa [min_eq_left (by linarith), one_smul]
  have hGc : ∀ q ∈ e.source, ‖q.1‖ ≤ 1 → 1 / 2 ≤ |q.2| → ContinuousAt G q := fun q hq hq1 hq2 =>
    (e.continuousAt (hsm q hq hq1 hq2).2).comp (f := fun r : ℂ × ℝ =>
      (min 1 (2 * |r.2| - 1) • r.1, r.2)) (by fun_prop)
  have hEc : ∀ q ∈ e.source, ‖q.1‖ ≤ 1 → (|q.2| = 1 / 2 → α q.2 = e (0, q.2)) →
      ContinuousAt E q := fun q hq hq1 hq2 => by
    have h1 : ContinuousAt (fun r : ℂ × ℝ => |r.2|) q := by fun_prop
    have h2 : ContinuousAt (fun r : ℂ × ℝ => α r.2) q := by fun_prop
    rcases lt_trichotomy |q.2| (1 / 2) with h | h | h
    · exact h2.congr ((h1.eventually_lt continuousAt_const h).mono fun r hr => (if_pos hr.le).symm)
    · have h3 : E q = α q.2 := if_pos h.le
      have h4 : G q = α q.2 := by
        rw [hq2 h]
        simp [G, h]
      rw [ContinuousAt, h3]
      exact h2.tendsto.if' (h4 ▸ (hGc q hq hq1 h.ge).tendsto)
    · exact (hGc q hq hq1 h.le).congr ((continuousAt_const.eventually_lt h1 h).mono fun r hr =>
        (if_neg (not_le.2 hr)).symm)
  have hEA : ∀ q ∈ e.source, ‖q.1‖ ≤ 1 → E q ∈ A \ D := fun q hq hq1 => by
    by_cases h : |q.2| ≤ 1 / 2
    · rw [show E q = α q.2 from if_pos h]
      exact hαA _
    · obtain ⟨h1, h2⟩ := hsm q hq hq1 (not_le.1 h).le
      rw [show E q = G q from if_neg h]
      exact hmemA _ _ h1 (fun h0 => h (by rw [h0]; norm_num)) h2
  have hEf : ∀ z, f z ∈ e.target → f z ∉ N → E (p z) = f z := fun z hz hzN => by
    have h1 : 1 < |(p z).2| := not_le.1 fun h => hzN (hpN z hz h)
    refine (if_neg (by linarith)).trans ?_
    change e (min 1 (2 * |(p z).2| - 1) • (p z).1, (p z).2) = f z
    rw [min_eq_left (by linarith), one_smul]
    exact (hp z hz).2.1
  set g : ℂ → X := fun z => if z ∈ Q then if f z ∈ e.target then E (p z) else f z else α 0
  have hgQ : ∀ z ∈ Q, f z ∈ e.target → g z = E (p z) := fun z hz hzt =>
    (if_pos hz).trans (if_pos hzt)
  have hgf : ∀ z ∈ Q, f z ∉ N → g z = f z := fun z hz hzN => by
    by_cases hzt : f z ∈ e.target
    exacts [(hgQ z hz hzt).trans (hEf z hzt hzN), (if_pos hz).trans (if_neg hzt)]
  refine ⟨g, continuous_iff_continuousAt.2 fun z => ?_, fun z => ?_,
    fun z hz => hgf z (hout z hz) (hrim z hz)⟩
  · by_cases hz : z ∈ Q
    · by_cases hzt : f z ∈ e.target
      · refine ((hEc _ (hp z hzt).1 (hp z hzt).2.2 (hαe z hz hzt)).comp (hpc z hzt)).congr ?_
        filter_upwards [hQ.mem_nhds hz, (e.open_target.preimage hf).mem_nhds hzt] with y hy hyt
        exact (hgQ y hy hyt).symm
      · refine hf.continuousAt.congr ?_
        filter_upwards [hQ.mem_nhds hz,
          (hN.isOpen_compl.preimage hf).mem_nhds fun h => hzt (hNt h)] with y hy hyN
        exact (hgf y hy hyN).symm
    have hg0 : g z = α 0 := if_neg hz
    by_cases hzD : f z ∈ D
    · have hzt : f z ∈ e.target := hNt (hDN hzD)
      have h1 : ContinuousAt (fun y => (p y).2) z := (hpc z hzt).snd
      have h2 : Tendsto (fun y => if y ∈ Q then α (p y).2 else α 0) (𝓝 z) (𝓝 (α 0)) := by
        refine Tendsto.if' ?_ tendsto_const_nhds
        rw [← hpD z hzD]
        exact hα.continuousAt.comp h1
      rw [ContinuousAt, hg0]
      refine h2.congr' ?_
      filter_upwards [(e.open_target.preimage hf).mem_nhds hzt,
        h1.abs.eventually_lt continuousAt_const
          (show |(p z).2| < 1 / 2 by rw [hpD z hzD]; norm_num)] with y hyt hy
      by_cases hyQ : y ∈ Q
      · rw [if_pos hyQ, hgQ y hyQ hyt]
        exact (if_pos hy.le).symm
      · rw [if_neg hyQ]
        exact (if_neg hyQ).symm
    · refine (continuousAt_const (y := α 0)).congr ?_
      filter_upwards [hZ.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hzD)]
        with y hy
      refine (if_neg fun hyQ => hz ?_).symm
      rw [show Q = _ from connectedComponentIn_eq hyQ, ← connectedComponentIn_eq hy]
      exact mem_connectedComponentIn hzD
  · by_cases hz : z ∈ Q
    · by_cases hzt : f z ∈ e.target
      · exact hgQ z hz hzt ▸ hEA _ (hp z hzt).1 (hp z hzt).2.2
      · exact hgf z hz (fun h => hzt (hNt h)) ▸ ⟨hfA z, hQD z hz⟩
    · rw [show g z = α 0 from if_neg hz]
      exact hαA 0

end Published2.Links.EmbeddedDiagram
