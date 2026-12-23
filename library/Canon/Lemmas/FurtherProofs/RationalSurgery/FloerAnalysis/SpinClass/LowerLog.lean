/-
Functions without zeros on the level which are one near the circles have logarithms off them.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.SourceDisc

/-!
# Logarithms off the circles

A function without zeros on the level which is `1` near the lower circles extends over the
handlebody, and the level off the circles flows back to the source.  Hence the function has a
continuous logarithm on the whole level off the circles.

## Main results

* `FloerAnalysis.SpinClass.LowerFlow.exists_log_off_circles`
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function PoleDegree

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow

open _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  (F : LowerFlow w g)

/-- Near a point of the level off the closed circles the flow backwards ends uniformly in any
neighbourhood of the source. -/
theorem eventually_flow_mem (hC : ∀ i, IsClosed (F.circle i)) {p : M} (_hp : p ∈ F.level)
    (hpc : ∀ i, p ∉ F.circle i) {O : Set M} (hO : O ∈ 𝓝 F.a₀) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[F.level] p, F.Θ (Real.log a.1) a.2 ∈ O := by
  obtain ⟨K, hKn, hKo, hKc⟩ := local_compact_nhds
    ((isClosed_iUnion_of_finite hC).isOpen_compl.mem_nhds
      fun h => (mem_iUnion.1 h).elim fun i hi => hpc i hi)
  have ht : (0 : R3) ∈ F.e₀.target := F.e₀_a₀ ▸ F.e₀.map_source F.mem_e₀
  have hev : ∀ᶠ y in 𝓝 (0 : R3), y ∈ F.e₀.target ∧ F.e₀.symm y ∈ O := by
    refine (Filter.eventually_mem_set.2 (F.e₀.open_target.mem_nhds ht)).and
      ((F.e₀.continuousAt_symm ht).eventually_mem ?_)
    rwa [← F.e₀_a₀, F.e₀.left_inv F.mem_e₀]
  obtain ⟨ρ, hρ, hsub⟩ := eventually_nhds_iff_ball.1 hev
  obtain ⟨T, -, hT⟩ := F.exists_time_back (hKc.inter_left F.isClosed_level) inter_subset_left
    (fun i => disjoint_left.2 fun q hq hi => hKo hq.2 (mem_iUnion.2 ⟨i, hi⟩)) hρ
    fun y hy => (hsub y hy).1
  have h1 : ∀ᶠ τ : ℝ in 𝓝[>] 0, Real.log τ ≤ -T :=
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot _)
  have h2 : ∀ᶠ q in 𝓝[F.level] p, q ∈ F.level ∩ K :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds hKn)
  filter_upwards [h1.prod_mk h2] with a ha
  obtain ⟨y, hy, e⟩ := hT _ ha.2 _ ha.1
  exact e ▸ (hsub y hy).2

/-- **A logarithm off the circles.**  A function without zeros on the level which is `1` near the
circles has a continuous logarithm off them. -/
theorem exists_log_off_circles (hC : ∀ i, IsClosed (F.circle i)) {z : M} (hz : z ∈ F.level)
    (hzc : ∀ i, z ∉ F.circle i) {q : M → ℂ} (hq : ContinuousOn q F.level)
    (h0 : ∀ p ∈ F.level, q p ≠ 0) {V : Set M} (hV : IsOpen V) (hVc : ∀ i, F.circle i ⊆ V)
    (h1 : ∀ p ∈ F.level ∩ V, q p = 1) :
    ∃ l : M → ℂ, ContinuousOn l (F.level \ ⋃ i, F.circle i) ∧
      ∀ p ∈ F.level \ ⋃ i, F.circle i, Complex.exp (l p) = q p := by
  classical
  obtain ⟨κ, hκ, -, -⟩ := F.exists_sourceFrame hz
    ((F.tendsto_atBot_of_level hz).resolve_right fun ⟨i, hi⟩ => hzc i ⟨hz, hi.2⟩)
  obtain ⟨A, hA, hA0, hAq⟩ := exists_extension hκ hq h0 hV hVc h1
  have ha : F.a₀ ∈ F.below := F.a₀_lt.le
  set U := F.level \ ⋃ i, F.circle i with hU
  let Φ : unitInterval × U → ℂ := fun a =>
    if (a.1 : ℝ) = 0 then A F.a₀ else A (F.Θ (Real.log a.1) a.2)
  have hmem : ∀ a : unitInterval × U, F.Θ (Real.log a.1) a.2 ∈ F.below := fun a =>
    F.flow_mem_below (F.mem_below_of_level a.2.2.1) (Real.log_nonpos a.1.2.1 a.1.2.2)
  have hΦ0 : ∀ a, Φ a ≠ 0 := fun a => by
    simp only [Φ]
    split_ifs
    exacts [hA0 _ ha, hA0 _ (hmem a)]
  have hΦ : Continuous Φ := continuous_iff_continuousAt.2 fun ⟨τ, p⟩ => by
    by_cases hτ : (τ : ℝ) = 0
    · rw [ContinuousAt, show Φ (τ, p) = A F.a₀ from if_pos hτ]
      intro W hW
      obtain ⟨O, hO, hOW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hA F.a₀ ha hW)
      have hpc : ∀ i, (p : M) ∉ F.circle i := fun i h => p.2.2 (mem_iUnion.2 ⟨i, h⟩)
      obtain ⟨I₁, hI₁, P, hP, hIP⟩ := mem_prod_iff.1 (F.eventually_flow_mem hC p.2.1 hpc hO)
      obtain ⟨J, hJ, hJI⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hI₁
      obtain ⟨P', hP', hPP⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hP
      have hn : (Subtype.val ⁻¹' J) ×ˢ (Subtype.val ⁻¹' P') ∈ 𝓝 (τ, p) :=
        prod_mem_nhds (continuous_subtype_val.continuousAt.preimage_mem_nhds (by rwa [hτ]))
          (continuous_subtype_val.continuousAt.preimage_mem_nhds hP')
      refine mem_map.2 (mem_of_superset hn fun a ha' => ?_)
      show Φ a ∈ W
      simp only [Φ]
      split_ifs with h
      · exact mem_of_mem_nhds hW
      · exact hOW ⟨hIP (mk_mem_prod (hJI ⟨ha'.1, lt_of_le_of_ne a.1.2.1 (Ne.symm h)⟩)
          (hPP ⟨ha'.2, a.2.2.1⟩)), hmem a⟩
    · have hev : ∀ᶠ a : unitInterval × U in 𝓝 (τ, p), (a.1 : ℝ) ≠ 0 :=
        ((isOpen_ne (x := (0 : ℝ))).preimage
          (continuous_subtype_val.comp continuous_fst)).mem_nhds hτ
      have hg : ContinuousAt (fun a : unitInterval × U => F.Θ (Real.log a.1) a.2) (τ, p) :=
        F.continuous_flow.continuousAt.comp
          ((ContinuousAt.log (f := fun a : unitInterval × U => (a.1 : ℝ))
            (continuous_subtype_val.comp continuous_fst).continuousAt hτ).prodMk
            (continuous_subtype_val.comp continuous_snd).continuousAt)
      refine ContinuousAt.congr ?_ (hev.mono fun a ha' => (if_neg ha').symm)
      exact (hA _ (hmem (τ, p))).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hg, Eventually.of_forall hmem⟩)
  obtain ⟨l, hl, hle⟩ := CircleLog.exists_log_of_homotopy Φ hΦ hΦ0
    (fun _ => Complex.log (A F.a₀)) continuous_const fun p => by
      simp [Φ, Complex.exp_log (hA0 _ ha)]
  refine ⟨fun p => if hp : p ∈ U then l ⟨p, hp⟩ else 0,
    continuousOn_iff_continuous_domRestrict.2 ?_, fun p hp => ?_⟩
  · convert hl using 1
    funext p
    simp [Set.domRestrict, p.2]
  · simp only [dif_pos hp, hle]
    simp [Φ, F.flow_zero, hAq p hp.1]

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow
