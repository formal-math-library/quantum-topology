/-
The values of an invariant of paths round the punctures of a closed surface sum to zero.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CompactSupport
import Canon.Lemmas.FloerAnalysis.CLS.PunctureTransfer
import Canon.Lemmas.FloerAnalysis.CLS.SmallCircle

/-!
# Invariants of paths on a punctured closed surface

Let `Θ` be an additive homotopy invariant of the paths of a closed surface less finitely many
points, with values in an abelian group.  The outside of small coordinate discs round the points
has compact closure in the punctured surface and jumps across each of their circles, so the values
of `Θ` on these circles sum to zero.  With values in a group of two elements this is the parity
statement for a double cover of a punctured surface: it cannot be non-trivial round an odd number
of punctures.

## Main results

* `GaugeAnalysis.sum_circle_eq_zero`: the values on small circles round the punctures sum to zero.
-/

noncomputable section

namespace GaugeAnalysis

open Set Filter Topology Metric FloerAnalysis
open scoped Manifold Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- Small closed coordinate discs round the points of a finite set: each lies in the target of its
chart and in a given neighbourhood, and they are disjoint. -/
theorem exists_small_discs {P : Finset S} {W : S → Set S} (hW : ∀ q ∈ P, W q ∈ 𝓝 q) :
    ∃ r : S → ℝ, (∀ q ∈ P, 0 < r q ∧ closedBall (chartAt ℂ q q) (r q) ⊆ (chartAt ℂ q).target ∧
        (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q) ⊆ W q) ∧
      (P : Set S).PairwiseDisjoint
        fun q => (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q) := by
  obtain ⟨V, hV, hdisj⟩ := P.finite_toSet.t2_separation
  have hex : ∀ q, ∃ r : ℝ, q ∈ P → 0 < r ∧
      closedBall (chartAt ℂ q q) r ⊆ (chartAt ℂ q).target ∧
      (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) r ⊆ W q ∩ V q := by
    intro q
    by_cases hq : q ∈ P
    · have hnhds : (chartAt ℂ q).target ∩ (chartAt ℂ q).symm ⁻¹' (W q ∩ V q) ∈
          𝓝 (chartAt ℂ q q) := by
        refine inter_mem ((chartAt ℂ q).open_target.mem_nhds (mem_chart_target ℂ q)) ?_
        refine ((chartAt ℂ q).continuousAt_symm (mem_chart_target ℂ q)).preimage_mem_nhds ?_
        rw [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)]
        exact inter_mem (hW q hq) ((hV q).2.mem_nhds (hV q).1)
      obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 hnhds
      exact ⟨r, fun _ => ⟨hr, fun z hz => (hsub hz).1,
        image_subset_iff.2 fun z hz => (hsub hz).2⟩⟩
    · exact ⟨1, fun h => absurd h hq⟩
  choose r hr using hex
  refine ⟨r, fun q hq => ⟨(hr q hq).1, (hr q hq).2.1, fun z hz => ((hr q hq).2.2 hz).1⟩,
    fun q hq q' hq' hne => ?_⟩
  exact (hdisj hq hq' hne).mono (fun z hz => ((hr q hq).2.2 hz).2)
    fun z hz => ((hr q' hq').2.2 hz).2

open scoped Classical in
/-- **The values round the punctures sum to zero.**  An additive homotopy invariant of the paths
of a closed surface less a finite set `P`, which takes the value `a q` on the small coordinate
circles round each point `q` of `P`, has `∑ q ∈ P, a q = 0`. -/
theorem sum_circle_eq_zero [CompactSpace S] {G : Type*} [AddCommGroup G] {P : Finset S}
    {U : TopologicalSpace.Opens S} (hU : (U : Set S) = (P : Set S)ᶜ)
    {Θ : ∀ ⦃x y : U⦄, Path x y → G} (hΘ : IsPathInvariant Θ) {a : S → G}
    (ha : ∀ q ∈ P, ∃ W ∈ 𝓝 q, ∀ r > 0, closedBall (chartAt ℂ q q) r ⊆ (chartAt ℂ q).target →
      (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) r ⊆ W →
      ∀ (c : Circle → U) (hc : Continuous c), (∀ z, (c z : S) = coordCircle q r z) →
        Θ (curvePath c hc 0 (2 * π)) = a q) :
    ∑ q ∈ P, a q = 0 := by
  have hWex : ∀ q, ∃ W : Set S, q ∈ P → W ∈ 𝓝 q ∧ ∀ r > 0,
      closedBall (chartAt ℂ q q) r ⊆ (chartAt ℂ q).target →
      (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) r ⊆ W →
      ∀ (c : Circle → U) (hc : Continuous c), (∀ z, (c z : S) = coordCircle q r z) →
        Θ (curvePath c hc 0 (2 * π)) = a q := fun q => by
    by_cases hq : q ∈ P
    · obtain ⟨W, hW, h⟩ := ha q hq
      exact ⟨W, fun _ => ⟨hW, h⟩⟩
    · exact ⟨univ, fun h => absurd h hq⟩
  choose W hW using hWex
  obtain ⟨r, hr, hdisj⟩ := exists_small_discs fun q hq => (hW q hq).1
  set K : S → Set S := fun q => (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q) with hK
  have hqK : ∀ q ∈ P, q ∈ K q := fun q hq => ⟨_, mem_closedBall_self (hr q hq).1.le,
    (chartAt ℂ q).left_inv (mem_chart_source ℂ q)⟩
  have hKc : ∀ q ∈ P, IsClosed (K q) := fun q hq =>
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt ℂ q).continuousOn_symm.mono (hr q hq).2.1)).isClosed
  have hne : ∀ q ∈ P, ∀ z, coordCircle q (r q) z ∈ U := by
    intro q hq z
    show _ ∈ (U : Set S)
    rw [hU]
    intro (hz : coordCircle q (r q) z ∈ P)
    have hzK : coordCircle q (r q) z ∈ K q :=
      ⟨_, coordCircle_mem_closedBall q (hr q hq).1.le z, rfl⟩
    have he : coordCircle q (r q) z = q := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hz hq hne) (hqK _ hz) hzK
    have := ((mem_range_coordCircle_iff (hr q hq).1 (hr q hq).2.1).1 ⟨z, he⟩).2
    rw [sub_self, norm_zero] at this
    exact (hr q hq).1.ne this
  set e : P → Circle → U := fun q z => ⟨coordCircle q (r q) z, hne q q.2 z⟩ with he
  have hcK : ∀ (q : P) z, (e q z : S) ∈ K q := fun q z =>
    ⟨_, coordCircle_mem_closedBall _ (hr q q.2).1.le z, rfl⟩
  have hlift : ∀ q : P, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => (e q (Circle.exp θ) : S) :=
    fun q => contMDiff_coordCircle (hr q q.2).1.le (hr q q.2).2.1
  have harr : IsArrangement e := by
    refine ⟨fun q z z' e' =>
        injective_coordCircle (hr q q.2).1 (hr q q.2).2.1 (congrArg Subtype.val e'),
      fun q x => (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := U)
        (fun θ : ℝ => e q (Circle.exp θ)) univ x).1 (hlift q x),
      fun q z => velocity_coordCircle_ne_zero (hr q q.2).1 (hr q q.2).2.1 z, fun q q' hqq => ?_⟩
    refine finite_empty.subset ?_
    rintro _ ⟨⟨z, rfl⟩, z', e'⟩
    exact Set.disjoint_left.1 (hdisj q'.2 q.2 fun h => hqq (Subtype.ext h.symm)) (hcK q' z')
      ((show (e q' z' : S) = e q z from congrArg Subtype.val e') ▸ hcK q z)
  set f : U → ℤ := fun p => if ∃ q ∈ P, (p : S) ∈ K q then 0 else 1 with hf
  have hloc : ∀ p : U, (p ∉ ⋃ k, range (e k)) → ∀ᶠ z in 𝓝 p, f z = f p := by
    intro p hp
    have hev : ∀ q ∈ P, ∀ᶠ z : U in 𝓝 p, ((z : S) ∈ K q ↔ (p : S) ∈ K q) := fun q hq => by
      refine continuous_subtype_val.continuousAt.eventually
        (eventually_mem_coordDisc (hr q hq).1 (hr q hq).2.1 fun h' => hp ?_)
      obtain ⟨z, hz⟩ := h'
      exact mem_iUnion.2 ⟨⟨q, hq⟩, z, Subtype.ext hz⟩
    filter_upwards [P.eventually_all.2 hev] with z hz
    simp only [hf]
    exact if_congr (exists_congr fun q => and_congr_right fun hq => hz q hq) rfl rfl
  have hsupp : IsCompact (closure {p : U | (p ∉ ⋃ k, range (e k)) ∧ f p ≠ 0}) := by
    set C : Set S := (⋃ q ∈ P, (chartAt ℂ q).symm '' ball (chartAt ℂ q q) (r q))ᶜ with hC
    have hCU : C ⊆ U := fun p hp => by
      rw [hU]
      intro (hpP : p ∈ P)
      exact hp (mem_iUnion₂.2 ⟨p, hpP, _, mem_ball_self (hr p hpP).1,
        (chartAt ℂ p).left_inv (mem_chart_source ℂ p)⟩)
    have hCc : IsClosed C := (isOpen_biUnion fun q hq =>
      (chartAt ℂ q).isOpen_image_symm_of_subset_target isOpen_ball
        (ball_subset_closedBall.trans (hr q hq).2.1)).isClosed_compl
    refine IsCompact.of_isClosed_subset (s := (Subtype.val : U → S) ⁻¹' C) ?_ isClosed_closure
      (closure_minimal (fun p hp hmem => hp.2 ?_) (hCc.preimage continuous_subtype_val))
    · refine Subtype.isCompact_iff.2 ?_
      rw [image_preimage_eq_of_subset fun z hz => ⟨⟨z, hCU hz⟩, rfl⟩]
      exact hCc.isCompact
    · obtain ⟨q, hq, hqm⟩ := mem_iUnion₂.1 hmem
      exact if_pos ⟨q, hq, image_mono ball_subset_closedBall hqm⟩
  have hcount : ∀ θ : ℝ, crossCount θ 0 (2 * π * ((-1 : ℤ) : ℝ)) = -1 := by
    intro θ
    rw [crossCount, show (2 * π * ((-1 : ℤ) : ℝ) - θ) / (2 * π) =
      (0 - θ) / (2 * π) + ((-1 : ℤ) : ℝ) by field_simp; ring, Int.floor_add_intCast]
    ring
  have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝 0) :=
    (continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds
  have hjump : ∀ q θ, (∀ q', q' ≠ q → e q (Circle.exp θ) ∉ range (e q')) →
      HasJump f (e q) θ (-1) := by
    intro q θ _
    have hco := eventually_coe_sidePoint U (e q) θ
    have hmem : (e q (Circle.exp θ) : S) ∈ K q := hcK q _
    have hopen : (⋃ q' ∈ P.erase q, K q')ᶜ ∈ 𝓝 (e q (Circle.exp θ) : S) := by
      refine (isClosed_biUnion_finset fun q' hq' => hKc q'
        (Finset.mem_of_mem_erase hq')).isOpen_compl.mem_nhds fun hmem' => ?_
      obtain ⟨q', hq', hm'⟩ := mem_iUnion₂.1 hmem'
      exact Set.disjoint_left.1 (hdisj (Finset.mem_of_mem_erase hq') q.2
        (Finset.ne_of_mem_erase hq')) hm' hmem
    have hside := (tendsto_sidePoint (coordCircle (q : S) (r q)) θ).eventually hopen
    have hval : ∀ᶠ ε : ℝ in 𝓝 0, f (sidePoint (e q) θ ε) =
        outside (q : S) (r q) (sidePoint (coordCircle (q : S) (r q)) θ ε) := by
      filter_upwards [hside, hco] with ε h1 h3
      simp only [hf, outside, h3]
      refine if_congr ⟨fun ⟨q', hq', hm'⟩ => ?_, fun hm' => ⟨q, q.2, hm'⟩⟩ rfl rfl
      by_cases e' : q' = q
      · rw [e'] at hm'
        exact hm'
      · exact absurd (mem_iUnion₂.2 ⟨q', Finset.mem_erase.2 ⟨e', hq'⟩, hm'⟩) h1
    filter_upwards [hasJump_outside (hr q q.2).1 (hr q q.2).2.1 θ,
      hval.filter_mono nhdsWithin_le_nhds, hneg.eventually hval] with ε e0 e1 e2
    rw [e1, e2, e0]
  have hzero := harr.sum_curvePath_eq_zero hΘ hloc hsupp (s := fun _ => 0)
    (t := fun _ => 2 * π * ((-1 : ℤ) : ℝ)) fun q θ hoth _ _ => by
      rw [hcount θ]
      exact hjump q θ hoth
  have hturn : ∀ q : P, Θ (curvePath (e q) (harr.continuous q) 0 (2 * π * ((-1 : ℤ) : ℝ))) =
      -a q := fun q => by
    have h1 := primitive_add_two_pi (harr.continuous q) hΘ (-(2 * π))
    have h2 := (hW q q.2).2 (r q) (hr q q.2).1 (hr q q.2).2.1 (hr q q.2).2.2 (e q)
      (harr.continuous q) fun z => rfl
    rw [neg_add_cancel, h2] at h1
    have h0 : primitive (harr.continuous q) Θ 0 = 0 := by
      rw [primitive, curvePath_eq_primitive _ hΘ, sub_self]
    rw [h0] at h1
    rw [show 2 * π * ((-1 : ℤ) : ℝ) = -(2 * π) by push_cast; ring]
    exact eq_neg_of_add_eq_zero_left h1.symm
  simp only [hturn, Finset.sum_neg_distrib, neg_eq_zero] at hzero
  rwa [Finset.sum_coe_sort P a] at hzero

end GaugeAnalysis
