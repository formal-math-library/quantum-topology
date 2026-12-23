/-
Prescribing the values of a map at finitely many points up to homotopy.
-/
import Canon.AlgebraicTopology.HQFT.XManifold
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Moving finitely many values of a map

A map of a compact manifold with boundary into a path connected space is homotopic, relative to
a closed set, to one with a prescribed value at finitely many points off the set: near each point
the manifold contracts to it, and the value then runs along a path.

## Main results

* `HQFTExterior.exists_homotopicRel_eq_of_finite`: the homotopic map.
* `HQFTExterior.finite_basepoints`: the base points of a pointed closed manifold are finite.
-/

open Set Filter
open scoped Topology Manifold ContDiff unitInterval

noncomputable section

namespace HQFTExterior

variable {Z : Type*} [TopologicalSpace Z]

/-- A point has an open neighbourhood that contracts to it in the manifold. -/
theorem exists_open_contraction (n : ℕ) [NeZero n] [ChartedSpace (EuclideanHalfSpace n) Z]
    (p : Z) :
    ∃ (V : Set Z) (c : ℝ → Z → Z), IsOpen V ∧ p ∈ V ∧
      ContinuousOn (fun a : ℝ × Z => c a.1 a.2) (Icc 0 1 ×ˢ V) ∧
      (∀ z ∈ V, c 0 z = z) ∧ ∀ z ∈ V, c 1 z = p := by
  set φ := extChartAt (𝓡∂ n) p
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (extChartAt_target_mem_nhdsWithin (x := p) : φ.target ∈ 𝓝[range (𝓡∂ n)] φ p)
  set V := φ.source ∩ φ ⁻¹' Metric.ball (φ p) ε
  have hV : IsOpen V := isOpen_extChartAt_preimage' p Metric.isOpen_ball
  have hline : ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ V, (1 - a.1) • φ a.2 + a.1 • φ p ∈ φ.target := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    have hp := φ.map_source (mem_extChartAt_source p)
    exact hball ⟨(convex_ball (φ p) ε) hz.2 (Metric.mem_ball_self hε) (by linarith [hs.2]) hs.1
      (by ring), (𝓡∂ n).convex_range (extChartAt_target_subset_range p (φ.map_source hz.1))
        (extChartAt_target_subset_range p hp) (by linarith [hs.2]) hs.1 (by ring)⟩
  refine ⟨V, fun s z => φ.symm ((1 - s) • φ z + s • φ p), hV,
    ⟨mem_extChartAt_source p, Metric.mem_ball_self hε⟩, ?_, fun z hz => ?_, fun z _ => ?_⟩
  · refine (continuousOn_extChartAt_symm p).comp ?_ hline
    exact ((continuousOn_const.sub continuousOn_fst).smul
      ((continuousOn_extChartAt p).comp continuousOn_snd fun a ha => ha.2.1)).add
        (continuousOn_fst.smul continuousOn_const)
  · simp only [sub_zero, one_smul, zero_smul, add_zero]
    exact φ.left_inv hz.1
  · simp only [sub_self, zero_smul, one_smul, zero_add]
    exact φ.left_inv (mem_extChartAt_source p)

variable [T2Space Z] [CompactSpace Z] {X : Type*} [TopologicalSpace X]

/-- The value at one point off a closed set moves along a path by a homotopy relative to the
set. -/
theorem exists_homotopicRel_eq_at (n : ℕ) [NeZero n] [ChartedSpace (EuclideanHalfSpace n) Z]
    (g : C(Z, X)) {S : Set Z} (hS : IsClosed S) {p : Z}
    (hp : p ∉ S) {y : X} (γ : Path (g p) y) :
    ∃ g' : C(Z, X), g.HomotopicRel g' S ∧ g' p = y := by
  classical
  obtain ⟨V, c, hV, hpV, hc, hc0, hc1⟩ := exists_open_contraction n p
  obtain ⟨U, hU, hpU, hUV⟩ := normal_exists_closure_subset isClosed_singleton
    (hV.inter hS.isOpen_compl) (singleton_subset_iff.2 ⟨hpV, hp⟩)
  obtain ⟨ρ, hρ0, hρ1, hρI⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
    isClosed_singleton (disjoint_left.2 fun z hz hzp => hz (hpU hzp))
  let H : I × Z → X := fun a =>
    if a.2 ∈ closure U then
      if (a.1 : ℝ) * ρ a.2 ≤ 1 / 2 then g (c (2 * ((a.1 : ℝ) * ρ a.2)) a.2)
      else γ.extend (2 * ((a.1 : ℝ) * ρ a.2) - 1)
    else g a.2
  have hr : ∀ a : I × Z, (a.1 : ℝ) * ρ a.2 ∈ Icc (0 : ℝ) 1 := fun a =>
    ⟨mul_nonneg a.1.2.1 (hρI a.2).1, mul_le_one₀ a.1.2.2 (hρI a.2).1 (hρI a.2).2⟩
  have hg : ∀ a : I × Z, a.2 ∉ U → H a = g a.2 := fun a ha => by
    have h0 : ρ a.2 = 0 := hρ0 ha
    simp only [H, h0, mul_zero]
    split_ifs with h1 h2
    · rw [hc0 a.2 (hUV h1).1]
    · norm_num at h2
    · rfl
  have hhalf : ∀ a : I × Z, a.2 ∈ closure U → (a.1 : ℝ) * ρ a.2 = 1 / 2 →
      g (c (2 * ((a.1 : ℝ) * ρ a.2)) a.2) = γ.extend (2 * ((a.1 : ℝ) * ρ a.2) - 1) :=
    fun a ha h => by rw [h]; norm_num [hc1 a.2 (hUV ha).1]
  have hrho : Continuous fun a : I × Z => (a.1 : ℝ) * ρ a.2 := by fun_prop
  have hclos : ContinuousOn H (univ ×ˢ closure U) := by
    have hE : ContinuousOn (fun a : I × Z => if (a.1 : ℝ) * ρ a.2 ≤ 1 / 2 then
        g (c (2 * ((a.1 : ℝ) * ρ a.2)) a.2) else γ.extend (2 * ((a.1 : ℝ) * ρ a.2) - 1))
        (univ ×ˢ closure U) := by
      refine ContinuousOn.if (fun a ha => ?_) ?_ ?_
      · exact hhalf a ha.1.2 (frontier_le_subset_eq hrho continuous_const ha.2)
      · refine g.continuous.comp_continuousOn (hc.comp
          (((continuous_const.mul hrho).prodMk continuous_snd).continuousOn) fun a ha => ?_)
        have h := ha.2
        rw [(isClosed_le hrho continuous_const).closure_eq] at h
        exact ⟨⟨show 0 ≤ 2 * ((a.1 : ℝ) * ρ a.2) by linarith [(hr a).1],
          show 2 * ((a.1 : ℝ) * ρ a.2) ≤ 1 by linarith [show (a.1 : ℝ) * ρ a.2 ≤ 1 / 2 from h]⟩,
          (hUV ha.1.2).1⟩
      · exact (γ.continuous_extend.comp (by fun_prop)).continuousOn
    exact hE.congr fun a ha => if_pos ha.2
  have hH : Continuous H := by
    rw [← continuousOn_univ, show (univ : Set (I × Z)) = univ ×ˢ closure U ∪ univ ×ˢ Uᶜ by
      ext a
      simpa using (em (a.2 ∈ U)).imp_left fun h => subset_closure h]
    exact hclos.union_of_isClosed ((g.continuous.comp continuous_snd).continuousOn.congr
      fun a ha => hg a ha.2) (isClosed_univ.prod isClosed_closure)
      (isClosed_univ.prod hU.isClosed_compl)
  have h0 : ∀ z, H (0, z) = g z := fun z => by
    simp only [H, Set.Icc.coe_zero, zero_mul]
    split_ifs with h1 h2
    · rw [mul_zero, hc0 z (hUV h1).1]
    · norm_num at h2
    · rfl
  refine ⟨⟨fun z => H (1, z), hH.comp (continuous_const.prodMk continuous_id)⟩,
    ⟨{ toFun := H, continuous_toFun := hH, map_zero_left := h0, map_one_left := fun z => rfl,
       prop' := fun t z hz => ?_ }⟩, ?_⟩
  · exact hg (t, z) fun h => (hUV (subset_closure h)).2 hz
  · have h1 : ρ p = 1 := hρ1 rfl
    show H (1, p) = y
    simp only [H, Set.Icc.coe_one, h1, one_mul, if_pos (subset_closure (hpU rfl))]
    norm_num

/-- The values at finitely many points off a closed set can be prescribed by a homotopy relative
to the set, into a path connected space. -/
theorem exists_homotopicRel_eq_of_finite (n : ℕ) [NeZero n]
    [ChartedSpace (EuclideanHalfSpace n) Z] [PathConnectedSpace X] (g : C(Z, X)) {S P : Set Z}
    (hS : IsClosed S) (hP : P.Finite) (hd : Disjoint P S) (y : X) :
    ∃ g' : C(Z, X), g.HomotopicRel g' S ∧ ∀ p ∈ P, g' p = y := by
  induction P, hP using Set.Finite.induction_on with
  | empty => exact ⟨g, ContinuousMap.HomotopicRel.refl g, fun p hp => hp.elim⟩
  | @insert p P hpP hP ih =>
    obtain ⟨g₁, h₁, hg₁⟩ := ih (hd.mono_left (subset_insert p P))
    obtain ⟨γ⟩ := PathConnectedSpace.joined (g₁ p) y
    obtain ⟨g₂, ⟨K⟩, hg₂⟩ := exists_homotopicRel_eq_at n g₁ (hS.union hP.isClosed)
      (fun h => h.elim (disjoint_left.1 hd (mem_insert p P)) hpP) γ
    refine ⟨g₂, h₁.trans ⟨⟨K.toHomotopy, fun t z hz => K.prop t z (Or.inl hz)⟩⟩, ?_⟩
    rintro q (rfl | hq)
    · exact hg₂
    · exact (K.apply_one q).symm.trans ((K.eq_fst 1 (Or.inr hq)).trans (hg₁ q hq))

/-- The base points of a pointed closed manifold are finite. -/
theorem finite_basepoints {m : ℕ} (M : HQFT.PointedClosedManifold m) : M.basepoints.Finite := by
  have : LocallyConnectedSpace M.M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin m)) M.M
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun z : M.M => connectedComponent z)
    (fun z => isOpen_connectedComponent) fun z _ => mem_iUnion.2 ⟨z, mem_connectedComponent⟩
  choose b hb hb' using M.existsUnique_basepoint
  refine (t.finite_toSet.image b).subset fun p hp => ?_
  obtain ⟨z, hz, hpz⟩ := mem_iUnion₂.1 (ht (mem_univ p))
  exact ⟨z, hz, (hb' z p ⟨hp, hpz⟩).symm⟩

end HQFTExterior

end
