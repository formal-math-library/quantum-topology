/-
Charts for fingers that avoid a closed set.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Finger

/-!
# Charts for fingers off a closed set

The chart for a finger between two edges of a region can be kept off a closed set, if the two edges
are next to one component of the region off that set.

## Main results

* `FurtherProofs.BorderedSlides.exists_fingerChart_avoiding`.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem Canon.Floer.Heegaard.Nice
open Canon.Floer.Heegaard.Examples (E2)

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Canon.ManifoldOrientation (𝓡 2) S} {m k : ℕ}
  {H : CurveSystem S m k} (F : H.CurveFrame o) {Z : Set S} {z₀ : S}

/-- A box about a point of an edge whose upper half lies in a component off a closed set. -/
theorem exists_boxChart_component {a : Bool} {i : Fin m} {u : ℝ} (hu : u ∉ F.times a i) {v : Bool}
    (hv : ∀ᶠ s in 𝓝[>] 0, F.band a i (u, sgn v * s) ∈ connectedComponentIn (H.complement \ Z) z₀)
    {U : Set S} (hU : IsOpen U) (huU : F.core a i u ∈ U) (hUZ : Disjoint U Z) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (ε : ℝ) (c : OpenPartialHomeomorph S E2), 0 < ε ∧ ε ≤ δ ∧ IsPositiveChart o c ∧
      c.target = {w | |w 0| < ε ∧ |w 1| < ε} ∧ c.source ⊆ U ∧
      (∀ z ∈ c.source, (z ∈ H.circleUnion a ↔ c z 1 = 0) ∧ z ∉ H.circleUnion !a) ∧
      (∀ w ∈ c.target, c.symm w = F.band a i (u + sgn v * w 0, sgn v * w 1)) ∧
      ∀ z ∈ c.source, 0 < c z 1 → z ∈ connectedComponentIn (H.complement \ Z) z₀ := by
  have hco : connectedComponentIn (H.complement \ Z) z₀ ⊆ H.complement :=
    (connectedComponentIn_subset _ _).trans sdiff_subset
  obtain ⟨s₀, hs₀⟩ := hv.exists
  have hR : F.SideMem a i u v (ConnectedComponents.mk ⟨_, hco hs₀⟩) := hv.mono fun s hs =>
    subset_regionSet_of_isPreconnected isPreconnected_connectedComponentIn hco hs₀
      (mem_regionSet.2 ⟨hco hs₀, rfl⟩) hs
  obtain ⟨ε, c, hε, hεδ, hcp, hct, hcU, hcc, hcs, hcR⟩ := F.exists_boxChart hu hR hU huU hδ
  refine ⟨ε, c, hε, hεδ, hcp, hct, hcU, hcc, hcs, fun z hz hz0 => ?_⟩
  obtain ⟨s, hs, hsε⟩ := (hv.and (Ioo_mem_nhdsGT hε)).exists
  have hconv : Convex ℝ {w : E2 | |w 0| < ε ∧ 0 < w 1 ∧ w 1 < ε} := by
    intro x hx y hy p q hp hq hpq
    obtain ⟨hx0, hx1, hx2⟩ := hx
    obtain ⟨hy0, hy1, hy2⟩ := hy
    rw [abs_lt] at hx0 hy0
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, abs_lt]
    rcases hp.eq_or_lt with rfl | hp'
    · obtain rfl : q = 1 := by linarith
      simp [hy0, hy1, hy2]
    · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  have hT : {w : E2 | |w 0| < ε ∧ 0 < w 1 ∧ w 1 < ε} ⊆ c.target := fun w ⟨h0, h1, h2⟩ => by
    rw [hct]
    exact ⟨h0, abs_lt.2 ⟨by linarith, h2⟩⟩
  have hmem : (!₂[0, s] : E2) ∈ {w : E2 | |w 0| < ε ∧ 0 < w 1 ∧ w 1 < ε} := by
    simpa [hε] using hsε
  have hsub : c.symm '' {w : E2 | |w 0| < ε ∧ 0 < w 1 ∧ w 1 < ε} ⊆ H.complement \ Z := by
    rintro _ ⟨w, hw, rfl⟩
    have hws := c.map_target (hT hw)
    refine ⟨(mem_complement_iff a).2 ⟨fun h => ?_, (hcc _ hws).2⟩,
      Set.disjoint_left.1 hUZ (hcU hws)⟩
    have := (hcc _ hws).1.1 h
    rw [c.right_inv (hT hw)] at this
    exact hw.2.1.ne' this
  rw [connectedComponentIn_eq hs]
  refine (hconv.isPreconnected.image _ (c.continuousOn_symm.mono hT)).subset_connectedComponentIn
    ⟨!₂[0, s], hmem, ?_⟩ hsub ⟨c z, ?_, c.left_inv hz⟩
  · rw [hcs _ (hT hmem)]
    simp
  · have := c.map_source hz
    rw [hct] at this
    exact ⟨this.1, hz0, (abs_lt.1 this.2).2⟩

/-- **A chart for a finger off a closed set**: between a beta edge and an alpha edge next to one
component of the complement of the curves and the set; its feet are as close to given ones as one
likes. -/
theorem exists_fingerChart_avoiding (hZ : IsClosed Z) (hbase : ∀ l, H.base l ∈ Z)
    {i j : Fin m} {u u' : ℝ} {v v' : Bool} (hu : u ∉ F.times false i) (hu' : u' ∉ F.times true j)
    (huZ : F.core false i u ∉ Z) (huZ' : F.core true j u' ∉ Z)
    (hv : ∀ᶠ s in 𝓝[>] 0,
      F.band false i (u, sgn v * s) ∈ connectedComponentIn (H.complement \ Z) z₀)
    (hv' : ∀ᶠ s in 𝓝[>] 0,
      F.band true j (u', sgn v' * s) ∈ connectedComponentIn (H.complement \ Z) z₀) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (c : H.FingerChart o) (u₁ u₂ : ℝ), |u₁ - u| < δ ∧ |u₂ - u'| < δ ∧
      Disjoint c.chart.source Z ∧
      (∀ w : E2, w 1 ∈ Ioo 0 1 → c.chart.symm w ∈ connectedComponentIn (H.complement \ Z) z₀) ∧
      (∀ x ∈ uIcc u u₁, x ∉ F.times false i) ∧ (∀ x ∈ uIcc u' u₂, x ∉ F.times true j) ∧
      c.chart.symm !₂[0, 0] = F.core false i u₁ ∧ c.chart.symm !₂[0, 1] = F.core true j u₂ ∧
      (∀ᶠ w in 𝓝[>] 0, F.band false i (u₁, sgn v * w) ∈ c.chart.source ∧
        0 < c.chart (F.band false i (u₁, sgn v * w)) 1) ∧
      ∀ᶠ w in 𝓝[>] 0, F.band true j (u₂, sgn v' * w) ∈ c.chart.source ∧
        c.chart (F.band true j (u₂, sgn v' * w)) 1 < 1 := by
  have hlc := ChartedSpace.locallyConnectedSpace E2 S
  have hco : IsOpen (H.complement \ Z) :=
    ((F.isClosed_circleUnion true).union (F.isClosed_circleUnion false)).isOpen_compl.sdiff hZ
  obtain ⟨ε', cq, hε', hεδ', hcqp, hcqt, hcqU, hcqc, hcqs, hcqR⟩ :=
    exists_boxChart_component F hu' hv' hZ.isOpen_compl huZ' disjoint_compl_left hδ
  set K := cq.symm '' {w : E2 | |w 0| ≤ ε' / 2 ∧ -(ε' / 2) ≤ w 1 ∧ w 1 ≤ 0}
  have hKt : {w : E2 | |w 0| ≤ ε' / 2 ∧ -(ε' / 2) ≤ w 1 ∧ w 1 ≤ 0} ⊆ cq.target :=
    fun w ⟨h0, h1, h2⟩ => by
      rw [hcqt]; exact ⟨by linarith, by rw [abs_lt]; constructor <;> linarith⟩
  have hbd : Bornology.IsBounded {w : E2 | |w 0| ≤ ε' / 2 ∧ -(ε' / 2) ≤ w 1 ∧ w 1 ≤ 0} :=
    (isBounded_closedBall (x := (0 : E2)) (r := ε')).subset fun w hw => by
      obtain ⟨h0, h1, h2⟩ := hw
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sqrt_le_left hε'.le, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos h2]
      nlinarith [abs_nonneg (w 0)]
  have hKc : IsClosed K := (IsCompact.image_of_continuousOn (isCompact_of_isClosed_isBounded
    ((isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
      ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)).inter
        (isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const))) hbd)
    (cq.continuousOn_symm.mono hKt)).isClosed
  have hcoreK : F.core false i u ∈ Zᶜ ∩ Kᶜ := ⟨huZ, fun ⟨w, hw, e⟩ =>
    (hcqc _ (e ▸ cq.map_target (hKt hw))).2 (F.core_mem_circleUnion false i u)⟩
  obtain ⟨ε, cp, hε, hεδ, hcpp, hcpt, hcpU, hcpc, hcps, hcpR⟩ :=
    exists_boxChart_component F hu hv (hZ.isOpen_compl.inter hKc.isOpen_compl) hcoreK
      (disjoint_compl_left.mono_left inter_subset_left) hδ
  have hABZ : (H.alphaUnion ∪ H.betaUnion ∪ Z)ᶜ = H.complement \ Z := by
    rw [compl_union]
    rfl
  obtain ⟨c₀, x₀, x₁, hcp, hct, hc, hstrip, hx₀, hx₁, h₀, h₁, hn₀, hn₁⟩ :=
    exists_segmentChart (A := H.alphaUnion) (B := H.betaUnion) (Z := Z)
      (R := connectedComponentIn (H.complement \ Z) z₀)
      (F.isClosed_circleUnion true) hco.connectedComponentIn isPreconnected_connectedComponentIn
      (hABZ ▸ connectedComponentIn_subset _ _)
      (fun T hT hsub ⟨z, hzT, hzR⟩ => by
        rw [connectedComponentIn_eq hzR]
        exact hT.subset_connectedComponentIn hzT (hABZ ▸ hsub))
      hε' hcqp hcqt (fun z hz => ⟨(hcqc z hz).1, (hcqc z hz).2, hcqU hz⟩) hcqR
      hε hcpp hcpt (fun z hz => ⟨(hcpc z hz).1, (hcpc z hz).2, (hcpU hz).1⟩) hcpR
      fun z hz => (hcpU hz).2
  let c : H.FingerChart o :=
    { chart := c₀
      isPositive := hcp
      target_eq := hct
      base_notMem := fun l hl => (hc _ hl).1 (hbase l)
      alpha_iff := fun z hz => (hc z hz).2.1
      beta_iff := fun z hz => (hc z hz).2.2 }
  have hfree : ∀ {a : Bool} {i : Fin m} {u : ℝ} {v : Bool} {e : ℝ} {d : OpenPartialHomeomorph S E2},
      d.target = {w | |w 0| < e ∧ |w 1| < e} → 0 < e →
      (∀ z ∈ d.source, z ∉ H.circleUnion !a) →
      (∀ w ∈ d.target, d.symm w = F.band a i (u + sgn v * w 0, sgn v * w 1)) →
      ∀ x₁, |x₁| < e → ∀ x ∈ uIcc u (u + sgn v * x₁), x ∉ F.times a i := by
    intro a i u v e d ht he hav hs x₁ hx₁ x hx hxt
    have hb : |sgn v * (x - u)| < e := by
      refine lt_of_le_of_lt ?_ hx₁
      rw [abs_mul, show |sgn v| = 1 by cases v <;> simp, one_mul]
      refine (abs_sub_left_of_mem_uIcc hx).trans ?_
      rw [add_sub_cancel_left, abs_mul, show |sgn v| = 1 by cases v <;> simp, one_mul]
    have hm : (!₂[sgn v * (x - u), 0] : E2) ∈ d.target := by
      rw [ht]; exact ⟨by simpa using hb, by simpa using he⟩
    have := hav _ (d.map_target hm)
    rw [hs _ hm] at this
    simp [← mul_assoc, sgn_mul_self] at this
    exact this ((mem_crossings_iff a).1 hxt).2
  have hcps' : ∀ {w : ℝ}, |w| < ε →
      cp.symm !₂[x₀, w] = F.band false i (u + sgn v * x₀, sgn v * w) := fun hw => by
    rw [hcps _ (by rw [hcpt]; exact ⟨by simpa using hx₀, by simpa using hw⟩)]
    simp
  have hcqs' : ∀ {w : ℝ}, |w| < ε' →
      cq.symm !₂[x₁, w] = F.band true j (u' + sgn v' * x₁, sgn v' * w) := fun hw => by
    rw [hcqs _ (by rw [hcqt]; exact ⟨by simpa using hx₁, by simpa using hw⟩)]
    simp
  have habs : ∀ (v : Bool) (u x : ℝ), |u + sgn v * x - u| = |x| := fun v u x => by
    cases v <;> simp
  refine ⟨c, u + sgn v * x₀, u' + sgn v' * x₁, (habs v u x₀).trans_lt (hx₀.trans_le hεδ),
    (habs v' u' x₁).trans_lt (hx₁.trans_le hεδ'),
    Set.disjoint_left.2 fun z hz => (hc z hz).1, hstrip,
    hfree hcpt hε (fun z hz => (hcpc z hz).2) hcps x₀ hx₀,
    hfree hcqt hε' (fun z hz => (hcqc z hz).2) hcqs x₁ hx₁,
    h₀.trans ((hcps' (by simpa using hε)).trans (by rw [mul_zero])),
    h₁.trans ((hcqs' (by simpa using hε')).trans (by rw [mul_zero])), ?_, ?_⟩
  · filter_upwards [hn₀, Ioo_mem_nhdsGT hε] with w hw hw'
    rwa [← hcps' (by rw [abs_of_pos hw'.1]; exact hw'.2)]
  · filter_upwards [hn₁, Ioo_mem_nhdsGT hε'] with w hw hw'
    rwa [← hcqs' (by rw [abs_of_pos hw'.1]; exact hw'.2)]

end FurtherProofs.BorderedSlides
