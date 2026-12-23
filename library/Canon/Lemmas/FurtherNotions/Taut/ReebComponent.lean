import Canon.Lemmas.Topology.Pseudogroup.ReebFoliation
import Canon.Lemmas.Topology.Pseudogroup.Transversal
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Foliations with a Reeb component

The upper half of the Reeb foliation of `S² × S¹` is a solid torus, bounded by the torus leaf.  A
foliation of a three-manifold has a Reeb component when this solid torus embeds into the manifold
and leaves go to leaves.  No closed transversal reaches the bounding torus, so a foliation with a
Reeb component is not taut.
-/

namespace FurtherNotions

open Topology Topology.Pseudogroup Set Filter

variable {M : Type*} [TopologicalSpace M]

/-- The map `j` embeds the upper half of `S² × S¹`, a solid torus, as a **Reeb component** of the
foliation `F` of a three-manifold: the image of the interior is open, and the leaves of the Reeb
foliation go to leaves of `F`. -/
structure IsReebComponent (F : CodimensionFoliation 3 1 M) (j : ReebSphere × Circle → M) :
    Prop where
  /-- The map is continuous on the solid torus. -/
  continuousOn : ContinuousOn j {p | 0 ≤ reebHeight p.1}
  /-- The map is injective on the solid torus. -/
  injOn : InjOn j {p | 0 ≤ reebHeight p.1}
  /-- The image of the interior of the solid torus is open. -/
  isOpen_image : IsOpen (j '' {p | 0 < reebHeight p.1})
  /-- Leaves go to leaves. -/
  image_leaf : ∀ p : ReebSphere × Circle, 0 ≤ reebHeight p.1 →
    j '' leaf reebFoliation p = leaf F (j p)

/-- The height of the direction of a point of `S² × S¹` is continuous. -/
theorem continuous_reebHeight_fst :
    Continuous fun p : ReebSphere × Circle => reebHeight p.1 :=
  (PiLp.continuous_apply 2 _ 0).comp (continuous_snd.comp (reebSplit.continuous.comp
    (continuous_subtype_val.comp continuous_fst)))

/-- The heights of the points of space without the origin that a point of `S² × S¹` stands for. -/
def reebHeights (p : ReebSphere × Circle) : Set ℝ :=
  {r | ∃ t, Circle.exp t = p.2 ∧ Real.exp t * reebHeight p.1 = r}

/-- In a chart, the heights are the multiples of the transverse coordinate by the powers of
`exp (2π)`. -/
theorem reebHeights_eq {a : ℝ} {p : ReebSphere × Circle} (hp : p ∈ (reebChart a).source) :
    reebHeights p =
      {r | ∃ k : ℤ, Real.exp (k * (2 * Real.pi)) * (reebChart a p).2 0 = r} := by
  have h : Circle.exp (angleBranch a p.2) = p.2 :=
    (angleBranch a).left_inv (mem_source_reebChart.1 hp)
  ext r
  rw [reebChart_apply_snd]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (ht.trans h.symm)
    exact ⟨k, by rw [← mul_assoc, ← Real.exp_add, hk, add_comm]⟩
  · rintro ⟨k, rfl⟩
    refine ⟨angleBranch a p.2 + k * (2 * Real.pi), ?_, ?_⟩
    · exact (Circle.exp_eq_exp.2 ⟨k, rfl⟩).trans h
    · rw [add_comm, Real.exp_add, mul_assoc]

/-- The heights depend on the leaf alone. -/
theorem reebHeights_eq_of_mem_leaf {p q : ReebSphere × Circle} (h : q ∈ leaf reebFoliation p) :
    reebHeights q = reebHeights p := by
  refine eq_of_mem_leaf (F := reebFoliation) (fun φ hφ z hz => ?_) h
  obtain ⟨a, ha⟩ := exists_mem_source_reebChart z
  obtain ⟨g, hg, he⟩ := eventually_snd_transition (reebChart_mem_charts a) hφ ha hz
  filter_upwards [he, (continuous_snd.continuousAt.comp ((reebChart a).continuousAt ha)).eventually
    (g.open_source.mem_nhds hg), (reebChart a).open_source.mem_nhds ha] with w hw hw' hwa heq
  rw [hw, he.self_of_nhds] at heq
  have h1 : (reebChart a w).2 = (reebChart a z).2 := g.injOn hw' hg heq
  rw [reebHeights_eq hwa, reebHeights_eq ha, h1]

/-- A leaf with a point of positive height has positive height. -/
theorem reebHeight_pos_of_mem_leaf {p q : ReebSphere × Circle} (hp : 0 < reebHeight p.1)
    (h : q ∈ leaf reebFoliation p) : 0 < reebHeight q.1 := by
  have h1 : Real.exp (Complex.arg (q.2 : ℂ)) * reebHeight q.1 ∈ reebHeights q :=
    ⟨_, Circle.exp_arg _, rfl⟩
  rw [reebHeights_eq_of_mem_leaf h] at h1
  obtain ⟨t, -, ht⟩ := h1
  exact pos_of_mul_pos_right (ht ▸ mul_pos (Real.exp_pos _) hp) (Real.exp_pos _).le

/-- Near each point of a chart there are points with a larger transverse coordinate. -/
theorem frequently_lt_reebChart {a : ℝ} {p : ReebSphere × Circle}
    (hp : p ∈ (reebChart a).source) :
    ∃ᶠ q in 𝓝 p, (reebChart a p).2 0 < (reebChart a q).2 0 := by
  intro h
  have h1 : ∀ᶠ z in 𝓝 (reebChart a p), ¬ (reebChart a p).2 0 < z.2 0 := by
    rw [← (reebChart a).map_nhds_eq hp]
    exact h
  have h2 : Tendsto (fun s : ℝ => reebChart a p + (0, coordOne s)) (𝓝[>] 0)
      (𝓝 (reebChart a p)) := by
    have h3 : Continuous fun s : ℝ => reebChart a p + (0, coordOne s) := by fun_prop
    have h4 := h3.tendsto 0
    rw [map_zero, Prod.mk_zero_zero, add_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0⟩ := ((h2.eventually h1).and self_mem_nhdsWithin).exists
  refine hs ?_
  simpa [coordOne] using hs0

/-- A continuous strictly monotone function sends neighbourhoods of a parameter to neighbourhoods
of its value. -/
theorem image_mem_nhds_of_strictMonoOn_or {v : ℝ → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (hv : ContinuousOn v (Ioo (t - δ) (t + δ)))
    (hm : StrictMonoOn v (Ioo (t - δ) (t + δ)) ∨ StrictAntiOn v (Ioo (t - δ) (t + δ)))
    {N : Set ℝ} (hN : N ∈ 𝓝 t) : v '' N ∈ 𝓝 (v t) := by
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem hN (Ioo_mem_nhds (show t - δ < t by linarith) (show t < t + δ by linarith)))
  rw [Real.closedBall_eq_Icc] at hsub
  have hl : t - ε ∈ Icc (t - ε) (t + ε) := left_mem_Icc.2 (by linarith)
  have hr : t + ε ∈ Icc (t - ε) (t + ε) := right_mem_Icc.2 (by linarith)
  have ht : t ∈ Icc (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have hcont : ContinuousOn v (Icc (t - ε) (t + ε)) := hv.mono fun s hs => (hsub hs).2
  refine mem_of_superset ?_ (image_mono fun s hs => (hsub hs).1)
  rcases hm with hm | hm
  · exact mem_of_superset (Icc_mem_nhds (hm (hsub hl).2 (hsub ht).2 (by linarith))
      (hm (hsub ht).2 (hsub hr).2 (by linarith))) (intermediate_value_Icc (by linarith) hcont)
  · exact mem_of_superset (Icc_mem_nhds (hm (hsub ht).2 (hsub hr).2 (by linarith))
      (hm (hsub hl).2 (hsub ht).2 (by linarith))) (intermediate_value_Icc' (by linarith) hcont)

/-- A power of `exp (2π)` by which two numbers in a short interval differ is trivial. -/
theorem eq_zero_of_exp_mul_mem_Ioo {m : ℤ} {c x : ℝ} (hc : 0 < c)
    (hx : x ∈ Ioo (c * Real.exp (-Real.pi)) (c * Real.exp Real.pi))
    (hmx : Real.exp (m * (2 * Real.pi)) * x ∈
      Ioo (c * Real.exp (-Real.pi)) (c * Real.exp Real.pi)) : m = 0 := by
  have hlt : ∀ k l : ℝ, Real.exp (k * (2 * Real.pi)) * (c * Real.exp (-Real.pi)) <
      Real.exp (l * (2 * Real.pi)) * (c * Real.exp Real.pi) → k < l + 1 := fun k l h => by
    rw [mul_left_comm, mul_left_comm _ c, mul_lt_mul_iff_right₀ hc, ← Real.exp_add,
      ← Real.exp_add, Real.exp_lt_exp] at h
    nlinarith [Real.pi_pos]
  have h1 := hlt m 0 (((mul_lt_mul_of_pos_left hx.1 (Real.exp_pos _)).trans hmx.2).trans_eq
    (by simp))
  have h2 := hlt 0 m ((by simpa using hmx.1 : _ < _).trans
    (mul_lt_mul_of_pos_left hx.2 (Real.exp_pos _)))
  have h3 : (m : ℝ) < 1 := by linarith
  have h4 : (-1 : ℝ) < m := by linarith
  have h5 : m < 1 := by exact_mod_cast h3
  have h6 : -1 < m := by exact_mod_cast h4
  omega

/-- No closed transversal reaches the torus that bounds a Reeb component: on an arc inside the
component between two points of the torus, the height of a lift to space would have a maximum. -/
theorem IsReebComponent.ne_of_isClosedTransversal {F : CodimensionFoliation 3 1 M}
    {j : ReebSphere × Circle → M} (h : IsReebComponent F j) {γ : ℝ → M}
    (hγ : IsClosedTransversal F γ) {p : ReebSphere × Circle} (hp : reebHeight p.1 = 0) (t₀ : ℝ) :
    γ t₀ ≠ j p := by
  intro ht₀
  have := F.t2Space
  have hcont := continuous_reebHeight_fst
  set S : Set (ReebSphere × Circle) := {q | 0 ≤ reebHeight q.1} with hS
  set U : Set M := j '' {q | 0 < reebHeight q.1} with hU
  have hSc : IsCompact S := (isClosed_le continuous_const hcont).isCompact
  have hUS : U ⊆ j '' S := image_mono fun q (hq : 0 < reebHeight q.1) => hq.le
  have hpU : j p ∉ U := by
    rintro ⟨q, hq, hqp⟩
    have hq0 : 0 < reebHeight q.1 := hq
    rw [h.injOn (show q ∈ S from hq0.le) (show p ∈ S from hp.ge) hqp, hp] at hq0
    exact hq0.false
  -- the curve passes through the interior of the component
  obtain ⟨t₁, ht₁⟩ : ∃ t, γ t ∈ U := by
    have h1 : ∀ᶠ q in 𝓝[S] p, j q ∈ {x | ∃ t, γ t ∈ leaf F x} :=
      (h.continuousOn p hp.ge).eventually (hγ.isOpen_setOf_meets.mem_nhds
        ⟨t₀, ht₀ ▸ mem_leaf_self F _⟩)
    obtain ⟨a, ha⟩ := exists_mem_source_reebChart p
    obtain ⟨q, hq, hq'⟩ := ((frequently_lt_reebChart ha).and_eventually
      (eventually_nhdsWithin_iff.1 h1)).exists
    rw [reebChart_apply_snd, reebChart_apply_snd, hp, mul_zero] at hq
    have hq0 : 0 < reebHeight q.1 := pos_of_mul_pos_right hq (Real.exp_pos _).le
    obtain ⟨t, ht⟩ := hq' hq0.le
    rw [← h.image_leaf q hq0.le] at ht
    exact ⟨t, image_mono (fun r hr => reebHeight_pos_of_mem_leaf hq0 hr) ht⟩
  -- the longest arc inside the component around this point
  have hUo : IsOpen (γ ⁻¹' U) := h.isOpen_image.preimage hγ.1
  have hout : ∀ k : ℤ, γ (t₀ + k) ∉ U := fun k => by
    have h1 := hγ.2.1.int_mul k t₀
    rw [mul_one] at h1
    rwa [h1, ht₀]
  obtain ⟨k, hk⟩ := exists_int_lt (t₁ - t₀)
  obtain ⟨l, hl⟩ := exists_int_gt (t₁ - t₀)
  obtain ⟨a, ⟨ha1, haU⟩, hamax⟩ := (isCompact_Icc.diff hUo).exists_isGreatest
    ⟨t₀ + k, left_mem_Icc.2 (show t₀ + k ≤ t₁ by linarith), hout k⟩
  obtain ⟨b, ⟨hb1, hbU⟩, hbmin⟩ := (isCompact_Icc.diff hUo).exists_isLeast
    ⟨t₀ + l, right_mem_Icc.2 (show t₁ ≤ t₀ + l by linarith), hout l⟩
  have hat : a < t₁ := lt_of_le_of_ne ha1.2 fun h1 => haU (h1 ▸ ht₁)
  have htb : t₁ < b := lt_of_le_of_ne hb1.1 fun h1 => hbU (h1 ▸ ht₁)
  have hab : a < b := hat.trans htb
  have hin : ∀ t ∈ Ioo a b, γ t ∈ U := by
    intro t ht
    by_contra hn
    rcases le_total t t₁ with h1 | h1
    · exact (hamax ⟨⟨ha1.1.trans ht.1.le, h1⟩, hn⟩).not_gt ht.1
    · exact (hbmin ⟨⟨h1, ht.2.le.trans hb1.2⟩, hn⟩).not_gt ht.2
  have hIcc : ∀ t ∈ Icc a b, γ t ∈ j '' S := by
    rw [← closure_Ioo hab.ne]
    exact closure_minimal (fun t ht => hUS (hin t ht))
      ((hSc.image_of_continuousOn h.continuousOn).isClosed.preimage hγ.1)
  -- the arc as one of `S² × S¹`
  obtain ⟨c, hc, hcS, hjc⟩ : ∃ c : ℝ → ReebSphere × Circle, Continuous c ∧ (∀ t, c t ∈ S) ∧
      ∀ t ∈ Icc a b, j (c t) = γ t := by
    have : CompactSpace S := isCompact_iff_compactSpace.1 hSc
    have he : IsClosedEmbedding (S.domRestrict j) :=
      (continuousOn_iff_continuous_domRestrict.1 h.continuousOn).isClosedEmbedding
        (injOn_iff_injective.1 h.injOn)
    choose f hfS hf using hIcc
    let g : Icc a b → S := fun t => ⟨f t t.2, hfS t t.2⟩
    have hg : Continuous g := he.isInducing.continuous_iff.2
      ((hγ.1.comp continuous_subtype_val).congr fun t => (hf t t.2).symm)
    refine ⟨fun t => g (projIcc a b hab.le t),
      continuous_subtype_val.comp (hg.comp continuous_projIcc), fun t => (g _).2, fun t ht => ?_⟩
    refine (hf _ _).trans ?_
    rw [projIcc_of_mem _ ht]
  -- the height of its lift to space
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun t => (c t).2, continuous_snd.comp hc⟩ : C(ℝ, Circle)) 0 (Complex.arg ((c 0).2 : ℂ))
    (Circle.exp_arg _)
  replace hθ : ∀ t, Circle.exp (θ t) = (c t).2 := congrFun hθ
  set H : ℝ → ℝ := fun t => Real.exp (θ t) * reebHeight (c t).1 with hH
  have hHc : Continuous H := (Real.continuous_exp.comp θ.continuous).mul (hcont.comp hc)
  have hzero : ∀ t ∈ Icc a b, γ t ∉ U → H t = 0 := fun t ht hn => by
    have h1 : reebHeight (c t).1 = 0 := by
      refine le_antisymm (not_lt.1 fun h1 => hn ⟨c t, h1, hjc t ht⟩) (hcS t)
    simp only [hH, h1, mul_zero]
  have hpos : ∀ t ∈ Ioo a b, 0 < reebHeight (c t).1 := fun t ht => by
    obtain ⟨q, hq, hqt⟩ := hin t ht
    have hq0 : 0 < reebHeight q.1 := hq
    rwa [h.injOn (show q ∈ S from hq0.le) (hcS t) (hqt.trans (hjc t ⟨ht.1.le, ht.2.le⟩).symm)]
      at hq0
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) hHc.continuousOn
  have hsmax : ∀ t ∈ Icc a b, H t ≤ H s := hmax
  have hs0 : 0 < H s := (mul_pos (Real.exp_pos _) (hpos t₁ ⟨hat, htb⟩)).trans_le
    (hsmax t₁ ⟨hat.le, htb.le⟩)
  have hsI : s ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
    · rintro rfl
      exact hs0.ne' (hzero _ hs haU)
    · rintro rfl
      exact hs0.ne' (hzero _ hs hbU)
  -- in a chart of the component the transverse coordinate is this height
  have hbranch : ∀ t, θ t ∈ Ioo (θ s - Real.pi) (θ s + Real.pi) →
      c t ∈ (reebChart (θ s)).source ∧ (reebChart (θ s) (c t)).2 0 = H t := fun t ht => by
    have h1 : (angleBranch (θ s)).symm (θ t) = (c t).2 := hθ t
    refine ⟨mem_source_reebChart.2 (h1 ▸ (angleBranch (θ s)).map_target ht), ?_⟩
    rw [reebChart_apply_snd, ← h1, (angleBranch (θ s)).right_inv ht]
  have hπ := Real.pi_pos
  obtain ⟨hcs, hHs⟩ := hbranch s ⟨by linarith, by linarith⟩
  have hexp : H s ∈ Ioo (H s * Real.exp (-Real.pi)) (H s * Real.exp Real.pi) :=
    ⟨mul_lt_of_lt_one_right hs0 (Real.exp_lt_one_iff.2 (by linarith)),
      lt_mul_of_one_lt_right hs0 (Real.one_lt_exp_iff.2 hπ)⟩
  -- the curve runs through all nearby plaques, so the coordinate has a maximum in the chart
  obtain ⟨φ, hφ, hφs⟩ := F.exists_mem_charts (γ s)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source hφs)
  have hjs : j (c s) = γ s := hjc s hs
  set v : ℝ → ℝ := fun t => (φ (γ t)).2 0 with hv
  obtain ⟨δ, hδ, hm⟩ := hγ.2.2 s φ hφ hφs
  obtain ⟨δ', hδ', hsrc⟩ := Metric.eventually_nhds_iff_ball.1
    (hγ.1.continuousAt.eventually (φ.open_source.mem_nhds hφs))
  have hφγ : ContinuousAt (fun t => φ (γ t)) s :=
    ContinuousAt.comp (φ.continuousAt hφs) hγ.1.continuousAt
  set N : Set ℝ := {t | t ∈ Icc a b ∧ γ t ∈ φ.source ∧ φ (γ t) ∈ Metric.ball (φ (γ s)) r ∧
    θ t ∈ Ioo (θ s - Real.pi) (θ s + Real.pi) ∧
    H t ∈ Ioo (H s * Real.exp (-Real.pi)) (H s * Real.exp Real.pi)} with hN
  have hNs : N ∈ 𝓝 s := by
    filter_upwards [Icc_mem_nhds hsI.1 hsI.2,
      hγ.1.continuousAt.eventually (φ.open_source.mem_nhds hφs),
      hφγ.eventually (Metric.ball_mem_nhds _ hr),
      θ.continuous.continuousAt.eventually (Ioo_mem_nhds (show θ s - Real.pi < θ s by linarith)
        (show θ s < θ s + Real.pi by linarith)),
      hHc.continuousAt.eventually (Ioo_mem_nhds hexp.1 hexp.2)] with t h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have himg : v '' N ∈ 𝓝 (v s) := by
    have hd : 0 < min δ δ' := lt_min hδ hδ'
    have hsub : Ioo (s - min δ δ') (s + min δ δ') ⊆ Ioo (s - δ) (s + δ) :=
      Ioo_subset_Ioo (by linarith [min_le_left δ δ']) (by linarith [min_le_left δ δ'])
    refine image_mem_nhds_of_strictMonoOn_or hd ?_
      (hm.imp (fun h => h.mono hsub) fun h => h.mono hsub) hNs
    refine (PiLp.continuous_apply 2 _ 0).comp_continuousOn (continuous_snd.comp_continuousOn
      (φ.continuousOn.comp hγ.1.continuousOn fun t ht => hsrc t ?_))
    rw [Real.ball_eq_Ioo]
    exact Ioo_subset_Ioo (by linarith [min_le_right δ δ']) (by linarith [min_le_right δ δ']) ht
  have hposo : {q : ReebSphere × Circle | 0 < reebHeight q.1} ∈ 𝓝 (c s) :=
    (isOpen_lt continuous_const hcont).mem_nhds (hpos s hsI)
  have hjc' : ContinuousAt j (c s) := h.continuousOn.continuousAt
    (mem_of_superset hposo fun q (hq : 0 < reebHeight q.1) => hq.le)
  have hφs' : j (c s) ∈ φ.source := hjs ▸ hφs
  have hφj : ContinuousAt (fun q => φ (j q)) (c s) :=
    ContinuousAt.comp (φ.continuousAt hφs') hjc'
  have hcoord : ContinuousAt (fun q => (reebChart (θ s) q).2 0) (c s) :=
    (PiLp.continuous_apply 2 _ 0).continuousAt.comp
      (continuous_snd.continuousAt.comp ((reebChart (θ s)).continuousAt hcs))
  refine frequently_lt_reebChart hcs ?_
  filter_upwards [hposo, hjc'.eventually (φ.open_source.mem_nhds hφs'),
    hφj.eventually (hjs ▸ Metric.ball_mem_nhds _ hr : Metric.ball (φ (γ s)) r ∈ 𝓝 (φ (j (c s)))),
    ((PiLp.continuous_apply 2 _ 0).continuousAt.comp (continuous_snd.continuousAt.comp hφj)
      : ContinuousAt (fun q => (φ (j q)).2 0) (c s)).eventually
      (hjs ▸ himg : v '' N ∈ 𝓝 ((φ (j (c s))).2 0)),
    (reebChart (θ s)).open_source.mem_nhds hcs,
    hcoord.eventually (Ioo_mem_nhds (hexp.1.trans_eq hHs.symm) (hHs.trans_lt hexp.2))]
    with q hq0 hqs hqb ⟨t, ⟨htI, hts, htb', htθ, htH⟩, htv⟩ hqc hqH
  obtain ⟨hct, hHt⟩ := hbranch t htθ
  have hleaf : j q ∈ leaf F (γ t) := mem_leaf_of_mem_box hφ hball hts hqs htb' hqb
    (by rw [← coordOne_apply_zero (φ (γ t)).2, ← coordOne_apply_zero (φ (j q)).2]
        exact congrArg coordOne htv.symm)
  rw [← hjc t htI, ← h.image_leaf (c t) (hcS t)] at hleaf
  obtain ⟨q', hq', hqq'⟩ := hleaf
  have hHt0 : 0 < H t := (mul_pos hs0 (Real.exp_pos _)).trans htH.1
  have hq'0 : 0 < reebHeight q'.1 :=
    reebHeight_pos_of_mem_leaf (pos_of_mul_pos_right hHt0 (Real.exp_pos _).le) hq'
  rw [h.injOn (show q' ∈ S from hq'0.le) (show q ∈ S from le_of_lt hq0) hqq'] at hq'
  -- points of one leaf have heights that differ by a power of `exp (2π)`, here the trivial one
  have h1 : (reebChart (θ s) q).2 0 ∈ reebHeights q := by
    rw [reebHeights_eq hqc]
    exact ⟨0, by simp⟩
  rw [reebHeights_eq_of_mem_leaf hq', reebHeights_eq hct, hHt] at h1
  obtain ⟨m, hm⟩ := h1
  rw [← hm] at hqH
  rw [hHs, ← hm, eq_zero_of_exp_mul_mem_Ioo hs0 htH hqH]
  simpa using hsmax t htI

/-- A foliation with a Reeb component is not taut, not even topologically. -/
theorem IsReebComponent.not_isTopologicallyTaut {F : CodimensionFoliation 3 1 M}
    {j : ReebSphere × Circle → M} (h : IsReebComponent F j) : ¬ IsTopologicallyTaut F := by
  intro ht
  obtain ⟨p, hp⟩ := exists_reebHeight_eq_zero
  obtain ⟨γ, hγ, t, hγt⟩ := ht (j p)
  rw [← h.image_leaf p hp.ge] at hγt
  obtain ⟨q, hq, hqt⟩ := hγt
  exact h.ne_of_isClosedTransversal hγ (reebHeight_eq_zero_of_mem_leaf hp hq) t hqt.symm

/-- The upper half of the Reeb foliation of `S² × S¹` is a Reeb component. -/
theorem isReebComponent_reebFoliation : IsReebComponent reebFoliation id where
  continuousOn := continuousOn_id
  injOn := injOn_id _
  isOpen_image := by
    rw [image_id]
    exact isOpen_lt continuous_const continuous_reebHeight_fst
  image_leaf p _ := image_id _

end FurtherNotions
