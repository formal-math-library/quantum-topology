/-
Small fingers do not change the generic type A modules.
-/
import Canon.BorderedFloer.Invariants.Proofs.Reduction
import Canon.Lemmas.FloerApplications.Signs.Finger.Lens
import Canon.Lemmas.FloerAnalysis.BP.CircleCollar
import Canon.Lemmas.FurtherProofs.BorderedInvariance.FingerDisc
import Canon.Lemmas.FurtherProofs.BorderedInvariance.PieceAdmissible

/-!
# Fingers of the right β-circles

At a tangency of a right β-circle with a glued lower circle the circles on the two sides differ by
two crossings.  The circle that crosses twice has a finger, and the circles below it are graphs that
can be moved to the other side of the tangency without touching the lower circles.

## Main results

* `FurtherProofs.BorderedGlue.eventually_isLensBox`: the box of a tangency.
* `FurtherProofs.BorderedGlue.isFingerInvariant_hasGenericModule`: small fingers do not change the
  generic modules if births do not.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsBandFamily IsCircleSystem IsTransverse bandCurve)
open FarFloer.Signs (IsTangencyAt bandGraph)

noncomputable section

namespace FurtherProofs.BorderedGlue

/-- Provincial admissibility is the same for identified diagrams. -/
theorem isProvinciallyAdmissible_of_diagramEquiv {k : ℕ} {Z : PointedMatchedCircle k}
    {H H' : AnalyticBorderedDiagram Z} (e : DiagramEquiv H H') (h : H.IsProvinciallyAdmissible) :
    H'.IsProvinciallyAdmissible := by
  intro n hn hend hpos y hy
  have himg : e.map '' univ = univ := by rw [image_univ]; exact e.map.surjective.range_eq
  obtain ⟨x, rfl⟩ := e.map.surjective y
  refine h (n ∘ e.map) (Manifold3.IsPeriodicDomain.comp e.map.toHomeomorph.isEmbedding (by
      show Manifold3.IsPeriodicDomain (e.map '' univ) (e.map '' H.alphaSet) (e.map '' H.betaSet)
        (e.map '' H.baseRay) n
      rw [himg, e.image_alphaSet, e.image_betaSet, e.image_baseRay]
      exact hn)) (fun a ha => hend _ ⟨e.map_mem_source_iff.2 ha.1, fun h' =>
        ha.2 (e.map_mem_alphaSet_iff.1 h')⟩) (fun a ha => hpos _ fun h' => ha
          (h'.imp e.map_mem_alphaSet_iff.1 e.map_mem_betaSet_iff.1)) x fun h' => hy
            (h'.imp e.map_mem_alphaSet_iff.2 e.map_mem_betaSet_iff.2)

section Box

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n m : Type*} {K L : Set S}
  {G : n → ℝ × ℝ → S} {h : n → ℝ → ℝ} {α : m → ℝ → S} {i₀ : n} {u₀ ρ : ℝ} {q : ℝ → ℝ}

/-- **The box of a tangency.**  The graphs of small positive multiples of the wave bound a lens, and
those of small negative ones stay on the other side. -/
theorem eventually_isLensBox (W : IsTangencyAt G h α i₀ u₀ q ρ) (hG : IsBandFamily K G)
    (hα : IsCircleSystem L α) :
    ∃ r τ, 0 < r ∧ ∀ᶠ c in 𝓝[>] (0 : ℝ), ∃ a b, IsLensBox (G i₀) (⋃ j, range (α j)) q
      (fun u => c * h i₀ u) (u₀ - r) a b (u₀ + r) ρ τ ∧
        ∀ u ∈ Ioo (u₀ - r) (u₀ + r), τ * (-c * h i₀ u - q u) < 0 := by
  choose za zb hz using W.twoCrossing
  have hρ := W.radius_pos
  have hρ1 := W.radius_lt
  have hqc : ContinuousAt q u₀ := (W.contDiffOn.contDiffAt
    (Icc_mem_nhds (by linarith) (by linarith))).continuousAt
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1
    ((continuous_abs.continuousAt.comp hqc).eventually_lt
      (continuousAt_const (y := ρ)) (by simp [W.apply_eq_zero, hρ]))
  obtain ⟨r, hr, hrρ, -, hroots⟩ := FarFloer.Signs.exists_zeros_of_double_zero hρ W.contDiffOn
    W.apply_eq_zero W.deriv_eq_zero ((hz i₀).contDiff.of_le (WithTop.coe_le_coe.2 le_top)) W.birth
    (δ := η / 2) (by linarith)
  have hqsmall : ∀ u ∈ Ioo (u₀ - r) (u₀ + r), |u - u₀| < ρ ∧ |q u| < ρ := fun u hu => by
    have hur : |u - u₀| < r := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨hur.trans hrρ, hη' (by rw [Real.dist_eq]; linarith [hr.2])⟩
  have hh0 : h i₀ u₀ ≠ 0 := fun h0 => by
    have := W.birth
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  obtain ⟨τ, hτ, hτh⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ 0 < τ * h i₀ u₀ := by
    rcases hh0.lt_or_gt with h0 | h0
    exacts [⟨-1, .inr rfl, by linarith⟩, ⟨1, .inl rfl, by linarith⟩]
  have hτ0 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
  have hq : ContDiffOn ℝ ∞ q (Ioo (u₀ - r) (u₀ + r)) := fun u hu =>
    (W.contDiffAt_of_lt (hG.isBand i₀) hα (hqsmall u hu).1 (hqsmall u hu).2).contDiffWithinAt
  have hu₀ : u₀ ∈ Ioo (u₀ - r) (u₀ + r) := ⟨by linarith [hr.1], by linarith [hr.1]⟩
  have hsign : ∀ {φ : ℝ → ℝ} {l r : ℝ}, ContinuousOn φ (Ioo l r) → u₀ ∈ Ioo l r →
      (∀ u ∈ Ioo l r, φ u ≠ 0) → 0 < φ u₀ → ∀ u ∈ Ioo l r, 0 < φ u := by
    intro φ l r hφ hu₀ h0 hpos u hu
    by_contra hle
    obtain ⟨v, hv, hv0⟩ := isPreconnected_Ioo.intermediate_value hu hu₀ hφ
      ⟨not_lt.1 hle, hpos.le⟩
    exact h0 v hv hv0
  have hcont : ∀ c : ℝ, ContinuousOn (fun u => τ * (c * h i₀ u - q u)) (Ioo (u₀ - r) (u₀ + r)) :=
    fun c => continuousOn_const.mul ((continuousOn_const.mul
      (hz i₀).contDiff.continuous.continuousOn).sub hq.continuousOn)
  have hval : ∀ c : ℝ, τ * (c * h i₀ u₀ - q u₀) = c * (τ * h i₀ u₀) := fun c => by
    rw [W.apply_eq_zero]
    ring
  refine ⟨r, τ, hr.1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hroots, nhdsWithin_le_nhds
    ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hroots), nhdsWithin_le_nhds
      (FarFloer.Signs.eventually_abs_mul_lt (hz i₀).contDiff.continuous (hz i₀).periodic hρ)]
    with c hc hcr hcn hcs
  obtain ⟨a, ha, b, hb, hiff, hda, hdb⟩ := hcr.2 hc
  have hdf : ∀ u, deriv (fun u => c * h i₀ u) u = c * deriv (h i₀) u := fun u =>
    (((hz i₀).contDiff.differentiable (by simp)) u).hasDerivAt.const_mul c |>.deriv
  refine ⟨a, b, ⟨hτ, hρ, hρ1.le, by linarith [hrρ, Real.two_le_pi], ha.1, ha.2.trans hb.1, hb.2, hq,
    fun u hu => ⟨(hqsmall u hu).2, hcs u⟩, fun u hu => eq_comm.trans
      (hiff u (Ioo_subset_Icc_self hu)), ⟨by rw [hdf]; exact hda.symm, by rw [hdf]; exact hdb.symm⟩,
    fun u hu => hsign ((hcont c).mono (Ioo_subset_Ioo ha.1.le hb.2.le)) ⟨ha.2, hb.1⟩
      (fun v hv h0 => ?_) (by rw [hval]; exact mul_pos hc hτh) u hu,
    fun u hu y hy => mem_iUnion.trans (W.square u y (hqsmall u hu).1.le hy.le)⟩, fun u hu => ?_⟩
  · have h1 := (hiff v ⟨ha.1.le.trans hv.1.le, hv.2.le.trans hb.2.le⟩).1
      (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hτ0)).symm
    rcases h1 with rfl | rfl
    exacts [lt_irrefl _ hv.1, lt_irrefl _ hv.2]
  · have h1 := hsign (φ := fun u => -(τ * (-c * h i₀ u - q u))) (hcont (-c)).neg hu₀
      (fun v hv h0 => hcn.1 (neg_lt_zero.2 hc) v (Ioo_subset_Icc_self hv)
        (sub_eq_zero.1 ((mul_eq_zero.1 (neg_eq_zero.1 h0)).resolve_left hτ0)).symm)
      (by rw [hval, neg_mul, neg_neg]; exact mul_pos hc hτh) u hu
    exact neg_pos.1 h1

/-- Between the circles below the finger and those on the other side of the tangency all graphs
cross the curves. -/
theorem isTransverse_segment (W : IsTangencyAt G h α i₀ u₀ q ρ) (hG : IsBandFamily K G) {c : ℝ}
    (hc : 0 < c) (htr : ∀ c', |c'| ≤ c → c' ≠ 0 → IsTransverse α (bandGraph G h c')) {r τ a b : ℝ}
    (hr : 0 < r) (hB : IsLensBox (G i₀) (⋃ j, range (α j)) q (fun u => c * h i₀ u) (u₀ - r) a b
      (u₀ + r) ρ τ) (hneg : ∀ u ∈ Ioo (u₀ - r) (u₀ + r), τ * (-c * h i₀ u - q u) < 0)
    {g : n → ℝ → ℝ} (hg : Periodic (g i₀) (2 * π)) (hgj : ∀ i ≠ i₀, g i = fun u => c * h i u)
    (hgin : ∀ u ∈ Ioo (u₀ - r) (u₀ + r), |g i₀ u| < ρ ∧ τ * (g i₀ u - q u) < 0) {l r' : ℝ}
    (hl : u₀ - r < l) (hr' : r' < u₀ + r)
    (hgout : ∀ u, (∀ m : ℤ, u + m * (2 * π) ∉ Icc l r') → g i₀ u = c * h i₀ u) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    IsTransverse α fun i u => G i (u, segment g (fun i u => -c * h i u) t i u) := by
  have hper : Periodic (h i₀) (2 * π) := (W.twoCrossing i₀).choose_spec.choose_spec.periodic
  -- on the side of the multiples
  have key : ∀ j i σ u, (i = i₀ → ∀ m : ℤ, u + m * (2 * π) ∉ Ioo (u₀ - r) (u₀ + r)) →
      α j σ = G i (u, segment g (fun i u => -c * h i u) t i u) →
        signedArea (curveVelocity (α j) σ)
          (curveVelocity (fun u => G i (u, segment g (fun i u => -c * h i u) t i u)) u) ≠ 0 := by
    intro j i σ u hu he
    set c' := (1 - 2 * t) * c with hc'
    have h1 : (fun u => G i (u, segment g (fun i u => -c * h i u) t i u)) =ᶠ[𝓝 u]
        bandGraph G h c' i := by
      have h2 : ∀ᶠ v in 𝓝 u, g i v = c * h i v := by
        by_cases hii : i = i₀
        · subst hii
          filter_upwards [(isClosed_translates l r').isOpen_compl.mem_nhds fun ⟨m, hm⟩ =>
            hu rfl m ⟨hl.trans_le hm.1, hm.2.trans_lt hr'⟩] with v hv
          exact hgout v fun m hm => hv ⟨m, hm⟩
        · exact .of_forall fun v => by rw [hgj i hii]
      filter_upwards [h2] with v hv
      show G i (v, _) = G i (v, _)
      rw [segment, hv, hc']
      congr 2
      ring
    rw [FloerAnalysis.BP.curveVelocity_congr h1]
    have h2 : α j σ = bandGraph G h c' i u := he.trans h1.self_of_nhds
    by_cases h0 : c' = 0
    · have h3 : bandGraph G h c' i = fun v => G i (v, 0) := funext fun v => by
        rw [h0]
        simp [FarFloer.Signs.bandGraph]
      rw [h3] at h2 ⊢
      refine W.transverse i j σ u h2 fun h4 => ?_
      obtain rfl := hG.eq_of_apply_eq i i₀ (u, 0) (u₀, 0) (by simp) (by simp) h4
      obtain ⟨-, m, hm⟩ := (hG.isBand i).injective (u₀, 0) (u, 0) (by simp) (by simp) h4.symm
      refine hu rfl m ?_
      simp only at hm
      constructor <;> linarith
    · refine htr c' ?_ h0 j i σ u h2
      rw [hc', abs_mul, abs_of_pos hc]
      exact mul_le_of_le_one_left hc.le (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  intro j i σ u he
  refine key j i σ u (fun hi m hm => ?_) he
  subst hi
  set s : ℝ := segment g (fun i u => -c * h i u) t i (u + m * (2 * π)) with hs
  have hs' : s = (1 - t) * g i (u + m * (2 * π)) + t * (-c * h i (u + m * (2 * π))) := by
    rw [hs, segment]
    ring
  have hsu : segment g (fun i u => -c * h i u) t i u = s := by
    rw [hs, segment, segment, hg.int_mul m u, hper.int_mul m u]
  have h1 := hgin _ hm
  have h2 := hneg _ hm
  have h3 : |-c * h i (u + m * (2 * π))| < ρ := by
    rw [neg_mul, abs_neg]
    exact (hB.abs_lt _ hm).2
  have hsρ : |s| < ρ := by
    have h4 := (convex_ball (0 : ℝ) ρ) (mem_ball_zero_iff.2 h1.1) (mem_ball_zero_iff.2 h3)
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    rw [hs']
    exact mem_ball_zero_iff.1 h4
  have hGp : G i (u + m * (2 * π), s) = G i (u, s) := by
    have h4 : Periodic (fun u => G i (u, s)) (2 * π) := fun u => (hG.isBand i).periodic u s
    exact h4.int_mul m u
  have h5 : s = q (u + m * (2 * π)) := (hB.mem_iff _ hm s hsρ).1 (by
    rw [hGp, ← hsu]
    exact mem_iUnion.2 ⟨j, σ, he⟩)
  have h6 : τ * (s - q (u + m * (2 * π))) = (1 - t) * (τ * (g i (u + m * (2 * π)) -
      q (u + m * (2 * π)))) + t * (τ * (-c * h i (u + m * (2 * π)) - q (u + m * (2 * π)))) := by
    rw [hs']
    ring
  rw [h5, sub_self, mul_zero] at h6
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0] at h6
    linarith [h1.2]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht.2) h1.2.le,
      mul_neg_of_pos_of_neg h0 h2]

end Box

variable {k : ℕ} {W : PointedMatchedCircle k} {M₀ : AInfinityModule (borderedDGA W)}

/-- Diagrams whose modules for a generic structure are equivalent have the same generic modules. -/
theorem hasGenericModule_iff_of_lower {H : AnalyticBorderedDiagram W}
    {D : BorderedFloer.Isotopy.BirthDisc H} (h : H.IsProvinciallyAdmissible)
    (h' : D.twisted.lower.IsProvinciallyAdmissible)
    (he : H.HoldsForGenericStructure fun J => ∀ M M', H.IsTypeAModule J M →
      D.twisted.lower.IsTypeAModule J M' → M.IsHomotopyEquivalent M') :
    HasGenericModule M₀ H ↔ HasGenericModule M₀ D.twisted.lower := by
  have h1 := FloerTheory.Bordered.holdsForGenericStructure_typeA H h
  have h2 : H.HoldsForGenericStructure fun J => ∃ M, D.twisted.lower.IsTypeAModule J M :=
    FloerTheory.Bordered.holdsForGenericStructure_typeA D.twisted.lower h'
  constructor
  · intro h0
    have h3 := holdsForGenericStructure_and H (holdsForGenericStructure_and H h0 h1) he
    intro V hVo hpV hVc
    obtain ⟨G, hG, hGd, hP⟩ := h3 V hVo hpV hVc
    refine ⟨G, hG, hGd, fun J hJ M' hM' => ?_⟩
    obtain ⟨⟨h4, M, hM⟩, h5⟩ := hP J hJ
    exact (h5 M M' hM hM').symm.trans (h4 M hM)
  · intro h0
    have h0' : H.HoldsForGenericStructure fun J => ∀ M, D.twisted.lower.IsTypeAModule J M →
      M.IsHomotopyEquivalent M₀ := h0
    have h3 := holdsForGenericStructure_and H (holdsForGenericStructure_and H h0' h2) he
    intro V hVo hpV hVc
    obtain ⟨G, hG, hGd, hP⟩ := h3 V hVo hpV hVc
    refine ⟨G, hG, hGd, fun J hJ M hM => ?_⟩
    obtain ⟨⟨h4, M', hM'⟩, h5⟩ := hP J hJ
    exact (h5 M M' hM hM').trans (h4 M' hM')

variable (L : AnalyticBorderedDiagram W.reverse) [NeZero L.genus]

/-- **Small fingers** do not change the generic modules if the modules before and after a birth are
equivalent. -/
theorem isFingerInvariant_hasGenericModule
    (hbirth : ∀ (H : AnalyticBorderedDiagram W) (D : BorderedFloer.Isotopy.BirthDisc H),
      D.IsFinger → H.IsProvinciallyAdmissible → D.twisted.lower.IsProvinciallyAdmissible →
        H.HoldsForGenericStructure fun J => ∀ M M', H.IsTypeAModule J M →
          D.twisted.lower.IsTypeAModule J M' → M.IsHomotopyEquivalent M') :
    IsFingerInvariant L (HasGenericModule M₀) := by
  intro H Q G a i₀ u₀ q ρ hQ hG _ _ hT
  obtain ⟨r, τ, hr, hbox⟩ := eventually_isLensBox hT hG (isCircleSystem_lowerCurve (L := L))
  obtain ⟨-, hcross⟩ := hT.exists_crossings hG (isCircleSystem_lowerCurve (L := L))
    (U := fun _ => univ) fun _ => univ_mem
  obtain ⟨ε, hε, hcross'⟩ := Metric.eventually_nhds_iff.1 hcross
  have hsmall := FarFloer.Signs.eventually_abs_mul_lt (f := fun u => a * Real.sin u) (by fun_prop)
    (fun u => by simp) (one_pos (α := ℝ))
  filter_upwards [hbox, self_mem_nhdsWithin, nhdsWithin_le_nhds hsmall,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hε)] with c hc hc0 hcs hcε h₁ h₂
  obtain ⟨a', b', hB, hneg⟩ := hc
  have hstrip : ∀ {x : ℝ}, |x| = c → IsStripFunction fun (_ : Fin H.genus) u =>
      x * (a * Real.sin u) := fun {x} hx =>
    ⟨fun _ => contDiff_const.mul (contDiff_const.mul Real.contDiff_sin),
      fun _ u => by simp, fun _ u => by
        have h1 := hcs u
        rwa [abs_mul, abs_of_pos (mem_Ioi.1 hc0), ← hx, ← abs_mul] at h1⟩
  have hrange : ∀ (x : ℝ) i, range (bandCurve G (x * a, 0) i) =
      range fun u => G i (u, x * (a * Real.sin u)) := fun x i => by
    rw [hG.range_bandCurve]
    simp [FloerAnalysis.Isotopy.wave, mul_assoc]
  have hset : (⋃ j, range ((gluedBased L H).lower j ∘ Circle.exp)) =
      circleSet (lowerCircle L H) := by
    rw [iUnion_congr fun j => Circle.exp_surjective.range_comp _]
    exact (lowerIndex L H).surjective.iUnion_comp fun q => range (lowerCircle L H q)
  have hf₂ := hstrip (abs_of_pos (mem_Ioi.1 hc0))
  have hf₁ := hstrip ((abs_neg c).trans (abs_of_pos (mem_Ioi.1 hc0)))
  obtain ⟨D, g, hD, hg, hgj, hgin, ⟨l, r', hl, hr', hgout⟩, hlow⟩ :=
    exists_finger h₂.system h₂.crosses hG subset_union_left hf₂ (hrange c) (hset ▸ hB)
  have htr := fun t (ht : t ∈ Icc (0 : ℝ) 1) => isTransverse_segment hT hG hc0 (fun c' hc' hc0' =>
    (hcross' (by
      rw [Real.dist_0_eq_abs]
      have h1 := mem_ball_zero_iff.1 hcε
      rw [Real.norm_eq_abs, abs_of_pos (mem_Ioi.1 hc0)] at h1
      exact hc'.trans_lt h1) hc0').2.1) hr hB hneg (hg.periodic i₀) hgj hgin hl hr' hgout ht
  have hc₁ : ∀ i, range (bandCurve G (-(c * a), 0) i) =
      range fun u => G i (u, -c * (a * Real.sin u)) := fun i => by rw [← neg_mul, hrange]
  have htr0 := htr 0 (left_mem_Icc.2 zero_le_one)
  simp only [segment, zero_mul, add_zero] at htr0
  have hn := h₁.graph hQ hG hf₁ hg hc₁ htr0
  have hn' := fun i => Manifold.range_circleDescent ((isCircleSystem_graph hG hg).periodic i)
  obtain ⟨e⟩ := hlow _ hn.system hn.crosses hn'
  have hadm := isProvinciallyAdmissible_of_diagramEquiv e.symm hn.isProvinciallyAdmissible
  exact (hasGenericModule_iff_of_graphs hG subset_union_left hg hf₁ htr hn.system hn.crosses
    h₁.system h₁.crosses hn' hc₁).symm.trans ((hasGenericModule_iff_of_diagramEquiv e).symm.trans
      (hasGenericModule_iff_of_lower h₂.isProvinciallyAdmissible hadm
        (hbirth _ D hD h₂.isProvinciallyAdmissible hadm)).symm)

end FurtherProofs.BorderedGlue

end
