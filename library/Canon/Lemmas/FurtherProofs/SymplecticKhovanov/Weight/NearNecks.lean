/-
Structures near one with necks, and their discs off the necks.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckedStructure
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.OuterStrips
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ProductTarget
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SectionLimits
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TamedPlanes

/-!
# Structures near one with necks

A structure with two necks is the structure without them, except over two half discs about points of
the edges of the bigon.  Structures that differ from it away from the necks only are, off the half
discs, structures that differ from the one without necks.  They are near it if the former are near
the one with necks.  So the discs over the bigon are strips for them off the half discs.

## Main results

* `SeidelSmith.IsStraightPair.isStripSolution_of_continuousOn`: continuous strips that solve Floer's
  equation inside are smooth up to the edges.
* `FloerAnalysis.PathSpace.continuousWithinAt_of_locally`: maps of paths that are, near each point,
  constant or the identity are continuous.
* `SeidelSmith.exists_structure_without_necks`: the structures without necks and their strips.
-/

open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients Function FloerAnalysis
open SymplecticKhovanov
open FloerAnalysis.GLUB (flatPath)
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.PathSpace (chartDomain coeffDeriv)
open Manifold.IsChartExtension (restrictPath)
open Metric (closedBall)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.PathSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {A B : Family E X} {x₀ : X} {q : ℝ × E}

/-- Near a point of a chart, coefficients depend on the paths near this point of the manifold. -/
theorem eventuallyEq_coefficients (hq : q ∈ chartDomain E x₀)
    (h : ∀ᶠ p in 𝓝 ((extChartAt 𝓘(ℝ, E) x₀).symm q.2), ∀ s ∈ Icc (0 : ℝ) 1, A s p = B s p) :
    coefficients A x₀ =ᶠ[𝓝[chartDomain E x₀] q] coefficients B x₀ := by
  have h1 : ContinuousAt (fun q : ℝ × E => (extChartAt 𝓘(ℝ, E) x₀).symm q.2) q :=
    ((continuousOn_extChartAt_symm x₀).continuousAt
      ((isOpen_extChartAt_target x₀).mem_nhds hq.2)).comp continuousAt_snd
  filter_upwards [nhdsWithin_le_nhds (h1.eventually h), self_mem_nhdsWithin] with p hp hp'
  simp only [coefficients]
  rw [hp p.1 hp'.1]

/-- Paths that are smooth near each point are smooth. -/
theorem contDiffOn_coefficients_of_locally (h : ∀ p₀ : X, ∃ B : Family E X,
      (∀ x, ContDiffOn ℝ ∞ (coefficients B x) (chartDomain E x)) ∧
        ∀ᶠ p in 𝓝 p₀, ∀ s ∈ Icc (0 : ℝ) 1, A s p = B s p) (x₀ : X) :
    ContDiffOn ℝ ∞ (coefficients A x₀) (chartDomain E x₀) := fun q hq => by
  obtain ⟨B, hB, hAB⟩ := h ((extChartAt 𝓘(ℝ, E) x₀).symm q.2)
  exact (hB x₀ q hq).congr_of_eventuallyEq_of_mem (eventuallyEq_coefficients hq hAB) hq

/-- **Locality.**  A map of paths that near each point is constant or the identity is continuous. -/
theorem continuousWithinAt_of_locally {S : Set (Family E X)} {T : Family E X → Family E X}
    (h : ∀ p₀ : X, (∀ᶠ p in 𝓝 p₀, ∀ B ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, T A s p = T B s p) ∨
      ∀ᶠ p in 𝓝 p₀, ∀ B ∈ insert A S, ∀ s ∈ Icc (0 : ℝ) 1, T B s p = B s p) :
    ContinuousWithinAt T S A := by
  refine tendsto_nhds_iff.2 fun x₀ k K hK hKs => tendstoUniformlyOn_deriv_iff.2 fun ε hε => ?_
  filter_upwards [nhdsWithin_le_nhds (tendstoUniformlyOn_deriv_iff.1
    (tendsto_nhds_iff.1 (tendsto_id (x := 𝓝 A)) x₀ k K hK hKs) ε hε), self_mem_nhdsWithin]
    with B hB hBS q hq
  have h1 {C C' : Family E X} (hC : ∀ᶠ p in 𝓝 ((extChartAt 𝓘(ℝ, E) x₀).symm q.2),
      ∀ s ∈ Icc (0 : ℝ) 1, C s p = C' s p) : coeffDeriv C x₀ k q = coeffDeriv C' x₀ k q := by
    have h2 := eventuallyEq_coefficients (hKs hq) hC
    exact h2.iteratedFDerivWithin_eq (h2.self_of_nhdsWithin (hKs hq)) k
  rcases h ((extChartAt 𝓘(ℝ, E) x₀).symm q.2) with h2 | h2
  · rw [h1 (h2.mono fun p hp => hp B hBS), dist_self]
    exact hε
  · rw [h1 (h2.mono fun p hp => hp A (mem_insert _ _)),
      h1 (h2.mono fun p hp => hp B (mem_insert_of_mem _ hBS))]
    exact hB q hq

end FloerAnalysis.PathSpace

namespace Manifold.IsChartExtension

variable {d : ℕ} {M X : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : M → X}

/-- The restriction of a path of structures depends continuously on the path. -/
theorem continuous_restrictPath (hj : IsChartExtension (Fin d → ℂ) j) :
    Continuous (restrictPath (d := d) j) := continuous_iff_continuousAt.2 fun A => by
  refine PathSpace.tendsto_nhds_iff.2 fun x₀ k K hK hKs => ?_
  have ht : (extChartAt 𝓘(ℝ, Fin d → ℂ) (j x₀)).target =
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target := by simpa using hj.target_eq x₀
  have hd : chartDomain (Fin d → ℂ) (j x₀) = chartDomain (Fin d → ℂ) x₀ := by
    rw [chartDomain, ht]
  have h1 (B : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) {q : ℝ × (Fin d → ℂ)} (hq : q ∈ K) :
      coeffDeriv (restrictPath j B) x₀ k q = coeffDeriv B (j x₀) k q := by
    rw [coeffDeriv, coeffDeriv, hd]
    exact iteratedFDerivWithin_congr (fun q hq => hj.coefficients_restrictPath x₀ hq.2) (hKs hq) k
  exact ((PathSpace.tendsto_nhds_iff.1 (tendsto_id (x := 𝓝 A)) (j x₀) k K hK (hd ▸ hKs)).congr
    (.of_forall fun B q hq => (h1 B hq).symm)).congr_right fun q hq => (h1 A hq).symm

end Manifold.IsChartExtension

namespace SeidelSmith

/-- **Smoothness up to the edges.**  Continuous strips that solve Floer's equation inside are smooth
up to the edges. -/
theorem IsStraightPair.isStripSolution_of_continuousOn {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → X}
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hD : IsOpen D)
    (hv : ContinuousOn v (Icc (0 : ℝ) 1 ×ˢ univ ∩ D))
    (hs : ∀ z ∈ D, z.1 ∈ Ioo (0 : ℝ) 1 → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v z)
    (heq : ∀ z ∈ D, z.1 ∈ Ioo (0 : ℝ) 1 → mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v z (1, 0) +
      J z.1 (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v z (0, 1)) = 0)
    (h0 : ∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ D → v (0, t) ∈ Tβ)
    (h1 : ∀ t : ℝ, ((1, t) : ℝ × ℝ) ∈ D → v (1, t) ∈ Tα) :
    IsStripSolution Tβ Tα (fun z => J z.1) D v := by
  refine ⟨hD, ?_, fun z hz => heq z hz.1 hz.2.1, h0, h1⟩
  have hedge {c ε t : ℝ} (hc : c = 0 ∧ ε = 1 ∨ c = 1 ∧ ε = -1) (ht : (c, t) ∈ D) {T : Set X}
      (hcT : ∀ t, (c, t) ∈ D → v (c, t) ∈ T)
      (hG : ∃ G, TorusChart.IsStraightening J (v (c, t)) T (TorusChart.coordIm d) G) :
      ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v (Icc (0 : ℝ) 1 ×ˢ univ) (c, t) := by
    obtain ⟨G, hG⟩ := hG
    refine MapChart.contMDiffWithinAt_edge hG (K := fun z => J z.1) hc (s₀ := c) ?_ rfl
      (hD.mem_nhds ht) (fun z hz => hJ.1.1 z.1 hz.1.1) ?_ hv hs hcT heq
      ⟨mem_extChartAt_source _, by rw [mem_preimage, ← hG.apply_zero]; exact G.map_source hG.mem⟩
    · rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
    · exact ((isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJ.1).2 (v (c, t))).comp
        (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (a.1.1, a.2)) (by fun_prop)
        fun a ha => ⟨ha.1.1.1, ha.2⟩
  rintro ⟨s, t⟩ ⟨hz, hst, -⟩
  refine ContMDiffWithinAt.mono ?_ inter_subset_right
  rcases hst.1.eq_or_lt with h | h
  · obtain rfl : 0 = s := h
    exact hedge (.inl ⟨rfl, rfl⟩) hz h0 (hT.exists_straightening_snd hJ (h0 t hz))
  rcases hst.2.eq_or_lt with h' | h'
  · obtain rfl : s = 1 := h'
    exact hedge (.inr ⟨rfl, rfl⟩) hz h1 (hT.exists_straightening_fst hJ (h1 t hz))
  · exact (hs _ hz ⟨h, h'⟩).contMDiffWithinAt

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- At times that are not halfway the strip is at a time that is not small, and also nearby. -/
theorem eventually_lt_abs_stripTime {r t₀ : ℝ} (hr : r < 1 / 16)
    (ht₀ : t₀ ∉ Ioo (1 / 4 : ℝ) (3 / 4)) :
    ∀ᶠ t in 𝓝 t₀, t ∈ Ioo (0 : ℝ) 1 → r < |stripTime t| := by
  by_cases h0 : t₀ ∈ Ioo (0 : ℝ) 1
  · have hc : ContinuousAt (fun t => |stripTime t|) t₀ :=
      (contDiffOn_stripTime.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0)).abs
    have h1 : r < |stripTime t₀| := by
      by_contra! h1
      refine ht₀ ?_
      rw [← interior_Icc, mem_interior_iff_mem_nhds]
      filter_upwards [isOpen_Ioo.mem_nhds h0, hc.eventually_lt_const (h1.trans_lt hr)] with t ht ht'
      exact mem_Icc_of_abs_stripTime_le ht ht'.le
    exact (hc.eventually_const_lt h1).mono fun t ht _ => ht
  · have h1 : t₀ ∉ Icc (1 / 4 : ℝ) (3 / 4) := fun h => h0 ⟨by linarith [h.1], by linarith [h.2]⟩
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h1] with t ht ht'
    by_contra! h2
    exact ht (mem_Icc_of_abs_stripTime_le ht' (h2.trans hr.le))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {P Z : Type*}
  [TopologicalSpace P] [ChartedSpace (Fin d → ℂ) P] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ P]
  [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [Nonempty Z]
  {ι : Z → E} {C : Set Z} {j : Z → P} (hj : Manifold.IsChartExtension (Fin d → ℂ) j)
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z} {O O' U : Set (P × PlanePair)}
  {A A' : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (P × PlanePair)} {N : Bool → NeckData d Z}
  {a r : ℝ}

/-- The structure with necks is the old one where the strip is at a time that is not small. -/
theorem neckedStructure_of_lt_abs (hN : ∀ b, (N b).IsTamed ι C) (ha : 0 < a) (hr : 0 < r)
    (hr' : r < 1 / 16) {s : ℝ} {p : P × PlanePair}
    (h : bend p.2 ∈ Ioo (0 : ℝ) 1 → r < |stripTime (bend p.2)|) :
    neckedStructure hj J N a r A s p = A s p := by
  refine neckedStructure_eq hj ha (fun b => ?_) (neckedFamily_of_le hN hr fun b ht =>
    (h ht).le.trans ?_)
  · by_contra h0
    have h1 : |(bigonCoordinate p.2.2).im| ≤ r := abs_im_le_of_neckPush_ne_zero hr fun h' =>
      h0 (bigonFunction_eq_zero (.inr (.inr h')))
    have h2 := abs_tanh_lt_half (h1.trans (by linarith))
    obtain ⟨h3, h4⟩ := abs_lt.1 h2
    rw [bend_eq_of_bigonFunction_ne_zero h0, stripTime_smoothTransition h2] at h
    exact h1.not_gt (h ⟨Real.smoothTransition.pos_of_pos (by linarith),
      Real.smoothTransition.lt_one_of_lt_one (by linarith)⟩)
  · simpa using abs_im_le_edgeCoordinate b (s + stripTime (bend p.2) * Complex.I)

/-- **Structures near one with necks** that differ from it away from the necks only belong to
structures near the one without necks, and depend continuously on them. -/
theorem exists_shearedOff_without_necks (hA : IsSuspension (fun t => hj.extendPath (J t)) O A)
    (hN : ∀ b, (N b).IsTamed ι C) (ha : 0 < a) (hr : 0 < r) (hr' : r < 1 / 16) (hUO : U ⊆ O)
    (hU : ∀ p ∈ U, bend p.2 ∉ Icc (1 / 4 : ℝ) (3 / 4)) (hA' : A' = neckedStructure hj J N a r A) :
    ∃ T : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (P × PlanePair) →
        EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (P × PlanePair),
      T A' = A ∧ (∀ B s p, A' s p = A s p → T B s p = B s p) ∧
      ContinuousWithinAt T (shearedOff (fun ζ => hj.extendPath (neckedFamily J N a r (bend ζ)))
        O' U A') A' ∧
      ∀ B ∈ shearedOff (fun ζ => hj.extendPath (neckedFamily J N a r (bend ζ))) O' U A',
        T B ∈ shearedOff (fun ζ => hj.extendPath (J (bend ζ))) O U A := by
  let T (B : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (P × PlanePair)) :
      EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (P × PlanePair) := fun s p =>
    (flatPath A s p + (flatPath B s p - flatPath A' s p) :
      (Fin (d + (1 + 1)) → ℂ) →L[ℝ] (Fin (d + (1 + 1)) → ℂ))
  have h1 (B : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (P × PlanePair)) (s : ℝ)
      (p : P × PlanePair) (h : A' s p = A s p) : T B s p = B s p := by
    change flatPath A s p + (flatPath B s p - flatPath A' s p) = flatPath B s p
    rw [show flatPath A' s p = flatPath A s p from h, add_sub_cancel]
  have h2 (B : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (P × PlanePair)) (s : ℝ)
      (p : P × PlanePair) (h : flatPath B s p = flatPath A' s p) : T B s p = A s p := by
    change flatPath A s p + (flatPath B s p - flatPath A' s p) = flatPath A s p
    rw [h, sub_self, add_zero]
  have hTA : T A' = A := funext fun s => funext fun p => h2 A' s p rfl
  have hb : Continuous fun p : P × PlanePair => bend p.2 :=
    contMDiff_bend.continuous.comp continuous_snd
  have hloc (p₀ : P × PlanePair) : (∀ᶠ p in 𝓝 p₀, p ∉ U) ∨ ∀ᶠ p in 𝓝 p₀, ∀ s, A' s p = A s p := by
    by_cases h : bend p₀.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4)
    · exact .inl <| ((hb.tendsto p₀).eventually (isOpen_Ioo.mem_nhds h)).mono fun p hp hpU =>
        hU p hpU (Ioo_subset_Icc_self hp)
    · exact .inr <| ((hb.tendsto p₀).eventually (eventually_lt_abs_stripTime hr' h)).mono
        fun p hp s => hA' ▸ neckedStructure_of_lt_abs hj hN ha hr hr' hp
  refine ⟨T, hTA, h1, PathSpace.continuousWithinAt_of_locally fun p₀ => ?_, fun B hB => ?_⟩
  · refine (hloc p₀).imp (fun h => h.mono fun p hp B hB s hs => ?_)
      fun h => h.mono fun p hp B _ s _ => h1 B s p (hp s)
    rw [hTA, h2 B s p (hB.2 s hs p hp)]
  · obtain ⟨h3, h4⟩ := isSheared_iff.1 hA
    obtain ⟨h5, h6⟩ := isSheared_iff.1 hB.1
    refine ⟨isSheared_iff.2 ⟨PathSpace.contDiffOn_coefficients_of_locally fun p₀ => ?_,
      fun s hs p => ?_⟩, fun s hs p hp => h2 B s p (hB.2 s hs p hp)⟩
    · rcases hloc p₀ with h | h
      · exact ⟨A, h3, h.mono fun p hp s hs => h2 B s p (hB.2 s hs p hp)⟩
      · exact ⟨B, h5, h.mono fun p hp s _ => h1 B s p (hp s)⟩
    · by_cases hp : p ∈ U
      · have h7 : A' s p = A s p :=
          hA' ▸ neckedStructure_of_notMem hj hN ha hr hr'.le (hU p hp)
        have h8 := hj.extendPath_congr (neckedFamily_of_notMem (J := J) (a := a) (s := s) hN hr
          hr'.le (hU p hp)) p.1
        rw [h1 B s p h7]
        obtain ⟨h9, ⟨b, hb⟩, -⟩ := h6 s hs p
        exact ⟨h9, ⟨b, hb.trans (congrArg (fun L : (Fin d → ℂ) →L[ℝ] Fin d → ℂ =>
          shearedMap L b) h8)⟩, fun h => absurd (hUO hp) h⟩
      · rw [h2 B s p (hB.2 s hs p hp)]
        exact h4 s hs p

/-- Off the squares about the two points the distance from them is not small. -/
theorem le_norm_edgeCoordinate_of_mem_outerPart {z : ℝ × ℝ} (hz : z ∈ outerPart r) (b : Bool) :
    r ≤ ‖edgeCoordinate b (z.1 + z.2 * Complex.I)‖ := by
  have h1 := not_or.1 hz
  have h2 {s t : ℝ} {w : ℂ} (hs : |s| = |w.re|) (ht : |t| = |w.im|) (h : r < max |s| |t|) :
      r ≤ ‖w‖ := by
    rw [hs, ht] at h
    exact h.le.trans (max_le (Complex.abs_re_le_norm w) (Complex.abs_im_le_norm w))
  simp only [Metric.mem_closedBall, not_le, Prod.dist_eq, Real.dist_eq] at h1
  cases b
  · exact h2 (by simp [edgeCoordinate]) (by simp [edgeCoordinate]) h1.1
  · exact h2 (by simp [edgeCoordinate, abs_sub_comm]) (by simp [edgeCoordinate]) h1.2

/-- Over the bigon off the half discs the structure with necks is the old one. -/
theorem neckedStructure_planeBigon (hN : ∀ b, (N b).IsTamed ι C) (ha : 0 < a) (hr : 0 < r)
    (hr' : r < 1 / 16) {z : ℝ × ℝ} (hz : z ∈ HeegaardFloer.strip) (hz' : z ∈ outerPart r)
    {p : P × PlanePair} (hp : p.2 = (rightCorner, stripForm planeBigon z)) :
    neckedStructure hj J N a r A z.1 p = A z.1 p := by
  have h1 := le_norm_edgeCoordinate_of_mem_outerPart hz'
  refine neckedStructure_eq hj ha (fun b => ?_) (neckedFamily_of_le hN hr fun b ht => ?_)
  · rw [hp, bigonFunction_planeBigon (fun β hβ => (abs_im_le_of_neckPush_ne_zero hr hβ).trans
      (by linarith)) hz]
    exact neckPush_of_ge hr (h1 b)
  · rw [hp] at ht ⊢
    rw [stripTime_bend hz ht]
    exact h1 b

/-- **Structures near one with necks.**  Off the half discs they are structures near the one without
necks, for the discs over the bigon. -/
theorem exists_structure_without_necks (hA : IsSuspension (fun t => hj.extendPath (J t)) O A)
    (hN : ∀ b, (N b).IsTamed ι C) (ha : 0 < a) (hr : 0 < r) (hr' : r < 1 / 16) (hUO : U ⊆ O)
    (hU : ∀ p ∈ U, bend p.2 ∉ Icc (1 / 4 : ℝ) (3 / 4)) (hA' : A' = neckedStructure hj J N a r A) :
    ∃ T : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (P × PlanePair) →
        EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (Z × PlanePair),
      T A' = restrictPath (Prod.map j id) A ∧
      ContinuousWithinAt T (shearedOff (fun ζ => hj.extendPath (neckedFamily J N a r (bend ζ)))
        O' U A') A' ∧
      ∀ B ∈ shearedOff (fun ζ => hj.extendPath (neckedFamily J N a r (bend ζ))) O' U A',
        T B ∈ shearedOff (fun ζ => J (bend ζ)) (Prod.map j id ⁻¹' O) (Prod.map j id ⁻¹' U)
          (restrictPath (Prod.map j id) A) ∧
        ∀ {L V : Set Z} {x y : P × PlanePair} {u : C(closedBall (0 : ℂ) 1, P × PlanePair)},
          IsStraightPair (d := d) L V → (∀ t, IsTamedPath L V (J t)) →
          IsDiscBetween (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) B x y u →
          IsOverBigon 0 u →
          (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ outerPart r, (stripForm u z).1 ∈ range j) →
          ∃ (v : ℝ × ℝ → Z × PlanePair) (x' y' : Z × PlanePair),
            IsStripSolution (movingSet (fun _ => id) V) (restingSet L) (fun z => T B z.1)
              (outerPart r) v ∧
            (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ outerPart r, Prod.map j id (v z) = stripForm u z) ∧
            x' ∈ restingSet L ∩ movingSet (fun _ => id) V ∧ Prod.map j id x' = x ∧
            y' ∈ restingSet L ∩ movingSet (fun _ => id) V ∧ Prod.map j id y' = y ∧
            (∀ W ∈ 𝓝 x', ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), v z ∈ W) ∧
            ∀ W ∈ 𝓝 y', ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, v z ∈ W := by
  have hj' := isChartExtension_prodMap (n := 1 + 1) (B := PlanePair) hj
  obtain ⟨T, hTA, hTB, hTc, hT⟩ :=
    exists_shearedOff_without_necks (O' := O') hj hA hN ha hr hr' hUO hU hA'
  refine ⟨fun B => restrictPath (Prod.map j id) (T B), congrArg _ hTA,
    hj'.continuous_restrictPath.continuousAt.comp_continuousWithinAt hTc, fun B hB =>
      ⟨⟨(hT B hB).1.restrict, fun s hs p hp => (hT B hB).2 s hs _ hp⟩, ?_⟩⟩
  intro L V x y u hLV hJ hu hθ huj
  have : Nonempty (Z × PlanePair) := ⟨(Classical.arbitrary Z, corners (true, true))⟩
  set Φ : Z × PlanePair → P × PlanePair := Prod.map j id with hΦ
  set e := hj'.isOpenEmbedding.toOpenPartialHomeomorph Φ with he
  have hinj : Injective Φ := hj'.isOpenEmbedding.injective
  have hL (p : Z × PlanePair) : Φ p ∈ restingSet (j '' L) ↔ p ∈ restingSet L :=
    and_congr_left' hj.isOpenEmbedding.injective.mem_set_image
  have hV (p : Z × PlanePair) :
      Φ p ∈ movingSet (fun _ => id) (j '' V) ↔ p ∈ movingSet (fun _ => id) V := by
    simp only [movingSet, image_id]
    exact and_congr_right' (and_congr_right' hj.isOpenEmbedding.injective.mem_set_image)
  have hlift {x : P × PlanePair} (hx : x ∈ restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V)) :
      ∃ x' ∈ restingSet L ∩ movingSet (fun _ => id) V, Φ x' = x := by
    obtain ⟨m, hm, hmx⟩ := hx.1.1
    have h1 : Φ (m, x.2) = x := Prod.ext hmx rfl
    exact ⟨_, ⟨(hL _).1 (h1.symm ▸ hx.1), (hV _).1 (h1.symm ▸ hx.2)⟩, h1⟩
  have hr0 {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ outerPart r) :
      stripForm u z ∈ range Φ := by
    obtain ⟨m, hm⟩ := huj z hz
    exact ⟨(m, (stripForm u z).2), Prod.ext hm rfl⟩
  have hv {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ outerPart r) :
      Φ (e.symm (stripForm u z)) = stripForm u z := e.right_inv (by simpa [he] using hr0 hz)
  obtain ⟨x', hx', hxx⟩ := hlift hu.left_mem
  obtain ⟨y', hy', hyy⟩ := hlift hu.right_mem
  have hsm {z : ℝ × ℝ} (hz : z ∈ outerPart r) (hz' : z.1 ∈ Ioo (0 : ℝ) 1) :
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) ∞ (fun z => e.symm (stripForm u z)) z :=
    ContMDiffAt.comp z ((hj'.contMDiffOn_symm ∞).contMDiffAt
      (hj'.isOpenEmbedding.isOpen_range.mem_nhds
        (hr0 ⟨⟨Ioo_subset_Icc_self hz', mem_univ _⟩, hz⟩)))
      ((StripDisc.contMDiffOn_stripForm hu.isHolomorphicDisk.1).contMDiffAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hz', trivial⟩))
  have hend {W : Set (Z × PlanePair)} {z : ℝ × ℝ} (hz : z.1 ∈ Icc (0 : ℝ) 1) (hz' : 1 ≤ |z.2|)
      (hW : stripForm u z ∈ Φ '' W) : e.symm (stripForm u z) ∈ W := by
    have h1 (c : ℝ) : z ∉ closedBall (c, 0) r := fun h => by
      have h2 := (le_max_right _ _).trans (Metric.mem_closedBall.1 h)
      simp only [Real.dist_eq, sub_zero] at h2
      linarith
    obtain ⟨w, hw, hwz⟩ := hW
    rwa [hinj ((hv ⟨⟨hz, mem_univ _⟩, not_or.2 ⟨h1 0, h1 1⟩⟩).trans hwz.symm)]
  refine ⟨fun z => e.symm (stripForm u z), x', y', ?_, fun z hz => hv hz, hx', hxx, hy', hyy,
    fun W hW => ?_, fun W hW => ?_⟩
  · refine (isStraightPair_planes hLV).isStripSolution_of_continuousOn
      ((hT B hB).1.restrict.isTamedPath_planes fun ζ => hJ _) (isOpen_outerPart r) ?_
      (fun z hz hz' => hsm hz hz') (fun z hz hz' => ?_) (fun t ht => ?_) fun t ht => ?_
    · exact e.continuousOn_symm.comp ((StripDisc.continuousOn_stripForm u).mono inter_subset_left)
        fun z hz => by simpa [he] using hr0 hz
    · have h1 : z ∈ Icc (0 : ℝ) 1 ×ˢ univ := ⟨Ioo_subset_Icc_self hz', mem_univ _⟩
      have h2 : Φ ∘ (fun z => e.symm (stripForm u z)) =ᶠ[𝓝 z] stripForm u := by
        filter_upwards [((isOpen_Ioo.prod isOpen_univ).inter (isOpen_outerPart r)).mem_nhds
          ⟨⟨hz', mem_univ _⟩, hz⟩] with z' h3
        exact hv ⟨⟨Ioo_subset_Icc_self h3.1.1, mem_univ _⟩, h3.2⟩
      have h3 := h2.mfderiv_eq.symm.trans ((hj'.hasMFDerivAt
        (I := 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ)) (e.symm (stripForm u z))).comp z
          ((hsm hz hz').mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
      have h4 : flatPath (T B) z.1 (Φ (e.symm (stripForm u z))) = flatPath B z.1 (stripForm u z) :=
        (congrArg (flatPath (T B) z.1) (hv ⟨h1, hz⟩)).trans (hTB B z.1 _ (hA' ▸
          neckedStructure_planeBigon hj hN ha hr hr' h1 hz (by simpa using hθ z h1)))
      exact (congrArg₂ (fun (D : ℝ × ℝ →L[ℝ] Fin (d + (1 + 1)) → ℂ)
        (L : (Fin (d + (1 + 1)) → ℂ) →L[ℝ] Fin (d + (1 + 1)) → ℂ) => D (1, 0) + L (D (0, 1)))
          h3.symm h4).trans (StripDisc.mfderiv_stripForm_equation hB.1.isAlmostComplexPath.1
            hu.isHolomorphicDisk hz')
    · rw [← hV, hv ⟨⟨by simp, mem_univ _⟩, ht⟩]
      exact StripDisc.stripForm_mem_of_zero hu.isWhitneyDisk t
    · rw [← hL, hv ⟨⟨by simp, mem_univ _⟩, ht⟩]
      exact StripDisc.stripForm_mem_of_one hu.isWhitneyDisk t
  · obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_bot hu.isWhitneyDisk
      (hxx ▸ hj'.isOpenEmbedding.isOpenMap.image_mem_nhds hW)
    refine ⟨max R 1, fun z hz => hend hz.1 (le_abs.2 (.inr (le_neg.2 ?_))) ?_⟩
    · exact hz.2.trans (neg_le_neg (le_max_right R 1))
    · simpa using hR (x := (z.1, -z.2)) ⟨hz.1, (le_max_left R 1).trans (le_neg.1 hz.2)⟩
  · obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_top hu.isWhitneyDisk
      (hyy ▸ hj'.isOpenEmbedding.isOpenMap.image_mem_nhds hW)
    exact ⟨max R 1, fun z hz => hend hz.1 (le_abs.2 (.inl ((le_max_right R 1).trans hz.2)))
      (hR ⟨hz.1, (le_max_left R 1).trans hz.2⟩)⟩

end SeidelSmith
