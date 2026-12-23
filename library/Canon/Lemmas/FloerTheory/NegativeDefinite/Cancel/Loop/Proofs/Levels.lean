/-
The orbits of a band and its two ends.
-/
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Band
import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.Avoidance
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LowPart.Cancel

/-!
# The orbits of a band and its ends

An orbit of a gradient-like field through the band of a Morse function either reaches the upper
level or tends to a zero in the band, and likewise backwards.  Where a level is parametrised by
`j : L → D` the map `(s, y) ↦ φ s (j y)` is an open embedding with smooth inverse, so being
joined to the level by an orbit is open and the point met on it depends smoothly on the orbit.

## Main results

* `FloerTheory.NegativeDefinite.injective_orbitMap`: no orbit meets a level twice.
* `FloerTheory.NegativeDefinite.tendsto_atTop_of_not_reach`: the orbits that do not come up.
* `FloerTheory.NegativeDefinite.contMDiffAt_levelPoint`: the point met on a level.
-/

noncomputable section

open Set Function Filter Canon
open scoped Manifold ContDiff Topology

namespace FloerTheory.NegativeDefinite

variable {D L : Type*} [TopologicalSpace D] [TopologicalSpace L]

/-- The points of the orbits through a parametrised level, with their times. -/
def orbitMap (φ : ℝ → D → D) (j : L → D) (q : ℝ × L) : D := φ q.1 (j q.2)

/-- The point of a parametrised level on the orbit of a point. -/
def levelPoint [Nonempty L] (φ : ℝ → D → D) (j : L → D) (x : D) : L :=
  (invFun (orbitMap φ j) x).2

variable [ChartedSpace (EuclideanSpace ℝ (Fin 4)) D] [IsManifold (𝓡 4) ∞ D] [T2Space D]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  {f : D → ℝ} {X : D → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → D → D} {O : Set D} {b c : ℝ}
  {j : L → D}

section Reach

variable (hφ : IsFlowOf φ X)
include hφ

omit [T2Space D] [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] in
/-- The set of points on the orbits through a level is invariant. -/
theorem flow_mem_range_orbitMap {x : D} (hx : x ∈ range (orbitMap φ j)) (t : ℝ) :
    φ t x ∈ range (orbitMap φ j) := by
  obtain ⟨q, rfl⟩ := hx
  exact ⟨(t + q.1, q.2), hφ.map_add t q.1 _⟩

omit [T2Space D] [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] in
/-- The points of the level are on its orbits. -/
theorem mem_range_orbitMap (y : L) : j y ∈ range (orbitMap φ j) :=
  ⟨(0, y), hφ.map_zero _⟩

variable (hf : IsMorseFunction (𝓡 4) f) (hX : IsGradientLike f X)
  (hband : HandleCalculus.IsHeightBand 4 f O b c) {l : ℝ} (hl : l = b ∨ l = c)
  (hrange : range j = {x ∈ closure O | f x = l})
include hf hX hband hl hrange

omit hφ [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [T2Space D]
  [IsManifold (𝓡 4) ∞ D] hX hf in
/-- The ends are regular. -/
theorem not_isCriticalPoint_level (y : L) : ¬IsCriticalPoint (𝓡 4) f (j y) := fun hc => by
  have hy : j y ∈ {x ∈ closure O | f x = l} := hrange ▸ mem_range_self y
  have hv := hband.mem_Ioo _ (hband.mem_of_isCriticalPoint hy.1 hc)
  rw [hy.2] at hv
  rcases hl with rfl | rfl
  · exact lt_irrefl _ hv.1
  · exact lt_irrefl _ hv.2

omit [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] in
/-- No orbit meets a level twice. -/
theorem injective_orbitMap (hj : Injective j) : Injective (orbitMap φ j) := by
  rintro ⟨s, y⟩ ⟨s', y'⟩ (h : φ s (j y) = φ s' (j y'))
  have hy : j y = φ (-s + s') (j y') := by rw [hφ.map_add, ← h, hφ.neg_apply]
  have hval : ∀ z : L, f (j z) = l := fun z =>
    (hrange ▸ mem_range_self z : j z ∈ {x ∈ closure O | f x = l}).2
  have hmono := hX.strictMono_height hφ hf.1
    (not_isCriticalPoint_level hband hl hrange y')
  have hs : -s + s' = 0 := hmono.injective <| by
    show f (φ (-s + s') (j y')) = f (φ 0 (j y'))
    rw [hφ.map_zero, ← hy, hval, hval]
  rw [hs, hφ.map_zero] at hy
  exact Prod.ext (by linarith) (hj hy)

variable [Nonempty L]

omit [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] in
/-- The point met on the level is the one on the orbit. -/
theorem levelPoint_flow (hj : Injective j) (s : ℝ) (y : L) :
    levelPoint φ j (φ s (j y)) = y :=
  congrArg Prod.snd
    (leftInverse_invFun (injective_orbitMap hφ hf hX hband hl hrange hj) (s, y))

/-- The point met on a level depends smoothly on the point. -/
theorem contMDiffAt_levelPoint (hj : Injective j)
    (hloc : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitMap φ j)) {x : D}
    (hx : x ∈ range (orbitMap φ j)) : ContMDiffAt (𝓡 4) (𝓡 3) ∞ (levelPoint φ j) x := by
  obtain ⟨q, rfl⟩ := hx
  have hq := hloc q
  refine (contMDiffAt_snd.comp _ hq.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hq.localInverse.open_source.mem_nhds hq.localInverse_mem_source] with z hz
  show (invFun (orbitMap φ j) z).2 = (hq.localInverse z).2
  conv_lhs => rw [← hq.localInverse_right_inv hz]
  rw [leftInverse_invFun (injective_orbitMap hφ hf hX hband hl hrange hj)]

end Reach

section Ends

variable (hφ : IsFlowOf φ X) (hf : IsMorseFunction (𝓡 4) f) (hX : IsGradientLike f X)
  (hband : HandleCalculus.IsHeightBand 4 f O b c)
  (hrange : range j = {x ∈ closure O | f x = c})
include hφ hf hX hband hrange

/-- Just below the upper level the orbits of its points are in the band. -/
theorem eventually_mem_band (hloc : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitMap φ j))
    (y : L) : ∀ᶠ s in 𝓝[<] (0 : ℝ), φ s (j y) ∈ O := by
  have hy : ∀ z : L, j z ∈ {x ∈ closure O | f x = c} := fun z => hrange ▸ mem_range_self z
  have : LocallyConnectedSpace L :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) L
  have hE : Continuous (orbitMap φ j) := hloc.contMDiff.continuous
  have h0 : orbitMap φ j (0, y) = j y := hφ.map_zero _
  have hopen : IsOpen ((f ∘ orbitMap φ j) ⁻¹' Ioi b) :=
    isOpen_Ioi.preimage (hf.1.continuous.comp hE)
  have hmem : (0, y) ∈ (f ∘ orbitMap φ j) ⁻¹' Ioi b := by
    simp only [mem_preimage, comp_apply, h0, (hy y).2, mem_Ioi, hband.lt]
  obtain ⟨A, B, hA, h0A, hB, hyB, hAB⟩ := mem_nhds_prod_iff'.1 (hopen.mem_nhds hmem)
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 (hA.mem_nhds h0A)
  set U := connectedComponentIn B y
  have hUB : U ⊆ B := connectedComponentIn_subset B y
  have hyU : y ∈ U := mem_connectedComponentIn hyB
  have hlow : ∀ {s : ℝ} {z : L}, |s| < ε → z ∈ U → b < f (φ s (j z)) := fun hs hz =>
    hAB (mk_mem_prod (hεA (by simpa [Real.dist_eq] using hs)) (hUB hz))
  have hbelow : ∀ {s : ℝ} {z : L}, f (φ s (j z)) < c ↔ s < 0 := fun {s z} => by
    have h := (hX.strictMono_height hφ hf.1 (not_isCriticalPoint_level hband (.inr rfl) hrange z)
      ).lt_iff_lt (a := s) (b := 0)
    rwa [hφ.map_zero, (hy z).2] at h
  obtain ⟨o, ⟨q, hq, rfl⟩, ho⟩ := mem_closure_iff.1 (hy y).1
    (orbitMap φ j '' (Metric.ball 0 ε ×ˢ U))
    (hloc.isOpenMap _ (Metric.isOpen_ball.prod hB.connectedComponentIn))
    ⟨(0, y), ⟨Metric.mem_ball_self hε, hyU⟩, h0⟩
  have hq1 : |q.1| < ε := by simpa [Real.dist_eq] using hq.1
  have hsub : orbitMap φ j '' (Ioo (-ε) 0 ×ˢ U) ⊆ O := by
    refine hband.subset_of_isPreconnected
      ((isPreconnected_Ioo.prod isPreconnected_connectedComponentIn).image _ hE.continuousOn) ?_
      ⟨_, ⟨q, ⟨⟨(abs_lt.1 hq1).1, hbelow.1 (hband.mem_Ioo _ ho).2⟩, hq.2⟩, rfl⟩, ho⟩
    rintro _ ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩
    exact ⟨hlow (abs_lt.2 ⟨hs.1, hs.2.trans hε⟩) hz, hbelow.2 hs.2⟩
  filter_upwards [Ioo_mem_nhdsLT (show -ε < 0 by linarith)] with s hs
  exact hsub ⟨(s, y), ⟨hs, hyU⟩, rfl⟩

variable [CompactSpace D]

omit [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] in
/-- An orbit in the band which does not come up to the upper level tends to a zero in the band. -/
theorem tendsto_atTop_of_not_reach {x : D} (hx : x ∈ O) (hno : x ∉ range (orbitMap φ j)) :
    ∃ z ∈ O, IsCriticalPoint (𝓡 4) f z ∧ Tendsto (fun t => φ t x) atTop (𝓝 z) := by
  obtain ⟨hb, hc⟩ := hband.mem_Ioo x hx
  have hcont : Continuous fun t => φ t x :=
    hφ.continuous.comp (continuous_id.prodMk continuous_const)
  have hmono := hX.monotone_height hφ hf.1 x
  have hlo : ∀ t, 0 ≤ t → b < f (φ t x) := fun t ht => by
    have h := hmono ht
    simp only [hφ.map_zero] at h
    linarith
  have hin : ∀ T, 0 ≤ T → (∀ t ∈ Icc 0 T, f (φ t x) < c) → φ T x ∈ O := fun T hT hlt =>
    hband.subset_of_isPreconnected (isPreconnected_Icc.image _ hcont.continuousOn)
      (by rintro _ ⟨t, ht, rfl⟩; exact ⟨hlo t ht.1, hlt t ht⟩)
      ⟨x, ⟨0, left_mem_Icc.2 hT, hφ.map_zero x⟩, hx⟩ ⟨T, right_mem_Icc.2 hT, rfl⟩
  by_cases hup : ∃ t, 0 ≤ t ∧ c ≤ f (φ t x)
  · obtain ⟨T, hT, hTc⟩ := hup
    refine absurd ?_ hno
    obtain ⟨s, hs, hsc⟩ := intermediate_value_Icc hT (hf.1.continuous.comp hcont).continuousOn
      (show c ∈ Icc (f (φ 0 x)) (f (φ T x)) from ⟨by rw [hφ.map_zero]; exact hc.le, hTc⟩)
    have hsc : f (φ s x) = c := hsc
    have hs0 : 0 < s := hs.1.lt_of_ne fun e => by
      rw [← e, hφ.map_zero] at hsc; exact hc.ne hsc
    have hxc : ¬IsCriticalPoint (𝓡 4) f x := fun hxc => by
      rw [hX.flow_eq_self hφ hxc] at hsc; exact hc.ne hsc
    have hcl : φ s x ∈ closure O := mem_closure_of_tendsto
      ((hcont.tendsto s).mono_left nhdsWithin_le_nhds)
      (by
        filter_upwards [Ioo_mem_nhdsLT hs0] with t ht
        exact hin t ht.1.le fun u hu =>
          hsc ▸ hX.strictMono_height hφ hf.1 hxc (hu.2.trans_lt ht.2))
    obtain ⟨y, hy⟩ : φ s x ∈ range j := hrange ▸ ⟨hcl, hsc⟩
    exact ⟨(-s, y), by rw [orbitMap, hy, hφ.neg_apply]⟩
  push Not at hup
  obtain ⟨z, hz, hlim⟩ := hX.exists_tendsto_atTop hφ hf x
  exact ⟨z, hband.mem_of_isCriticalPoint (mem_closure_of_tendsto hlim <|
    (eventually_ge_atTop 0).mono fun t ht => hin t ht fun u hu => hup u hu.1) hz, hz, hlim⟩

end Ends

section Lower

variable [CompactSpace D] (hφ : IsFlowOf φ X) (hf : IsMorseFunction (𝓡 4) f)
  (hX : IsGradientLike f X) (hband : HandleCalculus.IsHeightBand 4 f O b c)
  (hrange : range j = {x ∈ closure O | f x = b})
include hφ hf hX hband hrange

omit [CompactSpace D] in
/-- Just above the lower level the orbits of its points are in the band. -/
theorem eventually_mem_band_low
    (hloc : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitMap φ j))
    (y : L) : ∀ᶠ s in 𝓝[>] (0 : ℝ), φ s (j y) ∈ O := by
  have hloc' : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞
      (orbitMap (fun t => φ (-t)) j) := fun q =>
    ((((ContinuousLinearEquiv.neg ℝ).toDiffeomorph : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞).prodCongr
      (Diffeomorph.refl (𝓡 3) L ∞)).isLocalDiffeomorph q).comp _ _ (hloc _)
  have h := eventually_mem_band (φ := fun t => φ (-t)) hφ.reverse hf.neg hX.neg hband.neg
    (by simpa only [neg_inj] using hrange) hloc' y
  have ht : Tendsto (fun s : ℝ => -s) (𝓝[>] (0 : ℝ)) (𝓝[<] 0) := by
    simpa using tendsto_neg_nhdsGT (a := (0 : ℝ))
  simpa using ht.eventually h

omit [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] in
/-- An orbit in the band which does not come down to the lower level tends backwards to a zero in
the band. -/
theorem tendsto_atBot_of_not_reach {x : D} (hx : x ∈ O) (hno : x ∉ range (orbitMap φ j)) :
    ∃ z ∈ O, IsCriticalPoint (𝓡 4) f z ∧ Tendsto (fun t => φ t x) atBot (𝓝 z) := by
  obtain ⟨z, hz, hzc, hlim⟩ := tendsto_atTop_of_not_reach (φ := fun t => φ (-t)) (j := j)
    hφ.reverse hf.neg hX.neg hband.neg (by simpa only [neg_inj] using hrange) hx
    (by rintro ⟨⟨s, y⟩, rfl⟩; exact hno ⟨(-s, y), rfl⟩)
  exact ⟨z, hz, isCriticalPoint_neg_iff.1 hzc, by
    simpa [comp_def] using hlim.comp tendsto_neg_atBot_atTop⟩

end Lower

end FloerTheory.NegativeDefinite
