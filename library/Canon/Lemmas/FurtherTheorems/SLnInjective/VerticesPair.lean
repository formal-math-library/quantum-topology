/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.FurtherTheorems.SLnInjective.VerticesBall
import Canon.Lemmas.FurtherTheorems.SLnInjective.VerticesMove
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.SLnCut.VertexPicture
import Canon.Lemmas.Skein.SLnCut.WallRelations

/-!
# A sink next to a source in a straight box

In a long box of a chart a sink next to a source in the middle is a sum of braids, which may lie
anywhere in the box.

## Main result

* `FurtherTheorems.SLnInjective.mk_eq_sum_of_straight`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Skein FramedWeb WebPicture Real

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {n : ℕ}


/-- The points of a curve where it is a straight strand. -/
theorem upRay_of_eventuallyEq {γ : ℝ → Space} {t a : ℝ} (h : γ =ᶠ[𝓝 t] fun t => !₂[t, a, 0]) :
    upRay (γ t) (deriv γ t) = upRay !₂[t, a, 0] !₂[1, 0, 0] := by
  rw [h.deriv_eq, (hasDerivAt_graph (hasDerivAt_const t a)).deriv, h.eq_of_nhds]

/-- Far from the vertices a sink next to a source consists of straight strands. -/
theorem mem_sinkSource_iff {x : TangentPair (𝓡 3) Space} (hx : 3 < |x.1 0|) :
    x ∈ sinkSource n ↔ ∃ i : Fin n, x ∈ upRay !₂[x.1 0, strandPos n i, 0] !₂[1, 0, 0] := by
  have hf : Differentiable ℝ fan := contDiff_fan.differentiable (by simp)
  have hy1 : ∀ (i : Fin n) t, DifferentiableAt ℝ (fun t => strandPos n i * fan (-1 / 2 - t)) t :=
    fun i t => (hf.comp (differentiable_id.const_sub _)).const_mul _ t
  have hy2 : ∀ (i : Fin n) t, DifferentiableAt ℝ (fun t => strandPos n i * fan (t - 1 / 2)) t :=
    fun i t => (hf.comp (differentiable_id.sub_const _)).const_mul _ t
  have h1 : ∀ (i : Fin n) {t : ℝ}, t < -3 → (fun t => strandPos n i * fan (-1 / 2 - t)) =ᶠ[𝓝 t]
      fun _ => strandPos n i := fun i t ht => by
    filter_upwards [Iio_mem_nhds ht] with u hu
    rw [fan_of_one_le (by linarith [mem_Iio.1 hu]), mul_one]
  have h2 : ∀ (i : Fin n) {t : ℝ}, 3 < t → (fun t => strandPos n i * fan (t - 1 / 2)) =ᶠ[𝓝 t]
      fun _ => strandPos n i := fun i t ht => by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [fan_of_one_le (by linarith [mem_Ioi.1 hu]), mul_one]
  rw [sinkSource]
  simp only [framedPoints_graph (uniqueDiffOn_Iic _) fun t _ => hy1 _ t,
    framedPoints_graph (uniqueDiffOn_Ici _) fun t _ => hy2 _ t, mem_union, mem_iUnion]
  constructor
  · rintro (⟨i, t, h⟩ | ⟨i, t, h⟩)
    all_goals
      have h0 : x.1 0 = t := by rw [fst_of_mem_upRay h]; simp
      rw [h0] at hx ⊢
      refine ⟨i, ?_⟩
    · have h3 := h1 i (t := t) (by
        rcases lt_abs.1 hx with h | h
        · linarith [mem_Iic.1 t.2]
        · linarith)
      have h4 := h3.eq_of_nhds
      rwa [h3.deriv_eq, deriv_const, h4] at h
    · have h3 := h2 i (t := t) (by
        rcases lt_abs.1 hx with h | h
        · linarith
        · linarith [mem_Ici.1 t.2])
      have h4 := h3.eq_of_nhds
      rwa [h3.deriv_eq, deriv_const, h4] at h
  · rintro ⟨i, h⟩
    rcases lt_abs.1 hx with h' | h'
    · refine .inr ⟨i, ⟨x.1 0, mem_Ici.2 (by linarith)⟩, ?_⟩
      have h3 := h2 i h'
      have h4 := h3.eq_of_nhds
      show x ∈ upRay !₂[x.1 0, strandPos n i * fan (x.1 0 - 1 / 2), 0]
        !₂[1, deriv (fun t => strandPos n i * fan (t - 1 / 2)) (x.1 0), 0]
      rwa [h3.deriv_eq, deriv_const, h4]
    · refine .inl ⟨i, ⟨x.1 0, mem_Iic.2 (by linarith)⟩, ?_⟩
      have h3 := h1 i (t := x.1 0) (by linarith)
      have h4 := h3.eq_of_nhds
      show x ∈ upRay !₂[x.1 0, strandPos n i * fan (-1 / 2 - x.1 0), 0]
        !₂[1, deriv (fun t => strandPos n i * fan (-1 / 2 - t)) (x.1 0), 0]
      rwa [h3.deriv_eq, deriv_const, h4]

/-- Far from its crossings a braid consists of straight strands. -/
theorem mem_braid_iff {σ : Equiv.Perm (Fin n)} {x : TangentPair (𝓡 3) Space} (hx : 3 < |x.1 0|) :
    x ∈ braid σ ↔ ∃ i : Fin n, x ∈ upRay !₂[x.1 0, strandPos n i, 0] !₂[1, 0, 0] := by
  set γ : Fin n → ℝ → Space := fun i t => !₂[t, strandPos n i +
    (strandPos n (σ i) - strandPos n i) * smoothTransition ((t + 1) / 2),
    ((i : ℝ) + 1) / n * hill t] with hγ
  have hd : ∀ i t, DifferentiableAt ℝ (γ i) t := fun i t => by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => smoothTransition ((t + 1) / 2) :=
      smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)
    exact (EuclideanSurface.hasDerivAt_vec3 (hasDerivAt_id t)
      ((((h1.differentiable (by simp)).const_mul _).const_add _) t).hasDerivAt
      (((contDiff_hill.differentiable (by simp)).const_mul _) t).hasDerivAt).differentiableAt
  have h1 : ∀ i {t : ℝ}, t < -3 → γ i =ᶠ[𝓝 t] fun t => !₂[t, strandPos n i, 0] := fun i t ht => by
    filter_upwards [Iio_mem_nhds ht] with u hu
    have h := mem_Iio.1 hu
    simp only [hγ]
    rw [smoothTransition.zero_of_nonpos (by linarith), hill_of_one_le
      (le_abs.2 (.inr (by linarith))), mul_zero, mul_zero, add_zero]
  have h2 : ∀ i {t : ℝ}, 3 < t → γ i =ᶠ[𝓝 t] fun t => !₂[t, strandPos n (σ i), 0] := by
    intro i t ht
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have h := mem_Ioi.1 hu
    simp only [hγ]
    rw [smoothTransition.one_of_one_le (by linarith), hill_of_one_le
      (le_abs.2 (.inl (by linarith))), mul_zero, mul_one, add_sub_cancel]
  have hb : x ∈ braid σ ↔ ∃ i, x ∈ upRay (γ i (x.1 0)) (deriv (γ i) (x.1 0)) := by
    have hs : ∀ i, strand (strandPos n i) (strandPos n (σ i)) (((i : ℝ) + 1) / n) =
        ⋃ t : (univ : Set ℝ), upRay (γ i t) (deriv (γ i) t) := fun i =>
      framedPoints_spaceCurve uniqueDiffOn_univ fun t _ => hd i t
    simp only [braid, hs, mem_iUnion]
    refine exists_congr fun i => ⟨?_, fun h => ⟨⟨_, mem_univ _⟩, h⟩⟩
    rintro ⟨t, h⟩
    have h0 : x.1 0 = t := by rw [fst_of_mem_upRay h]; simp [hγ]
    rwa [h0]
  rw [hb]
  rcases lt_abs.1 hx with h | h
  · simp only [upRay_of_eventuallyEq (h2 _ h)]
    exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by rwa [σ.apply_symm_apply]⟩⟩
  · simp only [upRay_of_eventuallyEq (h1 _ (show x.1 0 < -3 by linarith))]


/-- The pictures of the relation of a sink next to a source stay near the first axis. -/
theorem abs_le_one_of_mem_sinkSource {x : TangentPair (𝓡 3) Space} (hx : x ∈ sinkSource n) :
    |x.1 1| ≤ 1 ∧ |x.1 2| ≤ 1 := by
  rcases hx with hx | hx
  all_goals
    obtain ⟨i, t, ht, a, b, c, -, -, rfl⟩ := mem_iUnion.1 hx
    refine ⟨SLnCut.abs_strandPos_mul_fan_le_one i ?_, ?_⟩
  · linarith [mem_Iic.1 ht]
  · simp [spaceCurve]
  · linarith [mem_Ici.1 ht]
  · simp [spaceCurve]

/-- The braids stay near the first axis. -/
theorem abs_le_one_of_mem_braid {σ : Equiv.Perm (Fin n)} {x : TangentPair (𝓡 3) Space}
    (hx : x ∈ braid σ) : |x.1 1| ≤ 1 ∧ |x.1 2| ≤ 1 := by
  obtain ⟨i, t, -, a, b, c, -, -, rfl⟩ := mem_iUnion.1 hx
  have hs := smoothTransition.nonneg ((t + 1) / 2)
  have hs' := smoothTransition.le_one ((t + 1) / 2)
  have h1 := abs_lt.1 (abs_strandPos_lt_one i)
  have h2 := abs_lt.1 (abs_strandPos_lt_one (σ i))
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩
  · show -1 ≤ strandPos n i + (strandPos n (σ i) - strandPos n i) * smoothTransition ((t + 1) / 2)
    nlinarith
  · show strandPos n i + (strandPos n (σ i) - strandPos n i) * smoothTransition ((t + 1) / 2) ≤ 1
    nlinarith
  · show -1 ≤ ((i : ℝ) + 1) / n * hill t
    have : 0 ≤ ((i : ℝ) + 1) / n * hill t := mul_nonneg (by positivity) (hill_nonneg t)
    linarith
  · show ((i : ℝ) + 1) / n * hill t ≤ 1
    have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
    have hi : ((i : ℝ) + 1) / n ≤ 1 := (div_le_one hn).2 (by exact_mod_cast i.2)
    exact mul_le_one₀ hi (hill_nonneg t) (hill_le_one t)

/-- The oriented framed points of the graph of a function, which is run through in the direction of
the first coordinate for `δ = 1` and backwards for `δ = -1`. -/
def graphRays (y : ℝ → ℝ) (s : Set ℝ) (δ : ℝ) : Set (TangentPair (𝓡 3) Space) :=
  ⋃ t : s, upRay !₂[t, y t, 0] (δ • !₂[1, deriv y t, 0])

/-- The profile of an edge is differentiable. -/
theorem differentiable_mul_fan (b : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) :
    Differentiable ℝ fun t => b * fan (u t) :=
  ((contDiff_fan.differentiable (by simp)).comp hu).const_mul b

/-- A sink next to a source consists of graphs. -/
theorem sinkSource_eq (n : ℕ) : sinkSource n =
    (⋃ i : Fin n, graphRays (fun t => strandPos n i * fan (-1 / 2 - t)) (Iic (-1 / 2)) 1) ∪
      ⋃ i : Fin n, graphRays (fun t => strandPos n i * fan (t - 1 / 2)) (Ici (1 / 2)) 1 := by
  have key : ∀ {y : ℝ → ℝ} {s : Set ℝ}, UniqueDiffOn ℝ s → Differentiable ℝ y →
      framedPoints (spaceCurve fun t => !₂[t, y t, 0]) s = graphRays y s 1 := fun hs hy => by
    simp only [graphRays, one_smul]
    exact framedPoints_graph hs fun t _ => hy t
  exact congrArg₂ _ (iUnion_congr fun i => key (uniqueDiffOn_Iic _)
    (differentiable_mul_fan _ (differentiable_id.const_sub _))) (iUnion_congr fun i =>
      key (uniqueDiffOn_Ici _) (differentiable_mul_fan _ (differentiable_id.sub_const _)))

/-- **Images of graphs.**  A map which keeps the upward direction moves the rays of the graph of a
function to those of another one if it moves the graph. -/
theorem tangentPairMap_image_graphRays {F : Space → Space} (hF : Differentiable ℝ F) {r : ℝ}
    (hr : 0 < r) (hup : ∀ p, fderiv ℝ F p upVector = r • upVector) {y z k : ℝ → ℝ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hy : Differentiable ℝ y) (hz : Differentiable ℝ z)
    (hk : Differentiable ℝ k) {ε : ℝ} (hε : ε * ε = 1) (hkε : ∀ t ∈ s, 0 < ε * deriv k t)
    (h : ∀ t ∈ s, F !₂[t, y t, 0] = !₂[k t, z (k t), 0]) (δ : ℝ) :
    tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) F '' graphRays y s δ = graphRays z (k '' s) (δ * ε) := by
  have key : ∀ t ∈ s, tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) F ''
      upRay !₂[t, y t, 0] (δ • !₂[1, deriv y t, 0]) =
        upRay !₂[k t, z (k t), 0] ((δ * ε) • !₂[1, deriv z (k t), 0]) := fun t ht => by
    have h1 : HasDerivWithinAt (fun t => F !₂[t, y t, 0])
        (fderiv ℝ F !₂[t, y t, 0] !₂[1, deriv y t, 0]) s t :=
      ((hF _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_graph (hy t).hasDerivAt)).hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun t => (!₂[k t, z (k t), 0] : Space))
        (deriv k t • !₂[1, deriv z (k t), 0]) s t :=
      ((hasDerivAt_graph (hz (k t)).hasDerivAt).scomp t (hk t).hasDerivAt).hasDerivWithinAt
    have h3 := (hs t ht).eq_deriv _ (h1.congr (fun u hu => (h u hu).symm) (h t ht).symm) h2
    rw [tangentPairMap_image_upRay hr (c := 0) (by rw [hup, zero_smul, add_zero]), map_smul, h3,
      h t ht, ← upRay_smul _ ((δ * ε) • _) (hkε t ht), smul_smul, smul_smul]
    congr 2
    linear_combination (-(δ * deriv k t)) * hε
  rw [graphRays, image_iUnion]
  ext x
  simp only [graphRays, mem_iUnion]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨⟨k t, t, t.2, rfl⟩, key t t.2 ▸ ht⟩
  · rintro ⟨⟨_, t, ht, rfl⟩, hx⟩
    exact ⟨⟨t, ht⟩, (key t ht).symm ▸ hx⟩

/-- A change of the first coordinate moves the graph of a function to the graph of another one. -/
theorem tangentPairMap_stretch_graphRays {g y z : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ t, 0 < deriv g t) {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hy : Differentiable ℝ y)
    (hz : Differentiable ℝ z) (h : ∀ t ∈ s, z (g t) = y t) (δ : ℝ) :
    tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (stretch g) '' graphRays y s δ =
      graphRays z (g '' s) δ := by
  have := tangentPairMap_image_graphRays ((contDiff_stretch hg).differentiable (by simp)) one_pos
    (fun p => by
      rw [fderiv_stretch hg]
      ext i
      fin_cases i <;> simp) hs hy hz (hg.differentiable (by simp)) (ε := 1) (mul_one 1)
    (fun t _ => by rw [one_mul]; exact hg' t) (fun t ht => by simp [stretch, h t ht]) δ
  rwa [mul_one] at this

/-- A function which translates the part of the first coordinate where the edges are not parallel
translates the picture of a sink next to a source. -/
theorem tangentPairMap_stretch_sinkSource {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ t, 0 < deriv g t) {a b τ : ℝ} (ha : ∀ t ≤ a, g t = t) (hb : ∀ t, b ≤ t → g t = t)
    (h : ∀ t ∈ Icc (-2 : ℝ) 2, g t = t + τ) :
    tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (stretch g) '' sinkSource n =
      tangentPairMap (J' := 𝓡 3) (stretch fun t => t + τ) '' sinkSource n := by
  have hm : StrictMono g := strictMono_of_deriv_pos hg'
  have hsurj : Surjective g := hg.continuous.surjective
    (tendsto_id.congr' (by filter_upwards [eventually_ge_atTop b] with t ht using (hb t ht).symm))
    (tendsto_id.congr' (by filter_upwards [eventually_le_atBot a] with t ht using (ha t ht).symm))
  have hτ : ContDiff ℝ ∞ fun t : ℝ => t + τ := contDiff_id.add contDiff_const
  have hτ' : ∀ t : ℝ, 0 < deriv (fun t : ℝ => t + τ) t := fun t => by simp
  have h1 : g '' Iic (-1 / 2) = (fun t : ℝ => t + τ) '' Iic (-1 / 2) := by
    have := (hm.orderIsoOfSurjective g hsurj).image_Iic (-1 / 2)
    rwa [StrictMono.coe_orderIsoOfSurjective, h _ ⟨by norm_num, by norm_num⟩,
      ← image_add_const_Iic] at this
  have h2 : g '' Ici (1 / 2) = (fun t : ℝ => t + τ) '' Ici (1 / 2) := by
    have := (hm.orderIsoOfSurjective g hsurj).image_Ici (1 / 2)
    rwa [StrictMono.coe_orderIsoOfSurjective, h _ ⟨by norm_num, by norm_num⟩,
      ← image_add_const_Ici] at this
  simp only [sinkSource_eq, image_union, image_iUnion]
  refine congrArg₂ _ (iUnion_congr fun i => ?_) (iUnion_congr fun i => ?_)
  · have hy : Differentiable ℝ fun t => strandPos n i * fan (-1 / 2 - t) :=
      differentiable_mul_fan _ (differentiable_id.const_sub _)
    have hz : Differentiable ℝ fun t => strandPos n i * fan (-1 / 2 - (t - τ)) :=
      differentiable_mul_fan _ ((differentiable_id.sub_const τ).const_sub _)
    rw [tangentPairMap_stretch_graphRays hτ hτ' (uniqueDiffOn_Iic _) hy hz (by simp),
      tangentPairMap_stretch_graphRays hg hg' (uniqueDiffOn_Iic _) hy hz (fun t ht => ?_), h1]
    rcases le_total (-2) t with h3 | h3
    · simp [h t ⟨h3, le_trans ht (by norm_num)⟩]
    · have h4 := hm.monotone h3
      rw [h (-2) (by norm_num)] at h4
      rw [fan_of_one_le (by linarith), fan_of_one_le (by linarith)]
  · have hy : Differentiable ℝ fun t => strandPos n i * fan (t - 1 / 2) :=
      differentiable_mul_fan _ (differentiable_id.sub_const _)
    have hz : Differentiable ℝ fun t => strandPos n i * fan (t - τ - 1 / 2) :=
      differentiable_mul_fan _ ((differentiable_id.sub_const τ).sub_const _)
    rw [tangentPairMap_stretch_graphRays hτ hτ' (uniqueDiffOn_Ici _) hy hz (by simp),
      tangentPairMap_stretch_graphRays hg hg' (uniqueDiffOn_Ici _) hy hz (fun t ht => ?_), h2]
    rcases le_total t 2 with h3 | h3
    · simp [h t ⟨le_trans (by norm_num) (mem_Ici.1 ht), h3⟩]
    · have h4 := hm.monotone h3
      rw [h 2 (by norm_num)] at h4
      rw [fan_of_one_le (by linarith), fan_of_one_le (by linarith)]

/-- The translations in the first direction of the rays that are parallel to it. -/
theorem mem_image_translation_iff {A : Set (TangentPair (𝓡 3) Space)}
    (hA : ∀ x : TangentPair (𝓡 3) Space, 3 < |x.1 0| →
      (x ∈ A ↔ ∃ i : Fin n, x ∈ upRay !₂[x.1 0, strandPos n i, 0] !₂[1, 0, 0]))
    {τ : ℝ} {x : TangentPair (𝓡 3) Space} (hx : 3 < |x.1 0 - τ|) :
    x ∈ tangentPairMap (J' := 𝓡 3) (stretch fun t => t + τ) '' A ↔
      ∃ i : Fin n, x ∈ upRay !₂[x.1 0, strandPos n i, 0] !₂[1, 0, 0] := by
  have hτ : ContDiff ℝ ∞ fun t : ℝ => t + τ := contDiff_id.add contDiff_const
  have key : ∀ (t a : ℝ), tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (stretch fun t => t + τ) ''
      upRay !₂[t, a, 0] !₂[1, 0, 0] = upRay !₂[t + τ, a, 0] !₂[1, 0, 0] := fun t a => by
    rw [tangentPairMap_image_upRay (b := 1) (c := 0) one_pos (by
      rw [fderiv_stretch hτ]
      ext i
      fin_cases i <;> simp), fderiv_stretch hτ]
    congr 1
    ext i
    fin_cases i <;> simp
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h0 : (tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (stretch fun t => t + τ) y).1 0 = y.1 0 + τ :=
      rfl
    rw [h0, add_sub_cancel_right] at hx
    obtain ⟨i, hi⟩ := (hA y hx).1 hy
    exact ⟨i, by rw [h0, ← key]; exact mem_image_of_mem _ hi⟩
  · rintro ⟨i, hi⟩
    rw [← sub_add_cancel (x.1 0) τ, ← key] at hi
    obtain ⟨y, hy, rfl⟩ := hi
    have h0 : y.1 0 =
        (tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (stretch fun t => t + τ) y).1 0 - τ := by
      rw [fst_of_mem_upRay hy]
      rfl
    exact ⟨y, (hA y (by rwa [h0])).2 ⟨i, by rwa [h0]⟩, rfl⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {φ : Space → S × ℝ}
  {Q : Set Space} {R : Type*} [CommRing R] {v : Rˣ}

/-- The relation of a sink next to a source as an equation. -/
theorem mk_sinkSource {W₀ : FramedWeb (𝓡∂ 2) S n} {W : Equiv.Perm (Fin n) → FramedWeb (𝓡∂ 2) S n}
    (h : IsBallMove o (fun i : Option (Equiv.Perm (Fin n)) => i.elim W₀ W)
      (fun i => i.elim (sinkSource n) braid) fun i => i.elim sinkSourceVertices fun _ => ∅) :
    StatedSLnSkein.mk o R v W₀ = ∑ σ : Equiv.Perm (Fin n),
      ((-(((v ^ 2) ^ n : Rˣ) : R)) ^ n.choose 2 *
        (-(((v ^ 2) ^ (1 - (n : ℤ)) : Rˣ) : R)) ^ Garside.Perm.invCount σ) •
          StatedSLnSkein.mk o R v (W σ) := by
  classical
  have h0 := StatedSLnSkein.linearCombination_mk_eq_zero (o := o) (v := v)
    (c := Finsupp.single W₀ 1 - ∑ σ : Equiv.Perm (Fin n), Finsupp.single (W σ)
      ((-(((v ^ 2) ^ n : Rˣ) : R)) ^ n.choose 2 *
        (-(((v ^ 2) ^ (1 - (n : ℤ)) : Rˣ) : R)) ^ Garside.Perm.invCount σ))
    (.inl (.inr ⟨W₀, W, h, rfl⟩))
  rw [← Finsupp.linearCombination_apply] at h0
  simp only [map_sub, map_sum, Finsupp.linearCombination_single, one_smul] at h0
  exact sub_eq_zero.1 h0

/-- **A sink next to a source in a straight box** is a sum of braids, which may lie anywhere in the
box. -/
theorem mk_eq_sum_of_straight [T2Space S] (hφ : IsOrientedChart o φ Q) {τ : ℝ} (hτ : |τ| ≤ 4)
    (hQ : column (-8) 8 0 (7 / 2) (7 / 2) ⊆ Q) {W : FramedWeb (𝓡∂ 2) S n}
    {V : Equiv.Perm (Fin n) → FramedWeb (𝓡∂ 2) S n}
    (hW : W.HasPicture φ (column (-8) 8 0 (7 / 2) (7 / 2)) (sinkSource n) sinkSourceVertices
      fun _ => ∅)
    (hV : ∀ σ, (V σ).HasPicture φ (column (-8) 8 0 (7 / 2) (7 / 2))
      (tangentPairMap (J' := 𝓡 3) (stretch fun t => t + τ) '' braid σ) ∅ fun _ => ∅)
    (hWV : ∀ σ, AgreeOutside (φ '' column (-8) 8 0 (7 / 2) (7 / 2)) W (V σ)) :
    StatedSLnSkein.mk o R v W = ∑ σ : Equiv.Perm (Fin n),
      ((-(((v ^ 2) ^ n : Rˣ) : R)) ^ n.choose 2 *
        (-(((v ^ 2) ^ (1 - (n : ℤ)) : Rˣ) : R)) ^ Garside.Perm.invCount σ) •
          StatedSLnSkein.mk o R v (V σ) := by
  obtain ⟨hτ1, hτ2⟩ := abs_le.1 hτ
  set B := column (-8) 8 0 (7 / 2) (7 / 2) with hB
  -- the vertices move to the place of the braids
  obtain ⟨g, hg, hg', hga, hgb, hgτ⟩ := exists_translation (a := -7) (b := 7) (t₀ := -2) (t₁ := 2)
    (τ := τ) (by norm_num) (by linarith) (by norm_num) (by linarith) (by norm_num)
  obtain ⟨W', hWW', hWo, hWp⟩ := exists_isotopic_slid hφ (lo := -7) (hi := 7) (R' := 2) (H' := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hQ W (fun p hp hpW => by
      obtain ⟨x, hx, rfl⟩ := exists_mem_of_mem_carrier (hφ.injOn.mono hQ) hW hp hpW
      have := abs_le_one_of_mem_sinkSource hx
      rw [sub_zero]
      constructor <;> linarith [this.1, this.2]) hg hg' hga hgb
  set α : Space → Space := stretch fun t => t + τ with hα
  have hαc : ContDiff ℝ ∞ α := contDiff_stretch (contDiff_id.add contDiff_const)
  have hαe : ∀ q, α q = !₂[τ, 0, 0] + q := fun q => by
    ext i
    fin_cases i <;> simp [hα, stretch, add_comm]
  have hαi : Injective α := fun p q h => by
    rw [hαe, hαe] at h
    exact add_left_cancel h
  have hαB : α '' standardBall ⊆ B := by
    rintro _ ⟨q, hq, rfl⟩
    have h0 := abs_le.1 (hq 0)
    have h1 := hq 1
    have h2 := hq 2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show -8 < q 0 + τ
      linarith
    · show q 0 + τ < 8
      linarith
    · show |q 1 - 0| < 7 / 2
      rw [sub_zero]
      linarith
    · show |q 2| < 7 / 2
      linarith
  have hvert : ∀ q ∈ sinkSourceVertices, stretch g q = α q ∧ q ∈ standardBall := by
    have hq : ∀ t ∈ Icc (-2 : ℝ) 2, stretch g !₂[t, 0, 0] = α !₂[t, 0, 0] ∧
        (!₂[t, 0, 0] : Space) ∈ standardBall := fun t ht => by
      refine ⟨by simp [hα, stretch, hgτ t ht], fun k => ?_⟩
      fin_cases k
      · exact abs_le.2 ⟨show -3 ≤ t by linarith [ht.1], show t ≤ 3 by linarith [ht.2]⟩
      · show |(0 : ℝ)| ≤ 3
        norm_num
      · show |(0 : ℝ)| ≤ 3
        norm_num
    rintro q (rfl | rfl)
    · exact hq _ ⟨by norm_num, by norm_num⟩
    · exact hq _ ⟨by norm_num, by norm_num⟩
  have hW' : W'.HasPicture φ B (tangentPairMap (J' := 𝓡 3) α '' sinkSource n)
      (α '' sinkSourceVertices) fun _ => ∅ := by
    have h := hWp _ _ hW
    rwa [tangentPairMap_stretch_sinkSource hg hg' hga hgb hgτ,
      image_congr fun q hq => (hvert q hq).1] at h
  -- outside the ball the pictures are straight strands
  have hout : ∀ σ, AgreeOutside (φ '' (α '' standardBall)) W' (V σ) := fun σ => by
    refine agreeOutside_of_hasPicture hW' (hV σ) ⟨hWo.1.symm.trans (hWV σ).1,
      hWo.2.1.symm.trans (hWV σ).2.1, fun k => (hWo.2.2 k).symm.trans ((hWV σ).2.2 k)⟩
      (fun x _ hx => ?_) fun p _ hp => ⟨fun ⟨q, hq, h⟩ => (hp ⟨q, (hvert q hq).2, h⟩).elim,
        fun h => h.elim⟩
    by_cases h : 3 < |x.1 0 - τ|
    · rw [mem_image_translation_iff (fun x => mem_sinkSource_iff) h,
        mem_image_translation_iff (fun x => mem_braid_iff) h]
    · have hne : ∀ y : TangentPair (𝓡 3) Space, |y.1 1| ≤ 1 ∧ |y.1 2| ≤ 1 →
          tangentPairMap (J' := 𝓡 3) α y ≠ x := by
        rintro y h1 rfl
        refine hx ⟨y.1, fun k => ?_, rfl⟩
        fin_cases k
        · have h2 : (tangentPairMap (J' := 𝓡 3) α y).1 0 - τ = y.1 0 := add_sub_cancel_right _ _
          rw [h2] at h
          exact not_lt.1 h
        · exact h1.1.trans (by norm_num)
        · exact h1.2.trans (by norm_num)
      exact ⟨fun ⟨y, hy, hyx⟩ => (hne y (abs_le_one_of_mem_sinkSource hy) hyx).elim,
        fun ⟨y, hy, hyx⟩ => (hne y (abs_le_one_of_mem_braid hy) hyx).elim⟩
  obtain ⟨ψ, hψ, hψB, hψp⟩ := hφ.exists_ball hαc (by
    rw [show α = fun q => !₂[τ, 0, 0] + q from funext hαe]
    exact Manifold.Orientation.euclidean_preserves_add_left _) hαi (hαB.trans hQ)
  rw [StatedSLnSkein.mk_eq_of_isotopic hWW']
  refine mk_sinkSource ⟨ψ, hψ, ?_, ?_⟩
  · rintro (_ | σ)
    · exact hψp _ _ _ (hW'.mono (hφ.injOn.mono hQ) hαB)
    · refine hψp (V σ) (braid σ) ∅ ?_
      rw [image_empty]
      exact (hV σ).mono (hφ.injOn.mono hQ) hαB
  · have h3 : ∀ i : Option (Equiv.Perm (Fin n)),
        AgreeOutside (ψ '' standardBall) W' (i.elim W' V) := by
      rw [hψB]
      rintro (_ | σ)
      · exact ⟨rfl, rfl, fun _ => rfl⟩
      · exact hout σ
    exact fun i j => ⟨(h3 i).1.symm.trans (h3 j).1, (h3 i).2.1.symm.trans (h3 j).2.1,
      fun k => ((h3 i).2.2 k).symm.trans ((h3 j).2.2 k)⟩

end FurtherTheorems.SLnInjective
