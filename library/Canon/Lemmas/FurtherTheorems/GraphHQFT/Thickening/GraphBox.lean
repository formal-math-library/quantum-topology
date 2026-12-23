/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.Reparam

/-!
# Thin boxes along a graph

The columns of an embedded box are made thinner, and moved upwards such that the middle levels are
parallel to the graph of a function.

## Main definitions

* `FurtherTheorems.GraphHQFT.graphBox`: the thin box, in the coordinates of the given one.

## Main results

* `FurtherTheorems.GraphHQFT.isThick_graphBox`: it is an embedded box.
* `FurtherTheorems.GraphHQFT.exists_pinch`: a change of the unit interval that shrinks its middle part.
* `FurtherTheorems.GraphHQFT.mem_iff_of_inter_subset`: closed sets that divide a convex open set in
  space at half the height.
-/

open Set Filter Topology RibbonGraphB FurtherTheory.GraphHQFT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

/-- The box whose columns are those over `f` with the height `ε`, moved upwards by `g` where `β` is
`1` and not at all where it is `0`. -/
def graphBox (β f : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (f p.1, p.2.1 + β p.2.1 * g (p.1, p.2.2), ε * p.2.2)

variable {β f : ℝ → ℝ} {g : ℝ × ℝ → ℝ} {ε B : ℝ} {N : Set (ℝ × ℝ)}

theorem det_fderiv_graphBox {p : ℝ × ℝ × ℝ} (hβ : DifferentiableAt ℝ β p.2.1)
    (hf : DifferentiableAt ℝ f p.1) (hg : DifferentiableAt ℝ g (p.1, p.2.2)) :
    (fderiv ℝ (graphBox β f g ε) p).det =
      deriv f p.1 * (1 + deriv β p.2.1 * g (p.1, p.2.2)) * ε := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => f p.1) _ p :=
    hf.hasDerivAt.hasFDerivAt.comp p hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p := hasFDerivAt_fst.comp p hasFDerivAt_snd
  have h3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p := hasFDerivAt_snd.comp p hasFDerivAt_snd
  have h4 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => β p.2.1) _ p := hβ.hasDerivAt.hasFDerivAt.comp p h2
  have h5 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => g (p.1, p.2.2)) _ p :=
    hg.hasFDerivAt.comp p (hasFDerivAt_fst.prodMk h3)
  have H : HasFDerivAt (graphBox β f g ε) _ p :=
    h1.prodMk ((h2.add (h4.mul h5)).prodMk (h3.const_mul ε))
  rw [H.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix
    (Module.Basis.ofEquivFun spaceCoord), Matrix.det_fin_three]
  have h0 : ∀ q, fderiv ℝ g q (0, 0) = 0 := fun q => map_zero _
  simp [LinearMap.toMatrix_apply, spaceCoord, h0, -mul_eq_mul_right_iff]
  ring

theorem contDiffOn_graphBox (hβ : ContDiff ℝ ∞ β) (hf : ContDiff ℝ ∞ f) (hg : ContDiffOn ℝ ∞ g N) :
    ContDiffOn ℝ ∞ (graphBox β f g ε) {p | (p.1, p.2.2) ∈ N} :=
  (hf.comp contDiff_fst).contDiffOn.prodMk (ContDiffOn.prodMk (ContDiffOn.add (by fun_prop)
    ((hβ.comp (contDiff_fst.comp contDiff_snd)).contDiffOn.mul (hg.comp
      (f := fun p : ℝ × ℝ × ℝ => ((p.1, p.2.2) : ℝ × ℝ)) (by fun_prop) fun p hp => hp)))
    (by fun_prop))

/-- **Thin boxes along a graph.**  An embedded box stays one if its columns are moved a little
upwards. -/
theorem isThick_graphBox {W : HQFT.Cobordism.{0} 2} {c : ℝ × ℝ × ℝ → W.W} (hc : IsThick W ∅ c)
    (hβ : ContDiff ℝ ∞ β) (hβB : ∀ t, |deriv β t| ≤ B) (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ s, 0 < deriv f s) (hε : 0 < ε) (hN : IsOpen N) (hbN : Icc 0 1 ×ˢ Icc (-1) 1 ⊆ N)
    (hg : ContDiffOn ℝ ∞ g N) (hgB : ∀ q ∈ N, B * |g q| < 1)
    (hbox : MapsTo (graphBox β f g ε) box box) : IsThick W ∅ (c ∘ graphBox β f g ε) := by
  obtain ⟨U, hU, hbU, H⟩ := exists_isThick_comp hc
  have hβd : ∀ t, HasDerivAt β (deriv β t) t := fun t =>
    ((hβ.differentiable (by simp)) t).hasDerivAt
  have hpos : ∀ t, ∀ q ∈ N, 0 < 1 + deriv β t * g q := fun t q hq => by
    have h1 : |deriv β t * g q| < 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hβB t) (abs_nonneg _)).trans_lt (hgB q hq)
    linarith [(abs_lt.1 h1).1]
  refine H (hN.preimage (f := fun p : ℝ × ℝ × ℝ => ((p.1, p.2.2) : ℝ × ℝ)) (by fun_prop))
    (fun p hp => hbN ⟨hp.1, hp.2.2⟩) (contDiffOn_graphBox hβ hf hg) ?_ (fun p hp => ?_)
    (hbox.mono_right hbU) fun p _ => by simp [within]
  · rintro ⟨s, t, z⟩ hp ⟨s', t', z'⟩ - h
    simp only [graphBox, Prod.mk.injEq, mul_eq_mul_left_iff, hε.ne', or_false] at h
    obtain ⟨h1, h2, rfl⟩ := h
    obtain rfl := (strictMono_of_deriv_pos hfd).injective h1
    have h3 : ∀ t, HasDerivAt (fun t => t + β t * g (s, z)) (1 + deriv β t * g (s, z)) t :=
      fun t => (hasDerivAt_id t).add ((hβd t).mul_const _)
    have h3 := strictMono_of_deriv_pos fun t => (h3 t).deriv ▸ hpos t _ hp
    rw [h3.injective h2]
  · rw [det_fderiv_graphBox (hβd _).differentiableAt ((hf.differentiable (by simp)) _)
      ((hg.contDiffAt (hN.mem_nhds hp)).differentiableAt (by simp))]
    exact mul_pos (mul_pos (hfd _) (hpos _ _ hp)) hε

/-- The levels in the middle, which are moved. -/
theorem exists_middle : ∃ (β : ℝ → ℝ) (B : ℝ), ContDiff ℝ ∞ β ∧
    (∀ t, |t - 1 / 2| ≤ 1 / 5 → β t = 1) ∧ (∀ t, 2 / 5 ≤ |t - 1 / 2| → β t = 0) ∧
      (∀ t, β t ∈ Icc (0 : ℝ) 1) ∧ ∀ t, |deriv β t| ≤ B := by
  let β : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 5, 2 / 5, by norm_num, by norm_num⟩
  have hβ : ContDiff ℝ ∞ β := β.contDiff
  obtain ⟨B, hB⟩ := (hβ.continuous_deriv (by simp)).bounded_above_of_compact_support
    β.hasCompactSupport.deriv
  exact ⟨β, B, hβ, fun t ht => β.one_of_mem_closedBall (by
    rwa [Metric.mem_closedBall, Real.dist_eq]), fun t ht => β.zero_of_le_dist (by
    rwa [Real.dist_eq]), fun t => ⟨β.nonneg, β.le_one⟩, hB⟩

/-- An increasing function that maps the unit interval onto itself and shrinks its middle part. -/
theorem exists_pinch (hε : ε ∈ Ioo (0 : ℝ) 1) : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧
    (∀ s, 0 < deriv σ s) ∧ σ 0 = 0 ∧ σ 1 = 1 ∧
      ∀ s ∈ Icc (1 / 5 : ℝ) (4 / 5), σ s = 1 / 2 + ε * (s - 1 / 2) := by
  let κ : ℝ → ℝ := fun s =>
    (Real.smoothTransition (5 * s - 4) - Real.smoothTransition (1 - 5 * s)) / 2
  have hκ : ContDiff ℝ ∞ κ := ((Real.smoothTransition.contDiff.comp (by fun_prop)).sub
    (Real.smoothTransition.contDiff.comp (by fun_prop))).div_const 2
  have hκm : Monotone κ := fun s t h => by
    have h1 := Real.smoothTransition.monotone (show 5 * s - 4 ≤ 5 * t - 4 by linarith)
    have h2 := Real.smoothTransition.monotone (show 1 - 5 * t ≤ 1 - 5 * s by linarith)
    simp only [κ]
    linarith
  refine ⟨fun s => 1 / 2 + ε * (s - 1 / 2) + (1 - ε) * κ s, by fun_prop, fun s => ?_, ?_, ?_,
    fun s hs => ?_⟩
  · have h1 : HasDerivAt (fun s => 1 / 2 + ε * (s - 1 / 2) + (1 - ε) * κ s)
        (ε * 1 + (1 - ε) * deriv κ s) s :=
      ((((hasDerivAt_id s).sub_const (1 / 2)).const_mul ε).const_add (1 / 2)).add
        (((hκ.differentiable (by simp)) s).hasDerivAt.const_mul (1 - ε))
    rw [h1.deriv]
    have h2 := mul_nonneg (sub_nonneg.2 hε.2.le) (hκm.deriv_nonneg (x := s))
    linarith [hε.1]
  · norm_num [κ, Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.one]
    ring
  · norm_num [κ, Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.one]
    ring
  · have h1 : κ s = 0 := by
      simp only [κ]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith [hs.2]),
        Real.smoothTransition.zero_of_nonpos (by linarith [hs.1]), sub_zero, zero_div]
    simp only [h1, mul_zero, add_zero]

/-- A convex open set in space that is divided into two closed parts at half the height. -/
theorem mem_iff_of_inter_subset {Y : Type*} [TopologicalSpace Y] {D : ℝ × ℝ × ℝ → Y}
    {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) (hconv : Convex ℝ O) (hD : ContinuousOn D O) {A B : Set Y}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (h : ∀ p ∈ O, D p ∈ A ∩ B → p.2.1 = 1 / 2) (h₀ : ∃ p ∈ O, p.2.1 < 1 / 2 ∧ D p ∈ A)
    (h₁ : ∃ p ∈ O, 1 / 2 < p.2.1 ∧ D p ∈ B) :
    ∀ p ∈ O, (D p ∈ A ↔ p.2.1 ≤ 1 / 2) ∧ (D p ∈ B ↔ 1 / 2 ≤ p.2.1) := by
  have key : ∀ {X : Set (ℝ × ℝ × ℝ)} {A B : Set Y}, Convex ℝ X → X ⊆ O → IsClosed A → IsClosed B →
      A ∪ B = univ → (∀ p ∈ X, D p ∉ A ∩ B) → (∃ p ∈ X, D p ∈ A) → ∀ p ∈ X, D p ∉ B := by
    intro X A B hX hXb hA hB hAB hn ⟨p₀, hp₀, hpA⟩ p hp
    have h1 : Disjoint Bᶜ Aᶜ := disjoint_compl_left_iff_subset.2 fun y hy =>
      (hAB.symm ▸ mem_univ y : y ∈ A ∪ B).resolve_left hy
    have h2 : D '' X ⊆ Bᶜ ∪ Aᶜ := by
      rintro _ ⟨q, hq, rfl⟩
      by_contra h
      exact hn q hq ⟨not_not.1 fun h' => h (.inr h'), not_not.1 fun h' => h (.inl h')⟩
    have h3 : (D '' X ∩ Bᶜ).Nonempty := ⟨D p₀, ⟨p₀, hp₀, rfl⟩, fun h => hn p₀ hp₀ ⟨hpA, h⟩⟩
    exact (hX.isPreconnected.image D (hD.mono hXb)).subset_left_of_subset_union hB.isOpen_compl
      hA.isOpen_compl h1 h2 h3 (mem_image_of_mem D hp)
  have hlow := key (X := O ∩ {p | p.2.1 < 1 / 2}) (A := A) (B := B) (hconv.inter
    (convex_halfSpace_lt (f := fun p : ℝ × ℝ × ℝ => p.2.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _))
    inter_subset_left hA hB hAB (fun p hp h' => (ne_of_lt hp.2) (h p hp.1 h'))
    (h₀.imp fun p hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  have hup := key (X := O ∩ {p | 1 / 2 < p.2.1}) (A := B) (B := A) (hconv.inter
    (convex_halfSpace_gt (f := fun p : ℝ × ℝ × ℝ => p.2.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _))
    inter_subset_left hB hA (union_comm A B ▸ hAB) (fun p hp h' => (ne_of_gt hp.2)
      (h p hp.1 h'.symm)) (h₁.imp fun p hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  have hor : ∀ p, D p ∈ A ∨ D p ∈ B := fun p => (hAB.symm ▸ mem_univ (D p) : D p ∈ A ∪ B)
  -- the level between the halves is in both parts
  have hmid : ∀ {X : Set (ℝ × ℝ × ℝ)} {A : Set Y} {l : Filter ℝ} [l.NeBot], IsClosed A → X ⊆ O →
      (∀ p ∈ X, D p ∈ A) → l ≤ 𝓝 (1 / 2) → ∀ p ∈ O, p.2.1 = 1 / 2 →
        (∀ᶠ t in l, (p.1, t, p.2.2) ∈ X) → D p ∈ A := by
    intro X A l _ hA hXb hX hl p hp ht hlX
    refine hA.closure_subset (closure_mono (image_subset_iff.2 hX)
      (((hD p hp).mono hXb).mem_closure_image (mem_closure_of_tendsto ?_ hlX)))
    have h1 : Tendsto (fun t : ℝ => ((p.1, t, p.2.2) : ℝ × ℝ × ℝ)) (𝓝 p.2.1) (𝓝 p) :=
      (show Continuous fun t : ℝ => ((p.1, t, p.2.2) : ℝ × ℝ × ℝ) by fun_prop).tendsto' _ _ rfl
    exact h1.mono_left (ht ▸ hl)
  have hv : ∀ p ∈ O, p.2.1 = 1 / 2 → ∀ᶠ t in 𝓝 (1 / 2 : ℝ), (p.1, t, p.2.2) ∈ O := fun p hp ht =>
    (show Continuous fun t : ℝ => ((p.1, t, p.2.2) : ℝ × ℝ × ℝ) by fun_prop).continuousAt.eventually
      (hO.mem_nhds (by rwa [← ht]))
  intro p hp
  rcases lt_trichotomy p.2.1 (1 / 2) with ht | ht | ht
  · have h1 := hlow p ⟨hp, ht⟩
    exact ⟨iff_of_true ((hor p).resolve_right h1) ht.le, iff_of_false h1 (not_le.2 ht)⟩
  · refine ⟨iff_of_true (hmid (l := 𝓝[<] (1 / 2)) hA inter_subset_left
      (fun q hq => (hor q).resolve_right (hlow q hq)) nhdsWithin_le_nhds p hp ht ?_) ht.le,
      iff_of_true (hmid (l := 𝓝[>] (1 / 2)) hB inter_subset_left
      (fun q hq => (hor q).resolve_left (hup q hq)) nhdsWithin_le_nhds p hp ht ?_) ht.ge⟩
    · filter_upwards [nhdsWithin_le_nhds (hv p hp ht), self_mem_nhdsWithin] with t h1 h2 using
        ⟨h1, h2⟩
    · filter_upwards [nhdsWithin_le_nhds (hv p hp ht), self_mem_nhdsWithin] with t h1 h2 using
        ⟨h1, h2⟩
  · have h1 := hup p ⟨hp, ht⟩
    exact ⟨iff_of_false h1 (not_le.2 ht), iff_of_true ((hor p).resolve_left h1) ht.le⟩

end FurtherTheorems.GraphHQFT

end
