/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.GermMove
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionRays
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Webs slid along the first coordinate of a chart

In a box of a chart of the thickened surface a web that stays away from the sides of the box may be
moved along the first coordinate, by any increasing function which is the identity near the ends.

## Main definitions and results

* `FurtherTheorems.SLnInjective.stretch`: a change of the first coordinate.
* `FurtherTheorems.SLnInjective.column`: the boxes.
* `FurtherTheorems.SLnInjective.exists_isotopic_slid`: the moved web.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Skein FramedWeb Real

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- There is a smooth increasing function which translates the interval `[t₀, t₁]` by `τ` and is the
identity outside `(a, b)`. -/
theorem exists_translation {a b t₀ t₁ τ : ℝ} (h₀ : a < t₀) (h₀' : a < t₀ + τ) (h₁ : t₁ < b)
    (h₁' : t₁ + τ < b) (h : t₀ ≤ t₁) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧
      (∀ t ≤ a, g t = t) ∧ (∀ t, b ≤ t → g t = t) ∧ ∀ t ∈ Icc t₀ t₁, g t = t + τ := by
  have hd : ∀ t : ℝ, 0 < deriv (fun t : ℝ => t) t := fun t => by simp
  obtain ⟨f, hf, hf', hfl, hfr⟩ := RibbonGraphB.exists_smooth_increasing_glue
    (f := fun t => t) (g := fun t => t + τ) contDiff_id (contDiff_id.add contDiff_const) hd
    (fun t => by simp) h₀ h₀'
  obtain ⟨g, hg, hg', hgl, hgr⟩ := RibbonGraphB.exists_smooth_increasing_glue
    (f := f) (g := fun t => t) hf contDiff_id hf' hd h₁ (by rwa [hfr t₁ h])
  exact ⟨g, hg, hg', fun t ht => by rw [hgl t (by linarith), hfl t ht], hgr,
    fun t ht => by rw [hgl t ht.2, hfr t ht.1]⟩

/-- A change of the first coordinate. -/
def stretch (g : ℝ → ℝ) (q : Space) : Space :=
  !₂[g (q 0), q 1, q 2]

/-- A smooth change of the first coordinate is smooth. -/
theorem contDiff_stretch {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (stretch g) := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : Space => q i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  exacts [hg.comp (hp 0), hp 1, hp 2]

/-- The differential of a change of the first coordinate. -/
theorem fderiv_stretch {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (q v : Space) :
    fderiv ℝ (stretch g) q v = !₂[deriv g (q 0) * v 0, v 1, v 2] := by
  have hl : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have hc : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => q i + t * v i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (q i)
  have h1 : HasDerivAt (fun t : ℝ => stretch g (q + t • v)) (fderiv ℝ (stretch g) q v) 0 := by
    have hd : HasFDerivAt (stretch g) (fderiv ℝ (stretch g) q) (q + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact ((contDiff_stretch hg).differentiable (by simp) q).hasFDerivAt
    exact hd.comp_hasDerivAt 0 hl
  refine h1.unique (EuclideanSurface.hasDerivAt_vec3 ?_ (hc 1) (hc 2))
  have h0 : HasDerivAt g (deriv g (q 0)) (q 0 + 0 * v 0) := by
    rw [zero_mul, add_zero]
    exact (hg.differentiable (by simp) (q 0)).hasDerivAt
  exact h0.comp 0 (hc 0)

/-- The differential of an increasing change of the first coordinate is bijective. -/
theorem bijective_fderiv_stretch {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {q : Space}
    (h : 0 < deriv g (q 0)) : Bijective (fderiv ℝ (stretch g) q) := by
  have hi : Injective (fderiv ℝ (stretch g) q) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [fderiv_stretch hg] at hv
    have e : ∀ i : Fin 3, (!₂[deriv g (q 0) * v 0, v 1, v 2] : Space) i = 0 := fun i => by
      rw [hv]
      rfl
    ext i
    fin_cases i
    exacts [(mul_eq_zero.1 (e 0)).resolve_left h.ne', e 1, e 2]
  exact ⟨hi, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (stretch g) q : Space →ₗ[ℝ] Space))).1 hi⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ}

/-- The open box over the interval `(a, b)` with the half-widths `R` and `H` around the line
`x₁ = c`, `x₂ = 0`. -/
def column (a b c R H : ℝ) : Set Space :=
  {q | q 0 ∈ Ioo a b ∧ |q 1 - c| < R ∧ |q 2| < H}

/-- The box is open and bounded. -/
theorem isOpen_isBounded_column (a b c R H : ℝ) :
    IsOpen (column a b c R H) ∧ Bornology.IsBounded (column a b c R H) := by
  have hp : ∀ i : Fin 3, Continuous fun q : Space => q i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous
  refine ⟨(isOpen_Ioo.preimage (hp 0)).inter
    ((isOpen_lt (((hp 1).sub continuous_const).abs) continuous_const).inter
      (isOpen_lt (hp 2).abs continuous_const)), isBounded_iff_forall_norm_le.2
      ⟨√((|a| + |b|) ^ 2 + (|c| + R) ^ 2 + H ^ 2), fun q hq => ?_⟩⟩
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [norm_eq_abs]
  have h0 : |q 0| ≤ |a| + |b| := abs_le.2 ⟨by linarith [hq.1.1, neg_abs_le a, abs_nonneg b],
    by linarith [hq.1.2, le_abs_self b, abs_nonneg a]⟩
  have h1 : |q 1| ≤ |c| + R := by
    have := abs_add_le (q 1 - c) c
    rw [sub_add_cancel] at this
    linarith [hq.2.1]
  have h2 := hq.2.2.le
  gcongr

/-- The closure of a box lies in every larger one. -/
theorem closure_column_subset {a b c R H a' b' R' H' : ℝ} (ha : a < a') (hb : b' < b) (hR : R' < R)
    (hH : H' < H) : closure (column a' b' c R' H') ⊆ column a b c R H := by
  have hp : ∀ i : Fin 3, Continuous fun q : Space => q i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous
  refine (closure_minimal (t := {q : Space | q 0 ∈ Icc a' b' ∧ |q 1 - c| ≤ R' ∧ |q 2| ≤ H'})
    (fun q hq => ⟨Ioo_subset_Icc_self hq.1, hq.2.1.le, hq.2.2.le⟩) ?_).trans fun q hq =>
      ⟨⟨ha.trans_le hq.1.1, hq.1.2.trans_lt hb⟩, hq.2.1.trans_lt hR, hq.2.2.trans_lt hH⟩
  exact (isClosed_Icc.preimage (hp 0)).inter
    ((isClosed_le (((hp 1).sub continuous_const).abs) continuous_const).inter
      (isClosed_le (hp 2).abs continuous_const))

/-- **A web slid along the first coordinate.**  In a box in which a web stays away from the sides
that are parallel to the first coordinate it may be moved by an increasing function of this
coordinate which is the identity near the ends. -/
theorem exists_isotopic_slid [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S} {φ : Space → S × ℝ}
    {Q : Set Space} (hφ : IsOrientedChart o φ Q) {a b c R H lo hi R' H' : ℝ} (ha : a < lo)
    (hb : hi < b) (hR : R' < R) (hH : H' < H) (hQ : column a b c R H ⊆ Q)
    (W : FramedWeb (𝓡∂ 2) S n)
    (hW : ∀ p ∈ column a b c R H, φ p ∈ W.carrier → |p 1 - c| < R' ∧ |p 2| < H') {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg' : ∀ t, 0 < deriv g t) (hlo : ∀ t ≤ lo, g t = t)
    (hhi : ∀ t, hi ≤ t → g t = t) :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' ∧ AgreeOutside (φ '' column a b c R H) W W' ∧
      ∀ (A : Set (TangentPair (𝓡 3) Space)) (V : Set Space),
        W.HasPicture φ (column a b c R H) A V (fun _ => ∅) →
        W'.HasPicture φ (column a b c R H) (tangentPairMap (J' := 𝓡 3) (stretch g) '' A)
          (stretch g '' V) fun _ => ∅ := by
  classical
  have hp : ∀ i : Fin 3, Continuous fun q : Space => q i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous
  set B := column a b c R H with hB
  set O := column ((a + lo) / 2) ((hi + b) / 2) c ((R' + R) / 2) ((H' + H) / 2) with hO
  have hOB : closure O ⊆ B :=
    closure_column_subset (by linarith) (by linarith) (by linarith) (by linarith)
  -- the stages of the function
  set gs : ℝ → ℝ → ℝ := fun s t => t + smoothTransition s * (g t - t) with hgs
  have hθ : ∀ s, smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have hgsc : ∀ s, ContDiff ℝ ∞ (gs s) := fun s =>
    contDiff_id.add (contDiff_const.mul (hg.sub contDiff_id))
  have hgsd : ∀ s t, 0 < deriv (gs s) t := fun s t => by
    have h1 : HasDerivAt (gs s) (1 + smoothTransition s * (deriv g t - 1)) t :=
      (hasDerivAt_id t).add (((hg.differentiable (by simp) t).hasDerivAt.sub
        (hasDerivAt_id t)).const_mul _)
    rw [h1.deriv]
    rcases (hθ s).1.eq_or_lt with h | h
    · rw [← h]
      norm_num
    · nlinarith [mul_pos h (hg' t), (hθ s).2]
  have hmono : ∀ s, StrictMono (gs s) := fun s => strictMono_of_deriv_pos (hgsd s)
  have hfix : ∀ s t, t ∉ Ioo lo hi → gs s t = t := fun s t ht => by
    have : g t = t := by
      rcases not_and_or.1 ht with h | h
      · exact hlo t (not_lt.1 h)
      · exact hhi t (not_lt.1 h)
    simp [hgs, this]
  set C : Set Space := {q | q 0 ∈ Icc lo hi ∧ |q 1 - c| ≤ R' ∧ |q 2| ≤ H'} with hC
  set U : Set Space := {q | |q 1 - c| < R' ∧ |q 2| < H'} with hU
  set f : ℝ → Space → Space := fun s p => if p ∈ C then stretch (gs s) p else p with hf
  have hstr : ∀ s, ∀ p ∈ U, f s p = stretch (gs s) p := fun s p hp => by
    by_cases h : p ∈ C
    · exact if_pos h
    · have h0 : p 0 ∉ Ioo lo hi := fun h0 => h ⟨Ioo_subset_Icc_self h0, hp.1.le, hp.2.le⟩
      rw [hf]
      simp only [if_neg h]
      ext i
      fin_cases i
      exacts [(hfix s _ h0).symm, rfl, rfl]
  have hUo : IsOpen U := (isOpen_lt (((hp 1).sub continuous_const).abs) continuous_const).inter
    (isOpen_lt (hp 2).abs continuous_const)
  have hCc : IsClosed C := (isClosed_Icc.preimage (hp 0)).inter
    ((isClosed_le (((hp 1).sub continuous_const).abs) continuous_const).inter
      (isClosed_le (hp 2).abs continuous_const))
  have hCO : C ⊆ O := fun p h => ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, by linarith [h.2.1],
    by linarith [h.2.2]⟩
  obtain ⟨hOo, hOb⟩ :=
    isOpen_isBounded_column ((a + lo) / 2) ((hi + b) / 2) c ((R' + R) / 2) ((H' + H) / 2)
  have hf1 : EqOn (f 1) (stretch g) U := fun p hp => by
    rw [hstr 1 p hp]
    simp [stretch, hgs, smoothTransition.one]
  have hsmooth : ContDiff ℝ ∞ fun z : ℝ × Space => stretch (gs z.1) z.2 := by
    have hq : ∀ i : Fin 3, ContDiff ℝ ∞ fun z : ℝ × Space => z.2 i := fun i =>
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp contDiff_snd
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    exacts [(hq 0).add ((smoothTransition.contDiff.comp contDiff_fst).mul
      ((hg.comp (hq 0)).sub (hq 0))), hq 1, hq 2]
  obtain ⟨W', h1, -, h3, h4⟩ := exists_isotopic_germ hφ hOo hOb (hOB.trans hQ) hCc hCO W hUo
    (fun p hp => hW p (hOB hp)) (f := f)
    (hsmooth.contDiffOn.congr fun z hz => hstr z.1 z.2 hz.2)
    (fun p hp => by
      rw [hstr 0 p hp]
      ext i
      fin_cases i <;> simp [stretch, hgs, smoothTransition.zero])
    (fun s p hp => if_neg hp)
    (fun s _ p hp q hq h => by
      rw [hstr s p (hW p (hOB hp.1) hp.2), hstr s q (hW q (hOB hq.1) hq.2)] at h
      have e := fun i : Fin 3 => congrArg (fun v : Space => v i) h
      ext i
      fin_cases i
      exacts [(hmono s).injective (e 0), e 1, e 2])
    (fun s _ p hp hpW => by
      have hpU := hW p (hOB (subset_closure (hCO hp))) hpW
      have he : f s =ᶠ[𝓝 p] stretch (gs s) := by
        filter_upwards [hUo.mem_nhds hpU] with q hq using hstr s q hq
      rw [he.fderiv_eq]
      exact bijective_fderiv_stretch (hgsc s) (hgsd s _))
    fun s _ p hp hpW => by
      have hpU := hW p (hOB (subset_closure (hCO hp))) hpW
      rw [hstr s p hpU]
      have hm := (hmono s).monotone
      refine ⟨⟨?_, ?_⟩, (hCO hp).2⟩
      · have := hm hp.1.1
        rw [hfix s lo fun h => lt_irrefl _ h.1] at this
        show (a + lo) / 2 < gs s (p 0)
        linarith
      · have := hm hp.1.2
        rw [hfix s hi fun h => lt_irrefl _ h.2] at this
        show gs s (p 0) < (hi + b) / 2
        linarith
  refine ⟨W', h1, agreeOutside_mono h3 (image_mono (subset_closure.trans hOB)), fun A V hA => ?_⟩
  obtain ⟨h5, h6, h7⟩ := h4 B (subset_closure.trans hOB) hQ A V hA
  have hgm : StrictMono g := strictMono_of_deriv_pos hg'
  have hgB : ∀ q : Space, stretch g q ∈ B ↔ q ∈ B := fun q => by
    have ha' := hlo a ha.le
    have hb' := hhi b hb.le
    refine and_congr ⟨fun h => ?_, fun h => ?_⟩ Iff.rfl
    · exact ⟨hgm.lt_iff_lt.1 (by rw [ha']; exact h.1), hgm.lt_iff_lt.1 (by rw [hb']; exact h.2)⟩
    · exact ⟨by have := hgm h.1; rwa [ha'] at this, by have := hgm h.2; rwa [hb'] at this⟩
  refine ⟨h5.trans (congrArg _ ?_), h6.trans (congrArg _ ?_), h7⟩
  · have hAU : ∀ x ∈ A ∩ pairsOver B, tangentPairMap (J' := 𝓡 3) (f 1) x =
        tangentPairMap (J' := 𝓡 3) (stretch g) x := fun x hx => by
      have hxU : x.1 ∈ U := hW _ hx.2 ⟨_, (hA.1.symm.subset (mem_image_of_mem _ hx)).1, rfl⟩
      refine tangentPairMap_congr ?_
      filter_upwards [hUo.mem_nhds hxU] with q hq using hf1 hq
    rw [image_congr hAU]
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨⟨y, hy.1, rfl⟩, hx⟩
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨⟨y, ⟨hy, (hgB y.1).1 hx⟩, rfl⟩, hx⟩
  · have hVU : ∀ p ∈ V ∩ B, f 1 p = stretch g p := fun p hp => hf1 (hW _ hp.2
      (W.vertices_subset_carrier (hA.2.1.symm.subset (mem_image_of_mem _ hp)).1))
    rw [image_congr hVU]
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨⟨y, hy.1, rfl⟩, hx⟩
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨⟨y, ⟨hy, (hgB y).1 hx⟩, rfl⟩, hx⟩

end FurtherTheorems.SLnInjective
