/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.GermMove
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionHalf

/-!
# The bottom part of a web over the half-space

Below some height a web over the open half-space is the standard picture.  By an isotopy with
compact support this height becomes `1`.

## Main definitions and results

* `FurtherTheorems.SLnInjective.IsMoved`: isotopies with compact support in the half-space.
* `FurtherTheorems.SLnInjective.HasBottom`: the standard picture below some height.
* `FurtherTheorems.SLnInjective.HasBottom.exists_raise`: it can be made higher.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.WebPicture Manifold Function

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The web `A'` with the vertices `V'` is the end of an isotopy of the web `A` with the vertices
`V` with compact support in the half-space. -/
def IsMoved (A : Set (TangentPair (𝓡 3) Space)) (V : Set Space) (A' : Set (TangentPair (𝓡 3) Space))
    (V' : Set Space) : Prop :=
  ∃ Θ, IsSupportedFamily {p : Space | 0 < p 0} Θ ∧
    A' = tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (Θ 1) '' A ∧ V' = Θ 1 '' V

variable {n : ℕ} {A A' A'' : Set (TangentPair (𝓡 3) Space)} {V V' V'' : Set Space}
  {w : Fin 3 → List Bool} {v : List Bool} {c : ℝ}

/-- Isotopies compose. -/
theorem IsMoved.trans (h : IsMoved A V A' V') (h' : IsMoved A' V' A'' V'') :
    IsMoved A V A'' V'' := by
  obtain ⟨Θ, hΘ, rfl, rfl⟩ := h
  obtain ⟨Θ', hΘ', rfl, rfl⟩ := h'
  refine ⟨_, hΘ'.comp hΘ, ?_, by rw [← image_comp]; rfl⟩
  rw [← image_comp]
  exact image_congr fun x _ => (tangentPairMap_comp
    ((hΘ'.contDiff 1).differentiable (by simp) _) ((hΘ.contDiff 1).differentiable (by simp) _)).symm

/-- The web at the end of an isotopy. -/
theorem IsMoved.isHalfWeb (h : IsMoved A V A' V') (hA : IsHalfWeb n A V) : IsHalfWeb n A' V' := by
  obtain ⟨Θ, hΘ, rfl, rfl⟩ := h
  exact hA.image hΘ 1

/-- The number of vertices at the end of an isotopy. -/
theorem IsMoved.ncard (h : IsMoved A V A' V') : V'.ncard = V.ncard := by
  obtain ⟨Θ, hΘ, rfl, rfl⟩ := h
  exact ncard_image_of_injective V (hΘ.bijective 1).1

/-- The identity acts trivially. -/
theorem tangentPairMap_id (x : TangentPair (𝓡 3) Space) :
    tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) id x = x := by
  refine tangentPair_ext rfl ?_ ?_
  all_goals
    rw [mfderiv_id]
    rfl

/-- An isotopy does nothing outside its support. -/
theorem tangentPairMap_of_notMem {O : Set Space} {Θ : ℝ → Space → Space}
    (hΘ : IsSupportedFamily O Θ) (t : ℝ) {x : TangentPair (𝓡 3) Space} (hx : x.1 ∉ O) :
    tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (Θ t) x = x := by
  obtain ⟨K, hK, hKO, hid⟩ := hΘ.2.2.2
  rw [tangentPairMap_congr (φ' := id), tangentPairMap_id]
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hx (hKO h)] with y hy
  exact hid t y hy

/-- Below the height `c` the web is the picture at the bottom with the strands `w` and the
vertices `v`. -/
structure HasBottom (n : ℕ) (w : Fin 3 → List Bool) (v : List Bool) (c : ℝ)
    (A : Set (TangentPair (𝓡 3) Space)) (V : Set Space) : Prop where
  /-- The picture. -/
  frames : A ∩ pairsOver {p | p 0 < c} = bottomPicture n w v ∩ pairsOver {p | p 0 ∈ Ioo 0 c}
  /-- The vertices. -/
  vertices : V ∩ {p | p 0 < c} = bottomVertices v
  /-- All of the standard vertices is below this height. -/
  height : 0 < c ∧ (v = [] ∨ 1 / 8 < c)

/-- A smooth step between `a` and `b`. -/
def step (a b x : ℝ) : ℝ :=
  Real.smoothTransition ((x - a) / (b - a))

theorem contDiff_step (a b : ℝ) : ContDiff ℝ ∞ (step a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem monotone_step {a b : ℝ} (h : a < b) : Monotone (step a b) := fun x y hxy =>
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))

theorem step_of_le {a b x : ℝ} (h : a < b) (hx : x ≤ a) : step a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem step_of_ge {a b x : ℝ} (h : a < b) (hx : b ≤ x) : step a b x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- The image of a vertical ray when only the first coordinate changes. -/
theorem fibreMap_image_vertical {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ) {t : ℝ} (h : 0 < deriv μ t)
    (a σ : ℝ) : tangentPairMap (J := 𝓡 3) (J' := 𝓡 3)
      (fibreMap μ (fun _ => 0) (fun _ => 1) (fun _ => 0) fun _ => 1) ''
        upRay !₂[t, a, 0] (σ • !₂[1, 0, 0]) = upRay !₂[μ t, a, 0] (σ • !₂[1, 0, 0]) := by
  have hd := hμ.differentiable (by simp)
  have hF : ContDiff ℝ ∞ (fibreMap μ (fun _ => 0) (fun _ => 1) (fun _ => 0) fun _ => 1) :=
    (contDiff_fibreMap (μ := fun _ => μ) (α := fun _ _ => 0) (β := fun _ _ => 1)
      (γ := fun _ _ => 0) (δ := fun _ _ => 1) (hμ.comp contDiff_snd) contDiff_const contDiff_const
      contDiff_const contDiff_const).comp (contDiff_prodMk_right (0 : ℝ))
  have hl : HasDerivAt (fun τ : ℝ => t + σ * τ) σ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add t
  have hc : HasDerivAt (fun τ : ℝ => (!₂[t + σ * τ, a, 0] : Space)) (σ • !₂[1, 0, 0]) 0 := by
    convert EuclideanSurface.hasDerivAt_vec3 hl (hasDerivAt_const 0 a) (hasDerivAt_const 0 0)
      using 1
    ext i
    fin_cases i <;> simp
  have hc' : HasDerivAt (fun τ : ℝ => fibreMap μ (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 1)
      (!₂[t + σ * τ, a, 0] : Space)) (deriv μ t • σ • !₂[1, 0, 0]) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ => μ (t + σ * τ)) (deriv μ t * σ) 0 := by
      have := (hd (t + σ * 0)).hasDerivAt.comp (0 : ℝ) hl
      rwa [mul_zero, add_zero] at this
    convert EuclideanSurface.hasDerivAt_vec3 h1 (hasDerivAt_const 0 a) (hasDerivAt_const 0 0)
      using 1
    · ext τ i
      fin_cases i <;> simp [fibreMap]
    · ext i
      fin_cases i <;> simp
  rw [fibreMap_image_upRay (hF.differentiable (by simp) _) hd (differentiable_const _)
    (differentiable_const _) (differentiable_const _) (differentiable_const _) one_pos hc (by simp)
    hc', upRay_smul _ _ h]
  congr 1
  ext i
  fin_cases i <;> simp [fibreMap]

/-- **The bottom part can be made higher.** -/
theorem HasBottom.exists_raise (hA : IsHalfWeb n A V) (h : HasBottom n w v c A V) :
    ∃ A' V', IsMoved A V A' V' ∧ HasBottom n w v 1 A' V' := by
  obtain ⟨c₁, hc0, hc1, hcv⟩ : ∃ c₁, 0 < c₁ ∧ c₁ < c ∧ (v = [] ∨ 1 / 8 ≤ c₁) := by
    obtain ⟨h0, hv | hv⟩ := h.height
    · exact ⟨c / 2, by linarith, by linarith, .inl hv⟩
    · exact ⟨(1 / 8 + c) / 2, by linarith, by linarith, .inr (by linarith)⟩
  obtain ⟨c₂, hc2, hc2'⟩ := exists_between hc1
  let μ : ℝ → ℝ → ℝ := fun s x => x + s * step c₂ c x
  have hμ : ContDiff ℝ ∞ (uncurry μ) :=
    contDiff_snd.add (contDiff_fst.mul ((contDiff_step c₂ c).comp contDiff_snd))
  have hμd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, 0 < deriv (μ s) x := fun s hs x => by
    have hd := ((contDiff_step c₂ c).differentiable (by simp) x).hasDerivAt
    have h1 : HasDerivAt (μ s) (1 + s * deriv (step c₂ c) x) x :=
      (hasDerivAt_id x).add (hd.const_mul s)
    rw [h1.deriv]
    have := (monotone_step hc2').deriv_nonneg (x := x)
    have := mul_nonneg hs.1 this
    linarith
  have hμ0 : ∀ s x, x ≤ c₂ → μ s x = x := fun s x hx => by simp [μ, step_of_le hc2' hx]
  have hc0' : Continuous fun p : Space => p 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous
  have hfix : ∀ s, ∀ y ∈ {p : Space | p 0 < c₂} ∩ univ,
      fibreMap (μ s) (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 1) y = y := fun s y hy => by
    ext i
    fin_cases i
    · exact hμ0 s _ hy.1.le
    · simp [fibreMap]
    · simp [fibreMap]
  obtain ⟨Θ, hΘ, hΘK⟩ := exists_family_fibreMap (α := fun _ _ => 0) (β := fun _ _ => 1)
    (γ := fun _ _ => 0) (δ := fun _ _ => 1) hμ contDiff_const contDiff_const contDiff_const
    contDiff_const (fun s hs x => ⟨hμd s hs x, one_pos, one_pos⟩) (hA.isCompact c₁ hc0) isOpen_univ
    (subset_univ _) (fun y _ => by ext i; fin_cases i <;> simp [fibreMap, μ])
    (isOpen_lt continuous_const hc0' : IsOpen {p : Space | c₁ < p 0})
    (isOpen_lt hc0' continuous_const : IsOpen {p : Space | p 0 < c₂}) hfix (fun s hs y hy => by
      rcases lt_or_ge (y 0) c₂ with h2 | h2
      · exact .inr h2
      · refine .inl (show c₁ < μ s (y 0) from hc2.trans_le (h2.trans ?_))
        have : 0 ≤ s * step c₂ c (y 0) := mul_nonneg hs.1 (Real.smoothTransition.nonneg _)
        simp only [μ]
        linarith)
  have hlow : ∀ x : TangentPair (𝓡 3) Space, x.1 0 ≤ c₁ →
      tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (Θ 1) x = x := fun x hx =>
    tangentPairMap_of_notMem hΘ 1 (not_lt.2 hx)
  have hhigh : ∀ x ∈ A, c₁ ≤ x.1 0 → tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (Θ 1) x =
      tangentPairMap (J := 𝓡 3) (J' := 𝓡 3)
        (fibreMap (μ 1) (fun _ => 0) (fun _ => 1) (fun _ => 0) fun _ => 1) x := fun x hx hx1 =>
    tangentPairMap_congr (hΘK.filter_mono (nhds_le_nhdsSet (show x.1 ∈ Sigma.fst '' A ∩ _ from
      ⟨mem_image_of_mem _ hx, hx1⟩)))
  have hμ1 : ContDiff ℝ ∞ (μ 1) := hμ.comp (contDiff_prodMk_right (1 : ℝ))
  have hmono : StrictMono (μ 1) := strictMono_of_deriv_pos (hμd 1 (by simp))
  have hμc : μ 1 c = c + 1 := by simp [μ, step_of_ge hc2' le_rfl]
  have hc : 0 < c := h.height.1
  refine ⟨_, _, ⟨Θ, hΘ.mono fun p hp => hc0.trans hp, rfl, rfl⟩, ?_, ?_, one_pos,
    .inr (by norm_num)⟩
  · ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      rcases le_or_gt (x.1 0) c₁ with h1 | h1
      · rw [hlow x h1] at hy ⊢
        have := h.frames.subset ⟨hx, show x.1 0 < c from h1.trans_lt hc1⟩
        exact ⟨this.1, hA.pos x hx, hy⟩
      · rw [hhigh x hx h1.le] at hy ⊢
        have hxc : x.1 0 < c := by
          rw [← hmono.lt_iff_lt, hμc]
          exact lt_trans (show μ 1 (x.1 0) < 1 from hy) (by linarith)
        obtain ⟨hxB, hx0, -⟩ := h.frames.subset ⟨hx, hxc⟩
        obtain ⟨a, b, hxa, hab⟩ := exists_vertical hxB (hcv.imp id fun h => h.trans h1.le)
        have hm := (fibreMap_image_vertical hμ1 (hμd 1 (by simp) (x.1 0)) a (dirSign b)).subset
          (mem_image_of_mem _ hxa)
        have hμx : c₁ < μ 1 (x.1 0) := (hμ0 1 c₁ hc2.le).symm.trans_lt (hmono h1)
        exact ⟨hab _ (hcv.imp id fun h => h.trans hμx.le) hm, hc0.trans hμx, hy⟩
    · rintro ⟨hyB, hy0, hy1⟩
      rcases le_or_gt (y.1 0) c₁ with h1 | h1
      · have hy := (h.frames.symm.subset ⟨hyB, hy0, h1.trans_lt hc1⟩).1
        exact ⟨⟨y, hy, hlow y h1⟩, hy1⟩
      · obtain ⟨a, b, hya, hab⟩ := exists_vertical hyB (hcv.imp id fun h => h.trans h1.le)
        obtain ⟨t, ht, hty⟩ : ∃ t ∈ Icc c₁ c, μ 1 t = y.1 0 :=
          intermediate_value_Icc hc1.le hμ1.continuous.continuousOn <| mem_Icc.2
            ⟨by rw [hμ0 1 c₁ hc2.le]; exact h1.le, by rw [hμc]; exact (hy1.trans (by linarith)).le⟩
        have htc : t < c := by
          rw [← hmono.lt_iff_lt, hμc, hty]
          exact lt_trans hy1 (by linarith)
        rw [← hty, ← fibreMap_image_vertical hμ1 (hμd 1 (by simp) t)] at hya
        obtain ⟨x, hx, rfl⟩ := hya
        have hx0 : x.1 0 = t := by rw [fst_of_mem_upRay hx]; simp
        have hxA : x ∈ A := (h.frames.symm.subset ⟨hab t (hcv.imp id fun h => h.trans ht.1) hx,
          show x.1 0 ∈ Ioo 0 c from hx0 ▸ ⟨hc0.trans_le ht.1, htc⟩⟩).1
        exact ⟨⟨x, hxA, hhigh x hxA (hx0 ▸ ht.1)⟩, hy1⟩
  · have hv1 : ∀ p ∈ bottomVertices v, p 0 ≤ c₁ := by
      rintro _ ⟨i, hi, rfl⟩
      have := hcv.resolve_left (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hi))
      simp only [Matrix.cons_val_zero]
      linarith
    rw [← h.vertices]
    ext q
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hq⟩
      rcases le_or_gt (p 0) c₁ with h1 | h1
      · rw [hΘ.eq_of_notMem 1 (not_lt.2 h1 : p ∉ {p : Space | c₁ < p 0})]
        exact ⟨hp, h1.trans_lt hc1⟩
      · have hpK := hΘK.filter_mono (nhds_le_nhdsSet (show p ∈ Sigma.fst '' A ∩ _ from
          ⟨hA.subset hp, h1.le⟩))
        rw [hpK.self_of_nhds] at hq
        have hxc : p 0 < c := by
          rw [← hmono.lt_iff_lt, hμc]
          exact lt_trans (show μ 1 (p 0) < 1 from hq) (by linarith)
        exact absurd (hv1 p (h.vertices.subset ⟨hp, hxc⟩)) (not_le.2 h1)
    · rintro ⟨hq, hqc⟩
      have h1 := hv1 q (h.vertices.subset ⟨hq, hqc⟩)
      refine ⟨⟨q, hq, hΘ.eq_of_notMem 1 (not_lt.2 h1 : q ∉ {p : Space | c₁ < p 0})⟩, ?_⟩
      obtain ⟨i, -, rfl⟩ := h.vertices.subset ⟨hq, hqc⟩
      show (!₂[1 / 16, vertexPlace i, 0] : Space) 0 < 1
      simp only [Matrix.cons_val_zero]
      norm_num

end FurtherTheorems.SLnInjective
