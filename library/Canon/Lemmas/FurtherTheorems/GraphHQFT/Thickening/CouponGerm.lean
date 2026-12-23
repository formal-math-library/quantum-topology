/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.ThickChart
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.ColumnGerm
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Edges
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.SquareIsotopy

/-!
# Germs along the square of a coupon

A map of space which carries the unit square to itself, keeps its edges and the framing is, on a
thin slab over the square, the end of an isotopy of space that keeps the square and moves only
points of a given neighbourhood of it.  The lines that leave the square straight, from fixed points
of its bases, stay fixed.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.exists_couponIsotopy`: the isotopy.
-/

open Set Filter Function Topology RibbonGraphB
open scoped unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

theorem HasStrictDerivWithinAt.of_inter {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {L : E →L[ℝ] F} {D N : Set E} {p : E}
    (h : HasStrictDerivWithinAt f L (D ∩ N) p) (hN : N ∈ 𝓝 p) : HasStrictDerivWithinAt f L D p := by
  unfold HasStrictDerivWithinAt at h ⊢
  rwa [nhdsWithin_prod_eq, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hN),
    ← nhdsWithin_prod_eq] at h

theorem rim_le {r : ℝ} (hr : 0 ≤ r) {x : ℝ × ℝ} (hx : x ∈ Icc (-r) (1 + r) ×ˢ Icc (-r) (1 + r)) :
    rim x ≤ r := by
  have key : ∀ s ∈ Icc (-r) (1 + r), |s - clip s| ≤ r := fun s hs => by
    rcases le_total s 0 with h | h
    · rw [clip, max_eq_left ((min_le_right _ _).trans h), abs_le]
      exact ⟨by linarith [hs.1], by linarith⟩
    · rcases le_total s 1 with h' | h'
      · rw [clip_of_mem ⟨h, h'⟩]
        simpa using hr
      · rw [clip, min_eq_left h', max_eq_right zero_le_one, abs_le]
        exact ⟨by linarith, by linarith [hs.2]⟩
  exact max_le (key _ hx.1) (key _ hx.2)

/-- The derivative along an edge of a bijection of the unit square that keeps the edges. -/
theorem exists_edgeDeriv {α : ℝ × ℝ → ℝ × ℝ} (hb : BijOn α unitSquare unitSquare)
    (hh : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, (α (s, level e)).2 = level e)
    (hv : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, (α (level e, t)).1 = level e)
    (hα : ∀ x ∈ unitSquare, ∃ A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ,
      HasStrictDerivWithinAt α (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) unitSquare x) (e : Bool) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ∃ b > (0 : ℝ), HasStrictDerivWithinAt (fun a => (α (a, level e)).1)
      (b • ContinuousLinearMap.id ℝ ℝ) (Icc 0 1) s := by
  have hlev : ∀ e, level e ∈ Icc (0 : ℝ) 1 := fun e => by cases e <;> simp [level]
  have hαc : ContinuousOn α unitSquare := fun x hx => by
    obtain ⟨A, hA⟩ := hα x hx
    exact hA.continuousWithinAt hx
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) s := uniqueDiffOn_Icc_zero_one s hs
  obtain ⟨A, hA⟩ := hα (s, level e) ⟨hs, hlev e⟩
  have h₁ : HasStrictDerivWithinAt (fun a => α (a, level e))
      ((A : ℝ × ℝ →L[ℝ] ℝ × ℝ).comp (.inl ℝ ℝ ℝ)) (Icc 0 1) s := by
    refine HasStrictDerivWithinAt.comp (f := fun a => (a, level e)) (D' := unitSquare) hA
      ((hasStrictDerivWithinAt_affine (.inl ℝ ℝ ℝ) (0, level e)).congr
        (Eventually.of_forall fun q => by simp)) hs ?_
    filter_upwards [self_mem_nhdsWithin] with q hq using ⟨hq, hlev e⟩
  have h₂ : HasStrictDerivWithinAt (fun a => (α (a, level e)).1)
      ((A (1, 0)).1 • ContinuousLinearMap.id ℝ ℝ) (Icc 0 1) s := by
    refine (congrArg (HasStrictDerivWithinAt _ · (Icc 0 1) s)
      (ContinuousLinearMap.ext fun v => ?_)).mpr
      (((hasStrictDerivWithinAt_affine (.fst ℝ ℝ ℝ) 0 (D := univ)).comp h₁ hs
        (Eventually.of_forall fun _ => mem_univ _)).congr (Eventually.of_forall fun q => by simp))
    have e : ((v, 0) : ℝ × ℝ) = v • (1, 0) := by simp
    change (A (1, 0)).1 * v = (A (v, 0)).1
    rw [e, map_smul, Prod.smul_fst, smul_eq_mul, mul_comm]
  have h₃ : (A (1, 0)).2 = 0 := by
    have h := (((hasStrictDerivWithinAt_affine (.snd ℝ ℝ ℝ) 0 (D := univ)).comp h₁ hs
      (Eventually.of_forall fun _ => mem_univ _)).hasFDerivWithinAt hs)
    have h' : HasFDerivWithinAt (fun a => ContinuousLinearMap.snd ℝ ℝ ℝ (α (a, level e)) + 0)
        (0 : ℝ →L[ℝ] ℝ) (Icc 0 1) s :=
      (hasFDerivWithinAt_const (level e) s (Icc 0 1)).congr (fun y hy => by simp [hh e y hy])
        (by simp [hh e s hs])
    exact DFunLike.congr_fun (hu.eq h h') (1 : ℝ)
  have hm : StrictMonoOn (fun a => (α (a, level e)).1) (Icc 0 1) := by
    refine ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one ?_ (continuous_fst.comp_continuousOn
      (hαc.comp (by fun_prop) fun s hs => ⟨hs, hlev e⟩)) fun s hs s' hs' h => ?_
    · change (α (level false, level e)).1 ≤ (α (level true, level e)).1
      rw [hv false _ (hlev e), hv true _ (hlev e)]
      exact zero_le_one
    · have := hb.injOn (x₁ := (s, level e)) (x₂ := (s', level e)) ⟨hs, hlev e⟩ ⟨hs', hlev e⟩
        (Prod.ext h ((hh e s hs).trans (hh e s' hs').symm))
      exact (Prod.ext_iff.1 this).1
  refine ⟨(A (1, 0)).1, lt_of_le_of_ne ?_ fun h => ?_, h₂⟩
  · have h := hm.monotoneOn.derivWithin_nonneg (x := s)
    rw [(h₂.hasFDerivWithinAt hs).hasDerivWithinAt.derivWithin hu] at h
    simpa using h
  · have h₄ : A (1, 0) = A 0 := by
      rw [map_zero]
      exact Prod.ext h.symm h₃
    simpa using A.injective h₄

/-- **Isotopies of space for germs along the unit square.** -/
theorem exists_couponIsotopy {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {α : ℝ × ℝ → ℝ × ℝ}
    (hb : BijOn α unitSquare unitSquare)
    (hh : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, (α (s, level e)).2 = level e)
    (hv : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, (α (level e, t)).1 = level e)
    (hφ : ∀ x ∈ unitSquare, φ (sheet x) = sheet (α x))
    (hL : ∀ x ∈ unitSquare, ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ,
      HasStrictDerivWithinAt φ L univ (sheet x) ∧ Injective L ∧ ∃ l > 0, L (0, 0, 1) = (0, 0, l))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : I → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Continuous (fun p : I × ℝ × ℝ × ℝ => g p.1 p.2) ∧
      (∀ u, Injective (g u)) ∧ (∀ p, g 0 p = p) ∧
      (∀ u p, δ ≤ rim (shadow p) ∨ δ ≤ |p.2.2| → g u p = p) ∧
      (∃ ε > 0, ∀ p, shadow p ∈ unitSquare → |p.2.2| ≤ ε → g 1 p = φ p) ∧
      (∀ u, g u '' (sheet '' unitSquare) = sheet '' unitSquare) ∧
      (∀ u, MapsTo (g u) (sheet '' openSquare) (sheet '' openSquare)) ∧
      (∀ u p, 0 < p.2.2 → 0 < (g u p).2.2) ∧
      ∀ e, ∀ s ∈ Ioo (0 : ℝ) 1, α (s, level e) = (s, level e) → ∀ t, sheet (s, t) ∈ wall e →
        (∀ u, g u (sheet (s, t)) = sheet (s, t)) ∧ ∃ b > 0, ∃ l > 0,
          HasStrictDerivWithinAt (g 1) (diag b 1 l) (wall e) (sheet (s, t)) := by
  obtain ⟨hαd, T, l, ν, hν, hT, hl, hTφ⟩ := exists_straight hb hφ hL
  have hαc : ContinuousOn α unitSquare := fun x hx => by
    obtain ⟨A, hA⟩ := hαd x hx
    exact hA.continuousWithinAt hx
  set r : ℝ := min δ (1 / 2) with hr
  have hr₀ : 0 < r := lt_min hδ one_half_pos
  have hrδ : r ≤ δ := min_le_left _ _
  have hr₁ : r ≤ 1 / 2 := min_le_right _ _
  obtain ⟨F, hFc, hFb, hF₀, hF₁, hFs, hFr, hFl⟩ := exists_squareIsotopy hαc hb hh hv
    (half_pos hr₀) (by linarith)
  obtain ⟨P, hPc, hPi, hP₀, hPr, hPs, hPz, hP₁, hPd⟩ := exists_columnIsotopy hν hT hl hr₀
  set ω : ℝ → I := fun z => ⟨max 0 (min 1 (2 - 2 * |z| / r)),
    le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ with hω
  have hωc : Continuous ω := Continuous.subtype_mk (by fun_prop) _
  have hω₀ : ∀ z, r ≤ |z| → ω z = 0 := fun z hz => by
    have h : 2 ≤ 2 * |z| / r := (le_div_iff₀ hr₀).2 (by linarith)
    exact Subtype.ext (max_eq_left ((min_le_right _ _).trans (by linarith)))
  have hω₁ : ∀ z, |z| ≤ r / 2 → ω z = 1 := fun z hz => by
    have h : 2 * |z| / r ≤ 1 := (div_le_one hr₀).2 (by linarith)
    refine Subtype.ext ?_
    simp only [hω]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, Icc.coe_one]
  set Q : I → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun u p =>
    ((F (u * ω p.2.2) (shadow p)).1, (F (u * ω p.2.2) (shadow p)).2, p.2.2) with hQ
  have hQc : Continuous fun p : I × ℝ × ℝ × ℝ => Q p.1 p.2 := by
    have h : Continuous fun p : I × ℝ × ℝ × ℝ => F (p.1 * ω p.2.2.2) (shadow p.2) :=
      hFc.comp (f := fun p : I × ℝ × ℝ × ℝ => (p.1 * ω p.2.2.2, shadow p.2)) (by fun_prop)
    exact h.fst.prodMk (h.snd.prodMk (by fun_prop))
  have hQi : ∀ u, Injective (Q u) := fun u p q h => by
    have h₂ : p.2.2 = q.2.2 := (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).2
    have h₁ : F (u * ω p.2.2) (shadow p) = F (u * ω p.2.2) (shadow q) := by
      conv_rhs => rw [h₂]
      exact Prod.ext (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1
    have h₃ := (hFb _).injective h₁
    exact Prod.ext (Prod.ext_iff.1 h₃).1 (Prod.ext (Prod.ext_iff.1 h₃).2 h₂)
  have hQs : ∀ u x, Q u (sheet x) = sheet (F u x) := fun u x => by
    have h : ω 0 = 1 := hω₁ 0 (by rw [abs_zero]; positivity)
    simp only [hQ, sheet_apply, shadow_apply, h, mul_one]
  have hQ₀ : ∀ p, Q 0 p = p := fun p => by
    simp only [hQ, zero_mul, hF₀]
    rfl
  refine ⟨fun u p => P u (Q u p), hPc.comp (continuous_fst.prodMk hQc),
    fun u => (hPi u).comp (hQi u), fun p => by simp only [hQ₀, hP₀], fun u p hp => ?_, ?_,
    fun u => ?_, fun u => ?_, fun u p hp => hPz u _ hp, fun e s hs hα t ht => ?_⟩
  · have h₁ : Q u p = p := by
      rcases hp with hp | hp
      · have h : F (u * ω p.2.2) (shadow p) = shadow p := hFr _ _ fun h => by
          have := rim_le (by positivity) h
          linarith
        simp only [hQ, h]
        rfl
      · have h := hω₀ p.2.2 (hrδ.trans hp)
        simp only [hQ, h, mul_zero, hF₀]
        rfl
    simp only [h₁]
    exact hPr u p (hp.imp hrδ.trans hrδ.trans)
  · obtain ⟨N, hN, hKN, hNP⟩ := mem_nhdsSet_iff_exists.1 hP₁
    obtain ⟨ε, hε, hεN⟩ :=
      (isCompact_unitSquare.image sheet.continuous).exists_thickening_subset_open
      hN hKN
    refine ⟨min (r / 2) (ε / 2), by positivity, fun p hp hz => ?_⟩
    have h₁ : Q 1 p = ((α (shadow p)).1, (α (shadow p)).2, p.2.2) := by
      have h : ω p.2.2 = 1 := hω₁ _ (hz.trans (min_le_left _ _))
      simp only [hQ, h, mul_one, hF₁ hp]
    have h₂ : Q 1 p ∈ N := by
      refine hεN (Metric.mem_thickening_iff.2 ⟨sheet (α (shadow p)),
        mem_image_of_mem _ (hb.mapsTo hp), ?_⟩)
      have h : |p.2.2| < ε := (hz.trans (min_le_right _ _)).trans_lt (by linarith)
      rw [h₁]
      simpa [Prod.dist_eq] using h
    simp only [hNP h₂ (by rw [h₁]; exact hb.mapsTo hp)]
    rw [h₁, hTφ _ hp]
    rfl
  · have h : ∀ x, P u (Q u (sheet x)) = sheet (F u x) := fun x => by rw [hQs, hPs]
    ext p
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨F u x, (hFs u x).2 hx, (h x).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := (hFb u).surjective y
      exact ⟨sheet x, ⟨x, (hFs u x).1 hy, rfl⟩, h x⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨F u x, ?_, by simp only [hQs, hPs]⟩
    rw [← interior_unitSquare] at hx ⊢
    exact interior_maximal (image_subset_iff.2 fun y hy => (hFs u y).2 (interior_subset hy))
      ((hFb u).isOpenMap _ isOpen_interior) (mem_image_of_mem _ hx)
  · have hs' : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
    -- the isotopy of the plane beyond the base
    have hFe : ∀ u a t, a ∈ Icc (0 : ℝ) 1 → sheet (a, t) ∈ wall e → F u (a, t) =
        (a + u * (hat (r / 2) (t - level e) * ((α (a, level e)).1 - a)), t) := by
      intro u a t ha ht
      have h0 : ∀ t', 1 ≤ |t'| → hat (r / 2) t' = 0 := fun t' h =>
        hat_of_le (half_pos hr₀) (by linarith)
      cases e
      · have ht : t ≤ 0 := ht.2.1
        rw [hFl u a ha t fun h => absurd h.1 ht.not_gt,
          h0 (t - 1) (by rw [abs_of_nonpos (by linarith)]; linarith)]
        simp [level]
      · have ht : 1 ≤ t := ht.2.1
        rw [hFl u a ha t fun h => absurd h.2 ht.not_gt,
          h0 t (by rw [abs_of_nonneg (by linarith)]; linarith)]
        simp [level]
    have hQst : ∀ u, Q u (sheet (s, t)) = sheet (s, t) := fun u => by
      rw [hQs, hFe u s t hs' ht, hα]
      simp
    refine ⟨fun u => by simp only [hQst, hPs], ?_⟩
    obtain ⟨b, hb₀, hbd⟩ := exists_edgeDeriv hb hh hv hαd e hs'
    obtain ⟨l', hl', hPd⟩ := hPd (s, t)
    set w : ℝ × ℝ × ℝ → ℝ := fun p => hat (r / 2) (p.2.1 - level e) with hw
    have hw₀ : w (sheet (s, t)) ∈ Icc (0 : ℝ) 1 := ⟨hat_nonneg _ _, hat_le_one (half_pos hr₀) _⟩
    set D : Set (ℝ × ℝ × ℝ) := wall e ∩ {p | p.1 ∈ Icc (0 : ℝ) 1} with hD
    have hsD : sheet (s, t) ∈ D := ⟨ht, hs'⟩
    have h₁ : HasStrictDerivWithinAt (fun p : ℝ × ℝ × ℝ => ((α (p.1, level e)).1 - p.1) •
        ((1, 0, 0) : ℝ × ℝ × ℝ)) (diag (b - 1) 0 0) D (sheet (s, t)) := by
      have h₂ : HasStrictDerivWithinAt (fun p : ℝ × ℝ × ℝ => p.1) (coord 0) D (sheet (s, t)) :=
        (hasStrictDerivWithinAt_affine (coord 0) 0).congr (Eventually.of_forall fun q => by simp)
      have h₃ : HasStrictDerivWithinAt (fun p : ℝ × ℝ × ℝ => (α (p.1, level e)).1 - p.1) _ D
          (sheet (s, t)) := HasFDerivAtFilter.sub
        (HasStrictDerivWithinAt.comp (f := fun p : ℝ × ℝ × ℝ => p.1)
          (g := fun a => (α (a, level e)).1) hbd h₂ hsD (by
          filter_upwards [self_mem_nhdsWithin] with q hq using hq.2)) h₂
      have h₄ := (hasStrictDerivWithinAt_affine (ContinuousLinearMap.toSpanSingleton ℝ
        ((1, 0, 0) : ℝ × ℝ × ℝ)) 0 (D := univ)).comp h₃ hsD
          (Eventually.of_forall fun _ => mem_univ _)
      refine (congrArg (HasStrictDerivWithinAt _ · D (sheet (s, t)))
        (ContinuousLinearMap.ext fun v => ?_)).mpr
          (h₄.congr (Eventually.of_forall fun q => by simp))
      simp [Prod.ext_iff]
      ring
    have h₂ := h₁.smul_of_lipschitz (w := w) (C := (r / 2)⁻¹) (fun p q => by
      refine (abs_hat_sub_le (half_pos hr₀) _ _).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
      exact abs_coord_sub_le 1 p q) hsD (by simp [hα])
    have h₃ : HasStrictDerivWithinAt (Q 1) (diag (1 + w (sheet (s, t)) * (b - 1)) 1 1) (wall e)
        (sheet (s, t)) := by
      refine HasStrictDerivWithinAt.of_inter (N := {p | p.1 ∈ Icc (0 : ℝ) 1}) ?_
        ((continuous_fst.tendsto' (sheet (s, t)) s rfl).eventually (Icc_mem_nhds hs.1 hs.2))
      have h₄ := HasFDerivAtFilter.add
        ((hasStrictDerivWithinAt_affine (.id ℝ (ℝ × ℝ × ℝ)) 0 (D := D) (p := sheet (s, t))).congr
          (Eventually.of_forall fun q => (add_zero q).symm)) h₂
      refine (congrArg (HasStrictDerivWithinAt _ · D (sheet (s, t)))
        (ContinuousLinearMap.ext fun v => ?_)).mpr (HasStrictDerivWithinAt.congr h₄ ?_)
      · simp [Prod.ext_iff]
        ring
      · have h₅ : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝[D] (sheet (s, t)), |p.2.2| < r / 2 := by
          have : Continuous fun p : ℝ × ℝ × ℝ => |p.2.2| := by fun_prop
          exact ((this.tendsto' (sheet (s, t)) 0 (by simp)).mono_left
            nhdsWithin_le_nhds).eventually_lt_const (by positivity)
        filter_upwards [h₅, self_mem_nhdsWithin] with p hp hpD
        have h₆ : F 1 (shadow p) = _ := hFe 1 p.1 p.2.1 hpD.2 ⟨mem_univ _, hpD.1.2.1, mem_univ _⟩
        simp only [hQ, hω₁ _ hp.le, mul_one, h₆]
        simp [hw, Prod.ext_iff]
    refine ⟨1 + w (sheet (s, t)) * (b - 1), ?_, l', hl', ?_⟩
    · rcases le_total 1 b with h | h <;> nlinarith [hw₀.1, hw₀.2]
    rw [← hQst 1] at hPd
    refine (congrArg (HasStrictDerivWithinAt _ · (wall e) (sheet (s, t)))
      (ContinuousLinearMap.ext fun v => ?_)).mpr
      (hPd.comp h₃ ht (Eventually.of_forall fun _ => mem_univ _))
    simp

end FurtherTheorems.GraphHQFT.Thickening

end
