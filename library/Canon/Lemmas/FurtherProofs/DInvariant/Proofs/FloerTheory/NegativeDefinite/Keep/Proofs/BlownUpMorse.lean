import Canon.Lemmas.FloerTheory.NegativeDefinite.Keep.Perturbation
import Canon.Lemmas.Kirby.ProjectivePlane
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Export.Manifold.DiagonalQuadratic
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Keep.Proofs.SaddleChart
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.FiberwiseCritical
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The function on a blow-up at a saddle

Blown up at the centre of its chart a saddle becomes, with the perturbed height near the
exceptional sphere, an adapted Morse function with two critical points of index two, the origins
of the two charts, one below and one above the old value.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsBlowUp`: a blow-up at the saddle.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsBlowUp.exists_morseFunction`: its Morse
  function. -/

open Set Function Filter Topology

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

open FloerTheory.NegativeDefinite.Perturbation

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}

/-- A blow-up of the bordism at the centre of the chart of a saddle, with its two charts. -/
structure IsBlowUp (S : Saddle W) (U : BordismB M N) (π : U.carrier → W.carrier)
    (c₁ c₂ : ℂ × ℂ → U.carrier) : Prop where
  contMDiff : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ π
  surjective : Surjective π
  inCollar : ∃ ε > (0 : ℝ), ∀ p, p.1.1 0 < ε → π (U.inCollar p) = W.inCollar p
  outCollar : ∃ ε > (0 : ℝ), ∀ p, p.1.1 0 < ε → π (U.outCollar p) = W.outCollar p
  injOn : InjOn π (π ⁻¹' {S.chart 0})ᶜ
  isLocalDiffeomorphAt : ∀ p, π p ≠ S.chart 0 →
    IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ π p
  isLocalDiffeomorph_left : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ c₁
  injective_left : Injective c₁
  isLocalDiffeomorph_right : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ c₂
  injective_right : Injective c₂
  map_left : ∀ l u, π (c₁ (l, u)) = S.chart (l, l * u)
  map_right : ∀ l u, π (c₂ (l, u)) = S.chart (l * u, l)
  range_union : range c₁ ∪ range c₂ = π ⁻¹' range S.chart

/-- Unperturbed, the height is the saddle at the image point. -/
theorem height_zero (x : ℂ × ℂ) : height 0 x = -‖x.1‖ ^ 2 + ‖x.1 * x.2‖ ^ 2 := by
  rw [height, raised, zero_mul, add_zero, sphereHeight, squared, norm_mul]
  field_simp
  ring

/-- The change of the height. -/
def bump (τ : ℝ) (x : ℂ × ℂ) : ℝ := height τ x - height 0 x

/-- Where one coordinate of the image point is longer than one, nothing is changed. -/
theorem bump_eq_zero {τ : ℝ} {x : ℂ × ℂ} (hx : 1 < ‖x.1‖ ∨ 1 < ‖x.1 * x.2‖) : bump τ x = 0 := by
  have h : 1 / 2 ≤ squared x := by
    rw [squared, mul_add, mul_one, ← mul_pow, ← norm_mul]
    rcases hx with h | h <;> nlinarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.1 * x.2‖]
  rw [bump, height_of_ge h, height_of_ge h, sub_self]

namespace IsBlowUp

variable {S : Saddle W} {U : BordismB M N} {π : U.carrier → W.carrier}
  {c₁ c₂ : ℂ × ℂ → U.carrier} (h : IsBlowUp S U π c₁ c₂)

include h

/-- The first chart is an open embedding. -/
theorem isOpenEmbedding_left : IsOpenEmbedding c₁ :=
  .of_continuous_injective_isOpenMap h.isLocalDiffeomorph_left.contMDiff.continuous
    h.injective_left h.isLocalDiffeomorph_left.isOpenMap

/-- The two charts agree on the punctured fibres. -/
theorem left_eq_right {x : ℂ × ℂ} (hx : x.2 ≠ 0) : c₁ x = c₂ (x.1 * x.2, x.2⁻¹) := by
  have key : ∀ l : ℂ, l ≠ 0 → c₁ (l, x.2) = c₂ (l * x.2, x.2⁻¹) := fun l hl => by
    have e : π (c₁ (l, x.2)) = π (c₂ (l * x.2, x.2⁻¹)) := by
      rw [h.map_left, h.map_right, mul_assoc, mul_inv_cancel₀ hx, mul_one]
    have hne : π (c₁ (l, x.2)) ≠ S.chart 0 := fun h0 => by
      rw [h.map_left] at h0
      exact hl (congrArg Prod.fst (S.injective_chart h0))
    exact h.injOn hne (by rw [mem_compl_iff, mem_preimage, ← e]; exact hne) e
  exact congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ))
    (h.isLocalDiffeomorph_left.contMDiff.continuous.comp
      (continuous_id.prodMk (continuous_const (y := x.2))))
    (h.isLocalDiffeomorph_right.contMDiff.continuous.comp
      ((continuous_id.mul (continuous_const (y := x.2))).prodMk
        (continuous_const (y := x.2⁻¹))))
    fun l hl => key l hl) x.1

/-- The overlap of the two charts. -/
theorem eq_of_left_eq_right {x y : ℂ × ℂ} (e : c₁ x = c₂ y) :
    x.2 ≠ 0 ∧ y = (x.1 * x.2, x.2⁻¹) := by
  have hx : x.2 ≠ 0 := fun hx => by
    have hev : ∀ᶠ t in 𝓝[≠] x.1, c₁ (t, x.2) ∈ range c₂ ∧ t ≠ 0 := by
      have hc : Continuous fun t : ℂ => c₁ (t, x.2) :=
        h.isLocalDiffeomorph_left.contMDiff.continuous.comp
          (continuous_id.prodMk (continuous_const (y := x.2)))
      have ho : ∀ᶠ t in 𝓝 x.1, c₁ (t, x.2) ∈ range c₂ :=
        hc.continuousAt.preimage_mem_nhds
          (h.isLocalDiffeomorph_right.isOpenMap.isOpen_range.mem_nhds ⟨y, e.symm⟩)
      have h0 : ∀ᶠ t in 𝓝[≠] x.1, t ≠ 0 := by
        rcases eq_or_ne x.1 0 with h1 | h1
        · rw [h1]; exact self_mem_nhdsWithin
        · exact (eventually_ne_nhds h1).filter_mono nhdsWithin_le_nhds
      exact (ho.filter_mono nhdsWithin_le_nhds).and h0
    obtain ⟨t, ⟨z, hz⟩, ht⟩ := hev.exists
    have := congrArg π hz
    rw [← Prod.mk.eta (p := z), h.map_right, h.map_left, hx, mul_zero] at this
    obtain ⟨h1, h2⟩ := Prod.mk.inj (S.injective_chart this)
    rw [h2, zero_mul] at h1
    exact ht h1.symm
  exact ⟨hx, h.injective_right (e.symm.trans (h.left_eq_right hx))⟩

/-- The exceptional sphere in the two charts. -/
theorem eq_of_map_eq_center {p : U.carrier} (hp : π p = S.chart 0) :
    ∃ u, p = c₁ (0, u) ∨ p = c₂ (0, u) := by
  have : p ∈ range c₁ ∪ range c₂ := h.range_union.ge ⟨0, hp.symm⟩
  rcases this with ⟨⟨l, u⟩, rfl⟩ | ⟨⟨l, u⟩, rfl⟩
  · rw [h.map_left] at hp
    have := congrArg Prod.fst (S.injective_chart hp)
    exact ⟨u, Or.inl (congrArg c₁ (Prod.ext this rfl))⟩
  · rw [h.map_right] at hp
    have := congrArg Prod.snd (S.injective_chart hp)
    exact ⟨u, Or.inr (congrArg c₂ (Prod.ext this rfl))⟩

omit h in
open Classical in
/-- The function on the blow-up. -/
def fn (S : Saddle W) (π : U.carrier → W.carrier) (c₁ c₂ : ℂ × ℂ → U.carrier) (τ : ℝ)
    (p : U.carrier) : ℝ :=
  S.fn.toFun (π p) + S.scale *
    (if p ∈ range c₁ then bump τ (invFun c₁ p)
      else if p ∈ range c₂ then -bump τ (invFun c₂ p) else 0)

/-- The function in the first chart. -/
theorem fn_left (τ : ℝ) (x : ℂ × ℂ) :
    fn S π c₁ c₂ τ (c₁ x) = S.fn.toFun (π (c₁ x)) + S.scale * bump τ x := by
  classical
  rw [fn, if_pos (mem_range_self x), leftInverse_invFun h.injective_left x]

/-- The function in the second chart. -/
theorem fn_right (τ : ℝ) (x : ℂ × ℂ) :
    fn S π c₁ c₂ τ (c₂ x) = S.fn.toFun (π (c₂ x)) + S.scale * -bump τ x := by
  classical
  rw [fn]
  split_ifs with h₁ h₂
  · obtain ⟨z, hz⟩ := h₁
    obtain ⟨hz2, rfl⟩ := h.eq_of_left_eq_right hz
    rw [← hz, leftInverse_invFun h.injective_left z]
    simp only [bump, height_swap τ hz2, height_swap 0 hz2]
    ring
  · rw [leftInverse_invFun h.injective_right x]
  · exact absurd (mem_range_self x) h₂

/-- Near the saddle the function is the perturbed height in the first chart. -/
theorem fn_left_of_lt (τ : ℝ) {x : ℂ × ℂ} (h₁ : ‖x.1‖ ≤ 2) (h₂ : ‖x.1 * x.2‖ ≤ 2) :
    fn S π c₁ c₂ τ (c₁ x) = S.fn.toFun (S.chart 0) + S.scale * height τ x := by
  obtain ⟨l, u⟩ := x
  rw [h.fn_left, h.map_left, S.fn_chart (l, l * u) h₁ h₂, bump, height_zero]
  ring

/-- Near the saddle the function is the negative of the perturbed height in the second chart. -/
theorem fn_right_of_lt (τ : ℝ) {x : ℂ × ℂ} (h₁ : ‖x.1‖ ≤ 2) (h₂ : ‖x.1 * x.2‖ ≤ 2) :
    fn S π c₁ c₂ τ (c₂ x) = S.fn.toFun (S.chart 0) + -S.scale * height τ x := by
  obtain ⟨l, u⟩ := x
  rw [h.fn_right, h.map_right, S.fn_chart (l * u, l) h₂ h₁, bump, height_zero]
  ring

/-- Off the preimage of the unit bidisc nothing is changed. -/
theorem fn_of_notMem (τ : ℝ) {p : U.carrier} (hp : π p ∉ S.chart '' Metric.closedBall 0 1) :
    fn S π c₁ c₂ τ p = S.fn.toFun (π p) := by
  have key : ∀ a b : ℂ, π p = S.chart (a, b) → 1 < ‖a‖ ∨ 1 < ‖b‖ := fun a b e => by
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    refine hp ⟨(a, b), ?_, e.symm⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact hc
  by_cases h₁ : p ∈ range c₁
  · obtain ⟨⟨l, u⟩, rfl⟩ := h₁
    rw [h.fn_left, bump_eq_zero (key _ _ (h.map_left l u)), mul_zero, add_zero]
  · by_cases h₂ : p ∈ range c₂
    · obtain ⟨⟨l, u⟩, rfl⟩ := h₂
      rw [h.fn_right, bump_eq_zero (key _ _ (h.map_right l u)).symm, neg_zero, mul_zero, add_zero]
    · classical
      rw [fn, if_neg h₁, if_neg h₂, mul_zero, add_zero]

/-- The function is smooth. -/
theorem contMDiff_fn (τ : ℝ) : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ (fn S π c₁ c₂ τ) := by
  have hb : ContDiff ℝ ∞ (bump τ) := (contDiff_height τ).sub (contDiff_height 0)
  have hs : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ (S.fn.toFun ∘ π) :=
    S.fn.contMDiff_toFun.comp h.contMDiff
  intro p
  have chart : ∀ {c : ℂ × ℂ → U.carrier} (hc : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ c)
      {k : ℂ × ℂ → ℝ}, ContDiff ℝ ∞ k →
      (∀ x, fn S π c₁ c₂ τ (c x) = S.fn.toFun (π (c x)) + k x) →
      ∀ x, ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ (fn S π c₁ c₂ τ) (c x) := fun {c} hc {k} hk hck x => by
    have hl := (hc x).localInverse_contMDiffAt
    refine ((hs.contMDiffAt.add
      (hk.contMDiff.contMDiffAt.comp (c x) hl))).congr_of_eventuallyEq ?_
    filter_upwards [(hc x).localInverse.open_source.mem_nhds (hc x).localInverse_mem_source]
      with q hq
    show _ = S.fn.toFun (π q) + k _
    conv_lhs => rw [← (hc x).localInverse_right_inv hq]
    rw [hck, (hc x).localInverse_right_inv hq]
  by_cases hp : π p ∈ S.chart '' Metric.closedBall 0 1
  · have : p ∈ range c₁ ∪ range c₂ := h.range_union.ge (image_subset_range _ _ hp)
    rcases this with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact chart h.isLocalDiffeomorph_left (contDiff_const.mul hb) (fun x => h.fn_left τ x) x
    · exact chart h.isLocalDiffeomorph_right (contDiff_const.mul hb.neg)
        (fun x => h.fn_right τ x) x
  · have hcl : IsClosed (π ⁻¹' (S.chart '' Metric.closedBall 0 1)) :=
      (((isCompact_closedBall _ _).image S.isLocalDiffeomorph_chart.contMDiff.continuous).isClosed
        ).preimage h.contMDiff.continuous
    refine hs.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds hp] with q hq
    exact h.fn_of_notMem τ hq

/-- Near the origin of a chart where it is a multiple of the perturbed height the function has a
critical point of index two, and only there. -/
theorem critical_chart {τ : ℝ} (hτ : 0 < τ) (hd : ∀ t, 0 < deriv (raised τ) t)
    {c : ℂ × ℂ → U.carrier} (hc : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ c) {k : ℝ}
    (hk : k ≠ 0) (heq : ∀ x : ℂ × ℂ, ‖x.1‖ ≤ 2 → ‖x.1 * x.2‖ ≤ 2 →
      fn S π c₁ c₂ τ (c x) = S.fn.toFun (S.chart 0) + k * height τ x) :
    (∀ x : ℂ × ℂ, ‖x.1‖ < 2 → ‖x.1 * x.2‖ < 2 →
        Manifold.IsCriticalPoint (𝓡∂ 4) (fn S π c₁ c₂ τ) (c x) → x = 0) ∧
      Manifold.IsNondegenerateCriticalPointB (𝓡∂ 4) (fn S π c₁ c₂ τ) (c 0) ∧
      Manifold.morseIndexB (𝓡∂ 4) (fn S π c₁ c₂ τ) (c 0) = 2 := by
  have hV : IsOpen {x : ℂ × ℂ | ‖x.1‖ < 2 ∧ ‖x.1 * x.2‖ < 2} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt (continuous_fst.mul continuous_snd).norm continuous_const)
  have hh : ∀ y, DifferentiableAt ℝ (height τ) y := fun y =>
    (contDiff_height τ).differentiable (by simp) y
  refine ⟨fun x h₁ h₂ hx => ?_, ?_⟩
  · have hev : fn S π c₁ c₂ τ ∘ c =ᶠ[𝓝 x] fun y =>
        S.fn.toFun (S.chart 0) + k * height τ y := by
      filter_upwards [hV.mem_nhds ⟨h₁, h₂⟩] with y hy
      exact heq y hy.1.le hy.2.le
    have h0 : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) (fn S π c₁ c₂ τ ∘ c) x = 0 := by
      have hf : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℝ) (fn S π c₁ c₂ τ) (c x) :=
        (h.contMDiff_fn τ (c x)).mdifferentiableAt (by simp)
      have hc' : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) c x :=
        (hc x).contMDiffAt.mdifferentiableAt (by simp)
      rw [mfderiv_comp x hf hc', hx.2]
      rfl
    rw [mfderiv_eq_fderiv, hev.fderiv_eq, fderiv_const_add, fderiv_const_mul (hh x)] at h0
    exact eq_zero_of_fderiv_eq_zero hτ hd ((smul_eq_zero.1 h0).resolve_left hk)
  · obtain ⟨φ, hφ0, hφ00, hφs, hφs', hφ⟩ := exists_morseCoordinates hτ
    set L : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] ℂ × ℂ := Kirby.toR4.symm
    set e : EuclideanSpace ℝ (Fin 4) → U.carrier := c ∘ φ.symm ∘ L
    have h0t : (0 : ℂ × ℂ) ∈ φ.target := hφ00 ▸ φ.map_source hφ0
    have hs0 : φ.symm 0 = 0 := (congrArg φ.symm hφ00.symm).trans (φ.left_inv hφ0)
    have he0 : e 0 = c 0 := by simp [e, hs0]
    let Φ : PartialDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ) ∞ :=
      { φ.symm.toPartialEquiv with
        open_source := φ.open_target
        open_target := φ.open_source
        contMDiffOn_toFun := hφs'.contMDiffOn
        contMDiffOn_invFun := hφs.contMDiffOn }
    have hloc : IsLocalDiffeomorphAt (𝓡 4) (𝓡∂ 4) ∞ e 0 := by
      have h₁ : IsLocalDiffeomorphAt (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞ L 0 :=
        L.toDiffeomorph.isLocalDiffeomorph 0
      have h₂ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ φ.symm (L 0) :=
        ⟨Φ, show L 0 ∈ φ.target by simpa using h0t, fun _ _ => rfl⟩
      exact (h₁.comp _ _ h₂).comp _ _ (hc _)
    set a : ℝ := S.fn.toFun (S.chart 0) + k * -τ
    set w : Fin 4 → ℝ := ![-k, -k, k, k]
    have hw : ∀ i, w i ≠ 0 := fun i => by fin_cases i <;> simp [w, hk]
    have hev : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)),
        (fn S π c₁ c₂ τ ∘ e) v = Export.Manifold.DiagQuadratic.quad w v + a := by
      have hsc : ContinuousAt (fun v => φ.symm (L v)) 0 :=
        ContinuousAt.comp (g := φ.symm) (by simpa using φ.continuousAt_symm h0t)
          L.continuous.continuousAt
      have hmem : φ.symm (L 0) ∈ {x : ℂ × ℂ | ‖x.1‖ < 2 ∧ ‖x.1 * x.2‖ < 2} := by simp [hs0]
      filter_upwards [L.continuous.continuousAt.preimage_mem_nhds
          (φ.open_target.mem_nhds (by simpa using h0t)),
        hsc.preimage_mem_nhds (hV.mem_nhds hmem)] with v hv hv'
      show fn S π c₁ c₂ τ (c (φ.symm (L v))) = _
      rw [heq _ hv'.1.le hv'.2.le, hφ _ (φ.map_target hv), φ.right_inv hv,
        Export.Manifold.DiagQuadratic.quad_apply, Fin.sum_univ_four]
      have h1 : ‖(L v).1‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        show v 0 * v 0 + v 1 * v 1 = _
        ring
      have h2 : ‖(L v).2‖ ^ 2 = v 2 ^ 2 + v 3 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        show v 2 * v 2 + v 3 * v 3 = _
        ring
      rw [h1, h2]
      simp [w, a]
      ring
    have hi4 : (𝓡 4).IsInteriorPoint (0 : EuclideanSpace ℝ (Fin 4)) :=
      BoundarylessManifold.isInteriorPoint
    have hie : (𝓡∂ 4).IsInteriorPoint (e 0) := (hloc.isInteriorPoint_iff (by simp)).1 hi4
    have hq := Export.Manifold.DiagQuadratic.isNondegenerateCriticalPointB_quad w hw
    have hn : Manifold.IsNondegenerateCriticalPointB (𝓡∂ 4) (fn S π c₁ c₂ τ) (e 0) := by
      refine (Manifold.isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt hloc
        (Eventually.of_forall fun y => h.contMDiff_fn τ y) hi4 hie).1 ?_
      exact (Manifold.isNondegenerateCriticalPoint_congr_add_const hi4
        ((Export.Manifold.DiagQuadratic.contMDiff_quad w).contMDiffAt.of_le (by norm_cast))
        hev).2 hq
    refine ⟨he0 ▸ hn, ?_⟩
    rw [← he0, ← Manifold.morseIndex_comp_of_isLocalDiffeomorphAt hloc (h.contMDiff_fn τ _)
      hn.2.1 hi4 hie, Manifold.morseIndex_congr_add_const hev,
      Export.Manifold.DiagQuadratic.morseIndexB_quad]
    rcases lt_or_gt_of_ne hk with hk' | hk'
    · rw [show {i : Fin 4 | w i < 0} = {2, 3} by
        ext i; fin_cases i <;> simp [w, hk', hk'.le]]
      exact ncard_pair (by decide)
    · rw [show {i : Fin 4 | w i < 0} = {0, 1} by
        ext i; fin_cases i <;> simp [w, hk', hk'.le]]
      exact ncard_pair (by decide)

/-- **The Morse function of the blow-up.** -/
theorem exists_morseFunction {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1 / 6)
    (hd : ∀ t, 0 < deriv (raised τ) t) :
    ∃ F : BordismB.AdaptedMorseFunction U, F.toFun = fn S π c₁ c₂ τ ∧
      {p | Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun p} = {c₁ 0, c₂ 0} ∧
      (∀ p, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun p →
        Manifold.morseIndexB (𝓡∂ 4) F.toFun p = 2) ∧
      F.toFun (c₁ 0) = S.fn.toFun (S.chart 0) - S.scale * τ ∧
      F.toFun (c₂ 0) = S.fn.toFun (S.chart 0) + S.scale * τ := by
  set G := fn S π c₁ c₂ τ
  set c := S.fn.toFun (S.chart 0)
  have hs := S.scale_pos
  obtain ⟨hcrit₁, hnd₁, hidx₁⟩ := h.critical_chart hτ hd h.isLocalDiffeomorph_left hs.ne'
    fun x h₁ h₂ => h.fn_left_of_lt τ h₁ h₂
  obtain ⟨hcrit₂, hnd₂, hidx₂⟩ := h.critical_chart hτ hd h.isLocalDiffeomorph_right
    (neg_ne_zero.2 hs.ne') fun x h₁ h₂ => h.fn_right_of_lt τ h₁ h₂
  have hv₁ : G (c₁ 0) = c - S.scale * τ := by
    show fn S π c₁ c₂ τ (c₁ 0) = _
    rw [h.fn_left_of_lt τ (by simp) (by simp), height, sphereHeight, squared, raised_of_le]
    · simp
      ring
    · simp
  have hv₂ : G (c₂ 0) = c + S.scale * τ := by
    show fn S π c₁ c₂ τ (c₂ 0) = _
    rw [h.fn_right_of_lt τ (by simp) (by simp), height, sphereHeight, squared, raised_of_le]
    · simp
      rfl
    · simp
  -- over the bidisc
  set E₁ := π ⁻¹' (S.chart '' Metric.closedBall 0 1)
  have hE₁ : IsClosed E₁ :=
    (((isCompact_closedBall _ _).image S.isLocalDiffeomorph_chart.contMDiff.continuous).isClosed
      ).preimage h.contMDiff.continuous
  have hcharts : ∀ p ∈ E₁, ∃ x : ℂ × ℂ, ‖x.1‖ ≤ 1 ∧ ‖x.1 * x.2‖ ≤ 1 ∧
      (p = c₁ x ∨ p = c₂ x) := by
    rintro p ⟨z, hz, hzp⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hz
    have : p ∈ range c₁ ∪ range c₂ := h.range_union.ge ⟨z, hzp⟩
    rcases this with ⟨⟨l, u⟩, rfl⟩ | ⟨⟨l, u⟩, rfl⟩
    · rw [h.map_left] at hzp
      obtain rfl := S.injective_chart hzp
      exact ⟨(l, u), hz.1, hz.2, Or.inl rfl⟩
    · rw [h.map_right] at hzp
      obtain rfl := S.injective_chart hzp
      exact ⟨(l, u), hz.2, hz.1, Or.inr rfl⟩
  have hIoo : ∀ p ∈ E₁, G p ∈ Ioo (0 : ℝ) 1 ∧ S.fn.toFun (π p) ∈ Ioo (0 : ℝ) 1 := by
    intro p hp
    refine ⟨?_, ?_⟩
    · obtain ⟨x, h₁, h₂, hx⟩ := hcharts p hp
      obtain ⟨hb, hb'⟩ := S.value_bounds
      have hsq : squared x ≤ 2 := by
        rw [squared, mul_add, mul_one, ← mul_pow, ← norm_mul]
        nlinarith [pow_le_pow_left₀ (norm_nonneg x.1) h₁ 2,
          pow_le_pow_left₀ (norm_nonneg (x.1 * x.2)) h₂ 2]
      obtain ⟨hl, hu⟩ := abs_le.1 ((abs_height_le hτ x).trans (add_le_add hsq hτ'))
      rcases hx with rfl | rfl
      · show fn S π c₁ c₂ τ _ ∈ _
        rw [h.fn_left_of_lt τ (by linarith) (by linarith)]
        constructor <;> nlinarith
      · show fn S π c₁ c₂ τ _ ∈ _
        rw [h.fn_right_of_lt τ (by linarith) (by linarith)]
        constructor <;> nlinarith
    · obtain ⟨z, -, hzp⟩ := hp
      rw [← hzp]
      exact S.fn_chart_mem_Ioo z
  have hend : ∀ {K : BordismB.ClosedOrientedManifold 3}
      {cW : EuclideanHalfSpace 1 × K.carrier → W.carrier}
      {cU : EuclideanHalfSpace 1 × K.carrier → U.carrier} {a : ℝ}, a ∉ Ioo (0 : ℝ) 1 →
      S.fn.toFun ⁻¹' {a} = cW '' {q | q.1.1 0 = 0} →
      (∃ ε > (0 : ℝ), ∀ q, q.1.1 0 < ε → π (cU q) = cW q) →
      G ⁻¹' {a} = cU '' {q | q.1.1 0 = 0} := by
    intro K cW cU a ha hW ⟨ε, hε, hπ⟩
    have hne : ∀ p, S.fn.toFun (π p) = a → π p ≠ S.chart 0 := fun p hp e =>
      ha (hp ▸ e ▸ S.fn_chart_mem_Ioo 0)
    have hiff : ∀ p, G p = a ↔ S.fn.toFun (π p) = a := fun p => by
      by_cases hp : p ∈ E₁
      · exact iff_of_false (fun e => ha (e ▸ (hIoo p hp).1)) fun e => ha (e ▸ (hIoo p hp).2)
      · show fn S π c₁ c₂ τ p = a ↔ _
        rw [h.fn_of_notMem τ hp]
    ext p
    rw [mem_preimage, mem_singleton_iff, hiff]
    constructor
    · intro hp
      obtain ⟨q, hq, hqp⟩ := hW.le (show π p ∈ S.fn.toFun ⁻¹' {a} from hp)
      have hq' : π (cU q) = π p := (hπ q (by rw [show q.1.1 0 = 0 from hq]; exact hε)).trans hqp
      exact ⟨q, hq, h.injOn (by rw [mem_compl_iff, mem_preimage, hq']; exact hne p hp)
        (hne p hp) hq'⟩
    · rintro ⟨q, hq, rfl⟩
      have : cW q ∈ S.fn.toFun ⁻¹' {a} := hW.ge ⟨q, hq, rfl⟩
      rw [hπ q (by rw [show q.1.1 0 = 0 from hq]; exact hε)]
      exact this
  have hcrit : ∀ p, Manifold.IsCriticalPoint (𝓡∂ 4) G p → p = c₁ 0 ∨ p = c₂ 0 := by
    intro p hp
    by_cases hpE : p ∈ E₁
    · obtain ⟨x, h₁, h₂, rfl | rfl⟩ := hcharts p hpE
      · exact Or.inl (by rw [hcrit₁ x (by linarith) (by linarith) hp])
      · exact Or.inr (by rw [hcrit₂ x (by linarith) (by linarith) hp])
    · have hne : π p ≠ S.chart 0 := fun e => hpE ⟨0, by simp, e.symm⟩
      have hev : G =ᶠ[𝓝 p] S.fn.toFun ∘ π := by
        filter_upwards [hE₁.isOpen_compl.mem_nhds hpE] with q hq
        exact h.fn_of_notMem τ hq
      have := (Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt
        (h.isLocalDiffeomorphAt p hne) (S.fn.contMDiff_toFun.mdifferentiableAt (by simp))).1
          ((Manifold.isCriticalPoint_congr_of_eventuallyEq hev).1 hp)
      exact absurd (S.eq_of_isCriticalPoint _ this) hne
  let F : BordismB.AdaptedMorseFunction U :=
    { toFun := G
      contMDiff_toFun := h.contMDiff_fn τ
      preimage_zero := hend (by simp) S.fn.preimage_zero h.inCollar
      preimage_one := hend (by simp) S.fn.preimage_one h.outCollar
      mem_Icc := fun p => by
        by_cases hp : p ∈ E₁
        · exact Ioo_subset_Icc_self (hIoo p hp).1
        · show fn S π c₁ c₂ τ p ∈ _
          rw [h.fn_of_notMem τ hp]
          exact S.fn.mem_Icc _
      nondegenerate := fun p hp => by
        rcases hcrit p hp with rfl | rfl
        · exact hnd₁
        · exact hnd₂
      isInteriorPoint := fun p hp => by
        rcases hcrit p hp with rfl | rfl
        · exact ((h.isLocalDiffeomorph_left 0).isInteriorPoint_iff (by simp)).1
            BoundarylessManifold.isInteriorPoint
        · exact ((h.isLocalDiffeomorph_right 0).isInteriorPoint_iff (by simp)).1
            BoundarylessManifold.isInteriorPoint
      injOn := fun p hp q hq e => by
        have := mul_pos hs hτ
        rcases hcrit p hp with rfl | rfl <;> rcases hcrit q hq with rfl | rfl
        · rfl
        · rw [hv₁, hv₂] at e
          linarith
        · rw [hv₁, hv₂] at e
          linarith
        · rfl }
  refine ⟨F, rfl, ?_, fun p hp => ?_, hv₁, hv₂⟩
  · refine Subset.antisymm (fun p hp => hcrit p hp) ?_
    rintro p (rfl | rfl)
    · exact hnd₁.2.1
    · exact hnd₂.2.1
  · rcases hcrit p hp with rfl | rfl
    · exact hidx₁
    · exact hidx₂

end IsBlowUp

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
