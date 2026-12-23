/-
The parallels of the core of a handle slide in the boxes along it.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.SlideArcs

/-!
# The parallels of the core in the boxes

In the thin boxes along the core of a handle slide the parallels of the core are vertical lines.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings.IsThin.frameFigure_eq`: the
  ribbons of a parallel in a box.
-/

open Set Function Filter Topology RibbonGraphB FurtherNotions.KirbySlide
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide

variable {s t : ℕ} {V : OneHandlebody s t} {S : V.StraightSlide} {y σ l : ℝ}

/-- The tube drawn in space along a band. -/
theorem hasFDerivAt_drawn_band (hl : (0, y, l) ∈ S.free) {x m : ℝ} (hx : σ * x + m = l) :
    HasFDerivAt (fun q : ℝ × ℝ => S.drawn (q.2, y, σ * q.1 + m))
      ((fderiv ℝ S.drawn (0, y, l)).comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (σ • ContinuousLinearMap.fst ℝ ℝ ℝ)))) (x, 0) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q.2, y, σ * q.1 + m))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (σ • ContinuousLinearMap.fst ℝ ℝ ℝ))) (x, 0) :=
    hasFDerivAt_snd.prodMk ((hasFDerivAt_const y _).prodMk
      ((hasFDerivAt_fst.const_mul σ).add_const m))
  refine HasFDerivAt.comp (x, (0 : ℝ)) (g := S.drawn) ?_ h1
  rw [hx]
  exact ((contDiffOn_drawn.contDiffAt (isOpen_free.mem_nhds hl)).differentiableAt
    (by simp)).hasFDerivAt

/-- The frames of the parallels of the core. -/
theorem isFrame_drawn (hσ : σ * σ = 1) (hl : (0, y, l) ∈ S.free) :
    V.region.IsFrame id (S.parallel (3 / 4 - y) σ) (S.drawn (0, y, l))
      (fderiv ℝ S.drawn (0, y, l) (0, 0, σ)) (fderiv ℝ S.drawn (0, y, l) (1, 0, 0)) := by
  have hx : σ * (σ * l) + 0 = l := by rw [← mul_assoc, hσ, one_mul, add_zero]
  have h1 := hasFDerivAt_drawn_band hl hx
  have h2 : ((0 : ℝ), y, σ * (σ * l) + 0) = (0, y, l) := by rw [hx]
  have hA : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.2, y, σ * q.1 + 0) := by fun_prop
  refine ⟨0, σ * l, fun q => S.drawn (q.2, y, σ * q.1 + 0), ?_, ?_, congrArg S.drawn h2, ?_, ?_⟩
  · refine ContDiffAt.comp (σ * l, (0 : ℝ)) (g := S.drawn) ?_ hA.contDiffAt
    rw [h2]
    exact contDiffOn_drawn.contDiffAt (isOpen_free.mem_nhds hl)
  · have h3 := hA.continuous.tendsto (σ * l, (0 : ℝ))
    rw [h2] at h3
    filter_upwards [h3.eventually (isOpen_free.mem_nhds hl)] with q hq
    have h4 := drawn_mem_trace (q := (q.2, y, σ * q.1 + 0)) hq
    rw [tube, add_zero] at h4
    rwa [add_zero]
  · rw [h1.fderiv]
    simp
  · rw [h1.fderiv]
    simp

namespace Crossings

variable {C : S.Crossings} {L : Fin (C.count + 1) → ℝ × ℝ × ℝ → ℝ} {ε : ℝ}
  {Ψ : Fin (C.count + 1) → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The frames of a parallel of the core in a thin box. -/
theorem IsThin.exists_of_isFrame (h : C.IsThin L ε Ψ) {k : Fin (C.count + 1)}
    (hy : y ∈ Icc (0 : ℝ) 1) {p τ ν : Space}
    (hp : V.region.IsFrame id (S.parallel (3 / 4 - y) σ) p τ ν)
    (hk : toCube V.height p ∈ Ψ k '' Icc 0 1) :
    ∃ x ∈ Icc (0 : ℝ) 1, p = S.drawn (0, y, L k (0, y, x)) ∧
      τ = fderiv ℝ S.drawn (0, y, L k (0, y, x)) (0, 0, σ) ∧
      ν = fderiv ℝ S.drawn (0, y, L k (0, y, x)) (1, 0, 0) := by
  obtain ⟨i, x, c, hc, hf, rfl, rfl, rfl⟩ := hp
  obtain ⟨q, hq, hqp⟩ := hk
  have hfree := h.mem_free k q hq
  have h3 := drawn_mem_trace hfree
  have e1 : S.drawn (thin L k ε q) = c (x, 0) := LeftInverse.injective
    (fromCube_toCube V.height_pos) ((h.eq k q hq).self_of_nhds.symm.trans hqp)
  have hT := S.isPiece.isTube KirbySlide.boxVector.finrank_eq
  have hy' : |3 / 4 - y| < 1 := abs_lt.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩
  obtain ⟨h6, n, h7⟩ := hT.exists_eq_add
    ((thin L k ε q).2.2, 3 / 4 - (thin L k ε q).2.1, (thin L k ε q).1) (σ * x, 3 / 4 - y, 0)
    hfree.2.1 hfree.1 hy' (by simp) (by
      rw [e1] at h3
      exact h3.2.symm.trans hf.self_of_nhds.2)
  obtain ⟨h8, h9⟩ := Prod.mk.inj h6
  have h10 : thin L k ε q = (0, y, L k (0, y, q.2.2)) := by
    have h11 : ε * (q.1 - 1 / 2) = 0 := h9.symm
    have h12 : q.2.1 = y := by
      have h13 : 3 / 4 - y = 3 / 4 - q.2.1 := h8
      linarith
    rw [thin, h11, h12]
  rw [h10] at hfree h7 e1
  have hx : σ * x + -n = L k (0, y, q.2.2) := by linarith [h7]
  have h1 := hasFDerivAt_drawn_band hfree hx
  have h2 : c =ᶠ[𝓝 (x, 0)] fun q => S.drawn (q.2, y, σ * q.1 + -n) := by
    have h3 : ∀ᶠ q in 𝓝 (x, (0 : ℝ)), c q ∈ V.cut (cutRadius fun _ => S.radius) :=
      hc.continuousAt.eventually ((V.cut _).isOpen.mem_nhds (e1 ▸ drawn_mem hfree))
    filter_upwards [h3, hf] with q h4 h5
    have h6 := hT.add_intCast (σ * q.1) (3 / 4 - y) q.2 (-n)
    rw [Int.cast_neg] at h6
    refine eq_drawn h4 ?_
    rw [tube, h6]
    exact h5
  refine ⟨q.2.2, ⟨hq.1.2.2, hq.2.2.2⟩, e1.symm, ?_, ?_⟩
  · rw [h2.fderiv_eq, h1.fderiv]
    simp
  · rw [h2.fderiv_eq, h1.fderiv]
    simp

/-- **The parallels of the core** are vertical lines in the boxes. -/
theorem IsThin.frameFigure_eq (h : C.IsThin L ε Ψ) (k : Fin (C.count + 1))
    (hy : y ∈ Icc (0 : ℝ) 1) (d : Bool) :
    {z | z ∈ frameFigure V.height () (V.region.IsFrame id (S.parallel (3 / 4 - y) (outward d))) ∧
      z.1 ∈ Ψ k '' Icc 0 1} = {z | ∃ x ∈ Icc (0 : ℝ) 1, ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ γ : ℝ,
        z = (Ψ k (1 / 2, y, x), fderiv ℝ (Ψ k) (1 / 2, y, x) (0, 0, outward d * α),
          fderiv ℝ (Ψ k) (1 / 2, y, x) (β, 0, γ), ())} := by
  have hσ := outward_mul_self d
  set σ := outward d
  -- the derivative of a box
  have key : ∀ x ∈ Icc (0 : ℝ) 1, ∃ l > (0 : ℝ), ∃ l' : ℝ, (0, y, L k (0, y, x)) ∈ S.free ∧
      Ψ k (1 / 2, y, x) = toCube V.height (S.drawn (0, y, L k (0, y, x))) ∧
      ∀ β γ, fderiv ℝ (Ψ k) (1 / 2, y, x) (β, 0, γ) =
        (ε * β) • fderiv ℝ (toCube V.height) (S.drawn (0, y, L k (0, y, x)))
          (fderiv ℝ S.drawn (0, y, L k (0, y, x)) (1, 0, 0)) +
        (σ * (l' * β + l * γ)) • fderiv ℝ (toCube V.height) (S.drawn (0, y, L k (0, y, x)))
          (fderiv ℝ S.drawn (0, y, L k (0, y, x)) (0, 0, σ)) := by
    intro x hx
    have hq : ((1 / 2 : ℝ), y, x) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
      ⟨⟨by norm_num, hy.1, hx.1⟩, ⟨by norm_num, hy.2, hx.2⟩⟩
    have h0 : thin L k ε (1 / 2, y, x) = (0, y, L k (0, y, x)) := by simp [thin]
    have hpos := h.deriv_pos k _ hq
    have hfree := h.mem_free k _ hq
    have hev := h.eq k _ hq
    simp only [sub_self, mul_zero] at hpos
    rw [h0] at hfree
    refine ⟨_, hpos, fderiv ℝ (L k) (0, y, x) (ε, 0, 0), hfree, hev.self_of_nhds.trans ?_, ?_⟩
    · rw [comp_apply, comp_apply, h0]
    intro β γ
    have hL : HasFDerivAt (L k) (fderiv ℝ (L k) (0, y, x)) (0, y, x) := by
      refine DifferentiableAt.hasFDerivAt (by_contra fun h1 => hpos.ne' ?_)
      rw [fderiv_zero_of_not_differentiableAt h1, zero_apply]
    let B : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
      (ε • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have hB : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (ε * (q.1 - 1 / 2), q.2)) B (1 / 2, y, x) :=
      ((hasFDerivAt_fst.sub_const _).const_mul ε).prodMk hasFDerivAt_snd
    have hL' : HasFDerivAt (L k) (fderiv ℝ (L k) (0, y, x))
        (ε * (((1 / 2 : ℝ), y, x).1 - 1 / 2), ((1 / 2 : ℝ), y, x).2) := by simpa using hL
    have hthin : HasFDerivAt (thin L k ε) (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp B).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          ((fderiv ℝ (L k) (0, y, x)).comp B))) (1 / 2, y, x) :=
      hB.fst.prodMk (hasFDerivAt_snd.fst.prodMk (HasFDerivAt.comp (1 / 2, y, x) hL' hB))
    have hd := ((contDiffOn_drawn.contDiffAt (isOpen_free.mem_nhds hfree)).differentiableAt
      (by simp)).hasFDerivAt
    have hc := ((contDiff_toCube V.height).differentiable (by simp)
      (S.drawn (0, y, L k (0, y, x)))).hasFDerivAt
    have hcd := HasFDerivAt.comp (0, y, L k (0, y, x)) hc hd
    rw [← h0] at hcd
    rw [hev.fderiv_eq, ← comp_assoc, (HasFDerivAt.comp (1 / 2, y, x) hcd hthin).fderiv, h0]
    have e : B (β, 0, γ) = β • (ε, 0, 0) + γ • (0, 0, 1) := by simp [B, mul_comm]
    simp only [← map_smul, ← map_add, ContinuousLinearMap.comp_apply]
    congr 2
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, e, map_add, map_smul]
    simp [mul_right_comm σ _ σ, hσ, mul_comm]
  ext z
  constructor
  · rintro ⟨⟨p, τ, ν, hp, a, ha, b, hb, m, rfl⟩, hk⟩
    obtain ⟨x, hx, rfl, rfl, rfl⟩ := h.exists_of_isFrame hy hp hk
    obtain ⟨l, hl, l', hfree, h1, h2⟩ := key x hx
    refine ⟨x, hx, a / l, by positivity, b / ε, div_pos hb h.pos, (σ * m - l' * (b / ε)) / l, ?_⟩
    rw [h1, h2, h2, mul_div_cancel₀ _ h.pos.ne', mul_div_cancel₀ _ hl.ne', add_sub_cancel,
      ← mul_assoc σ σ, hσ, one_mul, mul_zero, mul_zero, zero_smul, zero_add, zero_add]
    have e : σ * (l * (σ * (a / l))) = a := by
      rw [mul_left_comm σ l, ← mul_assoc σ σ, hσ, one_mul, mul_div_cancel₀ _ hl.ne']
    rw [e]
  · rintro ⟨x, hx, α, hα, β, hβ, γ, rfl⟩
    obtain ⟨l, hl, l', hfree, h1, h2⟩ := key x hx
    refine ⟨⟨_, _, _, isFrame_drawn hσ hfree, l * α, by positivity, ε * β, mul_pos h.pos hβ,
      σ * (l' * β + l * γ), ?_⟩, ⟨_, ⟨⟨by norm_num, hy.1, hx.1⟩, ⟨by norm_num, hy.2, hx.2⟩⟩, rfl⟩⟩
    have e : σ * (l' * 0 + l * (σ * α)) = l * α := by
      rw [mul_zero, zero_add, mul_left_comm σ l, ← mul_assoc σ σ, hσ, one_mul]
    rw [h1, h2, h2, e, mul_zero, zero_smul, zero_add]

end Crossings

end FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide

end
