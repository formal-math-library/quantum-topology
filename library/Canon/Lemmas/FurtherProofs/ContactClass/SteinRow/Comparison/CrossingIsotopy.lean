/-
An isotopy that straightens the crossing of a strip with a curve of its page.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.StripSlide
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.CurveCrossings
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.StripPage

/-!
# The crossing of a strip with a curve

A curve of a page crosses a strip once at each height.  An isotopy that keeps the pages moves the
strip so that the curve meets the level arc and the climbing arc of the strip in their common point
only, at half its time, where the arcs are given lines.

## Main results

* `FurtherProofs.ContactClass.exists_supportedFamily_bend`: bends of a vertical line to a graph.
* `FurtherProofs.ContactClass.exists_isotopy_crossing`: the isotopy.

Route: a horizontal bend makes the curve vertical in the strip; then the strip slides along it.
-/

open Set Function Filter Topology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- **Horizontal bends.**  A family of the plane that moves the points horizontally, with support in
the box, carries the middle half of a vertical line to a graph over it, by a translation near each
height. -/
theorem exists_supportedFamily_bend {m : ℝ → ℝ}
    (hm : ∀ v ∈ Ioo (-1 : ℝ) 1, ContDiffAt ℝ ∞ m v ∧ m v ∈ Ioo (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ Θ : ℝ → ℝ × ℝ → ℝ × ℝ, Manifold.IsSupportedFamily (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) Θ ∧
      (∀ t p, (Θ t p).2 = p.2) ∧ ∀ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ᶠ p in 𝓝 (x, v),
        Θ 1 p = (p.1 + (m p.2 - x), p.2) := by
  let f : ℝ → ℝ × ℝ → ℝ × ℝ := fun s p => (p.1 + s * (m p.2 - x), p.2)
  have hI : Icc (-1 / 2 : ℝ) (1 / 2) ⊆ Ioo (-1) 1 := fun v hv =>
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hder : ∀ s : ℝ, ∀ p : ℝ × ℝ, p.2 ∈ Ioo (-1 : ℝ) 1 → Bijective (fderiv ℝ (f s) p) := by
    intro s p hp
    have h1 := ((hm _ hp).1.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt p
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have h2 := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).add
      ((h1.sub_const x).const_mul s)).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
    have h3 : fderiv ℝ (f s) p = _ := h2.fderiv
    rw [h3]
    constructor
    · intro a b hab
      obtain ⟨h4, h5⟩ := Prod.ext_iff.1 hab
      simp at h4 h5
      rw [h5] at h4
      exact Prod.ext (by linarith) h5
    · intro b
      refine ⟨(b.1 - s * (deriv m p.2 * b.2), b.2), Prod.ext ?_ ?_⟩ <;> simp
  obtain ⟨Θ, τ, hΘ, hside, -, -, hτ1, -, hΘf⟩ := Manifold.exists_supportedFamily_extending
    (K := {x} ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)) (W := univ ×ˢ Ioo (-1 : ℝ) 1) (V := ∅) (f := f)
    (O := Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) (isCompact_singleton.prod isCompact_Icc)
    (isOpen_univ.prod isOpen_Ioo) (prod_mono (subset_univ _) hI) (by
      rintro ⟨s, p⟩ ⟨-, -, hp⟩
      have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => m q.2.2) (s, p) :=
        (hm _ hp).1.comp (s, p) (by fun_prop)
      have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.1 * (m q.2.2 - x)) (s, p) :=
        contDiffAt_fst.mul (h1.sub contDiffAt_const)
      exact (ContDiffAt.prodMk (ContDiffAt.add (by fun_prop) h2) (by fun_prop)).contDiffWithinAt)
    (fun p _ => by simp [f]) (isOpen_Ioo.prod isOpen_Ioo) isOpen_empty (fun s y hy => hy.1.elim)
    (fun s _ p hp q hq hpq => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpq
      exact Prod.ext (hp.1.trans hq.1.symm) h2)
    (fun s _ p hp => hder s p (hI hp.2))
    (fun s hs p hp => Or.inl ⟨by
      show p.1 + s * (m p.2 - x) ∈ Ioo (0 : ℝ) 1
      rw [show p.1 = x from hp.1]
      exact (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem hx (hm _ (hI hp.2)).2 hs, hI hp.2⟩)
  refine ⟨Θ, hΘ, fun t p => ?_, fun v hv => ?_⟩
  · have h1 := hside (ContinuousLinearMap.snd ℝ ℝ ℝ) p.2 (0, 1) (by simp) (by
      have h2 := ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
      have h3 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      rwa [h3, mul_one]) (fun r _ y _ => Iff.rfl) t p
    simp only [ContinuousLinearMap.coe_snd', sub_self, sign_zero, sign_eq_zero_iff] at h1
    linarith
  · have hxv : (x, v) ∈ {x} ×ˢ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨rfl, hv⟩
    have h1 := hΘf.filter_mono (nhds_le_nhdsSet hxv)
    filter_upwards [h1] with p hp
    rw [hp, hτ1]
    simp [f]

/-- The climbing arc is smooth. -/
theorem contDiff_climb : ContDiff ℝ ∞ climb :=
  contDiff_stripHeight.comp (by fun_prop)

/-- The climbing arc is steep. -/
theorem deriv_climb_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < deriv climb s := by
  have hp := Real.pi_pos
  have h1 : HasDerivAt (fun s : ℝ => -Real.cos (Real.pi * s) / 2)
      (Real.pi * Real.sin (Real.pi * s) / 2) s := by
    have h2 := (((hasDerivAt_id s).const_mul Real.pi).cos.neg).div_const 2
    refine h2.congr_deriv ?_
    simp
    ring
  have h3 : HasDerivAt climb (2 / Real.pi * (1 / (1 + (-Real.cos (Real.pi * s) / 2) ^ 2) *
      (Real.pi * Real.sin (Real.pi * s) / 2))) s := h1.arctan.const_mul (2 / Real.pi)
  rw [h3.deriv]
  have h4 : 0 < Real.sin (Real.pi * s) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hp hs.1) (by nlinarith [hs.2])
  positivity

/-- The sign of a triple whose first two vectors are changed in their plane. -/
theorem IsPositiveTriple.smul_smul_add {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} {x : M} {u v w : TangentSpace (𝓡 3) x}
    (h : IsPositiveTriple o x u v w) {a b : ℝ} (hab : 0 < a * b) (c : ℝ) :
    IsPositiveTriple o x (a • u) (c • u + b • v) w := by
  obtain ⟨e, he, hpos⟩ := h
  refine ⟨e, he, ?_⟩
  have h1 : e.det ![a • u, c • u + b • v, w] = a * b * e.det ![u, v, w] := by
    simp only [Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply]
    simp
    ring
  rw [h1]
  exact mul_pos hab hpos

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The crossing of a strip with a curve.**  A curve of a page crosses a strip once at each
height.  Then an isotopy that keeps the pages moves the strip so that the curve meets the level arc
and the climbing arc in their common point only, at half its time, and so that the arcs are given
lines there. -/
theorem exists_isotopy_crossing {B : Set M} (hB : IsClosed B) {π : M → ℂ}
    (hsm : ∀ x ∉ B, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ)
    (hγ' : ∀ u, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ) ≠ 0) (hpage : ∀ u, π (γ u) = -1 ∧ γ u ∉ B)
    (hinj : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, γ u = γ v → u = v) {f : ℝ × ℝ → M}
    -- the strip
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ f (Ioo 0 1 ×ˢ Ioo (-1) 1))
    (hf' : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f p))
    (hfi : InjOn f (Icc 0 1 ×ˢ Icc (-1) 1))
    (hfπ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, π (f p) = -1 ∧ f p ∉ B)
    (hfB : ∀ v ∈ Icc (-1 : ℝ) 1, f (0, v) ∈ B ∧ f (1, v) ∈ B)
    (hfo : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, ∃ v : TangentSpace (𝓡 3) (f p),
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (f p) v) = -Complex.I ∧
        IsPositiveTriple o (f p) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f p ((1 : ℝ), (0 : ℝ)))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f p ((0 : ℝ), (1 : ℝ))) v) {m τ ν : ℝ → ℝ}
    (hm : CrossesOnce f γ m τ ν)
    -- the lines
    {E : ℝ × ℝ → M}
    (hE : ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ E p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) E p) ∧ π (E p) = -1 ∧ E p ∉ B)
    (hEo : ∀ v : TangentSpace (𝓡 3) (E (1 / 2, 0)),
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (E (1 / 2, 0)) v) = -Complex.I →
        IsPositiveTriple o (E (1 / 2, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) E (1 / 2, 0) ((1 : ℝ), (0 : ℝ)))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) E (1 / 2, 0) ((0 : ℝ), (1 : ℝ))) v)
    {e c h : ℝ} (he : 0 < e) (hEγ : ∀ᶠ u in 𝓝 (0 : ℝ), γ (1 / 2 + u) = E (1 / 2, e * u))
    (hc : 0 < c) (hh : |h| < 1 / 4) {N : Set M} (hN : IsOpen N)
    (hfN : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, f p ∈ N)
    (hγN : ∀ u ∈ uIcc (τ (stripHeight h)) (1 / 2), γ u ∈ N) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ t, ∀ x ∉ N, ψ t x = x) ∧ (∀ t, ∀ x ∈ B, ψ t x = x) ∧
      (∀ t, ∀ x ∉ B, ψ t x ∉ B ∧ π (ψ t x) = π x) ∧
      ψ 1 (f (crossTime h, stripHeight h)) = γ (1 / 2) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        ψ 1 (f (s, v)) ∈ γ '' Icc 0 1 ↔ s = crossTime h) ∧
      ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), (E p ∈ ψ 1 '' levelArc f h ↔ p.2 = 0) ∧
        (E p ∈ ψ 1 '' climbingArc f ↔ p.2 = c * (p.1 - 1 / 2)) := by
  set R : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo (-1) 1 with hR
  have hRo : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  have hRI : R ⊆ Icc 0 1 ×ˢ Icc (-1) 1 := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  set x := crossTime h
  set v₀ := stripHeight h
  have hx : x ∈ Ioo (0 : ℝ) 1 :=
    Ioo_subset_Ioo (by norm_num) (by norm_num) (crossTime_mem hh)
  have hxv : climb x = v₀ := climb_crossTime hh
  have hv₀ : v₀ ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    have h1 := abs_lt.1 (abs_stripHeight_lt_half (hh.trans (by norm_num)))
    exact ⟨by linarith, h1.2.le⟩
  have hI : Icc (-1 / 2 : ℝ) (1 / 2) ⊆ Ioo (-1) 1 := fun v hv =>
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hxR : (x, v₀) ∈ R := ⟨hx, hI hv₀⟩
  -- the strip is bent so that the curve is vertical in it
  obtain ⟨Θ, hΘ, hΘ2, hΘx⟩ := exists_supportedFamily_bend
    (fun v hv => ⟨hm.contDiffAt v hv, (hm.mem v hv).1⟩) hx
  have hΘv : ∀ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), Θ 1 (x, v) = (m v, v) := fun v hv => by
    rw [(hΘx v hv).self_of_nhds]
    simp
  obtain ⟨C, hC, hCR, hΘC⟩ := hΘ.2.2.2
  obtain ⟨ψ, hψ, hψN, hψB, hψπ, hψf⟩ := exists_isotopy_of_page hB hsm (ι := Unit) (f := fun _ => f)
    hRo (fun _ => hf) (fun _ => hf') (fun _ => hfi.mono hRI) (fun _ => hfπ)
    (fun i j h => absurd (Subsingleton.elim i j) h) hC hCR hΘ.1 hΘ.2.1 hΘ.bijective
    hΘ.bijective_fderiv hΘC hN fun _ => image_subset_iff.2 fun p hp => hfN p (hCR hp)
  -- local coordinates in which the arcs are lines
  set b := τ v₀
  obtain ⟨hb, hνb⟩ : ν b = v₀ ∧ deriv ν b ≠ 0 := hm.height v₀ (hI hv₀)
  have hνγ : ∀ᶠ u in 𝓝 b, ContDiffAt ℝ ∞ ν u ∧ γ u = f (m (ν u), ν u) :=
    hm.eventually_eq v₀ (hI hv₀)
  obtain ⟨η, hηx, hη, -⟩ := exists_localInverse (g := climb) (x := x)
    (Eventually.of_forall fun s => contDiff_climb.contDiffAt) (deriv_climb_pos hx).ne'
  rw [hxv] at hηx hη
  let A : ℝ × ℝ → ℝ × ℝ := fun p => (η (ν (b + c * (p.1 - 1 / 2))), ν (b + p.2))
  let G : ℝ × ℝ → ℝ × ℝ := fun p => ((A p).1 + (m (A p).2 - x), (A p).2)
  set p₀ : ℝ × ℝ := (1 / 2, 0)
  have hb1 : Tendsto (fun p : ℝ × ℝ => b + c * (p.1 - 1 / 2)) (𝓝 p₀) (𝓝 b) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => b + c * (p.1 - 1 / 2)).tendsto' _ _ (by simp [p₀])
  have hb2 : Tendsto (fun p : ℝ × ℝ => b + p.2) (𝓝 p₀) (𝓝 b) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => b + p.2).tendsto' _ _ (by simp [p₀])
  have hνc : Tendsto ν (𝓝 b) (𝓝 v₀) := by
    have h1 := hνγ.self_of_nhds.1.continuousAt.tendsto
    rwa [hb] at h1
  have hA0 : A p₀ = (x, v₀) := by simp [A, p₀, hb, hηx]
  have hG0 : G p₀ = (m v₀, v₀) := by simp only [G, hA0]; simp
  have hAs : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ A p := by
    filter_upwards [hb1.eventually hνγ, hb2.eventually hνγ, (hνc.comp hb1).eventually hη]
      with p h1 h2 h3
    have h4 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ν (b + c * (p.1 - 1 / 2))) p :=
      h1.1.comp p (by fun_prop)
    exact (h3.1.comp p h4).prodMk (h2.1.comp p (by fun_prop))
  have hAc : Tendsto A (𝓝 p₀) (𝓝 (x, v₀)) := by
    have h1 := hAs.self_of_nhds.continuousAt.tendsto
    rwa [hA0] at h1
  have hGs : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ G p := by
    filter_upwards [hAs, hAc.eventually (hRo.mem_nhds hxR)] with p h1 h2
    have h3 : ContDiffAt ℝ ∞ (fun p => m (A p).2) p :=
      (hm.contDiffAt _ h2.2).comp p (contDiffAt_snd.comp p h1)
    exact ((contDiffAt_fst.comp p h1).add (h3.sub contDiffAt_const)).prodMk
      (contDiffAt_snd.comp p h1)
  have hGΘ : ∀ᶠ p in 𝓝 p₀, Θ 1 (A p) = G p := hAc.eventually (hΘx v₀ hv₀)
  have hGR : ∀ᶠ p in 𝓝 p₀, G p ∈ R := by
    refine hGs.self_of_nhds.continuousAt.eventually (hRo.mem_nhds ?_)
    rw [hG0]
    exact ⟨(hm.mem _ (hI hv₀)).1, hI hv₀⟩
  -- their derivatives
  obtain ⟨k, hk⟩ : ∃ k, HasDerivAt η k v₀ :=
    ⟨_, (hη.self_of_nhds.1.differentiableAt (by simp)).hasDerivAt⟩
  have hk0 : 0 < k := by
    have h1 : HasDerivAt climb (deriv climb x) (η v₀) := by
      rw [hηx]
      exact (contDiff_climb.differentiable (by simp) x).hasDerivAt
    have h2 := (h1.comp v₀ hk).unique
      ((hasDerivAt_id v₀).congr_of_eventuallyEq (hη.mono fun v hv => hv.2))
    exact pos_of_mul_pos_right (h2 ▸ one_pos) (deriv_climb_pos hx).le
  obtain ⟨n, hn⟩ : ∃ n, n = deriv ν b := ⟨_, rfl⟩
  have hν' : HasDerivAt ν n b := hn ▸ (hνγ.self_of_nhds.1.differentiableAt (by simp)).hasDerivAt
  have hn0 : n ≠ 0 := hn ▸ hνb
  obtain ⟨m', hm'⟩ : ∃ m', HasDerivAt m m' v₀ :=
    ⟨_, ((hm.contDiffAt _ (hI hv₀)).differentiableAt (by simp)).hasDerivAt⟩
  have hGd : ∀ w : ℝ × ℝ, fderiv ℝ G p₀ w = (k * (n * c) * w.1 + m' * n * w.2, n * w.2) := by
    have h1 : HasDerivAt (fun s : ℝ => b + c * (s - 1 / 2)) c (1 / 2) := by
      exact ((((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).const_mul c).const_add b).congr_deriv
        (mul_one c)
    have h2 : HasDerivAt (fun s => η (ν (b + c * (s - 1 / 2)))) (k * (n * c)) p₀.1 := by
      have h3 : HasDerivAt ν n (b + c * (1 / 2 - 1 / 2)) := by simpa using hν'
      have h4 : HasDerivAt η k (ν (b + c * (1 / 2 - 1 / 2))) := by simpa [hb] using hk
      exact h4.comp (1 / 2) (h3.comp (1 / 2) h1)
    have h5 : HasDerivAt (fun u => ν (b + u)) n p₀.2 := by
      have h3 : HasDerivAt ν n (b + 0) := by simpa using hν'
      exact (h3.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add b)).congr_deriv (mul_one n)
    have h6 : HasDerivAt (fun u => m (ν (b + u)) - x) (m' * n) p₀.2 := by
      have h4 : HasDerivAt m m' (ν (b + 0)) := by simpa [hb] using hm'
      exact (h4.comp (0 : ℝ) h5).sub_const x
    have h7 := ((h2.comp_hasFDerivAt p₀ (hasFDerivAt_fst (𝕜 := ℝ))).add
      (h6.comp_hasFDerivAt p₀ (hasFDerivAt_snd (𝕜 := ℝ)))).prodMk
        (h5.comp_hasFDerivAt p₀ (hasFDerivAt_snd (𝕜 := ℝ)))
    intro w
    rw [show fderiv ℝ G p₀ = _ from h7.fderiv]
    simp
  have ha0 : k * (n * c) ≠ 0 := mul_ne_zero hk0.ne' (mul_ne_zero hn0 hc.ne')
  have hGb : ∀ᶠ p in 𝓝 p₀, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) G p) := by
    refine Manifold.eventually_bijective_mfderiv (hGs.self_of_nhds.contMDiffAt.of_le (by simp)) ?_
    rw [mfderiv_eq_fderiv]
    have h1 : Injective (fderiv ℝ G p₀) := fun v w hvw => by
      rw [hGd, hGd] at hvw
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 hvw
      have h4 : v.2 = w.2 := mul_left_cancel₀ hn0 h3
      simp only [h4, add_left_inj] at h2
      exact Prod.ext (mul_left_cancel₀ ha0 h2) h4
    exact ⟨h1, (LinearMap.injective_iff_surjective (f := (fderiv ℝ G p₀).toLinearMap)).1 h1⟩
  let Φ : ℝ × ℝ → M := fun p => f (G p)
  have hfs : ∀ q ∈ R, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ f q := fun q hq =>
    hf.contMDiffAt (hRo.mem_nhds hq)
  have hΦd : ∀ p, G p ∈ R → ContDiffAt ℝ ∞ G p → ∀ w : ℝ × ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Φ p w : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f (G p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) G p w) :=
    fun p h1 h2 w => mfderiv_comp_apply (g := f) (f := G) p ((hfs _ h1).mdifferentiableAt (by simp))
      (h2.contMDiffAt.mdifferentiableAt (by simp)) w
  have hΦ : ∀ᶠ p in 𝓝 p₀, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ Φ p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Φ p) ∧ π (Φ p) = -1 ∧ Φ p ∉ B := by
    filter_upwards [hGs, hGR, hGb] with p h1 h2 h3
    refine ⟨(hfs _ h2).comp p h1.contMDiffAt, ?_, hfπ _ h2⟩
    rw [injective_iff_map_eq_zero]
    intro w hw
    exact (injective_iff_map_eq_zero _).1 h3.1 w
      ((injective_iff_map_eq_zero _).1 (hf' _ h2) _ ((hΦd p h2 h1 w).symm.trans hw))
  have hΦγ : ∀ᶠ u in 𝓝 (0 : ℝ), γ (b + u) = Φ (1 / 2, 1 * u) := by
    have h1 : Tendsto (fun u : ℝ => b + u) (𝓝 0) (𝓝 b) :=
      (continuous_const.add continuous_id).tendsto' 0 b (add_zero b)
    filter_upwards [h1.eventually hνγ] with u hu
    rw [hu.2]
    simp [Φ, G, A, hb, hηx]
  have hΦo : ∃ v : TangentSpace (𝓡 3) (Φ p₀),
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (Φ p₀) v) = -Complex.I ∧
        IsPositiveTriple o (Φ p₀) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Φ p₀ ((1 : ℝ), (0 : ℝ)))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Φ p₀ ((0 : ℝ), (1 : ℝ))) v := by
    obtain ⟨v, hv, hpos⟩ := hfo _ hGR.self_of_nhds
    refine ⟨v, hv, ?_⟩
    obtain ⟨D, hD⟩ : ∃ D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3),
      D = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f (G p₀) := ⟨_, rfl⟩
    have hat : ∀ u₁ u₂ w₁ w₂ : EuclideanSpace ℝ (Fin 3), w₁ = u₁ → w₂ = u₂ →
        IsPositiveTriple o (f (G p₀)) u₁ u₂ v → IsPositiveTriple o (f (G p₀)) w₁ w₂ v := by
      rintro _ _ _ _ rfl rfl h
      exact h
    have h1 : ∀ w : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Φ p₀ w : EuclideanSpace ℝ (Fin 3)) =
        (k * (n * c) * w.1 + m' * n * w.2) • D (1, 0) + (n * w.2) • D (0, 1) := fun w => by
      rw [← map_smul, ← map_smul, ← map_add, hD, hΦd p₀ hGR.self_of_nhds hGs.self_of_nhds w]
      refine congrArg _ ((congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ × ℝ => A w) mfderiv_eq_fderiv).trans
        ((hGd w).trans ?_))
      simp
    refine hat _ _ _ _ ((h1 _).trans ?_) ((h1 _).trans ?_) (hpos.smul_smul_add (a := k * (n * c))
      (b := n) ?_ (m' * n))
    · simp only [mul_one, mul_zero, add_zero, zero_smul, hD]
      rfl
    · simp only [mul_one, mul_zero, zero_add, hD]
      rfl
    · have := mul_pos (mul_pos hk0 hc) (mul_self_pos.2 hn0)
      linarith
  -- the slide along the curve
  have hbI := (hm.mem _ (hI hv₀)).2
  have hE0 : E p₀ = γ (1 / 2) := by
    have h1 := hEγ.self_of_nhds
    rwa [mul_zero, add_zero, eq_comm] at h1
  obtain ⟨χ, ⟨hχ, hχ0, -⟩, hχN, hχB, hχπ, hχγ, hχΦ⟩ := exists_isotopy_slide_strip (o := o) hB hsm hγ
    hγ' hpage hinj hΦ hE hΦo hEo hbI (b := 1 / 2) (by norm_num) one_pos hΦγ
    (θ := fun u => e * (u - 1 / 2)) (by fun_prop) (by simp) (by
      have h1 : HasDerivAt (fun u : ℝ => e * (u - 1 / 2)) e (1 / 2) :=
        (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).const_mul e).congr_deriv (mul_one e)
      rwa [h1.deriv]) (by
      have h1 : Tendsto (fun u : ℝ => u - 1 / 2) (𝓝 (1 / 2)) (𝓝 0) :=
        (continuous_id.sub continuous_const).tendsto' _ _ (by simp)
      filter_upwards [h1.eventually hEγ] with u hu
      rwa [add_sub_cancel] at hu) hN hγN
  obtain ⟨hψ1, hψ0, -⟩ := hψ
  have hγmem : ∀ y, χ 1 y ∈ γ '' Icc 0 1 ↔ y ∈ γ '' Icc 0 1 := fun y => by
    conv_lhs => rw [← hχγ]
    exact (χ 1).injective.mem_set_image
  have hEA : ∀ᶠ p in 𝓝 p₀, A p ∈ R ∧ E p = χ 1 (ψ 1 (f (A p))) := by
    filter_upwards [hχΦ, hAc.eventually (hRo.mem_nhds hxR), hGΘ] with p h1 h2 h3
    rw [hψf () _ h2, h3]
    exact ⟨h2, h1.symm⟩
  have himg : ∀ (S : Set M) y, χ 1 (ψ 1 y) ∈ (fun y => χ 1 (ψ 1 y)) '' S ↔ y ∈ S := fun S y =>
    ((χ 1).injective.comp (ψ 1).injective).mem_set_image
  refine ⟨fun t => (ψ t).trans (χ t), ⟨hχ.comp (contMDiff_fst.prodMk hψ1), ?_, univ,
    isCompact_univ, fun t x hx => absurd trivial hx⟩, fun t x hx => ?_, fun t x hx => ?_,
    fun t x hx => ?_, ?_, fun s hs v hv => ?_, ?_⟩
  · show (ψ 0).trans (χ 0) = _
    rw [hψ0, hχ0]
    rfl
  · simp [hψN t x hx, hχN t x hx]
  · simp [hψB t x hx, hχB t x hx]
  · obtain ⟨h1, h2⟩ := hψπ t x hx
    obtain ⟨h3, h4⟩ := hχπ t _ h1
    exact ⟨h3, h4.trans h2⟩
  · have h1 := hEA.self_of_nhds.2
    rw [hA0, hE0] at h1
    exact h1.symm
  · show χ 1 (ψ 1 (f (s, v))) ∈ γ '' Icc 0 1 ↔ s = x
    rw [hγmem]
    have hend : f (s, v) ∈ B → s ≠ x → (ψ 1 (f (s, v)) ∈ γ '' Icc 0 1 ↔ s = x) := fun h1 h2 => by
      refine iff_of_false ?_ h2
      rw [hψB 1 _ h1]
      rintro ⟨u, -, hu⟩
      exact (hpage u).2 (hu ▸ h1)
    have hv1 : v ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self (hI hv)
    rcases hs.1.eq_or_lt with rfl | hs0
    · exact hend (hfB v hv1).1 hx.1.ne
    rcases hs.2.eq_or_lt with rfl | hs1
    · exact hend (hfB v hv1).2 hx.2.ne'
    have hsR : (s, v) ∈ R := ⟨⟨hs0, hs1⟩, hI hv⟩
    rw [hψf () _ hsR]
    have h1 : Θ 1 (s, v) = ((Θ 1 (s, v)).1, v) := Prod.ext rfl (hΘ2 1 (s, v))
    have h2 : (Θ 1 (s, v)).1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hΘ.mapsTo 1 hsR).1
    rw [h1]
    constructor
    · rintro ⟨u, hu, hus⟩
      have h3 := ((hm.eq_iff v (hI hv) _ h2 u hu).1 hus.symm).1
      rw [h3, ← hΘv v hv] at h1
      exact congrArg Prod.fst ((hΘ.bijective 1).injective h1)
    · rintro rfl
      exact ⟨τ v, Ioo_subset_Icc_self (hm.mem v (hI hv)).2,
        ((hm.eq_iff v (hI hv) _ h2 _ (Ioo_subset_Icc_self (hm.mem v (hI hv)).2)).2
          ⟨by rw [hΘv v hv], rfl⟩).symm⟩
  · obtain ⟨μ, -, -, hμ⟩ := exists_localInverse (hνγ.mono fun u hu => hu.1) hνb
    have hνi : ∀ {u u' : ℝ}, μ (ν u) = u → μ (ν u') = u' → (ν u = ν u' ↔ u = u') := fun h1 h2 =>
      ⟨fun h => h1.symm.trans ((congrArg μ h).trans h2), fun h => congrArg ν h⟩
    filter_upwards [hEA, hb1.eventually hμ, hb2.eventually hμ, (hνc.comp hb1).eventually hη]
      with p h1 h2 h3 h4
    have hpI := hRI h1.1
    rw [h1.2]
    refine ⟨(himg _ _).trans ?_, (himg _ _).trans ?_⟩
    · have h5 : f (A p) ∈ levelArc f h ↔ (A p).2 = v₀ := by
        constructor
        · rintro ⟨s, hs, hsp⟩
          exact (congrArg Prod.snd (hfi ⟨hs, Ioo_subset_Icc_self (hI hv₀)⟩ hpI hsp)).symm
        · exact fun h => ⟨_, hpI.1, congrArg f (Prod.ext rfl h.symm)⟩
      rw [h5, ← hb]
      exact (hνi h3 hμ.self_of_nhds).trans (by simp)
    · have h5 : f (A p) ∈ climbingArc f ↔ (A p).2 = climb (A p).1 := by
        constructor
        · rintro ⟨s, hs, hsp⟩
          have h6 := abs_lt.1 (abs_climb_lt s)
          have h7 := hfi ⟨hs, by constructor <;> linarith⟩ hpI hsp
          rw [← h7]
        · exact fun h => ⟨_, hpI.1, congrArg f (Prod.ext rfl h.symm)⟩
      rw [h5]
      refine (Iff.of_eq (congrArg _ h4.2)).trans ((hνi h3 h2).trans ?_)
      rw [add_right_inj]

end FurtherProofs.ContactClass
