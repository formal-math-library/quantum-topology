/-
The picture of a code read off an analytic diagram of the torus.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.AxisCurves
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realisable.Picture
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realisable.SideCharts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Stabilised.Surface

/-!
# The picture of a code of a diagram

The curves of an analytic diagram of the torus, the crossings, charts and strips of a code of it
and left charts along the curves make a picture of the code.

## Main definitions

* `FloerTheory.BorderedUniqueness.diagramCurve`, `FloerTheory.BorderedUniqueness.endCurve`: all
  curves, and the curve of an end.

## Main results

* `FloerTheory.BorderedUniqueness.exists_isCodePicture`: the picture.
-/

noncomputable section

open Set Filter Topology Metric Function HeegaardFloer BorderedFloer BorderedFloer.CodeGluing
  BorderedFloer.AnalyticDiagramTest FloerTheory.BorderedUniqueness.Stabilised
open scoped Manifold ContDiff

namespace FloerTheory.BorderedUniqueness

variable (H : AnalyticBorderedDiagram torusCircle) (γ : Fin 2 → Circle → H.Surface)

/-- The α-circles, loops and β-circles of a diagram. -/
def diagramCurve : (Fin H.alphaCount ⊕ Fin 2) ⊕ Fin (H.alphaCount + 1) → Circle → H.Surface :=
  Sum.elim (Sum.elim H.alpha γ) (upperCircles H)

open Classical in
/-- The curve of an end of a code. -/
def endCurve {m g : ℕ} (p₀ : Fin m) (low : Fin m → Fin g ⊕ Fin 2) (up : Fin m → Fin (g + 1))
    (d : Fin m × ZMod 4) : (Fin g ⊕ Fin 2) ⊕ Fin (g + 1) :=
  if IsAlphaEnd p₀ d then Sum.inl (alphaLabel p₀ low d) else Sum.inr (up d.1)

/-- The points of all curves. -/
theorem curvePoints_diagramCurve :
    curvePoints (diagramCurve H γ) =
      ((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) ∪ ⋃ j, range (upperCircles H j) := by
  ext x
  simp only [curvePoints, diagramCurve, mem_iUnion, mem_union, Sum.exists, Sum.elim_inl,
    Sum.elim_inr]

/-- A chart read on the part sent into a smaller disc, enlarged to the unit disc. -/
theorem exists_scaled {X : Type*} [TopologicalSpace X] (Ψ : OpenPartialHomeomorph X ℂ)
    (hΨ : Ψ.target = ball 0 1) {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) :
    ∃ e : OpenPartialHomeomorph X ℂ, e.target = ball 0 1 ∧
      (∀ x, x ∈ e.source ↔ x ∈ Ψ.source ∧ Ψ x ∈ ball (0 : ℂ) ρ) ∧
      ∀ x, e x = ((ρ⁻¹ : ℝ) : ℂ) * Ψ x := by
  have hne : ((ρ⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero hρ.1.ne')
  set f := Homeomorph.mulLeft₀ _ hne
  have himg : f '' ball 0 ρ = ball 0 1 := by
    rw [f.image_eq_preimage_symm]
    ext z
    have e : f.symm z = (ρ : ℂ) * z := by
      refine f.injective ?_
      rw [f.apply_symm_apply]
      show z = ((ρ⁻¹ : ℝ) : ℂ) * ((ρ : ℂ) * z)
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hρ.1.ne', Complex.ofReal_one, one_mul]
    simp only [mem_preimage, e, mem_ball_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.1.le]
    exact ⟨fun h => by nlinarith [hρ.1], fun h => by nlinarith [hρ.1]⟩
  refine ⟨Ψ.trans (f.toOpenPartialHomeomorphOfImageEq _ isOpen_ball _ himg), ?_,
    fun x => Iff.rfl, fun x => rfl⟩
  refine subset_antisymm inter_subset_left fun z hz => ⟨hz, ?_⟩
  rw [hΨ]
  obtain ⟨w, hw, rfl⟩ := himg.ge hz
  show f.symm (f w) ∈ ball (0 : ℂ) 1
  rw [f.symm_apply_apply]
  exact ball_subset_ball hρ.2 hw

variable {H γ} (hγ : IsLoopPair H γ)
include hγ

/-- The curves are embedded. -/
theorem isEmbedding_diagramCurve (k) : Topology.IsEmbedding (diagramCurve H γ k) := by
  rcases k with (i | s) | j
  exacts [(H.circle_spec.2.1 i).1.isEmbedding, (hγ s).1, (H.circle_spec.1 _).1.isEmbedding]

/-- Each curve has the range of a curve with regular points off the puncture. -/
theorem exists_regular (k) : ∃ (c : Circle → H.Surface) (W : Set Circle),
    Topology.IsEmbedding c ∧ range c = range (diagramCurve H γ k) ∧ IsOpen W ∧
      (∀ u ∈ W, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c u) ∧ (∀ u ∈ W, velocity c u ≠ 0) ∧
      ∀ u, c u ≠ H.puncture → u ∈ W := by
  rcases k with (i | s) | j
  · exact ⟨H.alpha i, univ, (H.circle_spec.2.1 i).1.isEmbedding, rfl, isOpen_univ,
      fun u _ => (H.circle_spec.2.1 i).1.contMDiff u,
      fun u _ => velocity_ne_zero (H.circle_spec.2.1 i).1 u, fun u _ => mem_univ u⟩
  · exact ⟨H.arc s, {1}ᶜ, (H.arc_spec.1 s).1, (hγ s).2.1.symm, isOpen_compl_singleton,
      fun u hu => ((H.arc_spec.1 s).2.2.1 u hu).1, fun u hu => ((H.arc_spec.1 s).2.2.1 u hu).2,
      fun u hu e => hu (by rw [show u = 1 from e, (H.arc_spec.1 s).2.1])⟩
  · exact ⟨upperCircles H j, univ, (H.circle_spec.1 _).1.isEmbedding, rfl, isOpen_univ,
      fun u _ => (H.circle_spec.1 _).1.contMDiff u,
      fun u _ => velocity_ne_zero (H.circle_spec.1 _).1 u, fun u _ => mem_univ u⟩

variable {m : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin H.alphaCount ⊕ Fin 2} {up : Fin m → Fin (H.alphaCount + 1)}
  {P : Finset (Fin m × ZMod 4)} {pt : Fin m → H.Surface}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {w : H.Surface}
  (h : IsBorderedCodeAt univ H.alpha (upperCircles H) γ p₀ edge low up P pt c w)
include h

/-- Two curves meet at crossings only. -/
theorem diagramCurve_inter_subset (k k' : (Fin H.alphaCount ⊕ Fin 2) ⊕ Fin (H.alphaCount + 1))
    (hne : k ≠ k') : range (diagramCurve H γ k) ∩ range (diagramCurve H γ k') ⊆ range pt := by
  have hsys := isCurveSystem_of_isLoopPair hγ
  rintro y ⟨hy, hy'⟩
  by_cases h0 : y = γ 0 1
  · exact ⟨p₀, h.1.2.1.trans h0.symm⟩
  rcases k with k | j <;> rcases k' with k' | j'
  · exact absurd (congrArg Sum.inl (hsys.eq_of_mem hy hy' h0)) hne
  · exact (h.1.2.2.2 y).2 (.inr ⟨mem_alphaCurves hy, mem_iUnion.2 ⟨j', hy'⟩⟩)
  · exact (h.1.2.2.2 y).2 (.inr ⟨mem_alphaCurves hy', mem_iUnion.2 ⟨j, hy⟩⟩)
  · exact (disjoint_left.1 (hsys.beta_disjoint fun e => hne (congrArg Sum.inr e)) hy hy').elim

/-- Each crossing is on two curves. -/
theorem exists_two_curves (p : Fin m) :
    ∃ k k', k ≠ k' ∧ pt p ∈ range (diagramCurve H γ k) ∧ pt p ∈ range (diagramCurve H γ k') := by
  by_cases hp : p = p₀
  · subst hp
    refine ⟨.inl (.inr 0), .inl (.inr 1), by simp, ⟨1, h.1.2.1.symm⟩, ⟨1, ?_⟩⟩
    show γ 1 1 = _
    rw [h.1.2.1, loop_one hγ]
  · exact ⟨.inl (low p), .inr (up p), Sum.inl_ne_inr, (h.2.1 p hp).1, (h.2.1 p hp).2⟩

/-- Other curves than those of its ends miss a crossing. -/
theorem exists_endCurve_eq (p : Fin m) {k : (Fin H.alphaCount ⊕ Fin 2) ⊕ Fin (H.alphaCount + 1)}
    (hk : pt p ∈ range (diagramCurve H γ k)) : ∃ j, endCurve p₀ low up (p, j) = k := by
  have hsys := isCurveSystem_of_isLoopPair hγ
  by_cases hp : p = p₀
  · subst hp
    rcases k with (i | s) | j
    · exact (disjoint_left.1 (hsys.alpha_loop i 0) hk ⟨1, h.1.2.1.symm⟩).elim
    · refine ⟨if s = 0 then 0 else 1, ?_⟩
      fin_cases s
      · simp [endCurve, IsAlphaEnd, alphaLabel]
      · simp [endCurve, IsAlphaEnd, alphaLabel]
        decide
    · exact absurd (mem_iUnion.2 ⟨j, hk⟩) h.1.2.2.1
  have h0 : pt p ≠ γ 0 1 := fun e => hp (h.1.1 (e.trans h.1.2.1.symm))
  rcases k with k | j
  · refine ⟨0, ?_⟩
    have := hsys.eq_of_mem (h.2.1 p hp).1 hk h0
    simp [endCurve, IsAlphaEnd, alphaLabel, hp, this]
  · refine ⟨1, ?_⟩
    have : up p = j := by_contra fun hne =>
      disjoint_left.1 (hsys.beta_disjoint hne) (h.2.1 p hp).2 hk
    simp [endCurve, IsAlphaEnd, hp, this]
    decide

/-- The picture of a code of a diagram, with the corners of the code. -/
theorem exists_isCodePicture :
    ∃ (c' : Fin m → OpenPartialHomeomorph H.Surface ℂ)
      (strip : Fin m × ZMod 4 → ℝ → ℝ → H.Surface)
      (side : H.Surface → OpenPartialHomeomorph H.Surface ℂ),
      (∀ p j, (c' p).symm '' sector j = cornerSet (c p) j) ∧
      IsCodePicture (diagramCurve H γ) (endCurve p₀ low up) edge pt c' strip side := by
  classical
  have hsys := isCurveSystem_of_isLoopPair hγ
  have hemb := isEmbedding_diagramCurve hγ
  have hcl : ∀ k, IsClosed (range (diagramCurve H γ k)) := fun k =>
    (isCompact_range (hemb k).continuous).isClosed
  have hpts : ∀ k p, pt p ∈ ⋃ k' ∈ {k' | k' ≠ k}, range (diagramCurve H γ k') := fun k p => by
    obtain ⟨k₁, k₂, hne, h₁, h₂⟩ := exists_two_curves hγ h p
    by_cases e : k₁ = k
    · exact mem_iUnion₂.2 ⟨k₂, fun e' => hne (e.trans e'.symm), h₂⟩
    · exact mem_iUnion₂.2 ⟨k₁, e, h₁⟩
  -- the charts along the curves
  choose cv W hcv hrange hW hsm hv hWmem using exists_regular hγ
  have hchart : ∀ y ∈ curvePoints (diagramCurve H γ) \ range pt,
      ∃ (k : _) (θ ρ : ℝ) (Ψ e : OpenPartialHomeomorph H.Surface ℂ),
        y ∈ range (diagramCurve H γ k) ∧ cv k (Circle.exp θ) = y ∧
        IsLeftChart (cv k) θ Ψ ∧ ρ ∈ Ioc (0 : ℝ) 1 ∧
        e.target = ball 0 1 ∧ (∀ x, x ∈ e.source ↔ x ∈ Ψ.source ∧ Ψ x ∈ ball (0 : ℂ) ρ) ∧
        (∀ x, e x = ((ρ⁻¹ : ℝ) : ℂ) * Ψ x) ∧
        ∀ x ∈ e.source, x ∉ ⋃ k' ∈ {k' | k' ≠ k}, range (diagramCurve H γ k') := by
    rintro y ⟨hy, hnp⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    obtain ⟨u, hu⟩ : y ∈ range (cv k) := (hrange k).symm ▸ hk
    have hue : Circle.exp (Complex.arg u) = u := Circle.exp_arg u
    have hpunct : y ≠ H.puncture := fun e => hnp ⟨p₀, by rw [h.1.2.1, (hγ 0).2.2.1, e]⟩
    set T := ⋃ k' ∈ {k' | k' ≠ k}, range (diagramCurve H γ k')
    have hyT : y ∉ T := fun hm => by
      obtain ⟨k', hne, hk'⟩ := mem_iUnion₂.1 hm
      exact hnp (diagramCurve_inter_subset hγ h k' k hne ⟨hk', hk⟩)
    obtain ⟨Ψ, hΨ, ρ, hρ, hρT⟩ := exists_leftChart (hcv k) (hW k) (hsm k) (hv k)
      ((toFinite _).isClosed_biUnion fun k' _ => hcl k' : IsClosed T) (θ := Complex.arg u)
      (by rw [hue]; exact hWmem k u (hu ▸ hpunct)) (by rw [hue, hu]; exact hyT)
    obtain ⟨e, het, hes, hee⟩ := exists_scaled Ψ hΨ.straightening.target_eq hρ
    refine ⟨k, Complex.arg u, ρ, Ψ, e, hk, by rw [hue, hu], hΨ, hρ, het, hes, hee,
      fun x hx => ?_⟩
    obtain ⟨hx1, hx2⟩ := (hes x).1 hx
    have := hρT _ hx2
    rwa [Ψ.left_inv hx1] at this
  have : Nonempty (OpenPartialHomeomorph H.Surface ℂ) := ⟨H.endChart⟩
  choose! kk θ ρ Ψ side hk hθ hΨ hρ htgt hsrc hval hout using hchart
  -- strips and charts at the crossings
  choose hee hne strip hstrip using h.2.2.2.2.2.1
  set c' : Fin m → OpenPartialHomeomorph H.Surface ℂ := fun p =>
    (Homeomorph.Set.univ H.Surface).symm.transOpenPartialHomeomorph (c p)
  have hc' : ∀ p z, (c' p).symm z = (((c p).symm z : univ) : H.Surface) := fun p z => rfl
  have hΓ := curvePoints_diagramCurve H γ
  have hloop : ∀ s, range (γ s) ⊆ (⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s) := fun s x hx =>
    Or.inr (mem_iUnion.2 ⟨s, hx⟩)
  have him : ∀ (j : ZMod 4) (z : ℂ), ((j = 0 ∨ j = 2) →
      ((z * (-Complex.I) ^ j.val).im = 0 ↔ z.im = 0)) ∧
      (¬(j = 0 ∨ j = 2) → ((z * (-Complex.I) ^ j.val).im = 0 ↔ z.re = 0)) := fun j z => by
    refine ⟨?_, ?_⟩ <;> intro hj <;> rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl
    case refine_1.inl | refine_1.inr.inr.inl | refine_2.inr.inl | refine_2.inr.inr.inr =>
      simp [show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
        show (3 : ZMod 4).val = 3 from rfl, pow_succ]
    all_goals exact absurd hj (by decide)
  refine ⟨c', strip, side, fun p j => rfl,
    { isEmbedding := hemb
      pt_injective := h.1.1
      inter_subset := diagramCurve_inter_subset hγ h
      own_add_two := fun d => ?_
      exists_own := fun p k hk => exists_endCurve_eq hγ h p hk
      target := fun p => (h.2.2.1 p).1
      centre := fun p => (h.2.2.1 p).2.1
      axis := fun p z hz => ?_
      own_axis := fun d => ?_
      edge_edge := hee
      edge_ne := hne
      strip_continuous := fun d => (hstrip d).1
      strip_ends := fun d => ⟨(hstrip d).2.1, (hstrip d).2.2.1⟩
      strip_mem := fun d t ht => by rw [hΓ]; exact (hstrip d).2.2.2.1 t ht
      strip_start := fun d => ?_
      strip_finish := fun d => ?_
      strip_off := fun d s hs => ?_
      side_centre := fun y hy => ?_
      side_axis := fun y hy x hx => ?_
      side_coherent := fun y hy y' hy' => ?_ }⟩
  · have hsum : ∀ j : ZMod 4, (j + 2 = 0 ∨ j + 2 = 2) ↔ (j = 0 ∨ j = 2) := by decide
    simp only [endCurve, alphaLabel, IsAlphaEnd, hsum]
    congr
  · obtain ⟨-, -, hz'⟩ := h.2.2.1 p
    obtain ⟨hA, hB, hAp, hBp⟩ := hz' z hz
    rw [hΓ, hc']
    by_cases hp : p = p₀
    · rw [if_pos hp] at hA hB
      exact ⟨fun hm => hm.elim (hAp hp) fun hb => absurd hb (hBp hp),
        fun hax => Or.inl (hax.elim (fun e => hloop 0 (hA.2 e)) fun e => hloop 1 (hB.2 e))⟩
    · rw [if_neg hp] at hA hB
      exact ⟨fun hm => hm.imp hA.1 hB.1, fun hax => hax.imp hA.2 hB.2⟩
  · obtain ⟨p, j⟩ := d
    obtain ⟨htarget, hzero, hz'⟩ := h.2.2.1 p
    have hball : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) 1 := ball_mem_nhds _ one_pos
    simp only [hc']
    by_cases hp : p = p₀
    · filter_upwards [hball] with z hz
      obtain ⟨hA, hB, -, -⟩ := hz' z hz
      rw [if_pos hp] at hA hB
      simp only [endCurve, alphaLabel, IsAlphaEnd, hp, true_or, if_true]
      by_cases hj : j = 0 ∨ j = 2
      · rw [if_pos hj, (him j z).1 hj, ← hp]
        exact hA
      · rw [if_neg hj, (him j z).2 hj, ← hp]
        exact hB
    have h0 : pt p ≠ γ 0 1 := fun e => hp (h.1.1 (e.trans h.1.2.1.symm))
    -- near the crossing a family is the one curve through it
    have hnear : ∀ {k : (Fin H.alphaCount ⊕ Fin 2) ⊕ Fin (H.alphaCount + 1)} {X : Set H.Surface},
        pt p ∈ range (diagramCurve H γ k) → range (diagramCurve H γ k) ⊆ X →
          (∀ x ∈ X, ∃ k', x ∈ range (diagramCurve H γ k') ∧
            (k' ≠ k → pt p ∉ range (diagramCurve H γ k'))) →
          ∀ᶠ z in 𝓝 (0 : ℂ), ((c' p).symm z ∈ range (diagramCurve H γ k) ↔
            (c' p).symm z ∈ X) := by
      intro k X hpk hkX hX
      set T := ⋃ k' ∈ {k' | k' ≠ k ∧ pt p ∉ range (diagramCurve H γ k')},
        range (diagramCurve H γ k')
      have hT : IsClosed T := (toFinite _).isClosed_biUnion fun k' _ => hcl k'
      have hpT : pt p ∉ T := fun hm => by
        obtain ⟨k', hk', hm'⟩ := mem_iUnion₂.1 hm
        exact hk'.2 hm'
      have hcont : Tendsto (c' p).symm (𝓝 0) (𝓝 (pt p)) := by
        have := (c' p).continuousAt_symm (show (0 : ℂ) ∈ (c' p).target from
          htarget.symm ▸ mem_ball_self one_pos)
        rwa [ContinuousAt, hc', hzero] at this
      filter_upwards [hcont.eventually (hT.isOpen_compl.mem_nhds hpT)] with z hz
      refine ⟨fun hm => hkX hm, fun hm => ?_⟩
      obtain ⟨k', hk', hk''⟩ := hX _ hm
      by_cases e : k' = k
      · exact e ▸ hk'
      · exact absurd (mem_iUnion₂.2 ⟨k', ⟨e, hk'' e⟩, hk'⟩) hz
    by_cases hj : j = 0 ∨ j = 2
    · have hev := hnear (k := .inl (low p)) (X := (⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s))
        (h.2.1 p hp).1 (fun x hx => mem_alphaCurves hx) fun x hx => by
          obtain ⟨k', hk'⟩ := exists_mem_alphaCurves hx
          exact ⟨.inl k', hk', fun hne hm => hne
            (congrArg Sum.inl (hsys.eq_of_mem hm (h.2.1 p hp).1 h0))⟩
      filter_upwards [hev, hball] with z hz hzb
      obtain ⟨hA, -, -, -⟩ := hz' z hzb
      rw [if_neg hp] at hA
      simp only [endCurve, alphaLabel, IsAlphaEnd, hp, hj, false_or, if_false, if_true]
      rw [(him j z).1 hj, ← hc', hz, hc']
      exact hA
    · have hev := hnear (k := .inr (up p)) (X := ⋃ j, range (upperCircles H j))
        (h.2.1 p hp).2 (fun x hx => mem_iUnion.2 ⟨_, hx⟩) fun x hx => by
          obtain ⟨j', hj'⟩ := mem_iUnion.1 hx
          exact ⟨.inr j', hj', fun hne hm => disjoint_left.1
            (hsys.beta_disjoint fun e => hne (congrArg Sum.inr e)) hm (h.2.1 p hp).2⟩
      filter_upwards [hev, hball] with z hz hzb
      obtain ⟨-, hB, -, -⟩ := hz' z hzb
      rw [if_neg hp] at hB
      simp only [endCurve, IsAlphaEnd, hp, hj, false_or, if_false]
      rw [(him j z).2 hj, ← hc', hz, hc']
      exact hB
  · obtain ⟨ε, hε, hs⟩ := (hstrip d).2.2.2.2.1
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht using hs t ht
  · obtain ⟨ε, hε, hs⟩ := (hstrip d).2.2.2.2.2.1
    filter_upwards [Ioo_mem_nhdsLT (show 1 - ε < 1 by linarith)] with t ht using hs t ht
  · obtain ⟨h1, h2, h3⟩ := (hstrip d).2.2.2.2.2.2 s hs
    exact ⟨h1, h2, fun t ht => by rw [hΓ]; exact (h3 t ht).2⟩
  · obtain ⟨hs, h0⟩ : y ∈ (Ψ y).source ∧ Ψ y y = 0 :=
      ⟨by have := (hΨ y hy).straightening.mem_source; rwa [hθ y hy] at this,
        by have := (hΨ y hy).straightening.map_self; rwa [hθ y hy] at this⟩
    exact ⟨(hsrc y hy y).2 ⟨hs, by rw [h0]; exact mem_ball_self (hρ y hy).1⟩,
      by rw [hval y hy, h0, mul_zero], htgt y hy⟩
  · obtain ⟨hxs, -⟩ := (hsrc y hy x).1 hx
    have hxT := hout y hy x hx
    refine ⟨fun ⟨p, hp⟩ => hxT (hp ▸ hpts _ p), ?_⟩
    have hax : x ∈ range (diagramCurve H γ (kk y)) ↔ (Ψ y x).im = 0 :=
      hrange (kk y) ▸ (hΨ y hy).axis x hxs
    rw [hval y hy, Complex.im_ofReal_mul, mul_eq_zero, or_iff_right (inv_ne_zero (hρ y hy).1.ne'),
      ← hax]
    refine ⟨fun hm => ?_, fun hm => mem_iUnion.2 ⟨_, hm⟩⟩
    obtain ⟨k', hk'⟩ := mem_iUnion.1 hm
    by_cases e : k' = kk y
    · exact e ▸ hk'
    · exact absurd (mem_iUnion₂.2 ⟨k', e, hk'⟩) hxT
  · obtain ⟨hys, hyΓ⟩ := hy'
    have hy'T := hout y hy y' hys
    have hy'' : y' ∈ curvePoints (diagramCurve H γ) \ range pt :=
      ⟨hyΓ, fun ⟨p, hp⟩ => hy'T (hp ▸ hpts _ p)⟩
    obtain ⟨hy's, -⟩ := (hsrc y hy y').1 hys
    have hkk : kk y' = kk y := by_contra fun e =>
      hy'T (mem_iUnion₂.2 ⟨_, e, hk y' hy''⟩)
    have hpunct : y' ≠ H.puncture := fun e =>
      hy''.2 ⟨p₀, by rw [h.1.2.1, (hγ 0).2.2.1, e]⟩
    obtain ⟨θ', hθ', hΨ'⟩ : ∃ θ', cv (kk y) (Circle.exp θ') = y' ∧
        IsLeftChart (cv (kk y)) θ' (Ψ y') :=
      ⟨θ y', hkk ▸ hθ y' hy'', hkk ▸ hΨ y' hy''⟩
    have hev := (hΨ y hy).eventually_iff (hsm _) hΨ' (hθ'.symm ▸ hy's) (hcv _)
      (hWmem _ _ (hθ'.symm ▸ hpunct))
    rw [hθ'] at hev
    filter_upwards [hev] with x hx
    simp only [hval y hy, hval y' hy'', Complex.im_ofReal_mul]
    rw [mul_pos_iff_of_pos_left (inv_pos.2 (hρ y' hy'').1),
      mul_pos_iff_of_pos_left (inv_pos.2 (hρ y hy).1)]
    exact hx

end FloerTheory.BorderedUniqueness

end
