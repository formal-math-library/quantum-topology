/-
Arcs of a fingered twisted diagram drawn in the coordinates of its collar.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Crossings
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Marks

/-!
# Arcs in the strip

An arc of a code is a path between two crossings on the curves, with paths beside it on its left.
When it runs in the collar it is given by a family of plane paths with the right rays and quarters
at its two ends.

## Main definitions

* `FloerTheory.BorderedUniqueness.FingerDrawing.HasArc`: an arc between two ends.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.IsSetting.hasArc_of_plane`: arcs in the strip.
-/

open Set Topology Metric BorderedFloer BorderedFloer.GeometricTwist BorderedFloer.CodeGluing
  HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

/-- An arc on the curves `X` of the surface `S` from the end `d` to the end `d'`, with the face on
its left. -/
def HasArc {M : Type*} [TopologicalSpace M] {N : ℕ} (S X : Set M) (pt : Fin N → M)
    (c : Fin N → OpenPartialHomeomorph S ℂ) (d d' : Fin N × ZMod 4) : Prop :=
  ∃ h : ℝ → ℝ → M,
    ContinuousOn (Function.uncurry h) (Icc 0 1 ×ˢ Icc 0 1) ∧
    h 0 0 = pt d.1 ∧ h 1 0 = pt d'.1 ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, h t 0 ∈ X ∧ h t 0 ∉ range pt) ∧
    (∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
      h t 0 = (((c d.1).symm (r * Complex.I ^ d.2.val) : S) : M)) ∧
    (∃ ε > 0, ∀ t ∈ Ioo (1 - ε) (1 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
      h t 0 = (((c d'.1).symm (r * Complex.I ^ d'.2.val) : S) : M)) ∧
    ∀ s ∈ Ioc (0 : ℝ) 1, h 0 s ∈ cornerSet (c d.1) d.2 ∧
      h 1 s ∈ cornerSet (c d'.1) (d'.2 - 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, h t s ∈ S \ X

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g m n : ℕ} {bd : Set M} {φ : ℝ × ℝ → M}
  {C U : Set M} {D : Fin g → closedBall (0 : ℂ) 1 → M} {G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M}
  {w : ℝ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)} {R : ℕ} {θ : ℕ → ℝ}
  {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
  {pt : Fin m → M} {c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ} {z₀ : M}
  {s : TwistSite p₀ edge low P n} {W : AnnulusCollar bd φ C U D G w}

namespace IsSetting

variable (hS : IsSetting W a b l pt c z₀ s up θ R)
include hS

/-- The new curves. -/
theorem strip_mem_curves {p : ℝ × ℝ} (hp : p.2 ∈ Icc (-1 : ℝ) 1) :
    strip W p ∈ ((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j) ↔
      p ∈ lowerCurves n R θ ∨ p ∈ fibres n θ := by
  rw [mem_union, strip_mem_lower_new_iff W hS.knots hS.annulus_zero hS.disc hp,
    strip_mem_upper_iff W hS.straight]

/-- A generic point of the new curves is no crossing. -/
theorem strip_notMem_range {p : ℝ × ℝ} (hp : p.2 ∈ Icc (-1 : ℝ) 1)
    (hgen : p ∉ lowerCurves n R θ ∨ p ∉ fibres n θ) (hne : p.2 = 0 → ∀ i : ℤ, p.1 + i ≠ 0) :
    strip W p ∉ range (newPoint (n := n) W pt R θ) := by
  rw [hS.newPoint_spec.2.2.2]
  rintro (e | ⟨hA, hB⟩)
  · rw [hS.pushTwist_extra, ← s.pt_zero, pt_eq_strip W hS.straight (Nat.zero_le n),
      strip_eq_strip_iff W hp (by norm_num)] at e
    obtain ⟨e1, i, e2⟩ := e
    simp only [hS.knots.zero] at e1 e2
    exact hne e1 (-i) (by push_cast; linarith)
  · rw [strip_mem_lower_new_iff W hS.knots hS.annulus_zero hS.disc hp] at hA
    rw [strip_mem_upper_iff W hS.straight] at hB
    rcases hgen with q | q
    exacts [q hA, q hB]

variable {η : ℝ} {r : Fin m → ℝ} {L : ℕ → ℂ → ℝ × ℝ}
  {c' : Fin (m + n + (R + R)) → OpenPartialHomeomorph ↥(C ∩ U) ℂ}
  (hC : IsCharts W c s hS.knots l η r L c')
include hC

/-- The coordinates of a moved chart cover a small disc of the collar. -/
theorem exists_chart_radius {k : ℕ} {f : ℝ → ℝ} {q : Fin (m + n + (R + R))}
    (hq : IsHeight n s R θ k f q) (i : ℤ) :
    ∃ δ > 0, ∀ p : ℝ × ℝ, ‖toLocal (θ k) i f p‖ < δ → ∃ x ∈ ball (0 : ℂ) 1,
      L k x = (θ k + (toLocal (θ k) i f p).1, (toLocal (θ k) i f p).2) ∧
        (((c' q).symm x : ↥(C ∩ U)) : M) = strip W p := by
  have hF := hC.frame k hq.1
  obtain ⟨-, hsymm⟩ := hC.shifted k f q hq
  obtain ⟨δ, hδ, hδL⟩ := Metric.mem_nhds_iff.1 hF.image_mem_nhds
  refine ⟨δ, hδ, fun p hp => ?_⟩
  set u := toLocal (θ k) i f p with hu
  have hmem : (θ k + u.1, u.2) ∈ ball (θ k, (0 : ℝ)) δ := by
    rw [mem_ball, dist_eq_norm]
    simpa using hp
  obtain ⟨x, hx, hLx⟩ := hδL hmem
  refine ⟨x, hx, hLx, ?_⟩
  rw [hsymm x hx, hLx, ← strip_add_int W (_, _) i]
  simp [hu, toLocal]

/-- A point in a small quarter about a crossing is in that corner of its chart. -/
theorem strip_mem_cornerSet {k : ℕ} {f : ℝ → ℝ} {q : Fin (m + n + (R + R))}
    (hq : IsHeight n s R θ k f q) (i : ℤ) :
    ∃ δ > 0, ∀ (p : ℝ × ℝ) (j : ZMod 4), ‖toLocal (θ k) i f p‖ < δ →
      (toLocal (θ k) i f p ∈ quarter j → strip W p ∈ cornerSet (c' q) (s.dir k + j)) ∧
      (toLocal (θ k) i f p ∈ ray j → ∃ ρ ∈ Ioo (0 : ℝ) 1, strip W p =
        (((c' q).symm (ρ * Complex.I ^ (s.dir k + j).val) : ↥(C ∩ U)) : M)) := by
  obtain ⟨δ, hδ, h⟩ := hS.exists_chart_radius hC hq i
  refine ⟨δ, hδ, fun p j hp => ?_⟩
  obtain ⟨x, hx, hLx, e⟩ := h p hp
  have hF := hC.frame k hq.1
  refine ⟨fun hm => ⟨x, (hF.mem_sector_iff j hx).2 (by rw [hLx]; simpa using hm), e⟩,
    fun hm => ?_⟩
  obtain ⟨ρ, hρ, hxe⟩ := (hF.exists_mul_I_pow_iff j hx).2 (by rw [hLx]; simpa using hm)
  exact ⟨ρ, hρ, by rw [← e, hxe]⟩

/-- **Arcs in the strip.** -/
theorem hasArc_of_plane {H : ℝ → ℝ → ℝ × ℝ} (hH : Continuous (Function.uncurry H))
    {k k' : ℕ} {f f' : ℝ → ℝ} {q q' : Fin (m + n + (R + R))} {i i' : ℤ} {j j' : ZMod 4}
    (hq : IsHeight n s R θ k f q) (hq' : IsHeight n s R θ k' f' q')
    (h0 : H 0 0 = (θ k + i, f (θ k))) (h1 : H 1 0 = (θ k' + i', f' (θ k')))
    (hY : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, (H t u).2 ∈ Icc (-1 : ℝ) 1)
    (hon : ∀ t ∈ Ioo (0 : ℝ) 1, (H t 0 ∈ lowerCurves n R θ ∨ H t 0 ∈ fibres n θ) ∧
      (H t 0 ∉ lowerCurves n R θ ∨ H t 0 ∉ fibres n θ) ∧
      ((H t 0).2 = 0 → ∀ i : ℤ, (H t 0).1 + i ≠ 0))
    (hoff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioc (0 : ℝ) 1, H t u ∈ free n R θ)
    (hleave : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, toLocal (θ k) i f (H t 0) ∈ ray j)
    (hbeside : ∃ ε > 0, ∀ u ∈ Ioo (0 : ℝ) ε, toLocal (θ k) i f (H 0 u) ∈ quarter j)
    (harrive : ∃ ε > 0, ∀ t ∈ Ioo (1 - ε) (1 : ℝ), toLocal (θ k') i' f' (H t 0) ∈ ray j')
    (hbeside' : ∃ ε > 0, ∀ u ∈ Ioo (0 : ℝ) ε,
      toLocal (θ k') i' f' (H 1 u) ∈ quarter (j' - 1)) :
    HasArc (C ∩ U)
      (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
      (newPoint (n := n) W pt R θ) c' (q, s.dir k + j) (q', s.dir k' + j') := by
  obtain ⟨e1, he1, hr⟩ := hleave
  obtain ⟨e2, he2, hr'⟩ := harrive
  obtain ⟨e3, he3, hc⟩ := hbeside
  obtain ⟨e4, he4, hc'⟩ := hbeside'
  obtain ⟨δ, hδ, hchart⟩ := hS.strip_mem_cornerSet hC hq i
  obtain ⟨δ', hδ', hchart'⟩ := hS.strip_mem_cornerSet hC hq' i'
  have hloc : ∀ {x : ℝ} {i : ℤ} {f : ℝ → ℝ}, Continuous f →
      Continuous fun p : ℝ × ℝ => toLocal x i f (H p.1 p.2) := fun {x i f} hf => by
    unfold toLocal
    exact (((continuous_fst.comp hH).sub continuous_const).sub continuous_const).prodMk
      ((continuous_snd.comp hH).sub (hf.comp ((continuous_fst.comp hH).sub continuous_const)))
  obtain ⟨ε, hε, hsmall⟩ := Metric.continuousAt_iff.1
    ((hloc (x := θ k) (i := i) hq.continuous).continuousAt (x := ((0 : ℝ), (0 : ℝ)))) δ hδ
  obtain ⟨ε', hε', hsmall'⟩ := Metric.continuousAt_iff.1
    ((hloc (x := θ k') (i := i') hq'.continuous).continuousAt (x := ((1 : ℝ), (0 : ℝ)))) δ' hδ'
  have z0 : toLocal (θ k) i f (H 0 0) = 0 := by rw [h0]; simp [toLocal]
  have z1 : toLocal (θ k') i' f' (H 1 0) = 0 := by rw [h1]; simp [toLocal]
  have near0 : ∀ t u : ℝ, |t| < ε → |u| < ε → ‖toLocal (θ k) i f (H t u)‖ < δ := fun t u ht hu => by
    have := hsmall (x := (t, u)) (by simpa [Prod.dist_eq] using And.intro ht hu)
    rwa [dist_eq_norm, z0, sub_zero] at this
  have near1 : ∀ t u : ℝ, |t - 1| < ε' → |u| < ε' → ‖toLocal (θ k') i' f' (H t u)‖ < δ' :=
    fun t u ht hu => by
      have := hsmall' (x := (t, u)) (by simpa [Prod.dist_eq, Real.dist_eq] using And.intro ht hu)
      rwa [dist_eq_norm, z1, sub_zero] at this
  set μ := min (min 1 (min ε ε')) (min e3 e4) / 2 with hμ
  have hμ0 : 0 < μ := by positivity
  have hμl : μ < 1 ∧ μ < ε ∧ μ < ε' ∧ μ < e3 ∧ μ < e4 := by
    have a := min_le_left (min 1 (min ε ε')) (min e3 e4)
    have b := min_le_right (min 1 (min ε ε')) (min e3 e4)
    have a1 := a.trans (min_le_left _ _)
    have a2 := (a.trans (min_le_right _ _)).trans (min_le_left _ _)
    have a3 := (a.trans (min_le_right _ _)).trans (min_le_right _ _)
    have b1 := b.trans (min_le_left _ _)
    have b2 := b.trans (min_le_right _ _)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨m1, m2, m3, m4, m5⟩ := hμl
  have hscale : ∀ u ∈ Icc (0 : ℝ) 1, μ * u ∈ Icc (0 : ℝ) 1 ∧ μ * u ≤ μ := fun u hu =>
    ⟨⟨mul_nonneg hμ0.le hu.1, (mul_le_of_le_one_right hμ0.le hu.2).trans m1.le⟩,
      mul_le_of_le_one_right hμ0.le hu.2⟩
  have hfY : ∀ {k f} {q : Fin (m + n + (R + R))}, IsHeight n s R θ k f q →
      newPoint (n := n) W pt R θ q = strip W (θ k, f (θ k)) := fun hq => hq.newPoint_eq hS
  refine ⟨fun t u => strip W (H t (μ * u)), ?_, ?_, ?_, fun t ht => ?_, ?_, ?_, fun u hu => ?_⟩
  · exact ((continuous_strip W).comp (hH.comp
      (continuous_fst.prodMk (continuous_const.mul continuous_snd)))).continuousOn
  · simp only [mul_zero, h0]
    rw [hfY hq, ← strip_add_int W (θ k, f (θ k)) i]
  · simp only [mul_zero, h1]
    rw [hfY hq', ← strip_add_int W (θ k', f' (θ k')) i']
  · simp only [mul_zero]
    obtain ⟨g1, g2, g3⟩ := hon t ht
    have hy := hY t (Ioo_subset_Icc_self ht) 0 (left_mem_Icc.2 zero_le_one)
    exact ⟨(hS.strip_mem_curves hy).2 g1, hS.strip_notMem_range hy g2 g3⟩
  · refine ⟨min ε e1, lt_min hε he1, fun t ht => ?_⟩
    simp only [mul_zero]
    have ht' := lt_min_iff.1 ht.2
    exact (hchart (H t 0) j (near0 t 0 (by rw [abs_of_pos ht.1]; exact ht'.1)
      (by simpa using hε))).2 (hr t ⟨ht.1, ht'.2⟩)
  · refine ⟨min ε' e2, lt_min hε' he2, fun t ht => ?_⟩
    simp only [mul_zero]
    have := min_le_left ε' e2
    have := min_le_right ε' e2
    exact (hchart' (H t 0) j' (near1 t 0
      (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.1]) (by simpa using hε'))).2
      (hr' t ⟨by linarith [ht.1], ht.2⟩)
  · obtain ⟨hu1, hu2⟩ := hscale u (Ioc_subset_Icc_self hu)
    have hpos : 0 < μ * u := mul_pos hμ0 hu.1
    have hnu : |μ * u| = μ * u := abs_of_pos hpos
    refine ⟨?_, ?_, fun t ht => ?_⟩
    · exact (hchart (H 0 (μ * u)) j (near0 0 _ (by simpa using hε) (by linarith))).1
        (hc _ ⟨hpos, by linarith⟩)
    · rw [show s.dir k' + j' - 1 = s.dir k' + (j' - 1) from add_sub_assoc _ _ _]
      exact (hchart' (H 1 (μ * u)) (j' - 1) (near1 1 _ (by simpa using hε') (by linarith))).1
        (hc' _ ⟨hpos, by linarith⟩)
    · refine ⟨strip_mem W _, fun hX => ?_⟩
      obtain ⟨hl, hf⟩ := hoff t ht (μ * u) ⟨hpos, hu1.2⟩
      exact ((hS.strip_mem_curves (hY t ht _ hu1)).1 hX).elim hl hf

/-- The two arcs of a line in the strip with parallels on both sides, the parallel `e` on the left
for positive and on the right for negative `e`, drawn short of the ends. -/
theorem hasArc_pair {F : ℝ → ℝ → ℝ × ℝ} (hF : Continuous (Function.uncurry F)) {x y δ : ℝ}
    (hxy : x < y) (hδ : 0 < δ) {k k' : ℕ} {f f' : ℝ → ℝ} {q q' : Fin (m + n + (R + R))} {i i' : ℤ}
    {j j' : ZMod 4} (hq : IsHeight n s R θ k f q) (hq' : IsHeight n s R θ k' f' q')
    (hx : F 0 x = (θ k + i, f (θ k))) (hy : F 0 y = (θ k' + i', f' (θ k')))
    (hY : ∀ e τ, |e| ≤ δ → τ ∈ Icc x y → (F e τ).2 ∈ Icc (-1 : ℝ) 1)
    (hline : ∀ τ ∈ Ioo x y, (F 0 τ ∈ lowerCurves n R θ ∨ F 0 τ ∈ fibres n θ) ∧
      (F 0 τ ∉ lowerCurves n R θ ∨ F 0 τ ∉ fibres n θ) ∧
      ((F 0 τ).2 = 0 → ∀ i : ℤ, (F 0 τ).1 + i ≠ 0))
    (hfree : ∀ e τ, e ≠ 0 → |e| ≤ δ → x + 3 * |e| ≤ τ → τ + 3 * |e| ≤ y → F e τ ∈ free n R θ)
    (hexit : ∀ e τ, |e| ≤ δ → x + 3 * |e| ≤ τ → x < τ → τ ≤ x + δ →
      toLocal (θ k) i f (F e τ) ∈ exitSet j e)
    (hexit' : ∀ e τ, |e| ≤ δ → τ + 3 * |e| ≤ y → τ < y → y - δ ≤ τ →
      toLocal (θ k') i' f' (F e τ) ∈ exitSet j' (-e)) :
    HasArc (C ∩ U)
      (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
      (newPoint (n := n) W pt R θ) c' (q, s.dir k + j) (q', s.dir k' + j') ∧
    HasArc (C ∩ U)
      (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
      (newPoint (n := n) W pt R θ) c' (q', s.dir k' + j') (q, s.dir k + j) := by
  set μ := min (δ / 3) ((y - x) / 12)
  have hμ : 0 < μ := lt_min (by linarith) (by linarith)
  have hμδ : 3 * μ ≤ δ := by linarith [min_le_left (δ / 3) ((y - x) / 12)]
  have hμxy : 12 * μ ≤ y - x := by linarith [min_le_right (δ / 3) ((y - x) / 12)]
  have habs : ∀ u : ℝ, 0 ≤ u → |μ * u| = μ * u ∧ |-(μ * u)| = μ * u := fun u hu => by
    simp [abs_of_nonneg (mul_nonneg hμ.le hu)]
  have hle : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ μ * u ∧ μ * u ≤ μ := fun u hu =>
    ⟨mul_nonneg hμ.le hu.1, mul_le_of_le_one_right hμ.le hu.2⟩
  let τ : ℝ → ℝ → ℝ := fun t u => (1 - t) * (x + 3 * (μ * u)) + t * (y - 3 * (μ * u))
  have hτc : Continuous fun p : ℝ × ℝ => τ p.1 p.2 := by simp only [τ]; fun_prop
  have hτc' : Continuous fun p : ℝ × ℝ => τ (1 - p.1) p.2 := by simp only [τ]; fun_prop
  have hτ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      x + 3 * (μ * u) ≤ τ t u ∧ τ t u + 3 * (μ * u) ≤ y := fun t ht u hu => by
    obtain ⟨u0, u1⟩ := hle u hu
    have := mul_nonneg ht.1 (show 0 ≤ y - x - 6 * (μ * u) by linarith)
    have := mul_le_mul_of_nonneg_right ht.2 (show 0 ≤ y - x - 6 * (μ * u) by linarith)
    simp only [τ]
    constructor <;> linarith
  have hτ1 : ∀ t ∈ Ioo (0 : ℝ) 1, τ t 0 ∈ Ioo x y := fun t ht => by
    have := mul_pos ht.1 (sub_pos.2 hxy)
    have := mul_lt_mul_of_pos_right ht.2 (sub_pos.2 hxy)
    simp only [τ, mul_zero, add_zero, sub_zero]
    constructor <;> linarith
  have hτ0 : ∀ u, τ 0 u = x + 3 * (μ * u) ∧ τ 1 u = y - 3 * (μ * u) := fun u => by simp [τ]
  have hend : ∀ t ∈ Ioo (0 : ℝ) (min 1 (δ / (y - x))), τ t 0 ≤ x + δ ∧ y - δ ≤ τ (1 - t) 0 :=
    fun t ht => by
    have h2 := mul_le_mul_of_nonneg_right (ht.2.le.trans (min_le_right _ _)) (sub_pos.2 hxy).le
    rw [div_mul_cancel₀ _ (sub_pos.2 hxy).ne'] at h2
    simp only [τ, mul_zero, add_zero, sub_zero]
    constructor <;> linarith
  have hε : 0 < min 1 (δ / (y - x)) := lt_min one_pos (div_pos hδ (sub_pos.2 hxy))
  have hset : ∀ (j : ZMod 4) (c : ℝ), (c = 0 → exitSet j c = ray j) ∧
      (0 < c → exitSet j c = quarter j) ∧ (c < 0 → exitSet j c = quarter (j - 1)) := fun j c =>
    ⟨fun q => if_pos q, fun q => by rw [exitSet, if_neg q.ne', if_pos q],
      fun q => by rw [exitSet, if_neg q.ne, if_neg q.not_gt]⟩
  have h00 : |(0 : ℝ)| ≤ δ := by rw [abs_zero]; exact hδ.le
  have h30 : ∀ z : ℝ, z + 3 * |(0 : ℝ)| = z := fun z => by simp
  constructor
  · refine hS.hasArc_of_plane hC (H := fun t u => F (μ * u) (τ t u))
      (hF.comp ((continuous_const.mul continuous_snd).prodMk hτc))
      hq hq' (by simpa [τ] using hx) (by simpa [τ] using hy)
      (fun t ht u hu => hY _ _ (by rw [(habs u hu.1).1]; linarith [(hle u hu).2]) ?_)
      (fun t ht => by simpa only [mul_zero] using hline _ (hτ1 t ht))
      (fun t ht u hu => ?_) ⟨_, hε, fun t ht => ?_⟩ ⟨1, one_pos, fun u hu => ?_⟩
      ⟨_, hε, fun t ht => ?_⟩ ⟨1, one_pos, fun u hu => ?_⟩
    · obtain ⟨p1, p2⟩ := hτ t ht u hu
      exact ⟨by linarith [(hle u hu).1], by linarith [(hle u hu).1]⟩
    · obtain ⟨p1, p2⟩ := hτ t ht u (Ioc_subset_Icc_self hu)
      refine hfree _ _ (mul_pos hμ hu.1).ne' ?_ ?_ ?_ <;> rw [(habs u hu.1.le).1]
      exacts [by linarith [(hle u (Ioc_subset_Icc_self hu)).2], p1, p2]
    · have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
      rw [← (hset j 0).1 rfl, mul_zero]
      exact hexit 0 _ h00 ((h30 _).le.trans (hτ1 t htI).1.le) (hτ1 t htI).1 (hend t ht).1
    · have hu' := Ioo_subset_Icc_self hu
      have hp := mul_pos hμ hu.1
      rw [← (hset j _).2.1 hp, (hτ0 u).1]
      refine hexit _ _ ?_ ?_ (by linarith) (by linarith [(hle u hu').2]) <;>
        rw [(habs u hu.1.le).1]
      linarith [(hle u hu').2]
    · have ht' : 1 - t ∈ Ioo (0 : ℝ) (min 1 (δ / (y - x))) := ⟨by linarith [ht.2],
        by linarith [ht.1]⟩
      have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht'.2, min_le_left (1 : ℝ) (δ / (y - x))],
        ht.2⟩
      have := (hend _ ht').2
      rw [sub_sub_cancel] at this
      rw [← (hset j' (-0)).1 neg_zero, mul_zero]
      exact hexit' 0 _ h00 ((h30 _).le.trans (hτ1 t htI).2.le) (hτ1 t htI).2 this
    · have hu' := Ioo_subset_Icc_self hu
      have hp := mul_pos hμ hu.1
      rw [← (hset j' _).2.2 (neg_lt_zero.2 hp), (hτ0 u).2]
      refine hexit' _ _ ?_ ?_ (by linarith) (by linarith [(hle u hu').2]) <;>
        rw [(habs u hu.1.le).1]
      · linarith [(hle u hu').2]
      · linarith
  · refine hS.hasArc_of_plane hC (H := fun t u => F (-(μ * u)) (τ (1 - t) u))
      (hF.comp ((continuous_const.mul continuous_snd).neg.prodMk hτc'))
      hq' hq (by simpa [τ] using hy) (by simpa [τ] using hx)
      (fun t ht u hu => hY _ _ (by rw [(habs u hu.1).2]; linarith [(hle u hu).2]) ?_)
      (fun t ht => by
        simpa only [mul_zero, neg_zero] using hline _
          (hτ1 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩))
      (fun t ht u hu => ?_) ⟨_, hε, fun t ht => ?_⟩ ⟨1, one_pos, fun u hu => ?_⟩
      ⟨_, hε, fun t ht => ?_⟩ ⟨1, one_pos, fun u hu => ?_⟩
    · obtain ⟨p1, p2⟩ := hτ (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ u hu
      exact ⟨by linarith [(hle u hu).1], by linarith [(hle u hu).1]⟩
    · obtain ⟨p1, p2⟩ := hτ (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ u
        (Ioc_subset_Icc_self hu)
      refine hfree _ _ (neg_ne_zero.2 (mul_pos hμ hu.1).ne') ?_ ?_ ?_ <;>
        rw [(habs u hu.1.le).2]
      exacts [by linarith [(hle u (Ioc_subset_Icc_self hu)).2], p1, p2]
    · have htI : 1 - t ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [ht.2, min_le_left (1 : ℝ) (δ / (y - x))], by linarith [ht.1]⟩
      rw [← (hset j' (-0)).1 neg_zero, mul_zero]
      simp only [neg_zero]
      have := hexit' 0 _ h00 ((h30 _).le.trans (hτ1 _ htI).2.le) (hτ1 _ htI).2 (hend t ht).2
      simpa only [neg_zero] using this
    · have hu' := Ioo_subset_Icc_self hu
      have hp := mul_pos hμ hu.1
      rw [sub_zero, (hτ0 u).2]
      have := hexit' (-(μ * u)) (y - 3 * (μ * u))
        (by rw [(habs u hu.1.le).2]; linarith [(hle u hu').2])
        (by rw [(habs u hu.1.le).2]; linarith) (by linarith) (by linarith [(hle u hu').2])
      rwa [neg_neg, (hset j' _).2.1 hp] at this
    · have ht' : 1 - t ∈ Ioo (0 : ℝ) (min 1 (δ / (y - x))) := ⟨by linarith [ht.2],
        by linarith [ht.1]⟩
      have htI : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨ht'.1, ht'.2.trans_le (min_le_left _ _)⟩
      rw [← (hset j 0).1 rfl, mul_zero]
      simp only [neg_zero]
      exact hexit 0 _ h00 ((h30 _).le.trans (hτ1 _ htI).1.le) (hτ1 _ htI).1 (hend _ ht').1
    · have hu' := Ioo_subset_Icc_self hu
      have hp := mul_pos hμ hu.1
      rw [sub_self, (hτ0 u).1, ← (hset j _).2.2 (neg_lt_zero.2 hp)]
      refine hexit _ _ ?_ ?_ (by linarith) (by linarith [(hle u hu').2]) <;>
        rw [(habs u hu.1.le).2]
      linarith [(hle u hu').2]

end IsSetting

end FloerTheory.BorderedUniqueness.FingerDrawing

end
