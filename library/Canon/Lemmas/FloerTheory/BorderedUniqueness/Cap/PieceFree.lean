/-
The triangles of the capped pieces of a lower slide have no multiplicity outside the band core.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.BandPiece
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.FloerAnalysis.HS.TranslateSigns
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.FloerAnalysis.HS.TriangleNonneg
import Canon.Lemmas.FloerAnalysis.ISO.BandOrientation
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses

/-!
# Piece triangles are free

On a capped piece a lower slide has two triples, with a small wave as a middle family.  Outside
the right band core they have the region of the basepoint and, along the left half of the occupied
arc, the bigon between the core and the wave.  At the zero of the wave that is not the top the wave
has no vertex, so its jumps on the two sides agree: they are the value at the bigon and the
opposite of the value at the sliver across the zero.  For a non-negative domain that vanishes at
the basepoint both values are then zero.

## Main results

* `FloerTheory.BorderedUniqueness.Cap.IsNeckBands.exists_pieceFree_fst`: the triple through `π`.
* `FloerTheory.BorderedUniqueness.Cap.IsNeckBands.exists_pieceFree_snd`: the triple through `0`.
* `FloerTheory.BorderedUniqueness.Cap.rigidTriangles_eq_of_free`: then the counts free at more
  test points are those free at the basepoint.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Metric Function Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Manifold3
open BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (bandCurve)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

/-- **A segment across a graph in a band**: its upper end has the value of its lower end and the
jump of the graph. -/
theorem sub_eq_of_band_column {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G)
    (hpos : Isotopy.IsPositiveAt G 0) {C : Set S} (hC : IsClosed C) {f : S → ℤ}
    (hf : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u) {c : Circle → S}
    (hinj : Injective c) (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0) {h : ℝ → ℝ} {h' θ : ℝ} (hh : HasDerivAt h h' θ)
    (hcG : ∀ᶠ t in 𝓝 θ, c (Circle.exp t) = G (t, h t)) (hθ : |h θ| < 1) {n : ℤ}
    (hn : HasJump f c θ n) (hloc : ∀ᶠ y in 𝓝 (c (Circle.exp θ)), y ∈ C → y ∈ range c) {r : ℝ}
    (hr : 0 < r) (hoff : ∀ t ∈ Icc (-r) r, t ≠ 0 → G (θ, h θ + t) ∉ C) :
    f (G (θ, h θ + r)) - f (G (θ, h θ - r)) = n := by
  set q : ℝ → ℝ × ℝ := fun t => (t, h t)
  have hq : HasDerivAt q (1, h') θ := (hasDerivAt_id θ).prodMk hh
  set x₀ := G (q θ) with hx₀
  have hθ' : c (Circle.exp θ) = x₀ := hcG.self_of_nhds
  set D := fderiv ℝ (fun p => chartAt ℂ x₀ (G p)) (q θ)
  have hD : HasFDerivAt (fun p => chartAt ℂ x₀ (G p)) D (q θ) :=
    ((HS.contDiffAt_chart_band hG (mem_chart_source ℂ x₀)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hsrc : c (Circle.exp θ) ∈ (chartAt ℂ x₀).source := hθ' ▸ mem_chart_source ℂ x₀
  have hvel : coordVelocity c x₀ (Circle.exp θ) = D (1, h') := by
    refine (hasDerivAt_coordVelocity hc hsrc).unique ?_
    refine (hD.comp_hasDerivAt θ hq).congr_of_eventuallyEq (hcG.mono fun t ht => ?_)
    simp only [q, comp_apply, ht]
  have hσ : HasDerivAt (fun t : ℝ => chartAt ℂ x₀ (G (θ, h θ + t))) (D (0, 1)) 0 :=
    hD.comp_hasDerivAt_of_eq (f := fun t : ℝ => ((θ, h θ + t) : ℝ × ℝ)) 0
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id (0 : ℝ)).const_add (h θ))) (by simp [q])
  have him : (conj (coordVelocity c x₀ (Circle.exp θ)) * D (0, 1)).im =
      HS.bandArea G x₀ (q θ) := by
    have e : signedArea (D (1, h')) (D (0, 1)) = HS.bandArea G x₀ (q θ) := by
      rw [Isotopy.signedArea_map]
      simp [HS.bandArea, D]
    rw [hvel, ← e]
    simp [signedArea, Complex.mul_im]
    ring
  have h1 := (HS.sub_eq_of_crossing_path hC hf hinj hc hv hn hloc hsrc hr
    (σ := fun t => G (θ, h θ + t))
    (hG.contMDiff.continuous.comp (by fun_prop)).continuousOn (by simp [hθ', hx₀, q]) hoff hσ).1
  rw [him] at h1
  simpa only [← sub_eq_add_neg] using h1 (hG.bandArea_pos hpos hθ)

/-- The domain of a triangle is constant on the components off the three families. -/
private theorem constant_of_triangleDomain {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {d : ℕ} {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d} {f : S → ℤ}
    (h : HS.IsTriangleDomain a b c x y v f) :
    ∀ u ∈ (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ,
      ∀ u' ∈ connectedComponentIn (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ u, f u' = f u := by
  have e : (univ \ (circleSet a ∪ circleSet b)) \ circleSet c =
      (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ := by
    rw [Set.sdiff_sdiff, ← compl_eq_univ_sdiff]
  simpa only [e] using h.const

/-- **Free counts.**  Where a non-negative domain that vanishes at one of the test points vanishes
at all of them, the rigid triangles free at the test points are those free at that point. -/
theorem rigidTriangles_eq_of_free {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d k : ℕ} {a b c : Fin d → Circle → S} {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {x y v : SymmetricProductSpace S d}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hV : IsOpen V)
    (hBV : SymmetricProductSpace.mk '' {p : Fin d → S | ∃ k, p k ∈ B} ⊆ V)
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ x ∈ V, ∀ v : Fin d → ℂ, J z x v = Complex.I • v)
    (hB : ∀ p ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c,
      (connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ circleSet c) p ∩ B).Nonempty)
    {w : Fin k → S} {p₀ : S} (hp₀ : p₀ ∈ range w)
    (hw : ∀ j, w j ∉ circleSet a ∧ w j ∉ circleSet b ∧ w j ∉ circleSet c)
    (hfree : ∀ f : S → ℤ, HS.IsTriangleDomain a b c x y v f → f p₀ = 0 →
      (∀ u ∉ circleSet a ∪ circleSet b ∪ circleSet c, 0 ≤ f u) → ∀ j, f (w j) = 0) :
    rigidTriangles (range ∘ a) (range ∘ b) (range ∘ c) w J x y v =
      rigidTriangles (range ∘ a) (range ∘ b) (range ∘ c) (fun _ : Fin 1 => p₀) J x y v := by
  obtain ⟨j₀, hj₀⟩ := hp₀
  ext u
  refine ⟨fun ⟨ψ, hψ, hrest⟩ => ⟨ψ, fun _ => hj₀ ▸ hψ j₀, hrest⟩, ?_⟩
  rintro ⟨ψ, hψ, hind, hu⟩
  obtain ⟨f, hf, hnn, hmult⟩ := HS.exists_nonneg_isTriangleDomain ha hb hc hV hBV hJ hB hu
  obtain ⟨h₁, h₂, h₃⟩ := hj₀ ▸ hw j₀
  have h0 : f p₀ = 0 :=
    (hψ 0 (f p₀)).1 ((hmult _ h₁ h₂ h₃ _).2 rfl)
  refine ⟨ψ, fun j n => ?_, hind, hu⟩
  rw [hmult _ (hw j).1 (hw j).2.1 (hw j).2.2, hfree f hf h0
    (fun u hu => hnn u ⟨⟨trivial, fun h => hu (Or.inl h)⟩, fun h => hu (Or.inr h)⟩) j]

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W)

/-- The right outside is apart from the left piece outside the disc of radius `5/32`. -/
theorem disjoint_rightOutside :
    Disjoint (right L H '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ)
      (left L H '' (L.endChart.symm '' ball 0 (5 / 32))ᶜ) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨y, hy, rfl⟩ ⟨x, hx, he⟩
  obtain ⟨z, hz, hz1, rfl, rfl⟩ := (left_eq_right_iff L H
    (mem_left_of_notMem L H le_rfl (notMem_disc_of_ball (by norm_num) hx))
    (mem_piece' L H hy)).1 he
  have h2 : 5 / 32 ≤ ‖z‖ := not_lt.1 fun h => hx ⟨z, mem_ball_zero_iff.2 h, rfl⟩
  refine hy ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩
  rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_lt_iff₀ (by linarith)]
  linarith

/-- The right outside is closed. -/
theorem isClosed_rightOutside :
    IsClosed (right L H '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ) :=
  (((H.endChart.symm.isOpen_image_of_subset_source isOpen_ball fun z hz =>
      mem_endChart_target H ((mem_ball_zero_iff.1 hz).trans (by norm_num))).isClosed_compl.isCompact
    ).image_of_continuousOn ((right L H).continuousOn.mono fun _ hy =>
      mem_piece' L H hy)).isClosed

/-- The upper circles of a capped piece lie in the right outside. -/
theorem upper_subset_rightOutside (i : Fin 2) :
    circleSet (cappedBased L H i).upper ⊆
      right L H '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ := by
  refine iUnion_subset fun j => ?_
  rintro _ ⟨s, rfl⟩
  exact ⟨H.beta j s, notMem_disc H (beta_notMem H j s) (ball_subset_ball (by norm_num)), rfl⟩

/-- The right circles of a capped piece lie in the open right outside. -/
theorem range_inr_subset_rightOutside (a : Fin H.alphaCount) :
    range (lowerCircle L H (Sum.inl (Sum.inr a))) ⊆
      right L H '' (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ := by
  rintro _ ⟨s, rfl⟩
  exact ⟨H.alpha a s, notMem_disc H (alpha_notMem H a s) (closedBall_subset_ball (by norm_num)),
    rfl⟩

namespace IsNeckBands

variable {L H} {K : Set (GluedSurface L H)}
  {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H} (hG : IsNeckBands L H K G) (i : Fin 2)

include hG

omit hG in
/-- The number of the arc on the capped piece, and the other numbers. -/
private theorem cappedIndex_cases (k : Fin H.genus) :
    (lowerIndex L H).symm (cappedIndex L H i k) = arcPlace L H i ∨
      ∃ a, cappedIndex L H i k = Sum.inl (Sum.inr a) := by
  rcases h : finSumFinEquiv.symm k with x | a
  · exact Or.inl (congrArg (lowerIndex L H).symm (by simp [cappedIndex, h]))
  · exact Or.inr ⟨a, by simp [cappedIndex, h]⟩

/-- **The capped lower circles and small waves of them** lie in the right outside, but for those
of the arc. -/
theorem exists_translate_subset :
    ∃ τ₀ > 0, ∀ v : ℝ × ℝ, |v.1| + |v.2| < τ₀ → ∀ k,
      (lowerIndex L H).symm (cappedIndex L H i k) ≠ arcPlace L H i →
        range (translatedLower G v i k) ⊆ right L H '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ := by
  set E : Set (GluedSurface L H) := ⋃ a, range (lowerCircle L H (Sum.inl (Sum.inr a)))
  have hE : IsClosed E := isClosed_iUnion_of_finite fun a =>
    (isCompact_range ((lowerCircle_spec L H).1 _).isEmbedding.continuous).isClosed
  obtain ⟨r, hr, h⟩ := hG.exists_margin hE ((right L H).isOpen_image_of_subset_source
      (isCompact_disc H (by norm_num)).isClosed.isOpen_compl fun y hy => mem_piece' L H
        fun h => hy (image_mono ball_subset_closedBall h))
    (iUnion_subset fun a => range_inr_subset_rightOutside L H a)
  refine ⟨r, hr, fun v hv k hk => ?_⟩
  obtain ⟨a, ha⟩ := (cappedIndex_cases i k).resolve_left hk
  rw [translatedLower, hG.bands.range_bandCurve]
  rintro _ ⟨t, rfl⟩
  refine image_mono (compl_subset_compl.2 (image_mono ball_subset_closedBall))
    (h _ t 0 _ (by norm_num) ?_ ?_)
  · have := (hG.core ((lowerIndex L H).symm (cappedIndex L H i k))).subset ⟨t, rfl⟩
    rw [Equiv.apply_symm_apply] at this
    exact mem_iUnion.2 ⟨a, ha ▸ this⟩
  · rw [sub_zero]
    exact (FloerAnalysis.Isotopy.abs_wave_le v t).trans hv.le

omit hG in
/-- The height of a pushed point of a band. -/
private theorem push_mem {τ r t : ℝ} (hτ : τ ∈ Ioo 0 r) (ht : t ∈ Ioo 0 r) :
    t + τ * (1 - t / r) ∈ Ioo τ r := by
  have hr : 0 < r := ht.1.trans ht.2
  have h : t + τ * (1 - t / r) = τ + t / r * (r - τ) := by field_simp; ring
  have h1 := mul_pos (div_pos ht.1 hr) (sub_pos.2 hτ.2)
  have h2 := mul_lt_mul_of_pos_right ((div_lt_one hr).2 ht.2) (sub_pos.2 hτ.2)
  rw [h]
  constructor <;> linarith

/-- **Above, below and outside the bigons.**  For a small wave a function constant off curves that
are, outside the right outside, the core and the wave of the arc, and zero at the basepoint is zero
above and below both in a narrow band and everywhere else on the left. -/
theorem exists_zero_beyond {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, r ≤ δ ∧ r ≤ 1 / 2 ∧ ∀ τ ∈ Ioo 0 r, ∀ C : Set (GluedSurface L H), IsClosed C →
      C ⊆ right L H '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ ∪
        (range (fun s => G (arcPlace L H i) (s, 0)) ∪
          range (bandCurve G (τ, 0) (arcPlace L H i))) →
      (∀ s t, G (arcPlace L H i) (s, 0) ∈ left L H '' (L.endChart.symm '' closedBall 0 (5 / 32))ᶜ →
        |t| ≤ r → G (arcPlace L H i) (s, t) ∉ right L H '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ ∧
          (t ≠ 0 → t ≠ τ * Real.sin s → G (arcPlace L H i) (s, t) ∉ C)) ∧
      ∀ f : GluedSurface L H → ℤ,
        (∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u) →
        f (gluedBasepoint L H) = 0 →
        (∀ s u, G (arcPlace L H i) (s, 0) ∈
            left L H '' (L.endChart.symm '' closedBall 0 (5 / 32))ᶜ → |u| ≤ r →
          max 0 (τ * Real.sin s) < u ∨ u < min 0 (τ * Real.sin s) →
            f (G (arcPlace L H i) (s, u)) = 0) ∧
        ∀ q ∈ left L H '' (L.endChart.symm '' closedBall 0 (5 / 32))ᶜ,
          (∀ s u, |u| < r → G (arcPlace L H i) (s, u) ≠ q) → f q = 0 := by
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  set k := arcPlace L H i with hk
  set X := right L H '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ
  set O := left L H '' (L.endChart.symm '' closedBall 0 (5 / 32))ᶜ
  set E := left L H '' (L.endChart.symm '' ball 0 (5 / 32))ᶜ
  have hOE : O ⊆ E := image_mono (compl_subset_compl.2 (image_mono ball_subset_closedBall))
  have hO : IsOpen O := (left L H).isOpen_image_of_subset_source
    (isCompact_disc L (by norm_num)).isClosed.isOpen_compl
    fun x hx => mem_left_of_notMem L H (by norm_num) hx
  obtain ⟨r₁, hr₁, hmargin⟩ := hG.exists_margin (isClosed_left_outside L H)
    (isClosed_rightOutside L H).isOpen_compl (disjoint_rightOutside L H).symm.subset_compl_right
  obtain ⟨r, hr, hrr₁, hrδ, hr2⟩ : ∃ r > 0, r ≤ r₁ ∧ r ≤ δ ∧ r ≤ 1 / 2 :=
    ⟨min (min r₁ δ) (1 / 2), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  refine ⟨r, hr, hrδ, hr2, fun τ hτ C hC hCsub => ?_⟩
  have hS := hG.bands.isBandSystem
  have hc : Continuous (G k) := (hG.bands.isBand k).contMDiff.continuous
  have hv1 : |((τ, 0) : ℝ × ℝ).1| + |((τ, 0) : ℝ × ℝ).2| < 1 := by
    simp [abs_of_pos hτ.1]; linarith [hτ.2]
  have hw : ∀ s, |τ * Real.sin s| ≤ τ := fun s => by
    rw [abs_mul, abs_of_pos hτ.1]
    exact mul_le_of_le_one_right hτ.1.le (Real.abs_sin_le_one s)
  have hoff : ∀ s t t', G k (s, t) ∈ E → |t| ≤ r → |t' - t| ≤ r → |t'| ≤ r → t' ≠ 0 →
      t' ≠ τ * Real.sin s → G k (s, t') ∉ C := by
    intro s t t' hE ht htt ht' h0 hw' h
    rcases hCsub h with h | ⟨s', h⟩ | h
    · exact hmargin k s t t' (ht.trans (by linarith)) hE (htt.trans hrr₁) h
    · obtain ⟨-, h2, -⟩ := hS.eq_of_apply_eq k k (s', 0) (s, t') ⟨mem_univ _, by norm_num⟩
        ⟨mem_univ _, abs_lt.1 (by linarith)⟩ h
      exact h0 h2.symm
    · rw [hG.bands.range_bandCurve] at h
      obtain ⟨s', h⟩ := h
      obtain ⟨-, h2, m, hm⟩ := hS.eq_of_apply_eq k k _ (s, t')
        ⟨mem_univ _, abs_lt.1 ((FloerAnalysis.Isotopy.abs_wave_le _ s').trans_lt hv1)⟩
        ⟨mem_univ _, abs_lt.1 (by linarith)⟩ h
      simp only at h2 hm
      refine hw' ?_
      rw [← h2, show s' = s + m * (2 * π) by linarith]
      simp [FloerAnalysis.Isotopy.wave, Real.sin_add_int_mul_two_pi]
  refine ⟨fun s t hs ht => ⟨hmargin k s 0 t (by norm_num) (hOE hs)
      (by simpa using ht.trans hrr₁), hoff s 0 t (hOE hs) (by simpa using hr.le)
        (by simpa using ht) ht⟩,
    fun f hf hbase => ?_⟩
  have hfC : ContinuousOn f Cᶜ := fun y hy => (continuousAt_const.congr
    ((HS.eventually_eq_of_components hC hf hy).mono fun z hz => hz.symm)).continuousWithinAt
  -- the part off the cores, pushed off the wave
  set A := circleSet (cappedBased L H i).lower
  have hcore : ∀ s, G k (s, 0) ∈ A := fun s => by
    refine mem_iUnion.2 ⟨finSumFinEquiv (Sum.inl 0), ?_⟩
    have := (hG.core k).subset ⟨s, rfl⟩
    simpa [hk, arcPlace, cappedIndex] using this
  have hAmem : ∀ x ∈ O, x ∈ A → ∃ s, G k (s, 0) = x := fun x hx hA => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hA
    rcases cappedIndex_cases (L := L) (H := H) i j with h | ⟨a, ha⟩
    · have hc' : (cappedBased L H i).lower j = lowerCircle L H (lowerIndex L H k) := by
        rw [hk, ← h, Equiv.apply_symm_apply]
        rfl
      rwa [hc', ← hG.core k] at hj
    · refine absurd (hOE hx) (disjoint_left.1 (disjoint_rightOutside L H)
        (image_mono (compl_subset_compl.2 (image_mono ball_subset_closedBall))
          (range_inr_subset_rightOutside L H a ?_)))
      simpa [ha] using hj
  set φ : ℝ → Fin (L.genus + H.genus) → ℝ × ℝ → ℝ :=
    fun e j p => if j = k then p.2 + e * max 0 (1 - |p.2| / r) else p.2 with hφ
  have hper : ∀ e j t, Periodic (fun s => φ e j (s, t)) (2 * π) := fun e j t s => rfl
  have hφc : ∀ e j, Continuous (φ e j) := fun e j => by
    simp only [hφ]
    split_ifs <;> fun_prop
  have hout : ∀ e t, r ≤ |t| → ∀ j s, φ e j (s, t) = t := fun e t ht j s => by
    simp only [hφ, max_eq_left (show 1 - |t| / r ≤ 0 by rw [sub_nonpos, le_div_iff₀ hr]; linarith),
      mul_zero, add_zero, ite_self]
  have hfix : ∀ e j p, 1 / 2 ≤ |(p : ℝ × ℝ).2| → φ e j p = p.2 := fun e j p hp =>
    hout e p.2 (hr2.trans hp) j p.1
  set N := G k '' (univ ×ˢ Ioo (-1) 0)
  have hNo : IsOpen N := hS.isOpen_image k _ (isOpen_univ.prod isOpen_Ioo) fun p hp =>
    ⟨mem_univ _, hp.2.1, by linarith [hp.2.2]⟩
  have hN : ∀ s t, |t| < 1 → (G k (s, t) ∈ N ↔ t < 0) := fun s t ht => by
    refine ⟨?_, fun h => ⟨(s, t), ⟨mem_univ _, (abs_lt.1 ht).1, h⟩, rfl⟩⟩
    rintro ⟨⟨s', t'⟩, hp', he⟩
    have := (hS.eq_of_apply_eq k k (s', t') (s, t)
      ⟨mem_univ _, hp'.2.1, by linarith [hp'.2.2]⟩ ⟨mem_univ _, abs_lt.1 ht⟩ he).2.1
    simp only at this
    exact this ▸ hp'.2.2
  classical
  set Ψ : GluedSurface L H → GluedSurface L H :=
    fun x => if x ∈ N then bandPush G (φ (-τ)) x else bandPush G (φ τ) x with hΨ
  have hid : ∀ e x, (∀ s t, |t| < r → G k (s, t) ≠ x) → bandPush G (φ e) x = x := fun e x hx => by
    by_cases hband : ∃ j, ∃ p ∈ bandStrip, G j p = x
    · obtain ⟨j, ⟨s, t⟩, hp, rfl⟩ := hband
      rw [hS.bandPush_apply (hper e) hp]
      by_cases hj : j = k
      · subst hj
        exact congrArg (fun u => G k (s, u))
          (hout e t (not_lt.1 fun h => hx s t h rfl) _ s)
      · simp [hφ, hj]
    · push Not at hband
      exact bandPush_of_notMem _ hband
  have hΨid : ∀ x, (∀ s t, |t| < r → G k (s, t) ≠ x) → Ψ x = x := fun x hx => by
    simp [hΨ, hid _ _ hx]
  have hΨapply : ∀ s t, |t| < r → G k (s, t) ∉ A →
      (0 < t ∧ Ψ (G k (s, t)) = G k (s, t + τ * (1 - t / r))) ∨
        (t < 0 ∧ Ψ (G k (s, t)) = G k (s, -(-t + τ * (1 - -t / r)))) := by
    intro s t ht hA
    have hp : ((s, t) : ℝ × ℝ) ∈ bandStrip := ⟨mem_univ _, abs_lt.1 (by linarith)⟩
    have hm : max 0 (1 - |t| / r) = 1 - |t| / r :=
      max_eq_right (sub_nonneg.2 ((div_le_one hr).2 ht.le))
    rcases lt_or_gt_of_ne (show t ≠ 0 from fun h => hA (h ▸ hcore s)) with h | h
    · refine Or.inr ⟨h, ?_⟩
      simp only [hΨ, if_pos ((hN s t (by linarith)).2 h), hS.bandPush_apply (hper (-τ)) hp]
      rw [abs_of_neg h] at hm
      simp only [hφ, if_true, abs_of_neg h, hm]
      congr 2
      ring
    · refine Or.inl ⟨h, ?_⟩
      simp only [hΨ, if_neg fun hm' => lt_asymm h ((hN s t (by linarith)).1 hm'),
        hS.bandPush_apply (hper τ) hp]
      rw [abs_of_pos h] at hm
      simp only [hφ, if_true, abs_of_pos h, hm]
  have hΨc : ContinuousOn Ψ (O \ A) := by
    rintro x ⟨-, hxA⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hcont : ∀ e, ContinuousAt (bandPush G (φ e)) x := fun e =>
      (hS.continuous_bandPush (hper e) (hφc e) (hfix e)).continuousAt
    by_cases hxN : x ∈ N
    · exact (hcont (-τ)).congr
        (eventually_of_mem (hNo.mem_nhds hxN) fun y hy => (if_pos hy).symm)
    set Z := G k '' (Icc 0 (2 * π) ×ˢ Icc (-r) r)
    by_cases hxZ : x ∈ Z
    · obtain ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ := hxZ
      have ht1 : |t| < 1 := (abs_le.2 ht).trans_lt (by linarith)
      have ht0 : 0 < t := lt_of_le_of_ne (not_lt.1 fun h => hxN ((hN s t ht1).2 h))
        fun h => hxA (h ▸ hcore s)
      refine (hcont τ).congr (eventually_of_mem ((hS.isOpen_image k _
        (isOpen_univ.prod (isOpen_Ioo (a := 0) (b := 1))) fun p hp =>
          ⟨mem_univ _, by linarith [hp.2.1], hp.2.2⟩).mem_nhds
          ⟨(s, t), ⟨mem_univ _, ht0, (abs_lt.1 ht1).2⟩, rfl⟩) ?_)
      rintro _ ⟨⟨s', t'⟩, hp', rfl⟩
      exact (if_neg fun h => lt_asymm hp'.2.1
        ((hN s' t' (abs_lt.2 ⟨by linarith [hp'.2.1], hp'.2.2⟩)).1 h)).symm
    · have hZc : IsClosed Z := ((isCompact_Icc.prod isCompact_Icc).image hc).isClosed
      refine continuousAt_id.congr (eventually_of_mem (hZc.isOpen_compl.mem_nhds hxZ)
        fun y hy => (hΨid y fun s t ht he => hy ?_).symm)
      obtain ⟨s', hs', he'⟩ := (hS.periodic k t).exists_mem_Ico₀ Real.two_pi_pos s
      exact ⟨(s', t), ⟨Ico_subset_Icc_self hs', abs_le.1 ht.le⟩, he'.symm.trans he⟩
  have hΨC : MapsTo Ψ (O \ A) Cᶜ := by
    intro x hx
    by_cases hband : ∃ s t, |t| < r ∧ G k (s, t) = x
    · obtain ⟨s, t, ht, rfl⟩ := hband
      have ht' := abs_lt.1 ht
      have h4 := abs_le.1 (hw s)
      rcases hΨapply s t ht hx.2 with ⟨h, he⟩ | ⟨h, he⟩
      · obtain ⟨h1, h2⟩ := push_mem (τ := τ) hτ ⟨h, ht'.2⟩
        rw [he]
        refine hoff s t _ (hOE hx.1) ht.le ?_ ?_ (by linarith [hτ.1]) (by linarith) <;>
          rw [abs_le] <;> constructor <;> linarith [hτ.1]
      · obtain ⟨h1, h2⟩ := push_mem (τ := τ) hτ ⟨neg_pos.2 h, by linarith⟩
        rw [he]
        refine hoff s t _ (hOE hx.1) ht.le ?_ ?_ (by linarith [hτ.1]) (by linarith) <;>
          rw [abs_le] <;> constructor <;> linarith [hτ.1]
    · push Not at hband
      rw [hΨid x hband]
      intro h
      rcases hCsub h with h | ⟨s, h⟩ | h
      · exact disjoint_left.1 (disjoint_rightOutside L H) h (hOE hx.1)
      · exact hband s 0 (by simpa using hr) h
      · rw [hG.bands.range_bandCurve] at h
        obtain ⟨s, h⟩ := h
        refine hband s _ ?_ h
        simpa [FloerAnalysis.Isotopy.wave] using (hw s).trans_lt hτ.2
  have hzero : ∀ x ∈ O \ A, f (Ψ x) = 0 := by
    intro x hx
    have hset : (A ∪ Oᶜ)ᶜ = O \ A := by
      rw [compl_union, compl_compl, inter_comm]
      rfl
    have hb := basepoint_mem_connectedComponentIn L H i (ρ := 5 / 32) ⟨by norm_num, by norm_num⟩
      (X := Oᶜ) disjoint_compl_left hx.1 (show x ∈ (A ∪ Oᶜ)ᶜ from hset.symm ▸ hx)
    rw [hset] at hb
    have he := eq_of_continuousOn_of_isPreconnected (hfC.comp hΨc hΨC)
      isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      (mem_connectedComponentIn hx) hb
    have hoffb : ∀ j, ∀ p ∈ bandStrip, G j p ≠ gluedBasepoint L H := fun j p hp he' =>
      hG.bands.notMem j p (abs_lt.2 hp.2) (Or.inl he')
    simp only [comp_apply] at he
    rw [he]
    simp [hΨ, bandPush_of_notMem _ hoffb, hbase]
  refine ⟨fun s u hs hu hcase => ?_, fun q hq hqband => ?_⟩
  · have hev : ∀ᶠ t in 𝓝 (0 : ℝ), G k (s, t) ∈ O ∧ |t| < r := by
      have hcu : Continuous fun t : ℝ => G k (s, t) :=
        hc.comp (continuous_const.prodMk continuous_id)
      exact (hcu.continuousAt.eventually_mem (hO.mem_nhds hs)).and
        (continuous_abs.continuousAt.eventually_lt continuousAt_const (by simpa using hr))
    have hnot : ∀ t, t ≠ 0 → |t| < r → G k (s, t) ∈ O → G k (s, t) ∉ A := by
      intro t h0 h1 hO' hA
      obtain ⟨s', hs'⟩ := hAmem _ hO' hA
      exact h0 (hS.eq_of_apply_eq k k (s', 0) (s, t) ⟨mem_univ _, by norm_num⟩
        ⟨mem_univ _, abs_lt.1 (by linarith)⟩ hs').2.1.symm
    have hseg : ∀ p, f (G k (s, p)) = 0 → (∀ x ∈ uIcc u p, |x| ≤ r ∧ x ≠ 0 ∧ x ≠ τ * Real.sin s) →
        f (G k (s, u)) = 0 := fun p hp h => by
      rw [← hp]
      exact eq_of_continuousOn_of_isPreconnected hfC
        (isPreconnected_uIcc.image _
          (hc.comp (continuous_const.prodMk continuous_id)).continuousOn)
        (image_subset_iff.2 fun x hx => hoff s 0 x (hOE hs) (by simpa using hr.le)
          (by simpa using (h x hx).1) (h x hx).1 (h x hx).2.1 (h x hx).2.2)
        ⟨u, left_mem_uIcc, rfl⟩ ⟨p, right_mem_uIcc, rfl⟩
    have h4 := abs_le.1 (hw s)
    have hu' := abs_le.1 hu
    rcases hcase with h | h
    · obtain ⟨t, ⟨htO, htr⟩, ht⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
        (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      have hA := hnot t (ne_of_gt ht) htr htO
      have hz := hzero _ ⟨htO, hA⟩
      rcases hΨapply s t htr hA with ⟨ht', he⟩ | ⟨ht', -⟩
      swap
      · exact absurd ht' (lt_asymm ht)
      obtain ⟨h1, h2⟩ := push_mem (τ := τ) hτ ⟨ht', (abs_lt.1 htr).2⟩
      rw [he] at hz
      obtain ⟨h5, h6⟩ := max_lt_iff.1 h
      refine hseg _ hz fun x hx => ?_
      have hlo : max 0 (τ * Real.sin s) < x :=
        (lt_min h (max_lt (by linarith [hτ.1]) (by linarith))).trans_le hx.1
      obtain ⟨h7, h8⟩ := max_lt_iff.1 hlo
      exact ⟨by rw [abs_of_pos h7]; exact hx.2.trans (max_le hu'.2 h2.le), h7.ne', h8.ne'⟩
    · obtain ⟨t, ⟨htO, htr⟩, ht⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
        (eventually_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
      have hA := hnot t (ne_of_lt ht) htr htO
      have hz := hzero _ ⟨htO, hA⟩
      rcases hΨapply s t htr hA with ⟨ht', -⟩ | ⟨ht', he⟩
      · exact absurd ht' (lt_asymm ht)
      obtain ⟨h1, h2⟩ := push_mem (τ := τ) hτ ⟨neg_pos.2 ht', by linarith [(abs_lt.1 htr).1]⟩
      rw [he] at hz
      refine hseg _ hz fun x hx => ?_
      have hhi : x < min 0 (τ * Real.sin s) :=
        hx.2.trans_lt (max_lt h (lt_min (by linarith [hτ.1]) (by linarith)))
      obtain ⟨h7, h8⟩ := lt_min_iff.1 hhi
      refine ⟨?_, h7.ne, h8.ne⟩
      rw [abs_of_neg h7]
      linarith [(le_min hu'.1 (by linarith : -r ≤ -(-t + τ * (1 - -t / r)))).trans hx.1]
  · have hqA : q ∉ A := fun hA => by
      obtain ⟨s, hs⟩ := hAmem q hq hA
      exact hqband s 0 (by simpa using hr) hs
    simpa [hΨid q hqband] using hzero q ⟨hq, hqA⟩

/-- **The values outside the band core.**  A function constant off curves that are, outside the
right outside, the core and the wave of the arc, and jumps alike on the wave on both sides of one
zero, vanishes outside the band core if it vanishes at the basepoint and is non-negative. -/
theorem exists_pieceFree_of_jump (hpos : Isotopy.IsPositiveAt (G (arcPlace L H i)) 0) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 < δ) :
    ∃ τ₀ > 0, τ₀ ≤ 1 ∧ ∀ τ ∈ Ioo 0 τ₀, ∀ C : Set (GluedSurface L H), IsClosed C →
      C ⊆ right L H '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ ∪
        (range (fun s => G (arcPlace L H i) (s, 0)) ∪
          range (bandCurve G (τ, 0) (arcPlace L H i))) →
      ∀ f : GluedSurface L H → ℤ,
        (∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u) →
        f (gluedBasepoint L H) = 0 → (∀ u ∉ C, 0 ≤ f u) →
        ∀ θ n, (θ = 0 ∨ θ = π) →
          (∀ᶠ t in 𝓝[≠] θ, HasJump f (bandCurve G (τ, 0) (arcPlace L H i)) t n) →
          ∀ q ∉ rightBandCore L H G i ε δ, q ∉ C → f q = 0 := by
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  obtain ⟨r, hr, hrδ, hr2, hdata⟩ := hG.exists_zero_beyond i hδ
  refine ⟨r / 2, half_pos hr, by linarith,
    fun τ hτ₂ C hC hCsub f hf hbase hnn θ n hθ hjump => ?_⟩
  have hτ : τ ∈ Ioo 0 r := ⟨hτ₂.1, by linarith [hτ₂.2]⟩
  obtain ⟨hoff, hdata⟩ := hdata τ hτ C hC hCsub
  obtain ⟨hbeyond, hrest⟩ := hdata f hf hbase
  set k := arcPlace L H i with hk
  set O := left L H '' (L.endChart.symm '' closedBall 0 (5 / 32))ᶜ
  have hO : IsOpen O := (left L H).isOpen_image_of_subset_source
    (isCompact_disc L (by norm_num)).isClosed.isOpen_compl
    fun x hx => mem_left_of_notMem L H (by norm_num) hx
  have hB := hG.bands.isBand k
  have hS := hG.bands.isBandSystem
  have hc : Continuous (G k) := hB.contMDiff.continuous
  have hfC : ContinuousOn f Cᶜ := fun y hy => (continuousAt_const.congr
    ((HS.eventually_eq_of_components hC hf hy).mono fun z hz => hz.symm)).continuousWithinAt
  have hv1 : |((τ, 0) : ℝ × ℝ).1| + |((τ, 0) : ℝ × ℝ).2| < 1 := by
    simp [abs_of_pos hτ.1]; linarith [hτ.2]
  have hw : ∀ s, |τ * Real.sin s| ≤ τ := fun s => by
    rw [abs_mul, abs_of_pos hτ.1]
    exact mul_le_of_le_one_right hτ.1.le (Real.abs_sin_le_one s)
  have hhalf : ∀ s ∈ Icc 0 π, G k (s, 0) ∈ O := fun s hs =>
    mem_left_outside_of_notMem L H fun h => hG.notMem_rightCore hs i (interior_subset h)
  have hθ' : θ ∈ Icc 0 π := by
    rcases hθ with rfl | rfl
    exacts [⟨le_rfl, Real.pi_pos.le⟩, ⟨Real.pi_pos.le, le_rfl⟩]
  -- at the zero the two middle values cancel
  set M := bandCurve G (τ, 0) k
  have hM : ∀ t : ℝ, M (Circle.exp t) = G k (t, τ * Real.sin t) := fun t => by
    simp only [M, hG.bands.bandCurve_exp hv1]
    simp [FloerAnalysis.Isotopy.wave]
  have hfam := hG.bands.isCurveFamily_bandCurve hv1
  have hside : ∀ t, G k (t, 0) ∈ O → HasJump f M t n → τ * Real.sin t ≠ 0 →
      n = if 0 < τ * Real.sin t then -f (G k (t, τ * Real.sin t / 2))
        else f (G k (t, τ * Real.sin t / 2)) := by
    intro t htO hn hne
    set w := τ * Real.sin t with hwt
    have hwr := abs_le.1 (hw t)
    have hτr := hτ.2
    have hτr2 := hτ₂.2
    have hloc : ∀ᶠ y in 𝓝 (M (Circle.exp t)), y ∈ C → y ∈ range M := by
      have hcl : IsClosed (right L H '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ ∪
          range fun s => G k (s, 0)) :=
        (isClosed_rightOutside L H).union (((hS.periodic k 0).image_Icc Real.two_pi_pos 0) ▸
          (isCompact_Icc.image (hc.comp (continuous_id.prodMk continuous_const))).isClosed)
      refine eventually_of_mem (hcl.isOpen_compl.mem_nhds ?_) fun y hy hyC =>
        (hCsub hyC).elim (fun h => absurd (Or.inl h) hy) fun h =>
          h.elim (fun h => absurd (Or.inr h) hy) id
      rw [hM]
      rintro (h | ⟨s', h⟩)
      · exact (hoff t w htO (by linarith [hw t])).1 h
      · exact hne (hS.eq_of_apply_eq k k (s', 0) (t, w) ⟨mem_univ _, by norm_num⟩
          ⟨mem_univ _, abs_lt.1 ((hw t).trans_lt (by linarith))⟩ h).2.1.symm
    have hcol : ∀ {r' : ℝ}, 0 < r' → (∀ u ∈ Icc (-r') r', u ≠ 0 → G k (t, w + u) ∉ C) →
        f (G k (t, w + r')) - f (G k (t, w - r')) = n := fun {r'} h1 h2 =>
      sub_eq_of_band_column hB hpos hC hf (hfam.injective k) (hfam.contMDiff k)
        (hfam.velocity_ne_zero k) (h := fun t => τ * Real.sin t)
        ((Real.hasDerivAt_sin t).const_mul τ) (Eventually.of_forall hM)
        ((hw t).trans_lt (by linarith)) hn hloc h1 h2
    rcases lt_or_gt_of_ne hne with hneg | hpos'
    · have h := hcol (r' := -w / 2) (by linarith) fun u hu hu0 =>
        (hoff t _ htO (by rw [abs_le]; constructor <;> linarith [hu.1, hu.2])).2
          (by linarith [hu.2]) (fun e => hu0 (by linarith))
      have hb := hbeyond t (w + w / 2) htO (by rw [abs_le]; constructor <;> linarith)
        (Or.inr (lt_min (by linarith) (by linarith)))
      rw [show w + -w / 2 = w / 2 by ring, show w - -w / 2 = w + w / 2 by ring, hb, sub_zero] at h
      rw [if_neg (not_lt.2 hneg.le), h]
    · have h := hcol (r' := w / 2) (by linarith) fun u hu hu0 =>
        (hoff t _ htO (by rw [abs_le]; constructor <;> linarith [hu.1, hu.2])).2
          (by linarith [hu.1]) (fun e => hu0 (by linarith))
      rw [show w - w / 2 = w / 2 by ring, hbeyond t (w + w / 2) htO
        (by rw [abs_le]; constructor <;> linarith)
        (Or.inl (max_lt (by linarith) (by linarith))), zero_sub] at h
      rw [if_pos hpos', h]
  have hnn' : ∀ t, G k (t, 0) ∈ O → τ * Real.sin t ≠ 0 →
      0 ≤ f (G k (t, τ * Real.sin t / 2)) := fun t htO hne => by
    have h1 := abs_le.1 (hw t)
    refine hnn _ ((hoff t _ htO ?_).2 (by simpa using hne) fun e => hne (by linarith))
    rw [abs_le]
    constructor <;> linarith [hτ.2]
  have hev : ∀ᶠ t in 𝓝[≠] θ, G k (t, 0) ∈ O ∧ HasJump f M t n := by
    have hcu : Continuous fun t : ℝ => G k (t, 0) :=
      hc.comp (continuous_id.prodMk continuous_const)
    exact (Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (hcu.continuousAt.eventually_mem (hO.mem_nhds (hhalf θ hθ')))).and hjump
  obtain ⟨e, he, he1, hplus, hminus⟩ : ∃ e, 0 < e ∧ e < π ∧
      (G k (θ + e, 0) ∈ O ∧ HasJump f M (θ + e) n) ∧
      (G k (θ - e, 0) ∈ O ∧ HasJump f M (θ - e) n) := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ρ, hρ, h⟩ := hev
    have hpos' : 0 < min (ρ / 2) 1 := lt_min (half_pos hρ) one_pos
    refine ⟨_, hpos', (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three]),
      h ?_ ?_, h ?_ ?_⟩
    · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hpos']
      linarith [min_le_left (ρ / 2) 1]
    · simp only [mem_compl_iff, mem_singleton_iff, add_eq_left]; exact hpos'.ne'
    · rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hpos']
      linarith [min_le_left (ρ / 2) 1]
    · simp only [mem_compl_iff, mem_singleton_iff, sub_eq_self]; exact hpos'.ne'
  obtain ⟨tp, tm, htp, htpO, htmO, hsm⟩ : ∃ tp tm, tp ∈ Ioo 0 π ∧
      (G k (tp, 0) ∈ O ∧ HasJump f M tp n) ∧ (G k (tm, 0) ∈ O ∧ HasJump f M tm n) ∧
      Real.sin tm < 0 := by
    have hs := Real.sin_pos_of_pos_of_lt_pi he he1
    rcases hθ with rfl | rfl
    · exact ⟨0 + e, 0 - e, ⟨by linarith, by linarith⟩, hplus, hminus,
        by rw [zero_sub, Real.sin_neg]; linarith⟩
    · exact ⟨π - e, π + e, ⟨by linarith, by linarith⟩, hminus, hplus,
        by rw [add_comm, Real.sin_add_pi]; linarith⟩
  have hsp := mul_pos hτ.1 (Real.sin_pos_of_pos_of_lt_pi htp.1 htp.2)
  have hsn := mul_neg_of_pos_of_neg hτ.1 hsm
  have e1 := hside tp htpO.1 htpO.2 hsp.ne'
  have e2 := hside tm htmO.1 htmO.2 hsn.ne
  rw [if_pos hsp] at e1
  rw [if_neg (not_lt.2 hsn.le)] at e2
  have hmid : f (G k (tp, τ * Real.sin tp / 2)) = 0 := by
    linarith [hnn' tp htpO.1 hsp.ne', hnn' tm htmO.1 hsn.ne]
  -- the bigon is connected
  have hbigon : ∀ s ∈ Ioo 0 π, ∀ u ∈ Ioo 0 (τ * Real.sin s), f (G k (s, u)) = 0 := by
    intro s hs u hu
    rw [← hmid]
    set P := (fun p : ℝ × ℝ => G k (p.1, p.2 * (τ * Real.sin p.1))) '' (Ioo 0 π ×ˢ Ioo 0 1)
    refine eq_of_continuousOn_of_isPreconnected hfC (t := P)
      ((isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (hc.comp (by fun_prop)).continuousOn)
      (image_subset_iff.2 fun p hp => ?_)
      ⟨(s, u / (τ * Real.sin s)), ⟨hs, div_pos hu.1 (hu.1.trans hu.2),
        (div_lt_one (hu.1.trans hu.2)).2 hu.2⟩, by
        simp only [div_mul_cancel₀ _ (hu.1.trans hu.2).ne']⟩
      ⟨(tp, 1 / 2), ⟨htp, by norm_num, by norm_num⟩, by simp only; congr 2; ring⟩
    have h0 := mul_pos hτ.1 (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2)
    have h1 := mul_lt_mul_of_pos_right hp.2.2 h0
    have h2 := (le_abs_self _).trans (hw p.1)
    have h3 := mul_pos hp.2.1 h0
    exact (hoff _ _ (hhalf _ (Ioo_subset_Icc_self hp.1))
      (by rw [abs_of_pos h3]; linarith [hτ.2])).2 h3.ne' (by linarith)
  -- the point
  intro q hqR hqC
  by_cases hband : ∃ s u, |u| < r ∧ G k (s, u) = q
  swap
  · push Not at hband
    exact hrest q (mem_left_outside_of_notMem L H fun h => hqR (Or.inl (interior_subset h))) hband
  obtain ⟨s₀, u, hu, rfl⟩ := hband
  obtain ⟨s, hs, he'⟩ := (hS.periodic k u).exists_mem_Ico₀ Real.two_pi_pos s₀
  rw [he'] at hqR hqC ⊢
  have hu' : u ∈ Icc (-δ) δ := abs_le.1 (hu.le.trans hrδ)
  have hsI : s ∈ Ioo 0 π := by
    refine ⟨lt_of_le_of_ne hs.1 fun h0 => hqR (Or.inr ⟨(2 * π, u), ⟨⟨?_, ?_⟩, hu'⟩, ?_⟩),
      not_le.1 fun h => hqR (Or.inr ⟨(s, u), ⟨⟨by linarith, by linarith [hs.2]⟩, hu'⟩, rfl⟩)⟩
    · linarith [Real.pi_pos]
    · linarith
    · rw [← h0]
      simpa using (hS.periodic k u) 0
  -- near it there is a point off both curves
  obtain ⟨u', ⟨hu'eq, hu'r⟩, hu'0, hu'w⟩ :
      ∃ u', (f (G k (s, u')) = f (G k (s, u)) ∧ |u'| < r) ∧ u' ≠ 0 ∧ u' ≠ τ * Real.sin s := by
    have hcu : Continuous fun u' : ℝ => G k (s, u') :=
      hc.comp (continuous_const.prodMk continuous_id)
    have h1 : ∀ᶠ u' in 𝓝[≠] u, f (G k (s, u')) = f (G k (s, u)) ∧ |u'| < r :=
      nhdsWithin_le_nhds ((hcu.continuousAt.eventually
        (HS.eventually_eq_of_components hC hf hqC)).and
          (continuous_abs.continuousAt.eventually_lt continuousAt_const hu))
    have hne : ∀ c : ℝ, ∀ᶠ z in 𝓝[≠] u, z ≠ c := fun c => by
      rcases eq_or_ne c u with rfl | hne
      · exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne.symm)
    exact (h1.and ((hne 0).and (hne (τ * Real.sin s)))).exists
  rw [← hu'eq]
  have h0 := mul_pos hτ.1 (Real.sin_pos_of_pos_of_lt_pi hsI.1 hsI.2)
  rcases lt_or_gt_of_ne hu'0 with h | h
  · exact hbeyond s u' (hhalf s (Ioo_subset_Icc_self hsI)) hu'r.le
      (Or.inr (lt_min h (h.trans h0)))
  rcases lt_or_gt_of_ne hu'w with h' | h'
  · exact hbigon s hsI u' ⟨h, h'⟩
  · exact hbeyond s u' (hhalf s (Ioo_subset_Icc_self hsI)) hu'r.le (Or.inl (max_lt h h'))

/-- The jumps of the wave are alike near a zero that is no vertex. -/
theorem eventually_hasJump_of_edge {τ : ℝ} (hτ : |τ| < 1) {θ : ℝ} (hθ : θ = 0 ∨ θ = π)
    {f : GluedSurface L H → ℤ} {b c : Fin H.genus → Circle → GluedSurface L H}
    {x x' : SymmetricProductSpace (GluedSurface L H) H.genus}
    (hf : HS.HasEdgeJumps f (translatedLower G (τ, 0) i) (circleSet b ∪ circleSet c) x x')
    (hx : G (arcPlace L H i) (θ, 0) ∉ SymmetricProductSpace.points x)
    (hx' : G (arcPlace L H i) (θ, 0) ∉ SymmetricProductSpace.points x')
    (hoff : ∀ᶠ t in 𝓝[≠] θ,
      G (arcPlace L H i) (t, τ * Real.sin t) ∉ circleSet b ∪ circleSet c) :
    ∃ n, ∀ᶠ t in 𝓝[≠] θ, HasJump f (bandCurve G (τ, 0) (arcPlace L H i)) t n := by
  obtain ⟨s, t', hs, ht', hjump⟩ := hf
  set k : Fin H.genus := finSumFinEquiv (Sum.inl 0) with hk
  have hkarc : translatedLower G (τ, 0) i k = bandCurve G (τ, 0) (arcPlace L H i) := by
    simp [translatedLower, arcPlace, cappedIndex, hk]
  have hv1 : |((τ, 0) : ℝ × ℝ).1| + |((τ, 0) : ℝ × ℝ).2| < 1 := by simpa using hτ
  have hM : ∀ u : ℝ, translatedLower G (τ, 0) i k (Circle.exp u) =
      G (arcPlace L H i) (u, τ * Real.sin u) := fun u => by
    rw [hkarc, hG.bands.bandCurve_exp hv1]
    simp [FloerAnalysis.Isotopy.wave]
  have hsin : Real.sin θ = 0 := by rcases hθ with rfl | rfl <;> simp
  have hne : ∀ (u : Fin H.genus → ℝ) (z : SymmetricProductSpace (GluedSurface L H) H.genus),
      SymmetricProductSpace.mk (fun l => translatedLower G (τ, 0) i l (Circle.exp (u l))) = z →
      G (arcPlace L H i) (θ, 0) ∉ SymmetricProductSpace.points z →
      ∃ N : ℤ, ∀ᶠ t in 𝓝[≠] θ, ⌊(u k - t) / (2 * π)⌋ = N := by
    intro u z hz hnot
    obtain ⟨N, d, hd, hl, hr⟩ := FloerAnalysis.DomainBoundary.exists_floor_eventually (u k) θ
    have hd0 : d = 0 := hd.2 fun h => hnot (hz ▸ SymmetricProductSpace.mem_points_mk.2
      ⟨k, by rw [h, hM, hsin, mul_zero]⟩)
    refine ⟨N, ?_⟩
    rw [← nhdsLT_sup_nhdsGT, eventually_sup]
    exact ⟨hl, by simpa [hd0] using hr⟩
  obtain ⟨N, hN⟩ := hne s x hs hx
  obtain ⟨N', hN'⟩ := hne t' x' ht' hx'
  refine ⟨N' - N, ?_⟩
  filter_upwards [hN, hN', hoff] with u h1 h2 h3
  rw [← hkarc]
  have h4 := hjump k u (by rwa [hM])
  rwa [crossCount, h1, h2] at h4

/-- A wave leaves a set in the right outside and the core of its arc next to each zero. -/
theorem eventually_wave_notMem {τ : ℝ} (hτ : τ ≠ 0) (hτ1 : |τ| < 1) {θ : ℝ}
    (hθ : θ = 0 ∨ θ = π) {A : Set (GluedSurface L H)}
    (hA : A ⊆ right L H '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ ∪
      range (fun s => G (arcPlace L H i) (s, 0))) :
    (∀ᶠ t in 𝓝[≠] θ, G (arcPlace L H i) (t, τ * Real.sin t) ∉ A) ∧
      G (arcPlace L H i) (θ, 0) ∉ right L H '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ := by
  set k := arcPlace L H i
  have hθ' : θ ∈ Icc 0 π := by
    rcases hθ with rfl | rfl
    exacts [⟨le_rfl, Real.pi_pos.le⟩, ⟨Real.pi_pos.le, le_rfl⟩]
  have hsin : Real.sin θ = 0 := by rcases hθ with rfl | rfl <;> simp
  have hX : G k (θ, 0) ∉ right L H '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ := fun h =>
    disjoint_left.1 (disjoint_rightOutside L H) h
      (image_mono (compl_subset_compl.2 (image_mono ball_subset_closedBall))
        (mem_left_outside_of_notMem L H fun h' =>
          hG.notMem_rightCore hθ' i (interior_subset h')))
  refine ⟨?_, hX⟩
  have hc : Continuous fun t : ℝ => G k (t, τ * Real.sin t) :=
    (hG.bands.isBand k).contMDiff.continuous.comp (by fun_prop)
  have h1 : ∀ᶠ t in 𝓝 θ,
      G k (t, τ * Real.sin t) ∉ right L H '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ :=
    hc.continuousAt.eventually_mem ((isClosed_rightOutside L H).isOpen_compl.mem_nhds
      (by simpa [hsin] using hX))
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds θ Real.pi_pos)] with t ht hne hball h
  rcases hA h with h | ⟨s, hs⟩
  · exact ht h
  have hw : |τ * Real.sin t| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one t)).trans_lt hτ1
  have h0 := (hG.bands.isBandSystem.eq_of_apply_eq k k (s, 0) (t, τ * Real.sin t)
    ⟨mem_univ _, by norm_num⟩ ⟨mem_univ _, abs_lt.1 hw⟩ hs).2.1
  have hs0 : Real.sin (t - θ) = 0 := by
    rw [Real.sin_sub, hsin, (mul_eq_zero.1 h0.symm).resolve_left hτ]
    ring
  rw [mem_ball, Real.dist_eq, abs_lt] at hball
  exact hne (sub_eq_zero.1 ((Real.sin_eq_zero_iff_of_lt_of_lt hball.1 hball.2).1 hs0))

/-- Different zeros of the waves are different points. -/
theorem band_zero_ne {j j' : Fin (L.genus + H.genus)} {θ θ' : ℝ}
    (hθ : θ = 0 ∧ θ' = π ∨ θ = π ∧ θ' = 0) : G j (θ, 0) ≠ G j' (θ', 0) := fun he => by
  obtain ⟨-, -, n, hn⟩ := hG.bands.isBandSystem.eq_of_apply_eq j j' (θ, 0) (θ', 0)
    ⟨mem_univ _, by norm_num⟩ ⟨mem_univ _, by norm_num⟩ he
  simp only at hn
  rcases hθ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h : ((2 * n + 1 : ℤ) : ℝ) = 0 := by push_cast; nlinarith [Real.pi_pos]
    norm_cast at h
    omega
  · have h : ((2 * n - 1 : ℤ) : ℝ) = 0 := by push_cast; nlinarith [Real.pi_pos]
    norm_cast at h
    omega

/-- **The piece triangles through the zero at `π` are free.** -/
theorem exists_pieceFree_fst (hpos : Isotopy.IsPositiveAt (G (arcPlace L H i)) 0) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 < δ) :
    ∃ τ₀ > 0, ∀ τ ∈ Ioo 0 τ₀, ∀ b : Fin H.genus → Circle → GluedSurface L H,
      (∀ l, Continuous (b l)) →
      circleSet b ⊆ right L H '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ ∪
        range (fun s => G (arcPlace L H i) (s, 0)) →
      ∀ (y v : SymmetricProductSpace (GluedSurface L H) H.genus) (f : GluedSurface L H → ℤ),
        (∀ p ∈ SymmetricProductSpace.points v, p ∈ circleSet (cappedBased L H i).upper) →
        HS.IsTriangleDomain (translatedLower G (τ, 0) i) b (cappedBased L H i).upper
          (SymmetricProductSpace.mk fun l =>
            G ((lowerIndex L H).symm (cappedIndex L H i l)) (π, 0)) y v f →
        f (gluedBasepoint L H) = 0 →
        (∀ u ∉ circleSet (translatedLower G (τ, 0) i) ∪ circleSet b ∪
          circleSet (cappedBased L H i).upper, 0 ≤ f u) →
        ∀ q ∉ rightBandCore L H G i ε δ,
          q ∉ circleSet (translatedLower G (τ, 0) i) ∪ circleSet b ∪
            circleSet (cappedBased L H i).upper → f q = 0 := by
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  obtain ⟨τ₁, hτ₁, hτ₁1, hfree⟩ := hG.exists_pieceFree_of_jump i hpos hε hδ
  obtain ⟨τ₂, hτ₂, hsub⟩ := hG.exists_translate_subset i
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, fun τ hτ b hb hbsub y v f hv hdom hbase hnn => ?_⟩
  have hτ1 : |τ| < 1 := by rw [abs_of_pos hτ.1]; linarith [hτ.2, min_le_left τ₁ τ₂]
  have hv1 : |((τ, 0) : ℝ × ℝ).1| + |((τ, 0) : ℝ × ℝ).2| < τ₂ := by
    simp [abs_of_pos hτ.1]; linarith [hτ.2, min_le_right τ₁ τ₂]
  have hfam := hG.bands.isCurveFamily_bandCurve (v := (τ, 0)) (by simpa using hτ1)
  have hcl : ∀ {e : Fin H.genus → Circle → GluedSurface L H}, (∀ l, Continuous (e l)) →
      IsClosed (circleSet e) :=
    fun he => isClosed_iUnion_of_finite fun l => (isCompact_range (he l)).isClosed
  have hMsub : circleSet (translatedLower G (τ, 0) i) ⊆
      right L H '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ ∪
        range (bandCurve G (τ, 0) (arcPlace L H i)) := iUnion_subset fun l => by
    by_cases hl : (lowerIndex L H).symm (cappedIndex L H i l) = arcPlace L H i
    · exact (congrArg (fun j => range (bandCurve G (τ, 0) j)) hl).subset.trans subset_union_right
    · exact (hsub _ hv1 l hl).trans subset_union_left
  obtain ⟨hoff, hX0⟩ := hG.eventually_wave_notMem i hτ.1.ne' hτ1 (θ := 0) (Or.inl rfl)
    (A := circleSet b ∪ circleSet (cappedBased L H i).upper)
    (union_subset hbsub ((upper_subset_rightOutside L H i).trans subset_union_left))
  obtain ⟨n, hn⟩ := hG.eventually_hasJump_of_edge i hτ1 (Or.inl rfl) hdom.lower
    (fun h => by
      obtain ⟨l, hl⟩ := SymmetricProductSpace.mem_points_mk.1 h
      exact hG.band_zero_ne (Or.inr ⟨rfl, rfl⟩) hl)
    (fun h => hX0 (upper_subset_rightOutside L H i (hv _ h))) hoff
  refine hfree τ ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩ _
    (((hcl fun l => hfam.continuous _).union (hcl hb)).union
      (hcl (cappedBased L H i).isCurveFamily_upper.continuous)) ?_ f
    (constant_of_triangleDomain hdom) hbase hnn 0 n (Or.inl rfl) hn
  exact union_subset (union_subset (hMsub.trans (union_subset_union_right _ subset_union_right))
    (hbsub.trans (union_subset_union_right _ subset_union_left)))
    ((upper_subset_rightOutside L H i).trans subset_union_left)

/-- **The piece triangles through the zero at `0` are free.** -/
theorem exists_pieceFree_snd (hpos : Isotopy.IsPositiveAt (G (arcPlace L H i)) 0) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 < δ) :
    ∃ τ₀ > 0, ∀ τ ∈ Ioo 0 τ₀,
      ∀ (y v : SymmetricProductSpace (GluedSurface L H) H.genus) (f : GluedSurface L H → ℤ),
        (∀ p ∈ SymmetricProductSpace.points y, p ∈ circleSet (cappedBased L H i).upper) →
        HS.IsTriangleDomain (cappedBased L H i).lower (translatedLower G (τ, 0) i)
          (cappedBased L H i).upper
          (SymmetricProductSpace.mk fun l =>
            G ((lowerIndex L H).symm (cappedIndex L H i l)) (0, 0)) y v f →
        f (gluedBasepoint L H) = 0 →
        (∀ u ∉ circleSet (cappedBased L H i).lower ∪ circleSet (translatedLower G (τ, 0) i) ∪
          circleSet (cappedBased L H i).upper, 0 ≤ f u) →
        ∀ q ∉ rightBandCore L H G i ε δ,
          q ∉ circleSet (cappedBased L H i).lower ∪ circleSet (translatedLower G (τ, 0) i) ∪
            circleSet (cappedBased L H i).upper → f q = 0 := by
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  obtain ⟨τ₁, hτ₁, hτ₁1, hfree⟩ := hG.exists_pieceFree_of_jump i hpos hε hδ
  obtain ⟨τ₂, hτ₂, hsub⟩ := hG.exists_translate_subset i
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, fun τ hτ y v f hy hdom hbase hnn => ?_⟩
  have hτ1 : |τ| < 1 := by rw [abs_of_pos hτ.1]; linarith [hτ.2, min_le_left τ₁ τ₂]
  have hv1 : |((τ, 0) : ℝ × ℝ).1| + |((τ, 0) : ℝ × ℝ).2| < τ₂ := by
    simp [abs_of_pos hτ.1]; linarith [hτ.2, min_le_right τ₁ τ₂]
  have hfam := hG.bands.isCurveFamily_bandCurve (v := (τ, 0)) (by simpa using hτ1)
  have hcl : ∀ {e : Fin H.genus → Circle → GluedSurface L H}, (∀ l, Continuous (e l)) →
      IsClosed (circleSet e) :=
    fun he => isClosed_iUnion_of_finite fun l => (isCompact_range (he l)).isClosed
  have hMsub : circleSet (translatedLower G (τ, 0) i) ⊆
      right L H '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ ∪
        range (bandCurve G (τ, 0) (arcPlace L H i)) := iUnion_subset fun l => by
    by_cases hl : (lowerIndex L H).symm (cappedIndex L H i l) = arcPlace L H i
    · exact (congrArg (fun j => range (bandCurve G (τ, 0) j)) hl).subset.trans subset_union_right
    · exact (hsub _ hv1 l hl).trans subset_union_left
  have hlow : circleSet (cappedBased L H i).lower ⊆
      right L H '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ ∪
        range (fun s => G (arcPlace L H i) (s, 0)) := iUnion_subset fun l => by
    have hl : (cappedBased L H i).lower l = lowerCircle L H (cappedIndex L H i l) := rfl
    rw [hl]
    rcases cappedIndex_cases (L := L) (H := H) i l with h | ⟨a, ha⟩
    · have h' : lowerCircle L H (cappedIndex L H i l) =
          lowerCircle L H (lowerIndex L H (arcPlace L H i)) := by
        rw [← h, Equiv.apply_symm_apply]
      rw [h', ← hG.core]
      exact subset_union_right
    · rw [ha]
      exact (range_inr_subset_rightOutside L H a).trans
        ((image_mono (compl_subset_compl.2 (image_mono ball_subset_closedBall))).trans
          subset_union_left)
  obtain ⟨hoff, hX0⟩ := hG.eventually_wave_notMem i hτ.1.ne' hτ1 (θ := π) (Or.inr rfl)
    (A := circleSet (cappedBased L H i).lower ∪ circleSet (cappedBased L H i).upper)
    (union_subset hlow ((upper_subset_rightOutside L H i).trans subset_union_left))
  obtain ⟨n, hn⟩ := hG.eventually_hasJump_of_edge i hτ1 (Or.inr rfl) hdom.upper
    (fun h => hX0 (upper_subset_rightOutside L H i (hy _ h)))
    (fun h => by
      obtain ⟨l, hl⟩ := SymmetricProductSpace.mem_points_mk.1 h
      exact hG.band_zero_ne (Or.inl ⟨rfl, rfl⟩) hl) hoff
  refine hfree τ ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩ _
    (((hcl (cappedBased L H i).isCurveFamily_lower.continuous).union
      (hcl fun l => hfam.continuous _)).union
      (hcl (cappedBased L H i).isCurveFamily_upper.continuous)) ?_ f
    (constant_of_triangleDomain hdom) hbase hnn π n (Or.inr rfl) hn
  exact union_subset (union_subset (hlow.trans (union_subset_union_right _ subset_union_left))
    (hMsub.trans (union_subset_union_right _ subset_union_right)))
    ((upper_subset_rightOutside L H i).trans subset_union_left)

end IsNeckBands

end FloerTheory.BorderedUniqueness.Cap

end
