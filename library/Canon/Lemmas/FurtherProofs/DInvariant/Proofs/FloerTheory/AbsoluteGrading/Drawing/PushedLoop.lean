import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.ClosingCrossing
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.SidePush
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.DrawnLoop
import Mathlib.Algebra.Order.Star.Real

/-!
# Pushed drawn loops

Two paths from the basepoint to one circle that agree near their start and arrive from the left
close up with an arc of the circle.  Pushes by small times, of the sign of the left side near the
circle, carry this loop into the cut surface, and there its drawing goes round each centre by the
angle of the loop with the circle drawn on its rim.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing.IsSidePath`: a path to a circle
  that arrives from the left.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.increment_eq_add_of_norm_lt`: increments of
  nearby functions.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing.eventually_draw_push_near`:
  pushed points are drawn near.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing.eventually_closedTurns_pushed`:
  the turns. -/

noncomputable section

open Set Filter Complex FloerAnalysis FloerAnalysis.IND FloerAnalysis.Increment
  FloerAnalysis.TransverseField HeegaardFloer

open scoped Manifold ContDiff Topology ComplexConjugate

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- **Nearby functions** have increments that differ by the logarithms of the ratios at the
ends. -/
theorem increment_eq_add_of_norm_lt {f g : ℝ → ℂ} {a b : ℝ} (hf : ContinuousOn f (uIcc a b))
    (hg : ContinuousOn g (uIcc a b)) (h : ∀ x ∈ uIcc a b, ‖g x - f x‖ < ‖f x‖) :
    increment g a b = increment f a b + (log (g b / f b) - log (g a / f a)) := by
  have hf0 : ∀ x ∈ uIcc a b, f x ≠ 0 := fun x hx e => by
    have := h x hx
    rw [e, norm_zero] at this
    exact absurd this (not_lt.2 (norm_nonneg _))
  have hre : ∀ x ∈ uIcc a b, 0 < (g x / f x).re := fun x hx => by
    have h1 : ‖g x / f x - 1‖ < 1 := by
      rw [div_sub_one (hf0 x hx), norm_div, div_lt_one (norm_pos_iff.2 (hf0 x hx))]
      exact h x hx
    have := (neg_le_abs _).trans (abs_re_le_norm (g x / f x - 1))
    simp only [sub_re, one_re] at this
    linarith
  have hq : ContinuousOn (fun x => g x / f x) (uIcc a b) := hg.div hf hf0
  have hne : ∀ x ∈ uIcc a b, g x / f x ≠ 0 := fun x hx e => by simpa [e] using hre x hx
  rw [← increment_eq (L := fun x => log (g x / f x)) (hq.clog fun x hx => Or.inl (hre x hx))
    fun x hx => exp_log (hne x hx), ← increment_mul hf hf0 hq hne]
  exact increment_congr fun x hx => (mul_div_cancel₀ _ (hf0 x hx)).symm

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ} {z : S}
  {D : Set S} {a : Fin n → Circle → S} {σ : S → ℂ} {stem : Fin n → ℝ → S} {β : Fin n → ℝ}

namespace CutDrawing

/-- A path from the basepoint through the cut surface to the circle `i`, arriving from the left. -/
structure IsSidePath (C : CutDrawing z D a σ stem β) (i : Fin n) (γ : ℝ → S) : Prop where
  /-- It is continuous. -/
  continuous : Continuous γ
  /-- It starts at the basepoint. -/
  start : γ 0 = z
  /-- It ends on the circle. -/
  end_mem : γ 1 ∈ range (a i)
  /-- Between its ends it is in the cut surface. -/
  mem : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ cutDomain z a
  /-- It arrives from the left side. -/
  side : ∀ᶠ t in 𝓝[<] (1 : ℝ), γ t ∈ C.sideSet (sideA i) ∧
    C.radius (sideA i) < ‖C.sideMap (sideA i) (γ t) - C.centre (sideA i)‖

variable {C : CutDrawing z D a σ stem β} {i : Fin n} {γ δ : ℝ → S}

omit [RiemannSurface S] in
/-- After its start it is in the cut surface or on the circle. -/
theorem IsSidePath.mem_or (h : C.IsSidePath i γ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    γ t ∈ cutDomain z a ∨ γ t ∈ range (a i) := by
  rcases ht.2.lt_or_eq with h1 | rfl
  exacts [Or.inl (h.mem t ⟨ht.1, h1⟩), Or.inr h.end_mem]

/-- **Near a point of the circle** it is drawn on or outside the rim. -/
theorem IsSidePath.eventually_radius_le (h : C.IsSidePath i γ) (hz : z ∉ ⋃ j, range (a j))
    {x : S} (hx : x ∈ range (a i)) :
    ∀ᶠ y in 𝓝 x, y ∈ γ '' Icc 0 1 →
      C.radius (sideA i) ≤ ‖C.sideMap (sideA i) y - C.centre (sideA i)‖ := by
  obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 h.side
  set l' := max l 0
  have hl' : l' < 1 := max_lt hl zero_lt_one
  set P := γ '' Icc 0 l'
  have hP : IsClosed P := (isCompact_Icc.image h.continuous).isClosed
  have hxP : x ∉ P := by
    rintro ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h0
    · exact hz (h.start ▸ mem_iUnion.2 ⟨i, hx⟩)
    · exact notMem_cutDomain_of_mem_range hx (h.mem t ⟨h0, ht.2.trans_lt hl'⟩)
  filter_upwards [hP.isOpen_compl.mem_nhds hxP] with y hy
  rintro ⟨t, ht, rfl⟩
  rcases ht.2.lt_or_eq with h1 | rfl
  · exact (hsub ⟨(le_max_left l 0).trans_lt (not_le.1 fun hle => hy ⟨t, ⟨ht.1, hle⟩, rfl⟩), h1⟩).2.le
  · exact ((C.sideA_rim i _ (C.range_subset i h.end_mem).1).2 h.end_mem).ge

omit [RiemannSurface S] in
/-- The circle itself is drawn on the rim. -/
theorem radius_le_of_mem_range (C : CutDrawing z D a σ stem β) {x : S} (hx : x ∈ range (a i)) :
    C.radius (sideA i) ≤ ‖C.sideMap (sideA i) x - C.centre (sideA i)‖ :=
  ((C.sideA_rim i _ (C.range_subset i hx).1).2 hx).ge

variable {Φ : ℝ → S → S} {V : S → ℂ} {ς : ℝ}

/-- **Pushed points are drawn near** the extended drawing, for small times that have the sign of
the left side near the circle. -/
theorem eventually_draw_push_near (C : CutDrawing z D a σ stem β) (hΦ : IsPush Φ V)
    (ha : ∀ j, Continuous (a j)) {K L : Set S} (hK : IsCompact K)
    (hKsub : ∀ x ∈ K, x ∈ cutDomain z a ∨ x ∈ range (a i))
    (hnear : ∀ x ∈ range (a i), ∀ᶠ y in 𝓝 x, y ∈ K →
      C.radius (sideA i) ≤ ‖C.sideMap (sideA i) y - C.centre (sideA i)‖)
    (hL : range (a i) ⊆ interior L)
    (hrad : ∀ x ∈ range (a i), ∃ w : ℂ,
      w = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (C.sideMap (sideA i)) x : ℂ →L[ℝ] ℂ) (V x) ∧
        0 < ς * (conj (C.sideMap (sideA i) x - C.centre (sideA i)) * w).re)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x ∈ K, (x ∈ L → 0 < u * ς) →
      ‖C.draw (Φ u x) - C.sideDrawn i x‖ < η := by
  suffices ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x ∈ K, x ∈ K → (x ∈ L → 0 < u * ς) →
      ‖C.draw (Φ u x) - C.sideDrawn i x‖ < η from this.mono fun u hu x hx => hu x hx hx
  refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
  have hΦc : ContinuousAt (fun p : ℝ × S => Φ p.1 p.2) (0, x) := hΦ.continuous.continuousAt
  have hsnd : Tendsto (fun p : ℝ × S => p.2) (𝓝 (0, x)) (𝓝 x) := continuous_snd.tendsto _
  have hclose : ∀ g : S → ℂ, ContinuousAt g x →
      ∀ᶠ p : ℝ × S in 𝓝 (0, x), ‖g (Φ p.1 p.2) - g p.2‖ < η := fun g hg => by
    have h1 : Tendsto (fun p : ℝ × S => g (Φ p.1 p.2) - g p.2) (𝓝 (0, x)) (𝓝 0) := by
      have h2 : Tendsto (fun p : ℝ × S => Φ p.1 p.2) (𝓝 (0, x)) (𝓝 x) := by
        simpa [hΦ.apply_zero] using hΦc.tendsto
      simpa using (hg.tendsto.comp h2).sub (hg.tendsto.comp hsnd)
    exact h1.norm.eventually_lt_const (by simpa using hη)
  rcases hKsub x hx with hxO | hxc
  · have hO := isOpen_cutDomain (z := z) ha
    filter_upwards [hclose _ (C.smooth.continuousOn.continuousAt (hO.mem_nhds hxO)),
      hsnd.eventually (hO.mem_nhds hxO)] with p hp hp' _ _
    rwa [C.sideDrawn_of_mem hp']
  · have hxU := (C.range_subset i hxc).1
    have hU := (C.isOpen_sideSet (sideA i)).mem_nhds hxU
    obtain ⟨w, hw, hpos⟩ := hrad x hxc
    filter_upwards [hclose _ ((C.sideMap_smooth _).continuousOn.continuousAt hU),
      hsnd.eventually hU, hsnd.eventually (hnear x hxc),
      hsnd.eventually (mem_interior_iff_mem_nhds.1 (hL hxc)),
      eventually_norm_lt_push (c := C.centre (sideA i)) hΦ
        ((C.sideMap_smooth _).contMDiffAt hU) hw,
      hΦc.eventually_mem (by rwa [hΦ.apply_zero])] with p hp hpU hr hpL hgrow hpΦ hyK hsgn
    have hu := hsgn hpL
    have hς : ς ≠ 0 := right_ne_zero_of_mul hu.ne'
    have hlt := (hr hyK).trans_lt (hgrow (by
      rw [show p.1 * (conj (C.sideMap (sideA i) x - C.centre (sideA i)) * w).re =
        p.1 * ς * (ς * (conj (C.sideMap (sideA i) x - C.centre (sideA i)) * w).re) / (ς * ς) by
          field_simp]
      exact div_pos (mul_pos hu hpos) (mul_self_pos.2 hς)))
    rw [(C.sideMap_eq _ _ hpΦ hlt).2]
    rcases (hr hyK).eq_or_lt with he | he
    · obtain ⟨t, ht⟩ := (C.sideA_rim i _ hpU).1 he.symm
      rwa [← ht, C.sideDrawn_circle, ht]
    · rwa [C.sideDrawn_of_side hpU he]

/-- **The pushed loop goes round each centre by the angle of the drawn loop.** -/
theorem eventually_closedTurns_pushed (hΦ : IsPush Φ V) (ha : ∀ j, Continuous (a j))
    (hz : z ∉ ⋃ j, range (a j)) (hγ : C.IsSidePath i γ) (hδ : C.IsSidePath i δ) {θ b u₀ : ℝ}
    (hγ1 : γ 1 = a i (Circle.exp θ)) (hδ1 : δ 1 = a i (Circle.exp b)) (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1)
    (heq : EqOn γ δ (Icc 0 u₀)) {L : Set S} (hL : range (a i) ⊆ interior L)
    (hrad : ∀ x ∈ range (a i), ∃ w : ℂ,
      w = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (C.sideMap (sideA i)) x : ℂ →L[ℝ] ℂ) (V x) ∧
        0 < ς * (conj (C.sideMap (sideA i) x - C.centre (sideA i)) * w).re)
    (q : Fin (n * 2)) :
    ∀ᶠ u in 𝓝 (0 : ℝ), ∀ τ : S → ℝ, Continuous τ → (∀ x, |τ x| ≤ |u|) →
      (∀ x ∈ L, 0 < τ x * ς) →
      (∀ x ∈ γ '' Icc 0 1 ∪ δ '' Icc 0 1 ∪ range (a i), Φ (τ x) x ∈ cutDomain z a) →
      (closedTurns (fun t => C.draw (Φ (τ (γ t)) (γ t)))
        (fun t => C.draw (Φ (τ (arc (a i) θ b t)) (arc (a i) θ b t)))
        (fun t => C.draw (Φ (τ (δ t)) (δ t))) (C.centre q)).im =
      (increment (fun t => C.sideDrawn i (γ t) - C.centre q) u₀ 1).im +
        (increment (fun x => C.sideMap (sideA i) (a i (Circle.exp x)) - C.centre q) θ b).im -
        (increment (fun t => C.sideDrawn i (δ t) - C.centre q) u₀ 1).im := by
  set P := C.centre q
  set A := arc (a i) θ b
  have hI : uIcc u₀ 1 = Icc u₀ 1 := uIcc_of_le hu₀.2.le
  have hI' : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hAc : Continuous A := (ha i).comp (Circle.exp.continuous.comp (by fun_prop))
  have cont : ∀ X : ℝ → S, C.IsSidePath i X →
      ContinuousOn (fun t => C.sideDrawn i (X t) - P) (Icc u₀ 1) := fun X hX => by
    obtain ⟨t, ht⟩ := hX.end_mem
    exact (C.continuousOn_sideDrawn ha hX.continuous
      (fun s hs => hX.mem s ⟨hu₀.1.trans_le hs.1, hs.2⟩) ht.symm hX.side).sub continuousOn_const
  have contA : ContinuousOn (fun t => C.sideDrawn i (A t) - P) (Icc 0 1) := by
    refine (ContinuousOn.congr ?_ fun t _ => C.sideDrawn_circle _).sub continuousOn_const
    exact (C.sideMap_smooth _).continuousOn.comp hAc.continuousOn fun t _ =>
      (C.range_subset i (mem_range_self _)).1
  set K := γ '' Icc u₀ 1 ∪ δ '' Icc u₀ 1 ∪ range (a i)
  have hKsub : ∀ x ∈ K, x ∈ cutDomain z a ∨ x ∈ range (a i) := by
    rintro _ ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hx)
    exacts [hγ.mem_or ⟨hu₀.1.trans_le ht.1, ht.2⟩, hδ.mem_or ⟨hu₀.1.trans_le ht.1, ht.2⟩,
      Or.inr hx]
  have hKc : IsCompact K := ((isCompact_Icc.image hγ.continuous).union
    (isCompact_Icc.image hδ.continuous)).union (isCompact_range (ha i))
  obtain ⟨η, hη, hfar⟩ : ∃ η > 0, ∀ x ∈ K, η ≤ ‖C.sideDrawn i x - P‖ := by
    have key : ∀ (X : ℝ → S) (p : ℝ), ContinuousOn (fun t => C.sideDrawn i (X t) - P) (Icc p 1) →
        p ≤ 1 → (∀ t ∈ Icc p 1, X t ∈ cutDomain z a ∨ X t ∈ range (a i)) →
        ∃ η > 0, ∀ t ∈ Icc p 1, η ≤ ‖C.sideDrawn i (X t) - P‖ := fun X p hX hp hm => by
      obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hp) hX.norm
      exact ⟨_, norm_pos_iff.2 (C.sideDrawn_sub_centre_ne_zero (hm t₀ ht₀)), fun t ht => hmin ht⟩
    have hge : ∀ t, u₀ ≤ t → 0 < t := fun t ht => hu₀.1.trans_le ht
    obtain ⟨η₁, h₁, k₁⟩ := key γ u₀ (cont γ hγ) hu₀.2.le fun t ht => hγ.mem_or ⟨hge t ht.1, ht.2⟩
    obtain ⟨η₂, h₂, k₂⟩ := key δ u₀ (cont δ hδ) hu₀.2.le fun t ht => hδ.mem_or ⟨hge t ht.1, ht.2⟩
    obtain ⟨t₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (((C.sideMap_smooth (sideA i)).continuousOn.comp_continuous (ha i) fun t =>
        (C.range_subset i (mem_range_self t)).1).sub continuous_const).norm.continuousOn
    refine ⟨min (min η₁ η₂) ‖C.sideMap (sideA i) (a i t₀) - P‖, lt_min (lt_min h₁ h₂) ?_, ?_⟩
    · rw [← C.sideDrawn_circle (i := i) t₀]
      exact norm_pos_iff.2 (C.sideDrawn_sub_centre_ne_zero (Or.inr (mem_range_self t₀)))
    rintro _ ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, rfl⟩)
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (k₁ t ht)
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (k₂ t ht)
    · rw [C.sideDrawn_circle]
      exact (min_le_right _ _).trans (hmin (mem_univ t))
  have hnear : ∀ x ∈ range (a i), ∀ᶠ y in 𝓝 x, y ∈ K →
      C.radius (sideA i) ≤ ‖C.sideMap (sideA i) y - C.centre (sideA i)‖ := fun x hx => by
    filter_upwards [hγ.eventually_radius_le hz hx, hδ.eventually_radius_le hz hx] with y h1 h2
    rintro ((h | h) | h)
    exacts [h1 (image_mono (Icc_subset_Icc_left hu₀.1.le) h),
      h2 (image_mono (Icc_subset_Icc_left hu₀.1.le) h), C.radius_le_of_mem_range h]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (C.eventually_draw_push_near hΦ ha hKc hKsub hnear hL hrad hη)
  filter_upwards [(continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually (Iio_mem_nhds hε)]
    with u hu τ hτ hτu hsgn hτO
  set f := fun x => Φ (τ x) x
  have hf : Continuous f := hΦ.continuous.comp (hτ.prodMk continuous_id)
  have hd : ∀ x ∈ K, ‖(C.draw (f x) - P) - (C.sideDrawn i x - P)‖ < ‖C.sideDrawn i x - P‖ :=
    fun x hx => by
      rw [sub_sub_sub_cancel_right]
      exact (hball (by rw [Real.dist_0_eq_abs]; exact (hτu x).trans_lt hu) x hx
        fun h => hsgn x h).trans_le (hfar x hx)
  have cd : ∀ X : ℝ → S, Continuous X →
      (∀ t ∈ Icc (0 : ℝ) 1, X t ∈ γ '' Icc 0 1 ∪ δ '' Icc 0 1 ∪ range (a i)) →
      ContinuousOn (fun t => C.draw (f (X t)) - P) (Icc 0 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, C.draw (f (X t)) - P ≠ 0 := fun X hX hm =>
    ⟨(C.smooth.continuousOn.comp (hf.comp hX).continuousOn fun t ht => hτO _ (hm t ht)).sub
      continuousOn_const, fun t ht e => by
        have := C.radius_lt_draw (hτO _ (hm t ht)) q
        rw [show C.draw (f (X t)) - C.centre q = 0 from e, norm_zero] at this
        exact (C.radius_pos q).not_ge this.le⟩
  obtain ⟨cγ, nγ⟩ := cd γ hγ.continuous fun t ht => Or.inl (Or.inl ⟨t, ht, rfl⟩)
  obtain ⟨cδ, nδ⟩ := cd δ hδ.continuous fun t ht => Or.inl (Or.inr ⟨t, ht, rfl⟩)
  obtain ⟨cA, -⟩ := cd A hAc fun t _ => Or.inr (mem_range_self _)
  have h01 : u₀ ∈ Icc (0 : ℝ) 1 := ⟨hu₀.1.le, hu₀.2.le⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ehead : increment (fun t => C.draw (f (γ t)) - P) 0 u₀ =
      increment (fun t => C.draw (f (δ t)) - P) 0 u₀ := increment_congr fun t ht => by
    rw [uIcc_of_le hu₀.1.le] at ht
    simp only [heq ht]
  have eA : increment (fun x => C.sideMap (sideA i) (a i (Circle.exp x)) - P) θ b =
      increment (fun t => C.sideDrawn i (A t) - P) 0 1 := by
    have h := increment_comp (f := fun x => C.sideMap (sideA i) (a i (Circle.exp x)) - P)
      (a := 0) (b := 1) (p := min θ b) (q := max θ b) (α := fun t => θ + t * (b - θ)) (by fun_prop)
      (fun t ht => by
        rw [hI'] at ht
        rcases le_total θ b with h | h
        · rw [min_eq_left h, max_eq_right h]
          constructor <;> nlinarith [ht.1, ht.2]
        · rw [min_eq_right h, max_eq_left h]
          constructor <;> nlinarith [ht.1, ht.2])
      (((C.sideMap_smooth _).continuousOn.comp ((ha i).comp Circle.exp.continuous).continuousOn
        fun x _ => (C.range_subset i (mem_range_self _)).1).sub continuousOn_const)
      fun x _ => C.sideDrawn_circle (i := i) (Circle.exp x) ▸
        C.sideDrawn_sub_centre_ne_zero (Or.inr (mem_range_self _))
    simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at h
    rw [← h]
    simp only [A, arc, C.sideDrawn_circle]
  have eγ := increment_eq_add_of_norm_lt (a := u₀) (b := 1) (hI ▸ cont γ hγ)
    (hI ▸ cγ.mono (Icc_subset_Icc_left hu₀.1.le))
    fun t ht => hd _ (Or.inl (Or.inl ⟨t, hI ▸ ht, rfl⟩))
  have eδ := increment_eq_add_of_norm_lt (a := u₀) (b := 1) (hI ▸ cont δ hδ)
    (hI ▸ cδ.mono (Icc_subset_Icc_left hu₀.1.le))
    fun t ht => hd _ (Or.inl (Or.inr ⟨t, hI ▸ ht, rfl⟩))
  have eA' := increment_eq_add_of_norm_lt (a := 0) (b := 1) (hI' ▸ contA) (hI' ▸ cA)
    fun t _ => hd _ (Or.inr (mem_range_self _))
  rw [eA, ← Complex.add_im, ← Complex.sub_im]
  refine congrArg Complex.im ?_
  simp only [closedTurns]
  rw [show increment (fun t => C.draw (Φ (τ (γ t)) (γ t)) - P) 0 1 = _ from
      (increment_add cγ nγ h0 h01 h1).symm,
    show increment (fun t => C.draw (Φ (τ (δ t)) (δ t)) - P) 0 1 = _ from
      (increment_add cδ nδ h0 h01 h1).symm, eγ, eδ,
    show increment (fun t => C.draw (Φ (τ (A t)) (A t)) - P) 0 1 = _ from eA', ehead]
  simp only [heq ⟨hu₀.1.le, le_rfl⟩, hγ1, hδ1, A, arc, zero_mul, add_zero, one_mul, add_sub_cancel]
  ring

end CutDrawing

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
