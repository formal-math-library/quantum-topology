/-
A Morse function in normal form about the zeros of index two and a side in a level below them.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Middle.BoxPoint
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Middle.LiftPoint
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowBox
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Existence

/-!
# Data for the middle piece

A Morse function `f` with a pseudo-gradient which, in boxes about its critical points of value
between `-1` and `1`, is `‖y‖² - ‖x‖²` with the linear flow of a box, and a function `ν` near the
level `{f = -a}`, constant along the orbits and `B ‖x‖² ‖y‖² - A` near the descending circles of
the boxes, whose critical points below zero elsewhere are lifts of low points of the level.
A point above the level which the flow does not carry above `3 a / 2` in a long time is in a box.

## Main definitions and results

* `HandleCalculus.Trisect.IsBoxData f X φ C a`.
* `HandleCalculus.Trisect.IsTubeSide f X φ C a ν τ κ A B`.
* `HandleCalculus.Trisect.IsBoxData.exists_forall_mem_box`.
-/

noncomputable section

open Set Filter Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {m : ℕ} {f : M → ℝ} {X : M → E4} {φ : ℝ → M → M} {C : Fin m → ℂ × ℂ → M} {a : ℝ}

/-- A Morse function and a pseudo-gradient, in normal form in boxes about the critical points of
value between `-1` and `1`, with a height `a` for the level below these. -/
structure IsBoxData (f : M → ℝ) (X : M → E4) (φ : ℝ → M → M) (C : Fin m → ℂ × ℂ → M) (a : ℝ) :
    Prop where
  /-- The function is Morse. -/
  morse : IsMorseFunction (𝓡 4) f
  /-- The field is a pseudo-gradient of it. -/
  pseudoGradient : IsPseudoGradient f X
  /-- The flow of the field. -/
  isFlow : IsFlowOf φ X
  /-- The height is positive. -/
  pos : 0 < a
  /-- The height is small. -/
  lt_quarter : a < 1 / 4
  /-- The boxes. -/
  box : ∀ i, IsFlowBox φ (C i)
  /-- The function in a box. -/
  apply_box : ∀ i, ∀ z ∈ boxDomain, f (C i z) = ‖z.2‖ ^ 2 - ‖z.1‖ ^ 2
  /-- The boxes are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (C i '' boxDomain) (C j '' boxDomain)
  /-- The other critical values are not between `-1` and `1`. -/
  exists_eq_center : ∀ p, IsCriticalPoint (𝓡 4) f p → -1 < f p → f p < 1 → ∃ i, C i 0 = p

/-- A side near the level `{f = -a}`: constant along the orbits there, `B ‖x‖² ‖y‖² - A` near the
descending circles of the boxes, with regular level zero and, below it outside these, only lifts
of low points, which together with the circles lie on orbits through a connected part well below
zero. -/
structure IsTubeSide (f : M → ℝ) (X : M → E4) (φ : ℝ → M → M) (C : Fin m → ℂ × ℂ → M)
    (a : ℝ) (ν : M → ℝ) (τ κ A B : ℝ) : Prop where
  /-- The side is smooth. -/
  contMDiff : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ν
  /-- The width of the tubes is positive. -/
  width_pos : 0 < τ
  /-- The tubes are narrow. -/
  width_le : τ ≤ a
  /-- The depth of the collar is positive. -/
  depth_pos : 0 < κ
  /-- The collar is shallow. -/
  depth_le : κ ≤ a
  /-- The factor is positive. -/
  factor_pos : 0 < B
  /-- The circles are below zero. -/
  offset_pos : 0 < A
  /-- The side is constant along the orbits in the collar. -/
  rate_eq_zero : ∀ x, |f x + a| < κ → differential (𝓡 4) 𝓘(ℝ, ℝ) ν x (X x) = 0
  /-- The side in the tubes. -/
  apply_box : ∀ i, ∀ z ∈ boxDomain, |f (C i z) + a| < κ → ‖z.2‖ ^ 2 ≤ τ →
    ν (C i z) = boxTube A B z
  /-- Zero is a regular value in the collar. -/
  regular : ∀ x, |f x + a| < κ → IsCriticalPoint (𝓡 4) ν x → ν x ≠ 0
  /-- The critical points below zero outside the tubes are lifts of low points. -/
  lift : ∀ x, |f x + a| < κ → ν x < 0 → IsCriticalPoint (𝓡 4) ν x →
    (∀ i, ∀ z ∈ boxDomain, ‖z.2‖ ^ 2 ≤ τ → C i z ≠ x) → IsLowLift ν (X x) x
  /-- A connected part well below zero meets the orbits of all these points. -/
  connected : ∃ c, 0 < c ∧ ∃ S : Set M, IsConnected S ∧
    (∀ y ∈ S, f y = -a ∧ ν y ≤ -c) ∧ (∀ i, C i ((Real.sqrt a : ℂ), 0) ∈ S) ∧
      ∀ x, |f x + a| < κ → ν x < 0 → IsCriticalPoint (𝓡 4) ν x →
        (∀ i, ∀ z ∈ boxDomain, ‖z.2‖ ^ 2 ≤ τ → C i z ≠ x) → ∃ t, φ t x ∈ S

/-- The squared norms along the flow of a box. -/
theorem norm_sq_boxFlow (r : ℝ) (z : ℂ × ℂ) :
    ‖(boxFlow r z).1‖ ^ 2 = Real.exp (-(2 * r)) * ‖z.1‖ ^ 2 ∧
      ‖(boxFlow r z).2‖ ^ 2 = Real.exp (2 * r) * ‖z.2‖ ^ 2 := by
  have key : ∀ (t : ℝ) (w : ℂ), ‖Real.exp t • w‖ ^ 2 = Real.exp (2 * t) * ‖w‖ ^ 2 := fun t w => by
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, mul_pow, ← Real.exp_nat_mul]
    norm_num
  constructor
  · simpa [boxFlow_apply] using key (-r) z.1
  · simpa [boxFlow_apply] using key r z.2

/-- A point of squared norms less than four is in the box. -/
theorem mem_boxDomain_of_sq {z : ℂ × ℂ} (h1 : ‖z.1‖ ^ 2 < 4) (h2 : ‖z.2‖ ^ 2 < 4) :
    z ∈ (boxDomain : Set (ℂ × ℂ)) :=
  ⟨by nlinarith [norm_nonneg z.1], by nlinarith [norm_nonneg z.2]⟩

namespace IsBoxData

variable [T2Space M] (h : IsBoxData f X φ C a)
include h

/-- The function does not decrease along the flow. -/
theorem monotone_height (x : M) : Monotone fun t => f (φ t x) := by
  by_cases hx : IsCriticalPoint (𝓡 4) f x
  · intro s t _
    simp [h.isFlow.eq_self_of_field_eq_zero h.pseudoGradient.contMDiff_field
      (h.pseudoGradient.eq_zero x hx)]
  · exact (h.pseudoGradient.strictMono_height h.isFlow h.morse.1 hx).monotone

/-- An orbit through a small box stays in the box, with squared norms below `2 a`, as long as the
function is between `-a` and `3 a / 2` on it. -/
theorem mem_box_of_flow {i : Fin m} {z : ℂ × ℂ} (h1 : ‖z.1‖ ^ 2 < a / 4) (h2 : ‖z.2‖ ^ 2 < a / 4)
    {r : ℝ} (hlo : -a ≤ f (φ r (C i z))) (hhi : f (φ r (C i z)) ≤ 3 * a / 2) :
    ‖(boxFlow r z).1‖ ^ 2 < 2 * a ∧ ‖(boxFlow r z).2‖ ^ 2 < 2 * a ∧
      φ r (C i z) = C i (boxFlow r z) := by
  have ha := h.pos
  have ha4 := h.lt_quarter
  have hz : z ∈ (boxDomain : Set (ℂ × ℂ)) := mem_boxDomain_of_sq (by linarith) (by linarith)
  obtain ⟨e1, e2⟩ := norm_sq_boxFlow r z
  have hlt : ‖(boxFlow r z).1‖ ^ 2 < 2 * a ∧ ‖(boxFlow r z).2‖ ^ 2 < 2 * a := by
    rw [e1, e2]
    rcases le_total r 0 with hr | hr
    · have hY : Real.exp (2 * r) * ‖z.2‖ ^ 2 ≤ ‖z.2‖ ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.2 (by linarith))
      refine ⟨?_, by linarith⟩
      by_contra! hge
      obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := intermediate_value_Icc' hr
        (by fun_prop : Continuous fun t : ℝ => Real.exp (-(2 * t)) * ‖z.1‖ ^ 2).continuousOn
        (show 2 * a ∈ Icc _ _ from ⟨by simp; linarith, hge⟩)
      obtain ⟨d1, d2⟩ := norm_sq_boxFlow s z
      have hY' : Real.exp (2 * s) * ‖z.2‖ ^ 2 ≤ ‖z.2‖ ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.2 (by linarith))
      have hm : boxFlow s z ∈ (boxDomain : Set (ℂ × ℂ)) :=
        mem_boxDomain_of_sq (by rw [d1]; dsimp only at hs; linarith) (by rw [d2]; linarith)
      have := h.monotone_height (C i z) hs1
      dsimp only at this hs
      rw [(h.box i).flow_eq z hz s hm, h.apply_box i _ hm, d1, d2, hs] at this
      linarith
    · have hX : Real.exp (-(2 * r)) * ‖z.1‖ ^ 2 ≤ ‖z.1‖ ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.2 (by linarith))
      refine ⟨by linarith, ?_⟩
      by_contra! hge
      obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := intermediate_value_Icc hr
        (by fun_prop : Continuous fun t : ℝ => Real.exp (2 * t) * ‖z.2‖ ^ 2).continuousOn
        (show 2 * a ∈ Icc _ _ from ⟨by simp; linarith, hge⟩)
      obtain ⟨d1, d2⟩ := norm_sq_boxFlow s z
      have hX' : Real.exp (-(2 * s)) * ‖z.1‖ ^ 2 ≤ ‖z.1‖ ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.2 (by linarith))
      have hm : boxFlow s z ∈ (boxDomain : Set (ℂ × ℂ)) :=
        mem_boxDomain_of_sq (by rw [d1]; linarith) (by rw [d2]; dsimp only at hs; linarith)
      have := h.monotone_height (C i z) hs2
      dsimp only at this hs
      rw [(h.box i).flow_eq z hz s hm, h.apply_box i _ hm, d1, d2, hs] at this
      linarith
  exact ⟨hlt.1, hlt.2, (h.box i).flow_eq z hz r
    (mem_boxDomain_of_sq (by linarith [hlt.1]) (by linarith [hlt.2]))⟩

/-- A point not below the level which the flow does not carry above `3 a / 2` in a long time is
in a box, near the circle of which the flow does not carry out. -/
theorem exists_forall_mem_box [CompactSpace M] :
    ∃ S : ℝ, ∀ s, S ≤ s → ∀ x, -a ≤ f x → f (φ s x) ≤ 3 * a / 2 →
      ∃ i z, C i z = x ∧ ‖z.1‖ ^ 2 < 2 * a ∧ ‖z.2‖ ^ 2 < 2 * a ∧
        ‖z.2‖ ^ 2 * Real.exp (2 * s) < 2 * a := by
  have ha := h.pos
  have ha4 := h.lt_quarter
  set V₀ : Set (ℂ × ℂ) := {z | ‖z.1‖ ^ 2 < a / 4 ∧ ‖z.2‖ ^ 2 < a / 4}
  have hV₀ : V₀ ⊆ boxDomain := fun z hz =>
    mem_boxDomain_of_sq (by linarith [hz.1]) (by linarith [hz.2])
  set V : Set M := ⋃ i, C i '' V₀
  have hV : IsOpen V := isOpen_iUnion fun i =>
    isOpen_iff_mem_nhds.2 fun _ ⟨z, hz, e⟩ => e ▸ by
      obtain ⟨Φ, hzΦ, heq⟩ := (h.box i).isLocalDiffeomorphAt z (hV₀ hz)
      have ho : IsOpen V₀ :=
        (isOpen_lt (f := fun z : ℂ × ℂ => ‖z.1‖ ^ 2) (by fun_prop) continuous_const).inter
          (isOpen_lt (f := fun z : ℂ × ℂ => ‖z.2‖ ^ 2) (by fun_prop) continuous_const)
      refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (ho.inter Φ.open_source) inter_subset_right).mem_nhds ⟨z, ⟨hz, hzΦ⟩, (heq hzΦ).symm⟩) ?_
      rintro _ ⟨w, ⟨hw, hwΦ⟩, rfl⟩
      exact ⟨w, hw, heq hwΦ⟩
  set K : Set M := {x | -a ≤ f x ∧ f x ≤ 3 * a / 2} ∩ Vᶜ
  have hK : IsCompact K :=
    (((isClosed_le continuous_const h.morse.1.continuous).inter
      (isClosed_le h.morse.1.continuous continuous_const)).inter hV.isClosed_compl).isCompact
  set r := fun x => differential (𝓡 4) 𝓘(ℝ, ℝ) f x (X x)
  obtain ⟨d, hd, hdK⟩ : ∃ d, 0 < d ∧ ∀ x ∈ K, d ≤ r x := by
    rcases K.eq_empty_or_nonempty with hK0 | hne
    · exact ⟨1, one_pos, fun x hx => by simp [hK0] at hx⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne
      (continuous_differential_apply h.pseudoGradient.contMDiff_field h.morse.1).continuousOn
    refine ⟨r x₀, h.pseudoGradient.pos x₀ fun hc => hx₀.2 ?_, fun x hx => hmin hx⟩
    obtain ⟨i, hi⟩ := h.exists_eq_center x₀ hc (by linarith [hx₀.1.1]) (by linarith [hx₀.1.2])
    exact mem_iUnion.2 ⟨i, 0, ⟨by simp [ha], by simp [ha]⟩, hi⟩
  refine ⟨5 * a / (2 * d) + 1, fun s hs x hlo hhi => ?_⟩
  have hs0 : 0 < s := by
    have : 0 < 5 * a / (2 * d) := by positivity
    linarith
  have hmem : ∀ t ∈ Icc 0 s, -a ≤ f (φ t x) ∧ f (φ t x) ≤ 3 * a / 2 := fun t ht =>
    ⟨hlo.trans (by simpa [h.isFlow.map_zero] using h.monotone_height x ht.1),
      (h.monotone_height x ht.2).trans hhi⟩
  obtain ⟨t, ht, htV⟩ : ∃ t ∈ Icc 0 s, φ t x ∈ V := by
    by_contra! hout
    have hder : ∀ t, HasDerivAt (fun u => f (φ u x)) (r (φ t x)) t :=
      h.isFlow.hasDerivAt_comp (h.morse.1.mdifferentiable (by simp)) x
    obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope (fun u => f (φ u x)) (fun u => r (φ u x)) hs0
      (fun u _ => (hder u).continuousAt.continuousWithinAt) fun u _ => hder u
    have := hdK _ ⟨hmem u (Ioo_subset_Icc_self hu), hout u (Ioo_subset_Icc_self hu)⟩
    rw [eq_div_iff (by linarith)] at he
    simp only [sub_zero, h.isFlow.map_zero] at he
    have h1 : 5 * a / (2 * d) < s := by linarith
    rw [div_lt_iff₀ (by positivity)] at h1
    nlinarith [mul_le_mul_of_nonneg_right this hs0.le]
  obtain ⟨i, hi⟩ := mem_iUnion.1 htV
  obtain ⟨z₀, ⟨hz1, hz2⟩, hz⟩ := hi
  have e : φ (-t) (C i z₀) = x := by rw [hz, h.isFlow.neg_apply]
  have e' : φ (s - t) (C i z₀) = φ s x := by
    rw [hz, ← h.isFlow.map_add, sub_add_cancel]
  obtain ⟨a1, a2, a3⟩ := h.mem_box_of_flow hz1 hz2 (i := i) (r := -t) (by rw [e]; exact hlo)
    (by rw [e]; simpa [h.isFlow.map_zero] using (hmem 0 (left_mem_Icc.2 hs0.le)).2)
  obtain ⟨-, b2, -⟩ := h.mem_box_of_flow hz1 hz2 (i := i) (r := s - t)
    (by rw [e']; exact (hmem s (right_mem_Icc.2 hs0.le)).1) (by rw [e']; exact hhi)
  refine ⟨i, boxFlow (-t) z₀, a3 ▸ e, a1, a2, ?_⟩
  rw [(norm_sq_boxFlow (s - t) z₀).2, show 2 * (s - t) = 2 * -t + 2 * s by ring,
    Real.exp_add] at b2
  rw [(norm_sq_boxFlow (-t) z₀).2]
  linarith

end IsBoxData

end HandleCalculus.Trisect

end
