/-
Homeomorphisms of space keep the cyclic order of three half-planes with a common edge.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.RegionLabels.SignedCone
import Canon.Lemmas.LinkPoly.FoamEvaluation.RightHanded
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The pages at a binding

Near an inner point of a binding a foam in space looks like an open book: it consists of three
half-planes, the pages, that are bounded by one line.  If a homeomorphism of space takes the pages
of one such book to those of another one near a point, then the pages correspond in their cyclic
orders, where the orders are compared by the sides of one of the pages.

## Main definitions

* `GlFoam.page`, `GlFoam.innerPage`: a half-plane with and without its edge.

## Main results

* `GlFoam.false_of_pages`: no homeomorphism exchanges two pages and keeps the third one.
-/

open Set Filter Topology

namespace GlFoam

open RegionLabels

variable {d u v w z : (ℝ × ℝ) × ℝ}

/-- The half-plane bounded by the line of `d` that contains `u`. -/
def page (d u : (ℝ × ℝ) × ℝ) : Set ((ℝ × ℝ) × ℝ) := {z | ∃ a t : ℝ, 0 ≤ a ∧ z = a • u + t • d}

/-- The open half-plane bounded by the line of `d` that contains `u`. -/
def innerPage (d u : (ℝ × ℝ) × ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {z | ∃ a t : ℝ, 0 < a ∧ z = a • u + t • d}

/-- The determinant with the direction of the edge on a half-plane. -/
theorem det3_page (a t : ℝ) : det3 d (a • u + t • d) v = a * det3 d u v := by
  simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The relation of the determinants of four vectors with the direction `d`. -/
private theorem plucker :
    det3 d u v * det3 d w z + det3 d v w * det3 d u z + det3 d w u * det3 d v z = 0 := by
  unfold det3
  ring

/-- A half-plane by determinants. -/
private theorem mem_page_of_det3 (h : det3 d u z = 0) (hw : det3 d u w ≠ 0)
    (h0 : 0 ≤ det3 d z w * det3 d u w) : z ∈ page d u := by
  refine ⟨det3 d z w / det3 d u w, det3 u w z / det3 d u w, ?_, ?_⟩
  · rw [← mul_div_mul_right _ _ hw]
    exact div_nonneg h0 (mul_self_nonneg _)
  · have := det3_smul_eq d u w z
    rw [h, zero_smul, add_zero, add_comm, ← det3_rotate w d z] at this
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← this, smul_smul,
      inv_mul_cancel₀ hw, one_smul]

/-- Two half-planes with a common edge divide space into two parts. -/
private theorem rightHandOrder_or (h : RightHandOrder d u v w) (hu : z ∉ page d u)
    (hv : z ∉ page d v) : RightHandOrder d u z v ∨ RightHandOrder d v z u := by
  have hu' : ∀ x, det3 d u z = 0 → det3 d u x ≠ 0 → det3 d z x * det3 d u x < 0 := fun x h0 hx =>
    not_le.1 fun h => hu (mem_page_of_det3 h0 hx h)
  have hv' : ∀ x, det3 d v z = 0 → det3 d v x ≠ 0 → det3 d z x * det3 d v x < 0 := fun x h0 hx =>
    not_le.1 fun h => hv (mem_page_of_det3 h0 hx h)
  have h1 := det3_swap d z u
  have h2 := det3_swap d v z
  have h3 := det3_swap d u v
  have h4 := det3_swap d w u
  have hp := plucker (d := d) (u := u) (v := v) (w := w) (z := z)
  unfold RightHandOrder at *
  obtain hC | hC | hC := lt_trichotomy (det3 d v u) 0
  · have hC' : 0 < det3 d u v := by linarith
    by_cases hA : det3 d u z < 0
    · exact .inr (.inr (.inl ⟨by linarith, hC'⟩))
    by_cases hB : det3 d z v < 0
    · exact .inr (.inr (.inr ⟨hC', by linarith⟩))
    push Not at hA hB
    refine .inl (.inl ⟨hA.lt_of_ne' fun h0 => ?_, hB.lt_of_ne' fun h0 => ?_⟩)
    · nlinarith [hu' v h0 hC'.ne']
    · nlinarith [hv' u (by linarith) hC.ne]
  · have huv : ¬ 0 < det3 d u v := by linarith
    obtain ⟨h6, -⟩ | ⟨h6, h7⟩ | ⟨-, h6⟩ := h
    · exact absurd h6 huv
    · have h8 : det3 d v w * det3 d u z = det3 d w u * det3 d z v := by
        have h9 : det3 d u v = 0 := by linarith
        rw [h9] at hp
        linear_combination hp - det3 d w u * h2
      obtain hA | hA | hA := lt_trichotomy (det3 d u z) 0
      · have hB : det3 d z v < 0 := by
          by_contra! hB
          nlinarith [mul_nonneg h7.le hB]
        exact .inr (.inl ⟨by linarith, by linarith⟩)
      · have hB : det3 d z v = 0 := by
          rw [hA, mul_zero] at h8
          exact (mul_eq_zero.1 h8.symm).resolve_left h7.ne'
        nlinarith [hu' w hA (by linarith), hv' w (by linarith) h6.ne']
      · have hB : 0 < det3 d z v := by
          by_contra! hB
          nlinarith [mul_pos h6 hA]
        exact .inl (.inl ⟨hA, hB⟩)
    · exact absurd h6 huv
  · by_cases hA : 0 < det3 d u z
    · exact .inl (.inr (.inr ⟨hC, hA⟩))
    by_cases hB : 0 < det3 d z v
    · exact .inl (.inr (.inl ⟨hB, hC⟩))
    push Not at hA hB
    refine .inr (.inl ⟨?_, ?_⟩)
    · have : det3 d z v < 0 := hB.lt_of_ne fun h0 => by
        nlinarith [hv' u (by linarith) hC.ne']
      linarith
    · have : det3 d u z < 0 := hA.lt_of_ne fun h0 => by
        nlinarith [hu' v h0 (by linarith)]
      linarith

/-- The two parts have no point in common. -/
private theorem not_rightHandOrder (h : RightHandOrder d u z v) : ¬ RightHandOrder d v z u :=
  fun h' => not_rightHandOrder_swap h h'.rotate.rotate

private theorem continuous_det3 {X : Type*} [TopologicalSpace X] {f g k : X → (ℝ × ℝ) × ℝ}
    (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun x => det3 (f x) (g x) (k x) := by
  unfold det3
  fun_prop

/-- The two parts are open. -/
private theorem isOpen_rightHandOrder : IsOpen {z | RightHandOrder d u z v} := by
  have h {f g k : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} (hf : Continuous f) (hg : Continuous g)
      (hk : Continuous k) : IsOpen {z | 0 < det3 (f z) (g z) (k z)} :=
    isOpen_lt continuous_const (continuous_det3 hf hg hk)
  have h1 := h (continuous_const (y := d)) (continuous_const (y := u)) continuous_id
  have h2 := h (continuous_const (y := d)) continuous_id (continuous_const (y := v))
  have h3 := h (continuous_const (y := d)) (continuous_const (y := v)) (continuous_const (y := u))
  exact (h1.inter h2).union ((h2.inter h3).union (h3.inter h1))

/-- The positive side of a half-plane lies before the next half-plane. -/
private theorem eventually_rightHandOrder (h : RightHandOrder d u w v) (hz : z ∈ innerPage d u) :
    ∀ᶠ y in 𝓝 z, 0 < det3 d u y → RightHandOrder d u y w := by
  obtain h0 | h0 | h0 := lt_trichotomy (det3 d u w) 0
  · refine .of_forall fun y hy => .inr (.inr ⟨?_, hy⟩)
    rw [det3_swap]
    linarith
  · refine .of_forall fun y hy => .inl ⟨hy, ?_⟩
    have h1 : 0 < det3 d w v ∧ 0 < det3 d v u := by
      rcases h with h | h | h
      exacts [absurd h.1 h0.not_gt, h, absurd h.2 h0.not_gt]
    have h2 := plucker (d := d) (u := u) (v := w) (w := v) (z := y)
    rw [h0, zero_mul, zero_add, det3_swap d y w] at h2
    by_contra! h3
    nlinarith [mul_pos h1.1 hy, h1.2]
  · obtain ⟨a, t, ha, rfl⟩ := hz
    have h1 : 0 < det3 d (a • u + t • d) w := by
      rw [det3_page]
      positivity
    filter_upwards [(continuous_det3 continuous_const continuous_id
      continuous_const).continuousAt.eventually_const_lt h1] with y hy hy'
    exact .inl ⟨hy', hy⟩

/-- **The cyclic order of three half-planes with a common edge** is kept by a continuous map `h` of
space: if near `x` the three half-planes are taken to three half-planes, nothing else to the first
and the last of these, and the positive side of the first one to the positive side, then the other
two are not exchanged. -/
theorem false_of_pages {h : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} (hc : Continuous h)
    {x d' u' v' w' : (ℝ × ℝ) × ℝ} (ho : RightHandOrder d u v w) (huv : 0 < det3 d u v)
    (ho' : RightHandOrder d' u' w' v')
    (hoff : ∀ᶠ z in 𝓝 x, z - x ∉ page d u → z - x ∉ page d v → z - x ∉ page d w →
      h z - h x ∉ page d' u' ∧ h z - h x ∉ page d' w')
    (hv : ∀ᶠ z in 𝓝 x, z - x ∈ innerPage d v → h z - h x ∈ innerPage d' v')
    (hu : ∀ᶠ z in 𝓝 x, z - x ∈ innerPage d u → h z - h x ∈ innerPage d' u' ∧
      ∀ᶠ y in 𝓝 z, 0 < det3 d u (y - x) → 0 < det3 d' u' (h y - h x)) : False := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hoff.and (hv.and hu))
  have hn : 0 < ‖u‖ + ‖v‖ + 1 := by positivity
  let ε := δ / (‖u‖ + ‖v‖ + 1)
  have hε : 0 < ε := by positivity
  let p (t : ℝ) := x + ε • ((1 - t) • u + t • v)
  have hpx (t : ℝ) : p t - x = ε • ((1 - t) • u + t • v) := add_sub_cancel_left _ _
  have hp {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : p t ∈ Metric.ball x δ := by
    rw [mem_ball_iff_norm, hpx, norm_smul, Real.norm_of_nonneg hε.le]
    have h2 : ‖(1 - t) • u + t • v‖ ≤ ‖u‖ + ‖v‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul] <;>
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
    calc ε * ‖(1 - t) • u + t • v‖ ≤ ε * (‖u‖ + ‖v‖) := by gcongr
      _ < ε * (‖u‖ + ‖v‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hε
      _ = δ := div_mul_cancel₀ _ hn.ne'
  have hpc : Continuous p := by fun_prop
  have hgc : Continuous fun t => h (p t) - h x := (hc.comp hpc).sub continuous_const
  have hdet (e : (ℝ × ℝ) × ℝ) (t : ℝ) :
      det3 d e (p t - x) = ε * ((1 - t) * det3 d e u + t * det3 d e v) := by
    rw [hpx]
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hself (e : (ℝ × ℝ) × ℝ) : det3 d e e = 0 := by
    unfold det3
    ring
  have hvu : det3 d v u < 0 := by
    rw [det3_swap]
    linarith
  have hpage {e z : (ℝ × ℝ) × ℝ} (h : z ∈ page d e) : ∃ a, 0 ≤ a ∧
      ∀ f, det3 d f z = a * det3 d f e := by
    obtain ⟨a, t, ha, rfl⟩ := h
    refine ⟨a, ha, fun f => ?_⟩
    rw [det3_swap, det3_page, det3_swap d f]
    ring
  have hend : RightHandOrder d' w' (h (p 1) - h x) u' := by
    obtain ⟨a, t, ha, h1⟩ := (hball _ (hp zero_le_one le_rfl)).2.1 ⟨ε, 0, hε, by simp [hpx]⟩
    have h2 (e : (ℝ × ℝ) × ℝ) : det3 d' (a • v' + t • d') e = a * det3 d' v' e := det3_page a t
    have h3 (e : (ℝ × ℝ) × ℝ) : det3 d' e (a • v' + t • d') = a * det3 d' e v' := by
      rw [det3_swap, h2, det3_swap d' e]
      ring
    rw [h1]
    unfold RightHandOrder
    rw [h2, h3, mul_pos_iff_of_pos_left ha, mul_pos_iff_of_pos_left ha]
    exact ho'.rotate
  -- the path lies off the half-planes until it ends in the second one
  have hmem : ∀ t ∈ Ioc (0 : ℝ) 1, RightHandOrder d' u' (h (p t) - h x) w' ∨
      RightHandOrder d' w' (h (p t) - h x) u' := by
    rintro t ⟨h0, h1⟩
    obtain rfl | h1 := h1.eq_or_lt
    · exact .inr hend
    have h3 : 0 < det3 d u (p t - x) := by
      rw [hdet, hself, mul_zero, zero_add]
      positivity
    have h4 : det3 d v (p t - x) < 0 := by
      rw [hdet, hself, mul_zero, add_zero]
      exact mul_neg_of_pos_of_neg hε (mul_neg_of_pos_of_neg (by linarith) hvu)
    have hu3 : p t - x ∉ page d u := fun h => by
      obtain ⟨a, -, ha⟩ := hpage h
      rw [ha, hself, mul_zero] at h3
      exact h3.false
    have hv3 : p t - x ∉ page d v := fun h => by
      obtain ⟨a, -, ha⟩ := hpage h
      rw [ha, hself, mul_zero] at h4
      exact h4.false
    have hw3 : p t - x ∉ page d w := fun h => by
      obtain ⟨a, ha, ha'⟩ := hpage h
      rw [ha'] at h3 h4
      have h5 : 0 < det3 d u w := by
        by_contra! h5
        exact h3.not_ge (mul_nonpos_of_nonneg_of_nonpos ha h5)
      have h6 : det3 d v w < 0 := by
        by_contra! h6
        exact h4.not_ge (mul_nonneg ha h6)
      rw [det3_swap] at h5
      rcases ho with h | h | h <;> linarith [h.1, h.2]
    obtain ⟨h5, h6⟩ := (hball _ (hp h0.le h1.le)).1 hu3 hv3 hw3
    exact rightHandOrder_or ho' h5 h6
  -- it starts on the positive side of the first half-plane
  obtain ⟨h1, h2⟩ := (hball _ (hp le_rfl zero_le_one)).2.2 ⟨ε, 0, hε, by simp [hpx]⟩
  obtain ⟨t, ⟨h3, h4⟩, h5⟩ := ((((hpc.tendsto 0).eventually h2).and ((hgc.tendsto 0).eventually
    (eventually_rightHandOrder ho' h1))).filter_mono nhdsWithin_le_nhds |>.and
      (Ioc_mem_nhdsGT one_pos)).exists
  have h6 := h4 (h3 (by
    rw [hdet, hself, mul_zero, zero_add]
    have := h5.1
    positivity))
  have h7 := isPreconnected_Ioc.image _ hgc.continuousOn |>.subset_left_of_subset_union
    isOpen_rightHandOrder isOpen_rightHandOrder
    (disjoint_left.2 fun z hz => not_rightHandOrder hz) (image_subset_iff.2 hmem)
    ⟨_, ⟨t, h5, rfl⟩, h6⟩ ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩
  exact not_rightHandOrder h7 hend

end GlFoam
