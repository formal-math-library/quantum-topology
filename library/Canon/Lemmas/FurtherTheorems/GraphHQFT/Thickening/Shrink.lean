/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.ImplantFamily
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Margin
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Press

/-!
# Shrinking a thick ribbon graph

The boxes of a ribbon graph are narrowed to their strata by an isotopy of the manifold.  Near the
coupons it narrows the attached arcs as well; a second isotopy, off the coupons, narrows the rest of
the arcs.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.narrow`: the map that scales a box towards its middle line.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.exists_pressing`: the isotopy near the coupons.
* `FurtherTheorems.GraphHQFT.Thickening.exists_narrowing`: the isotopy near the arcs.
* `FurtherTheorems.GraphHQFT.Thickening.exists_shrinking`: the isotopy that shrinks the graph.
-/

open Set Filter Function Topology RibbonGraphB
open scoped Manifold
open FieldTheoryResults.SurgeryHQFT (box portPlace)
open FurtherTheory.GraphHQFT (IsThick within joint RibbonGraph)

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

/-- The map that scales a box by `ρ` towards its middle line. -/
def narrow (ρ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + ρ * (p.1 - 1 / 2), p.2.1, ρ * p.2.2)

/-- The map that scales a box by `1 + σ` from its centre. -/
def enlarge (σ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + (1 + σ) * (p.1 - 1 / 2), 1 / 2 + (1 + σ) * (p.2.1 - 1 / 2), (1 + σ) * p.2.2)

variable {p : ℝ × ℝ × ℝ}

/-- Narrowing by the factor `1` is the identity. -/
theorem narrow_one : narrow 1 p = p := by
  simp [narrow]

/-- The factors of narrowings are multiplied. -/
theorem narrow_narrow (ρ ρ' : ℝ) : narrow ρ (narrow ρ' p) = narrow (ρ * ρ') p := by
  simp [narrow, mul_assoc]

/-- Scaling towards the middle preserves the unit interval. -/
theorem middle_mem {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    1 / 2 + ρ * (s - 1 / 2) ∈ Icc (0 : ℝ) 1 := by
  constructor <;> nlinarith [mul_nonneg hρ.1 hs.1, mul_nonneg hρ.1 (sub_nonneg.2 hs.2), hρ.2]

/-- Scaling towards zero preserves the interval from `-1` to `1`. -/
theorem mul_mem_Icc_neg {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    ρ * z ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_Icc, ← abs_le] at hz ⊢
  rw [abs_mul, abs_of_nonneg hρ.1]
  exact mul_le_one₀ hρ.2 (abs_nonneg z) hz

/-- Narrowing preserves the box. -/
theorem narrow_mem {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (hp : p ∈ box) : narrow ρ p ∈ box :=
  ⟨middle_mem hρ hp.1, hp.2.1, mul_mem_Icc_neg hρ hp.2.2⟩

/-- The enlarged box, in coordinates. -/
theorem mem_enlarge_iff {σ : ℝ} (hσ : 0 < σ) : p ∈ enlarge σ '' box ↔
    |2 * p.1 - 1| ≤ 1 + σ ∧ |2 * p.2.1 - 1| ≤ 1 + σ ∧ |p.2.2| ≤ 1 + σ := by
  have h₁ : 0 < 1 + σ := by linarith
  constructor
  · rintro ⟨q, ⟨⟨hs, hs'⟩, ⟨ht, ht'⟩, hz⟩, rfl⟩
    simp only [enlarge, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [hz.1, hz.2]
  · rintro ⟨hs, ht, hz⟩
    rw [abs_le] at hs ht hz
    refine ⟨(1 / 2 + (p.1 - 1 / 2) / (1 + σ), 1 / 2 + (p.2.1 - 1 / 2) / (1 + σ), p.2.2 / (1 + σ)),
      ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · have : -(1 / 2) ≤ (p.1 - 1 / 2) / (1 + σ) := (le_div_iff₀ h₁).2 (by linarith)
      linarith
    · have : (p.1 - 1 / 2) / (1 + σ) ≤ 1 / 2 := (div_le_iff₀ h₁).2 (by linarith)
      linarith
    · have : -(1 / 2) ≤ (p.2.1 - 1 / 2) / (1 + σ) := (le_div_iff₀ h₁).2 (by linarith)
      linarith
    · have : (p.2.1 - 1 / 2) / (1 + σ) ≤ 1 / 2 := (div_le_iff₀ h₁).2 (by linarith)
      linarith
    · exact (le_div_iff₀ h₁).2 (by linarith)
    · exact (div_le_iff₀ h₁).2 (by linarith)
    · simp only [enlarge, add_sub_cancel_left, mul_div_cancel₀ _ h₁.ne', add_sub_cancel]

/-! ### The isotopy near the coupons -/

/-- The factor by which pressing a coupon narrows an attached arc at the distance `d` from its
end. -/
def taper (σ d : ℝ) : ℝ :=
  ramp (1 + σ / 2) (1 + σ) (1 + 6 * d)

section Joint

variable {n : ℕ} {i : Fin n} {e top : Bool} {s t z σ η ε u : ℝ} {h₀ h₁ : ℝ → ℝ}

/-- The height, in the box of a coupon, of a point of an attached arc. -/
theorem joint_height (ht : e = false → 0 ≤ t) (ht' : e = true → t ≤ 0) :
    (joint n i e top s t z).2.1 = level top + 3 * (cond top |t| (-|t|)) := by
  cases e <;> cases top <;> simp only [joint, level] <;> norm_num at ht ht' ⊢ <;>
    simp [abs_of_nonneg, abs_of_nonpos, ht, ht']
  linarith

/-- Attached arcs are between the vertical sides of the box of a coupon. -/
theorem joint_fst_mem (hs : s ∈ Icc (0 : ℝ) 1) : (joint n i e top s t z).1 ∈ Icc (0 : ℝ) 1 := by
  unfold joint
  split_ifs
  · exact RibbonGraph.portPlace_mem i ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · exact RibbonGraph.portPlace_mem i hs

/-- Attached arcs continue a coupon at the same distance along the framing. -/
theorem joint_snd : (joint n i e top s t z).2.2 = z := by
  unfold joint
  split_ifs <;> rfl

/-- The distance of a point of an attached arc from the middle of the coupon. -/
theorem abs_joint (ht : e = false → 0 ≤ t) (ht' : e = true → t ≤ 0) :
    |2 * (joint n i e top s t z).2.1 - 1| = 1 + 6 * |t| := by
  have := abs_nonneg t
  rw [joint_height ht ht']
  cases top
  · rw [abs_of_nonpos] <;> simp [level] <;> linarith
  · rw [abs_of_nonneg] <;> simp [level] <;> linarith

/-- On the line through a base of the unit square a shear is given by the map for this line. -/
theorem shear_base (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) (x : ℝ) :
    (shear η h₀ h₁ u (x, level top)).1 = x + u * (cond top h₁ h₀ x - x) := by
  cases top
  · simp [shear, level, hat_zero, hat_of_le hη.1 (r := -1) (by norm_num; linarith [hη.2])]
  · simp [shear, level, hat_zero, hat_of_le hη.1 (r := 1) (by norm_num; linarith [hη.2])]

/-- Pressing a coupon narrows an attached arc near its end. -/
theorem press_joint (hσ : 0 < σ) (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) (hm₀ : StrictMono h₀)
    (hm₁ : StrictMono h₁) (hi₀ : ∀ s ∉ Ioo (0 : ℝ) 1, h₀ s = s)
    (hi₁ : ∀ s ∉ Ioo (0 : ℝ) 1, h₁ s = s) (hK : IsSqueeze ε n (cond top h₁ h₀))
    (hu : u ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1)
    (ht : e = false → 0 ≤ t) (ht' : e = true → t ≤ 0) :
    press σ η h₀ h₁ u (u * (1 - ε)) (joint n i e top s t z) =
      joint n i e top (1 / 2 + (1 - u * (1 - ε) * taper σ |t|) * (s - 1 / 2)) t
        ((1 - u * (1 - ε) * taper σ |t|) * z) := by
  have hclip : clip (joint n i e top s t z).2.1 = level top := by
    have := abs_nonneg t
    rw [joint_height ht ht', clip]
    cases top <;> simp [level, this]
  rw [press_apply hσ hη hm₀ hm₁ hi₀ hi₁ hu (joint_fst_mem hs) (by rwa [joint_snd]), fade,
    abs_joint ht ht', ← taper, joint_snd, hclip, shear_base hη]
  have hport : ∀ s ∈ Icc (0 : ℝ) 1, portPlace n i s + u * taper σ |t| *
      (cond top h₁ h₀ (portPlace n i s) - portPlace n i s) =
        portPlace n i (1 / 2 + (1 - u * (1 - ε) * taper σ |t|) * (s - 1 / 2)) := fun s hs => by
    rw [hK.port i s hs]
    simp only [portPlace]
    ring
  unfold joint
  split_ifs
  · simp only
    rw [hport _ ⟨by linarith [hs.2], by linarith [hs.1]⟩]
    congr 2
    ring
  · simp only
    rw [hport s hs]

end Joint

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- The distances of a point from the ends of the unit interval add up to at least `1`. -/
theorem one_le_abs_add (t : ℝ) (e : Bool) : 1 ≤ |t - level e| + |t - level (!e)| := by
  rw [abs_sub_comm t (level e)]
  refine le_trans ?_ (abs_sub_le (level e) t (level (!e)))
  cases e <;> simp [level]

/-- The attached arcs continue the coupons straight on a common length. -/
theorem exists_straight_length : ∃ δ ∈ Ioo (0 : ℝ) (1 / 3), ∀ c top (i : Fin (Γ.legs c top).length),
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
      Γ.arc ((Γ.legs c top).get i).1 (s, level ((Γ.legs c top).get i).2 + t, z) =
        Γ.coupon c (joint (Γ.legs c top).length i ((Γ.legs c top).get i).2 top s t z) := by
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c top (i : Fin (Γ.legs c top).length),
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
        Γ.arc ((Γ.legs c top).get i).1 (s, level ((Γ.legs c top).get i).2 + t, z) =
          Γ.coupon c (joint (Γ.legs c top).length i ((Γ.legs c top).get i).2 top s t z) := by
    refine eventually_all.2 fun c => eventually_all.2 fun top => eventually_all.2 fun i => ?_
    obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon c top i
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with δ' hδ' s hs z hz t ht
    exact H s hs z hz t (ht.trans hδ')
  obtain ⟨δ, h, hδ⟩ := (h.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num))).exists
  exact ⟨δ, hδ, h⟩

/-- **Pressing the coupons.**  An isotopy presses the boxes of the coupons flat and narrows the
places of the arcs on them.  It narrows the attached arcs near their ends. -/
theorem exists_pressing {N : Set W.W} (hN : IsOpen N) (hΓ : ∀ c, Γ.coupon c '' box ⊆ N) {η ε : ℝ}
    (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) (hε : ε ∈ Ioc (0 : ℝ) 1) {K : ℕ → ℝ → ℝ}
    (hK : ∀ n, IsSqueeze ε n (K n)) :
    ∃ (S : unitInterval → W.W → W.W) (h : Fin Γ.arcs → ℝ → ℝ) (κ : ℝ), 0 < κ ∧
      Continuous (fun p : unitInterval × W.W => S p.1 p.2) ∧ (∀ u, Injective (S u)) ∧
      (∀ w, S 0 w = w) ∧ (∀ u, ∀ w ∉ N, S u w = w) ∧
      (∀ u, ∀ w ∈ (𝓡∂ (2 + 1)).boundary W.W, S u w = w) ∧
      (∀ r, Continuous (h r) ∧ (∀ t, h r t ∈ Icc (0 : ℝ) 1) ∧
        ∀ e, (∃ c top, (r, e) ∈ Γ.legs c top) → ∀ t, |t - level e| ≤ κ → h r t = 1) ∧
      (∀ r u, ∀ p ∈ box, S u (Γ.arc r p) =
        Γ.arc r (narrow (1 - u * (1 - ε) * h r p.2.1) p)) ∧
      ∀ c u, ∀ p ∈ box, S u (Γ.coupon c p) = Γ.coupon c
        ((shear η (K (Γ.legs c false).length) (K (Γ.legs c true).length) u (p.1, p.2.1)).1, p.2.1,
          (1 - u * (1 - ε)) * p.2.2) := by
  classical
  obtain ⟨δ, hδ, hst⟩ := exists_straight_length Γ
  have C := fun c => (nonempty_thickChart (Γ.isThick_coupon c)).some
  have hD : Continuous fun p : ℝ × ℝ × ℝ × ℝ => enlarge p.1 p.2 := by
    unfold enlarge
    fun_prop
  have hD₀ : ∀ p, enlarge 0 p = p := fun p => by simp [enlarge]
  -- the straight parts of the arcs are in the charts of the coupons
  obtain ⟨σ₁, hdom, hσ₁⟩ : ∃ σ₁ : ℝ, (∀ c, ∀ p ∈ box, enlarge σ₁ p ∈ (C c).dom) ∧ 0 < σ₁ :=
    (((eventually_all.2 fun c => eventually_forall_mem isCompact_box (C c).isOpen_dom
      (C c).box_subset hD hD₀).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  set δ' := min δ (σ₁ / 6) with hδ'
  have hδ'₀ : 0 < δ' := lt_min hδ.1 (by positivity)
  -- the parts of the arcs off the coupon
  set A : Fin Γ.coupons → Fin Γ.arcs → Set (ℝ × ℝ × ℝ) := fun c r =>
    {p | p ∈ box ∧ ∀ e top, (r, e) ∈ Γ.legs c top → δ' ≤ |p.2.1 - level e|} with hA
  have hAc : ∀ c r, IsClosed (Γ.arc r '' A c r) := fun c r => by
    refine isClosed_image_of_isThick (Γ.isThick_arc r) ?_ fun p hp => hp.1
    simp only [hA, ofPred_and, ofPred_forall]
    exact isCompact_box.isClosed.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop))
  obtain ⟨σ, ⟨hroom, hdisj⟩, hσ₀, hσδ⟩ : ∃ σ : ℝ, ((∀ c, ∀ p ∈ box, enlarge σ p ∈ (C c).dom ∧
      Γ.coupon c (enlarge σ p) ∈ N ∩ (⋃ r, Γ.arc r '' A c r)ᶜ) ∧ ∀ c c', c ≠ c' → ∀ p ∈ box,
        ∀ q ∈ box, Γ.coupon c (enlarge σ p) ≠ Γ.coupon c' (enlarge σ q)) ∧ σ ∈ Ioo 0 δ' := by
    refine (((eventually_room C (fun _ => isCompact_box) (fun _ => subset_rfl) hD hD₀
      (fun c σ p _ => by simp [within_empty]) (fun c => hN.inter
        (isClosed_iUnion_of_finite (hAc c)).isOpen_compl) (fun c => ?_)
      Γ.coupon_disjoint).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hδ'₀)).exists
    refine subset_inter (hΓ c) ?_
    rintro _ ⟨q, hq, rfl⟩ hx
    obtain ⟨r, p, ⟨hp, hp'⟩, h⟩ := mem_iUnion.1 hx
    obtain ⟨e, top, hm, he⟩ := Γ.arc_coupon r c p hp q hq h
    have := hp' e top hm
    rw [he, sub_self, abs_zero] at this
    linarith
  have hw : ∀ u : unitInterval, (u : ℝ) * (1 - ε) ∈ Ico (0 : ℝ) 1 := fun u =>
    ⟨mul_nonneg u.2.1 (by linarith [hε.2]),
      (mul_le_of_le_one_left (by linarith [hε.2]) u.2.2).trans_lt (by linarith [hε.1])⟩
  set g : Fin Γ.coupons → unitInterval → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun c u =>
    press σ η (K (Γ.legs c false).length) (K (Γ.legs c true).length) u (u * (1 - ε)) with hg
  have hgi : ∀ c u, Injective (g c u) := fun c u =>
    injective_press hσ₀ hη (hK _).strictMono (hK _).strictMono u.2 (hw u)
  set O : Set (ℝ × ℝ × ℝ) :=
    {p | |2 * p.1 - 1| < 1 + σ ∧ |2 * p.2.1 - 1| < 1 + σ ∧ |p.2.2| < 1 + σ} with hO
  have hgO : ∀ c u, ∀ p ∉ O, g c u p = p := fun c u p hp =>
    press_of_notMem hσ₀ (hK _).eq_self (hK _).eq_self hp
  have hOR : O ⊆ enlarge σ '' box := fun p hp =>
    (mem_enlarge_iff hσ₀).2 ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  have hR : ∀ c, enlarge σ '' box ⊆ (C c).dom ∩ within ∅ := fun c => by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(hroom c p hp).1, by simp [within_empty]⟩
  have hOo : IsOpen O := by
    simp only [hO, ofPred_and]
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))
  have hd : ∀ c c', c ≠ c' →
      Disjoint (Γ.coupon c '' (enlarge σ '' box)) (Γ.coupon c' '' (enlarge σ '' box)) := by
    refine fun c c' hc => disjoint_left.2 ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, h⟩
    exact hdisj c c' hc p hp q hq h.symm
  have hm : ∀ c u, MapsTo (g c u) (enlarge σ '' box) (enlarge σ '' box) := fun c u p hp => by
    by_contra hn
    have h := hgi c u (hgO c u _ fun h => hn (hOR h))
    exact hn (h.symm ▸ hp)
  obtain ⟨S, hSc, hSi, hS, hSn⟩ := exists_implant (f := Γ.coupon) (R := fun _ => enlarge σ '' box)
    (O := fun _ => O) (g := g)
    (fun _ => isCompact_box.image (hD.comp (f := fun p => (σ, p)) (by fun_prop)))
    (fun c => (C c).continuousOn.mono (hR c)) (fun c => (C c).injOn.mono (hR c)) hd (fun _ => hOR)
    (fun c => by simpa [within_empty] using
      (C c).isOpen_image_of_subset hOo fun p hp => (hR c (hOR hp)).1)
    (fun c => ((continuous_press (hK _).continuous (hK _).continuous).comp
      (f := fun p : unitInterval × ℝ × ℝ × ℝ => (((p.1 : ℝ), p.1 * (1 - ε)), p.2))
        (by fun_prop)).continuousOn)
    (fun c u => (hgi c u).injOn) hm fun c u p _ => hgO c u p
  have hbox : box ⊆ enlarge σ '' box := fun p hp => (mem_enlarge_iff hσ₀).2
    ⟨abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      abs_le.2 ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩,
      abs_le.2 ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩⟩
  -- the factors by which the arcs become narrower
  set h : Fin Γ.arcs → Bool → ℝ → ℝ := fun r e t =>
    if ∃ c top, (r, e) ∈ Γ.legs c top then taper σ |t - level e| else 0 with hh
  have hh₁ : ∀ r e t, h r e t ∈ Icc (0 : ℝ) 1 := fun r e t => by
    simp only [hh]
    split_ifs
    exacts [ramp_mem _ _ _, by simp]
  refine ⟨S, fun r t => max (h r false t) (h r true t), σ / 12, by positivity, hSc, hSi,
    fun w => ?_, fun u w hw => hSn u w ?_, fun u w hw => hSn u w ?_, fun r => ⟨?_, fun t =>
      ⟨(hh₁ r _ t).1.trans (le_max_left _ _), max_le (hh₁ r _ t).2 (hh₁ r _ t).2⟩,
      fun e he t ht => ?_⟩, fun r u p hp => ?_, fun c u p hp => ?_⟩
  · by_cases hw : ∃ c, w ∈ Γ.coupon c '' (enlarge σ '' box)
    · obtain ⟨c, y, hy, rfl⟩ := hw
      rw [hS c 0 y hy]
      simp only [hg, Set.Icc.coe_zero, zero_mul, press_zero]
    · exact hSn 0 w (not_exists.1 hw)
  · rintro c ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact hw (hroom c p hp).2.1
  · rintro c ⟨y, hy, rfl⟩
    simpa using ((C c).mem_boundary y (hR c hy)).1 hw
  · have hc : ∀ e, Continuous (h r e) := fun e => by
      have := continuous_ramp (1 + σ / 2) (1 + σ)
      simp only [hh]
      split_ifs
      · unfold taper
        fun_prop
      · exact continuous_const
    exact (hc false).max (hc true)
  · have h₁ : h r e t = 1 := by
      simp only [hh]
      rw [if_pos he, taper, ramp_of_le (by linarith) (by linarith)]
    cases e
    · exact le_antisymm (max_le (hh₁ r _ t).2 (hh₁ r _ t).2) (h₁ ▸ le_max_left _ _)
    · exact le_antisymm (max_le (hh₁ r _ t).2 (hh₁ r _ t).2) (h₁ ▸ le_max_right _ _)
  · have hsign : ∀ e, (e = false → 0 ≤ p.2.1 - level e) ∧ (e = true → p.2.1 - level e ≤ 0) :=
      fun e => ⟨fun he => by simpa [he, level] using hp.2.1.1,
        fun he => by simpa [he, level] using hp.2.1.2⟩
    have hline : ∀ e c top, (r, e) ∈ Γ.legs c top → |p.2.1 - level e| < δ →
        ∃ i : Fin (Γ.legs c top).length, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
          Γ.arc r (s, p.2.1, z) = Γ.coupon c
            (joint (Γ.legs c top).length i e top s (p.2.1 - level e) z) := fun e c top hm he => by
      obtain ⟨i, hi⟩ := List.get_of_mem hm
      have := hst c top i
      rw [hi] at this
      exact ⟨i, fun s hs z hz => by simpa using this s hs z hz _ he⟩
    have hmem : ∀ {τ : ℝ}, 0 < τ → ∀ {n} (i : Fin n) e top, 6 * |p.2.1 - level e| ≤ τ →
        joint n i e top p.1 (p.2.1 - level e) p.2.2 ∈ enlarge τ '' box := fun hτ n i e top he => by
      have h₁ := joint_fst_mem (i := i) (e := e) (top := top) (t := p.2.1 - level e) (z := p.2.2)
        hp.1
      refine (mem_enlarge_iff hτ).2 ⟨abs_le.2 ⟨by linarith [h₁.1], by linarith [h₁.2]⟩, ?_, ?_⟩
      · rw [abs_joint (hsign e).1 (hsign e).2]
        linarith
      · rw [joint_snd]
        exact (abs_le.2 hp.2.2).trans (by linarith)
    by_cases hx : ∃ c, Γ.arc r p ∈ Γ.coupon c '' (enlarge σ '' box)
    · obtain ⟨c, y, hy, hyx⟩ := hx
      -- the point is near an attached end
      obtain ⟨e, top, hm, he⟩ : ∃ e top, (r, e) ∈ Γ.legs c top ∧ |p.2.1 - level e| < δ' := by
        by_contra hn
        push Not at hn
        obtain ⟨q, hq, rfl⟩ := hy
        exact (hroom c q hq).2.2 (mem_iUnion.2 ⟨r, p, ⟨hp, hn⟩, hyx.symm⟩)
      obtain ⟨i, hi⟩ := hline e c top hm (he.trans_le (min_le_left _ _))
      have hy' : y = joint (Γ.legs c top).length i e top p.1 (p.2.1 - level e) p.2.2 := by
        obtain ⟨q, hq, hq'⟩ := hmem hσ₁ i e top (by linarith [he.trans_le (min_le_right _ _)])
        exact (C c).injOn (hR c hy) ⟨hq' ▸ hdom c q hq, by simp [within_empty]⟩
          (hyx.trans (hi p.1 hp.1 p.2.2 hp.2.2))
      have hmax : max (h r false p.2.1) (h r true p.2.1) = taper σ |p.2.1 - level e| := by
        have h₁ : h r e p.2.1 = taper σ |p.2.1 - level e| := if_pos ⟨c, top, hm⟩
        have h₂ : h r (!e) p.2.1 = 0 := by
          simp only [hh]
          split_ifs
          · refine ramp_of_ge (by linarith) ?_
            linarith [one_le_abs_add p.2.1 e, min_le_left δ (σ₁ / 6), hδ.2]
          · rfl
        cases e
        · rw [← h₁, show h r true p.2.1 = 0 from h₂, max_eq_left (hh₁ r _ _).1]
        · rw [← h₁, show h r false p.2.1 = 0 from h₂, max_eq_right (hh₁ r _ _).1]
      have hρ : 1 - u * (1 - ε) * taper σ |p.2.1 - level e| ∈ Icc (0 : ℝ) 1 :=
        Ioc_subset_Icc_self (factor_mem (hw u) (ramp_mem _ _ _))
      rw [← hyx, hS c u y hy, hy', hg]
      simp only
      rw [press_joint hσ₀ hη (hK _).strictMono (hK _).strictMono (hK _).eq_self (hK _).eq_self
        (by cases top <;> exact hK _) u.2 hp.1 hp.2.2 (hsign e).1 (hsign e).2, ← hi _
          (middle_mem hρ hp.1) _ (mul_mem_Icc_neg hρ hp.2.2), hmax]
      rfl
    · have h₀ : ∀ e, h r e p.2.1 = 0 := fun e => by
        simp only [hh]
        split_ifs with he
        · obtain ⟨c, top, hm⟩ := he
          refine ramp_of_ge (by linarith) (not_lt.1 fun hlt => hx ⟨c, ?_⟩)
          have hδ₁ := min_le_left δ (σ₁ / 6)
          obtain ⟨i, hi⟩ := hline e c top hm (by linarith)
          have := hi p.1 hp.1 p.2.2 hp.2.2
          exact ⟨_, hmem hσ₀ i e top (by linarith), this.symm⟩
        · rfl
      simp only
      rw [hSn u _ (not_exists.1 hx), h₀, h₀, max_self, mul_zero, sub_zero, narrow_one]
  · rw [hS c u p (hbox hp), hg]
    simp only
    rw [press_apply hσ₀ hη (hK _).strictMono (hK _).strictMono (hK _).eq_self (hK _).eq_self u.2
      hp.1 hp.2.2, fade, ramp_of_le (by linarith), mul_one, mul_one, clip_of_mem hp.2.1]
    exact abs_le.2 ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩

/-! ### The isotopy near the arcs -/

/-- The map that scales a box towards its middle line, by factors depending on the height. -/
def taperedNarrow (σ : ℝ) (l : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1 + (squeeze 1 (1 + σ) (l p.2.1) (2 * p.1 - 1, p.2.2)).1) / 2, p.2.1,
    (squeeze 1 (1 + σ) (l p.2.1) (2 * p.1 - 1, p.2.2)).2)

/-- Where the plane is scaled by `a`, the box is narrowed by this factor. -/
theorem taperedNarrow_of_eq {σ : ℝ} {l : ℝ → ℝ} {a : ℝ}
    (h : squeeze 1 (1 + σ) (l p.2.1) (2 * p.1 - 1, p.2.2) = a • (2 * p.1 - 1, p.2.2)) :
    taperedNarrow σ l p = narrow a p := by
  rw [taperedNarrow, h, narrow]
  refine Prod.ext ?_ rfl
  simp only [Prod.smul_mk, smul_eq_mul]
  ring

/-- The widened part of a box between given heights, in coordinates. -/
theorem mem_narrow_iff {σ : ℝ} (hσ : 0 < σ) {T : Set ℝ} :
    p ∈ narrow (1 + σ) '' (Icc 0 1 ×ˢ T ×ˢ Icc (-1) 1) ↔
      ‖(2 * p.1 - 1, p.2.2)‖ ≤ 1 + σ ∧ p.2.1 ∈ T := by
  have h₁ : 0 < 1 + σ := by linarith
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  constructor
  · rintro ⟨q, ⟨⟨hs, hs'⟩, ht, hz⟩, rfl⟩
    simp only [narrow, abs_le]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ht⟩ <;> nlinarith [hz.1, hz.2]
  · rintro ⟨⟨hs, hz⟩, ht⟩
    rw [abs_le] at hs hz
    refine ⟨(1 / 2 + (p.1 - 1 / 2) / (1 + σ), p.2.1, p.2.2 / (1 + σ)),
      ⟨⟨?_, ?_⟩, ht, ?_, ?_⟩, ?_⟩
    · have : -(1 / 2) ≤ (p.1 - 1 / 2) / (1 + σ) := (le_div_iff₀ h₁).2 (by linarith)
      linarith
    · have : (p.1 - 1 / 2) / (1 + σ) ≤ 1 / 2 := (div_le_iff₀ h₁).2 (by linarith)
      linarith
    · exact (le_div_iff₀ h₁).2 (by linarith)
    · exact (div_le_iff₀ h₁).2 (by linarith)
    · simp only [narrow, add_sub_cancel_left, mul_div_cancel₀ _ h₁.ne', add_sub_cancel]

/-- **Narrowing the arcs.**  An isotopy off the coupons narrows the boxes of the arcs. -/
theorem exists_narrowing {N : Set W.W} (hN : IsOpen N) (hΓ : ∀ r, Γ.arc r '' box ⊆ N)
    {l : Fin Γ.arcs → unitInterval × ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hlc : ∀ r, Continuous (l r))
    (hl : ∀ r q, l r q ∈ Ico (0 : ℝ) 1) (hl₀ : ∀ r t, l r (0, t) = 0)
    (hle : ∀ r e, (∃ c top, (r, e) ∈ Γ.legs c top) → ∀ u t, |t - level e| ≤ κ → l r (u, t) = 0) :
    ∃ T : unitInterval → W.W → W.W, Continuous (fun p : unitInterval × W.W => T p.1 p.2) ∧
      (∀ u, Injective (T u)) ∧ (∀ w, T 0 w = w) ∧ (∀ u, ∀ w ∉ N, T u w = w) ∧
      (∀ u, MapsTo (T u) ((𝓡∂ (2 + 1)).boundary W.W) ((𝓡∂ (2 + 1)).boundary W.W)) ∧
      (∀ c u, ∀ p ∈ box, T u (Γ.coupon c p) = Γ.coupon c p) ∧
      ∀ r u, ∀ p ∈ box, T u (Γ.arc r p) = Γ.arc r (narrow (1 - l r (u, p.2.1)) p) := by
  classical
  set F : Fin Γ.arcs → Set Bool := fun r => {e | ∀ c top, (r, e) ∉ Γ.legs c top} with hF
  have hatt : ∀ r, ∀ e ∉ F r, ∃ c top, (r, e) ∈ Γ.legs c top := fun r e he => by
    by_contra h
    push Not at h
    exact he h
  have C := fun r => (nonempty_thickChart (Γ.isThick_arc r)).some
  have hD : Continuous fun p : ℝ × ℝ × ℝ × ℝ => narrow (1 + p.1) p.2 := by
    unfold narrow
    fun_prop
  -- the parts of the arcs off their ends
  set T : Fin Γ.arcs → Set ℝ := fun r =>
    {t | t ∈ Icc (0 : ℝ) 1 ∧ ∀ e ∉ F r, κ ≤ |t - level e|} with hT
  have hTc : ∀ r, IsCompact (T r) := fun r => by
    simp only [hT, ofPred_and, ofPred_forall]
    exact isCompact_Icc.inter_right (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop))
  set A : Fin Γ.arcs → Set (ℝ × ℝ × ℝ) := fun r => Icc 0 1 ×ˢ T r ×ˢ Icc (-1) 1 with hA
  have hAb : ∀ r, A r ⊆ box := fun r p hp => ⟨hp.1, hp.2.1.1, hp.2.2⟩
  have hAc : ∀ r, IsCompact (A r) := fun r => isCompact_Icc.prod ((hTc r).prod isCompact_Icc)
  set Z : Fin Γ.arcs → Set W.W := fun r =>
    (⋃ c, Γ.coupon c '' box) ∪ ⋃ r', ⋃ _ : r' ≠ r, Γ.arc r' '' box with hZ
  have hZc : ∀ r, IsClosed (Z r) := fun r =>
    (isClosed_iUnion_of_finite fun c => isClosed_image_of_isThick (Γ.isThick_coupon c)
      isCompact_box.isClosed subset_rfl).union (isClosed_iUnion_of_finite fun r' =>
        isClosed_iUnion_of_finite fun _ => isClosed_image_of_isThick (Γ.isThick_arc r')
          isCompact_box.isClosed subset_rfl)
  obtain ⟨σ, ⟨hroom, hdisj⟩, hσ₀⟩ : ∃ σ : ℝ, ((∀ r, ∀ p ∈ A r, narrow (1 + σ) p ∈ (C r).dom ∧
      Γ.arc r (narrow (1 + σ) p) ∈ N ∩ (Z r)ᶜ) ∧ ∀ r r', r ≠ r' → ∀ p ∈ A r, ∀ q ∈ A r',
        Γ.arc r (narrow (1 + σ) p) ≠ Γ.arc r' (narrow (1 + σ) q)) ∧ 0 < σ := by
    refine (((eventually_room (D := fun σ => narrow (1 + σ)) C hAc hAb hD
      (fun p => by rw [add_zero, narrow_one])
      (fun r σ p hp => ⟨fun _ => hp.2.1.1.1, fun _ => hp.2.1.1.2⟩)
      (fun r => hN.inter (hZc r).isOpen_compl) (fun r => ?_) fun r r' hr =>
        (Γ.arc_disjoint r r' hr).mono (image_mono (hAb r)) (image_mono (hAb r'))).filter_mono
          nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨hΓ r (mem_image_of_mem _ (hAb r hp)), ?_⟩
    rintro (hx | hx)
    · obtain ⟨c, q, hq, h⟩ := mem_iUnion.1 hx
      obtain ⟨e, top, hm, he⟩ := Γ.arc_coupon r c p (hAb r hp) q hq h.symm
      have := hp.2.1.2 e fun h => h c top hm
      rw [he, sub_self, abs_zero] at this
      linarith
    · obtain ⟨r', hr, q, hq, h⟩ := mem_iUnion₂.1 hx
      exact (Γ.arc_disjoint r' r hr).ne_of_mem (mem_image_of_mem _ hq)
        (mem_image_of_mem _ (hAb r hp)) h
  have hR : ∀ r, narrow (1 + σ) '' A r ⊆ (C r).dom ∩ within (F r) := fun r => by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(hroom r p hp).1, fun _ => hp.2.1.1.1, fun _ => hp.2.1.1.2⟩
  have hd : ∀ r r', r ≠ r' →
      Disjoint (Γ.arc r '' (narrow (1 + σ) '' A r)) (Γ.arc r' '' (narrow (1 + σ) '' A r')) := by
    refine fun r r' hr => disjoint_left.2 ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, h⟩
    exact hdisj r r' hr p hp q hq h.symm
  set g : Fin Γ.arcs → unitInterval → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun r u =>
    taperedNarrow σ fun t => l r (u, t) with hg
  -- the moved points
  set P : Fin Γ.arcs → Set (ℝ × ℝ × ℝ) := fun r =>
    {p | p ∈ (C r).dom ∧ ‖(2 * p.1 - 1, p.2.2)‖ < 1 + σ ∧
      ∀ e ∉ F r, κ < cond e (1 - p.2.1) p.2.1} with hP
  have hPo : ∀ r, IsOpen (P r) := fun r => by
    simp only [hP, ofPred_and, ofPred_forall]
    refine (C r).isOpen_dom.inter ((isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_iInter_of_finite fun e => isOpen_iInter_of_finite fun _ =>
        isOpen_lt continuous_const ?_))
    cases e <;> simp only [cond_true, cond_false] <;> fun_prop
  have hPR : ∀ r, P r ∩ within (F r) ⊆ narrow (1 + σ) '' A r := fun r p hp => by
    refine (mem_narrow_iff hσ₀).2 ⟨hp.1.2.1.le, ⟨?_, ?_⟩, fun e he => ?_⟩
    · by_cases h : false ∈ F r
      · exact hp.2.1 h
      · exact hκ.le.trans (hp.1.2.2 _ h).le
    · by_cases h : true ∈ F r
      · exact hp.2.2 h
      · linarith [show κ < 1 - p.2.1 from hp.1.2.2 _ h]
    · have h := (hp.1.2.2 e he).le
      cases e
      · exact h.trans (by simpa [level] using le_abs_self p.2.1)
      · exact h.trans (by simpa [level] using neg_le_abs (p.2.1 - 1))
  have hgP : ∀ r u, ∀ p ∈ narrow (1 + σ) '' A r, p ∉ P r ∩ within (F r) → g r u p = p :=
    fun r u p hp hn => by
      have key : squeeze 1 (1 + σ) (l r (u, p.2.1)) (2 * p.1 - 1, p.2.2) =
          (1 : ℝ) • (2 * p.1 - 1, p.2.2) := by
        rw [one_smul]
        by_cases h : ‖(2 * p.1 - 1, p.2.2)‖ < 1 + σ
        · obtain ⟨e, he, hte⟩ : ∃ e ∉ F r, cond e (1 - p.2.1) p.2.1 ≤ κ := by
            by_contra hcon
            push Not at hcon
            exact hn ⟨⟨(hR r hp).1, h, hcon⟩, (hR r hp).2⟩
          rw [hle r e (hatt r e he), squeeze_zero]
          have ht := ((mem_narrow_iff hσ₀).1 hp).2.1
          cases e
          · simpa [level, abs_of_nonneg ht.1] using hte
          · simpa [level, abs_of_nonpos (sub_nonpos.2 ht.2)] using hte
        · exact squeeze_of_ge (by linarith) (not_lt.1 h)
      exact (taperedNarrow_of_eq key).trans narrow_one
  have hm : ∀ r u, MapsTo (g r u) (narrow (1 + σ) '' A r) (narrow (1 + σ) '' A r) :=
    fun r u p hp => by
      obtain ⟨h, ht⟩ := (mem_narrow_iff hσ₀).1 hp
      refine (mem_narrow_iff hσ₀).2 ⟨?_, ht⟩
      have hv : (2 * (g r u p).1 - 1, (g r u p).2.2) =
          squeeze 1 (1 + σ) (l r (u, p.2.1)) (2 * p.1 - 1, p.2.2) := by
        refine Prod.ext ?_ rfl
        simp only [hg, taperedNarrow]
        ring
      exact hv ▸ (norm_squeeze_le (hl r (u, p.2.1)) _).trans h
  have hgi : ∀ r u, Injective (g r u) := by
    rintro r u ⟨s, t, z⟩ ⟨s', t', z'⟩ h
    simp only [hg, taperedNarrow, Prod.mk.injEq] at h
    obtain ⟨h₁, rfl, h₂⟩ := h
    have := injective_squeeze (by linarith) (hl r (u, t)) (Prod.ext (by linarith) h₂)
    simp only [Prod.mk.injEq] at this
    rw [this.2, show s = s' by linarith [this.1]]
  have hgc : ∀ r, Continuous fun p : unitInterval × ℝ × ℝ × ℝ => g r p.1 p.2 := fun r => by
    have h := (continuous_squeeze (E := ℝ × ℝ) 1 (1 + σ)).comp
      (f := fun p : unitInterval × ℝ × ℝ × ℝ => (l r (p.1, p.2.2.1), (2 * p.2.1 - 1, p.2.2.2)))
      (((hlc r).comp (f := fun p : unitInterval × ℝ × ℝ × ℝ => (p.1, p.2.2.1))
        (by fun_prop)).prodMk (by fun_prop))
    exact ((continuous_const.add (continuous_fst.comp h)).div_const 2).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk (continuous_snd.comp h))
  obtain ⟨S, hSc, hSi, hS, hSn⟩ := exists_implant (f := Γ.arc) (R := fun r => narrow (1 + σ) '' A r)
    (O := fun r => P r ∩ within (F r)) (g := g)
    (fun r => (hAc r).image (hD.comp (f := fun p => (σ, p)) (by fun_prop)))
    (fun r => (C r).continuousOn.mono (hR r)) (fun r => (C r).injOn.mono (hR r)) hd hPR
    (fun r => (C r).isOpen_image_of_subset (hPo r) fun p hp => hp.1)
    (fun r => (hgc r).continuousOn) (fun r u => (hgi r u).injOn) hm hgP
  refine ⟨S, hSc, hSi, fun w => ?_, fun u w hw => hSn u w ?_, fun u w hw => ?_,
    fun c u p hp => hSn u _ ?_, fun r u p hp => ?_⟩
  · by_cases hw : ∃ r, w ∈ Γ.arc r '' (narrow (1 + σ) '' A r)
    · obtain ⟨r, y, hy, rfl⟩ := hw
      rw [hS r 0 y hy]
      exact congrArg _ ((taperedNarrow_of_eq (a := 1)
        (by rw [hl₀, squeeze_zero, one_smul])).trans narrow_one)
    · exact hSn 0 w (not_exists.1 hw)
  · rintro r ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact hw (hroom r p hp).2.1
  · by_cases hw' : ∃ r, w ∈ Γ.arc r '' (narrow (1 + σ) '' A r)
    · obtain ⟨r, y, hy, rfl⟩ := hw'
      rw [hS r u y hy]
      exact ((C r).mem_boundary _ (hR r (hm r u hy))).2 (((C r).mem_boundary y (hR r hy)).1 hw)
    · rwa [hSn u w (not_exists.1 hw')]
  · rintro r ⟨_, ⟨q, hq, rfl⟩, h⟩
    exact (hroom r q hq).2.2 (Or.inl (mem_iUnion.2 ⟨c, p, hp, h.symm⟩))
  · by_cases ht : p.2.1 ∈ T r
    · have hv : ‖(2 * p.1 - 1, p.2.2)‖ ≤ 1 := max_le
        (abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩) (abs_le.2 hp.2.2)
      rw [hS r u p ((mem_narrow_iff hσ₀).2 ⟨hv.trans (by linarith), ht⟩)]
      exact congrArg _ (taperedNarrow_of_eq (squeeze_of_le (by linarith) hv))
    · obtain ⟨e, he, hte⟩ : ∃ e ∉ F r, |p.2.1 - level e| < κ := by
        by_contra hcon
        push Not at hcon
        exact ht ⟨hp.2.1, hcon⟩
      rw [hle r e (hatt r e he) u _ hte.le, sub_zero, narrow_one]
      refine hSn u _ ?_
      rintro r' ⟨_, ⟨q, hq, rfl⟩, h⟩
      by_cases hr : r = r'
      · subst hr
        have := (C r).injOn (hR r (mem_image_of_mem _ hq))
          ⟨(C r).box_subset hp, box_subset_within _ hp⟩ h
        exact ht (this ▸ hq.2.1)
      · exact (hroom r' q hq).2.2 (Or.inr (mem_iUnion₂.2 ⟨r, hr, p, hp, h.symm⟩))

/-- **Shrinking a thick graph.**  An isotopy of the manifold narrows the boxes of a ribbon graph to
their strata by the factor `ε`. -/
theorem exists_shrinking {N : Set W.W} (hN : IsOpen N) (hΓ : ∀ e, Γ.thick e '' box ⊆ N) {η ε : ℝ}
    (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) (hε : ε ∈ Ioc (0 : ℝ) 1) {K : ℕ → ℝ → ℝ}
    (hK : ∀ n, IsSqueeze ε n (K n)) :
    ∃ S : unitInterval → W.W → W.W, Continuous (fun p : unitInterval × W.W => S p.1 p.2) ∧
      (∀ u, Injective (S u)) ∧ (∀ w, S 0 w = w) ∧ (∀ u, ∀ w ∉ N, S u w = w) ∧
      (∀ u, MapsTo (S u) ((𝓡∂ (2 + 1)).boundary W.W) ((𝓡∂ (2 + 1)).boundary W.W)) ∧
      (∀ r u, ∀ p ∈ box, S u (Γ.arc r p) = Γ.arc r (narrow (1 - u * (1 - ε)) p)) ∧
      ∀ c u, ∀ p ∈ box, S u (Γ.coupon c p) = Γ.coupon c
        ((shear η (K (Γ.legs c false).length) (K (Γ.legs c true).length) u (p.1, p.2.1)).1, p.2.1,
          (1 - u * (1 - ε)) * p.2.2) := by
  obtain ⟨S, h, κ, hκ, hSc, hSi, hS₀, hSN, hSb, hh, hSa, hSp⟩ :=
    exists_pressing Γ hN (fun c => hΓ (.inr c)) hη hε hK
  have hw : ∀ u : unitInterval, (u : ℝ) * (1 - ε) ∈ Ico (0 : ℝ) 1 := fun u =>
    ⟨mul_nonneg u.2.1 (by linarith [hε.2]),
      (mul_le_of_le_one_left (by linarith [hε.2]) u.2.2).trans_lt (by linarith [hε.1])⟩
  have hpos : ∀ r (u : unitInterval) t, 0 < 1 - u * (1 - ε) * h r t := fun r u t =>
    (factor_mem (hw u) ((hh r).2.1 t)).1
  have hle : ∀ r (u : unitInterval) t, 1 - u * (1 - ε) ≤ 1 - u * (1 - ε) * h r t := fun r u t => by
    linarith [mul_le_of_le_one_right (hw u).1 ((hh r).2.1 t).2]
  obtain ⟨T, hTc, hTi, hT₀, hTN, hTb, hTp, hTa⟩ := exists_narrowing Γ hN (fun r => hΓ (.inl r))
    (l := fun r q => 1 - (1 - q.1 * (1 - ε)) / (1 - q.1 * (1 - ε) * h r q.2)) hκ
    (fun r => continuous_const.sub (Continuous.div (by fun_prop)
      (continuous_const.sub (Continuous.mul (by fun_prop) ((hh r).1.comp continuous_snd)))
        fun q => (hpos r q.1 q.2).ne'))
    (fun r q => ⟨sub_nonneg.2 ((div_le_one (hpos r q.1 q.2)).2 (hle r q.1 q.2)),
      sub_lt_self _ (div_pos (by linarith [(hw q.1).2]) (hpos r q.1 q.2))⟩)
    (fun r t => by simp)
    (fun r e he u t ht => by
      simp only
      rw [(hh r).2.2 e he t ht, mul_one, div_self (by linarith [(hw u).2]), sub_self])
  refine ⟨fun u w => S u (T u w), hSc.comp (continuous_fst.prodMk hTc),
    fun u => (hSi u).comp (hTi u), fun w => (congrArg _ (hT₀ w)).trans (hS₀ w),
    fun u w hw => (congrArg _ (hTN u w hw)).trans (hSN u w hw), fun u w hw => ?_,
    fun r u p hp => ?_, fun c u p hp => ?_⟩
  · simp only
    rw [hSb u _ (hTb u hw)]
    exact hTb u hw
  · simp only
    rw [hTa r u p hp, sub_sub_cancel, hSa r u _ (narrow_mem ⟨div_nonneg (by linarith [(hw u).2])
      (hpos r u _).le, (div_le_one (hpos r u _)).2 (hle r u _)⟩ hp), narrow_narrow]
    congr 2
    exact mul_div_cancel₀ _ (hpos r u _).ne'
  · simp only
    rw [hTp c u p hp, hSp c u p hp]

end FurtherTheorems.GraphHQFT.Thickening

end
