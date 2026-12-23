/-
A handle that is cut along two spheres, with a shell hidden between them.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.RadialLegs

/-!
# Hidden shells

To compare the values at two radii `c φ < c' φ` of the cut at one handle, the shell between the two
spheres is hidden: the handle is cut at the larger radius round its first foot, and at the smaller
one as seen from its second foot.

## Main definitions

* `FurtherNotions.RelativeHandlebody.shellRadius`: the radii of these spheres.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.exists_isShellStep`: at each foot the new cut differs
  from one of the given cuts by a shell.
-/

open Set Function Filter Metric Topology TopologicalSpace Skein RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The radii of the spheres when a shell in the tube of every handle `φ` is hidden, between the
radii `c φ` and `c' φ` round the foot `φ false`. -/
def shellRadius (c c' : AttachingMap → ℝ) (φ : AttachingMap) (e : Bool) : ℝ :=
  if e then (c φ)⁻¹ else c' φ

namespace OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {n : ℕ} {g : Fin n → ℝ × ℝ → V.region.Front}
  {c c' : AttachingMap → ℝ} {φ : AttachingMap} {top : Bool}

/-- The cut that hides a shell in the tube of one handle is composed of two cuts. -/
theorem IsStraight.shellRadius (hg : V.IsStraight (cutRadius c) g)
    (hg' : V.IsStraight (cutRadius c') g) (hc : ∀ ψ ∈ V.region.feet, c ψ ≤ c' ψ) :
    V.IsStraight (shellRadius c c') g := by
  refine hg.of_eq_or_eq hg' (fun ψ hψ e => ?_) fun ψ hψ => ?_
  · cases e
    exacts [Or.inr rfl, Or.inl rfl]
  · have h1 : c ψ ∈ Ioo (1 / 2 : ℝ) 2 := hg.isCut.mem ψ hψ false
    show 1 ≤ c' ψ * (c ψ)⁻¹
    rw [← div_eq_mul_inv, one_le_div (by linarith [h1.1])]
    exact hc ψ hψ

/-- **The two spheres of a handle.**  When the shell between two spheres of a handle is hidden, the
new cut differs from the one at the smaller radius at the first foot, and from the one at the larger
radius at the second foot. -/
theorem exists_isShellStep (hφ : φ ∈ V.region.feet) (hlt : c φ < c' φ)
    (hne : ∀ ψ ∈ V.region.feet, ψ ≠ φ → c ψ = c' ψ) (hg : V.IsStraight (cutRadius c) g)
    (hg' : V.IsStraight (cutRadius c') g) (hcone : ∀ v τ ν, ‖v‖ ∈ Icc (c φ) (c' φ) →
      V.region.IsFrame (φ false) g v τ ν → ‖v‖ < 2 * (outward top * v 2)) :
    ∃ a b, V.IsShellStep g (cutRadius c) (shellRadius c c') φ false top a b ∧
      V.IsShellStep g (cutRadius c') (shellRadius c c') φ true top b⁻¹ a⁻¹ := by
  have hc : c φ ∈ Ioo (1 / 2 : ℝ) 2 := hg.isCut.mem φ hφ false
  have hc' : c' φ ∈ Ioo (1 / 2 : ℝ) 2 := hg'.isCut.mem φ hφ false
  have h0 : 0 < c φ := by linarith [hc.1]
  have h0' : 0 < c' φ := by linarith [hc'.1]
  obtain ⟨δ, hδ, hz⟩ := hg.exists_isRadialZone
  obtain ⟨δ', hδ', hz'⟩ := hg'.exists_isRadialZone
  have hi : ContinuousAt (fun x : ℝ => x⁻¹) (c φ) := continuousAt_inv₀ h0.ne'
  have hi' : ContinuousAt (fun x : ℝ => x⁻¹) (c' φ) := continuousAt_inv₀ h0'.ne'
  have hm : c φ < (c φ + c' φ) / 2 := by linarith
  have hm' : (c φ + c' φ) / 2 < c' φ := by linarith
  obtain ⟨a, ha, ha1, ha2, ha3⟩ := (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds
    (s := Ioi (c φ)) ((eventually_lt_nhds (show c φ < c φ + δ by linarith)).and
      ((hi.eventually_const_lt (show (c φ)⁻¹ - δ < (c φ)⁻¹ by linarith)).and
        (eventually_lt_nhds hm))))).exists
  obtain ⟨b, hb, hb1, hb2, hb3⟩ := (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds
    (s := Iio (c' φ)) ((eventually_gt_nhds (show c' φ - δ' < c' φ by linarith)).and
      ((hi'.eventually_lt_const (show (c' φ)⁻¹ < (c' φ)⁻¹ + δ' by linarith)).and
        (eventually_gt_nhds hm'))))).exists
  have ha0 : 0 < a := h0.trans ha
  have hab : a < b := ha3.trans hb3
  have hb0 : 0 < b := ha0.trans hab
  have hc2 : (c φ)⁻¹ < 2 := by
    rw [inv_lt_comm₀ h0 two_pos]
    linarith [hc.1]
  refine ⟨a, b, ⟨hφ, h0, ha, hab, hb, hc'.2, fun ψ hψ d hd => ?_, (hz φ hφ false).mono ?_,
    (hz' φ hφ false).mono ?_, hcone⟩, ⟨hφ, inv_pos.2 h0', (inv_lt_inv₀ h0' hb0).2 hb,
      (inv_lt_inv₀ hb0 ha0).2 hab, (inv_lt_inv₀ ha0 h0).2 ha, hc2, fun ψ hψ d hd => ?_,
      (hz' φ hφ true).mono ?_, (hz φ hφ true).mono ?_, fun v τ ν hv hf => ?_⟩⟩
  · cases d
    · exact (hne ψ hψ fun h => hd (by rw [h])).symm
    · rfl
  · exact fun x hx => ⟨show c φ - δ < x by linarith [show c φ ≤ x from hx.1],
      show x < c φ + δ from hx.2.trans_lt ha1⟩
  · exact fun x hx => ⟨show c' φ - δ' < x from hb1.trans_le hx.1,
      show x < c' φ + δ' by linarith [show x ≤ c' φ from hx.2]⟩
  · cases d
    · rfl
    · exact congrArg _ (hne ψ hψ fun h => hd (by rw [h]))
  · exact fun x hx => ⟨show (c' φ)⁻¹ - δ' < x by linarith [show (c' φ)⁻¹ ≤ x from hx.1],
      show x < (c' φ)⁻¹ + δ' from hx.2.trans_lt hb2⟩
  · exact fun x hx => ⟨show (c φ)⁻¹ - δ < x from ha2.trans_le hx.1,
      show x < (c φ)⁻¹ + δ by linarith [show x ≤ (c φ)⁻¹ from hx.2]⟩
  · have h1 : (c' φ)⁻¹ ≤ ‖v‖ := hv.1
    have h2 : ‖v‖ ≤ (c φ)⁻¹ := hv.2
    have h3 : 0 < ‖v‖ := (inv_pos.2 h0').trans_le h1
    have h4 : v ∈ shell :=
      ⟨((lt_inv_comm₀ (by norm_num) h0').2 (by linarith [hc'.2])).trans_le h1, h2.trans_lt hc2⟩
    obtain ⟨τ', ν', h5⟩ := exists_isFrame_invert hg.isBandGerm hφ h4 hf
    have h6 := hcone (invert v) τ' ν' ?_ h5
    · have h7 := mul_lt_mul_of_pos_left h6 (pow_pos h3 2)
      rw [norm_invert, invert_apply] at h7
      have h8 : ‖v‖ ^ 2 * ‖v‖⁻¹ = ‖v‖ := by field_simp
      have h9 : ‖v‖ ^ 2 * (2 * (outward top * ((‖v‖ ^ 2)⁻¹ * v 2))) = 2 * (outward top * v 2) := by
        field_simp
      rwa [h8, h9] at h7
    · rw [norm_invert]
      exact ⟨by rwa [le_inv_comm₀ h0 h3], by rwa [inv_le_comm₀ h3 h0']⟩

variable {ρ ρ' : AttachingMap → Bool → ℝ} {e : Bool} {a b a' b' : ℝ}

/-- The two zones in which the cores are radial may be chosen smaller. -/
theorem IsShellStep.mono (h : V.IsShellStep g ρ ρ' φ e top a b) (ha : ρ φ e < a') (haa' : a' ≤ a)
    (hbb' : b ≤ b') (hb : b' < ρ' φ e) : V.IsShellStep g ρ ρ' φ e top a' b' :=
  { h with
    lt_fst := ha
    lt := haa'.trans_lt (h.lt.trans_le hbb')
    snd_lt := hb
    isRadialZone_fst := h.isRadialZone_fst.mono (Icc_subset_Icc_right haa')
    isRadialZone_snd := h.isRadialZone_snd.mono (Icc_subset_Icc_left hbb') }

/-- On the side of the legs all legs of a coupon are cores. -/
theorem legCount_legSide (ρ : AttachingMap → Bool → ℝ) (φ : AttachingMap) (e : Bool) :
    V.legCount ρ g φ e (V.legSide φ) = (V.legs ρ g φ e (V.legSide φ)).ncard := by
  have h : φ ∉ if V.legSide φ then standardFeet t V.height else standardFeet s 0 := by
    by_cases h1 : φ ∈ standardFeet s 0 ∪ V.handles
    · rw [if_pos (by simpa [legSide] using h1)]
      rintro ⟨i, -, rfl⟩
      have h2 : standardFoot i V.height false 0 2 = V.height := by simp [standardFoot_apply_two]
      obtain ⟨j, -, h3⟩ | h3 := h1
      · rw [h3, standardFoot_apply_two] at h2
        simp at h2
        exact V.height_pos.ne h2
      · exact (V.mem_slab _ h3 false 0 (by simp)).2.ne h2
    · rw [if_neg (by simpa [legSide] using h1)]
      exact fun h2 => h1 (Or.inl h2)
  rw [legCount, if_neg h, add_zero]

/-- On the other side the numbers of legs do not depend on the cut. -/
theorem legCount_not_eq (h : V.legs ρ g φ e (!top) = ∅) {e' : Bool}
    (h' : V.legs ρ' g φ e' (!top) = ∅) :
    V.legCount ρ g φ e (!top) = V.legCount ρ' g φ e' (!top) := by
  rw [legCount, legCount, h, h']

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
