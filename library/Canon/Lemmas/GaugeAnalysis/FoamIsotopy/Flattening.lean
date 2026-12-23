/-
An isotopy of foams can be made the identity to infinite order at the ends.
-/
import Canon.Lemmas.GaugeAnalysis.FoamIsotopy.Clock
import Canon.Lemmas.GaugeAnalysis.FoamIsotopy.SlabFamily

/-!
# Flat isotopies

A family of diffeomorphisms of the slab that fix its boundary becomes, when the time is measured
by the flat clock, a family that agrees with the identity to infinite order at both ends, so that
its extension by the identity is smooth on all of space-time.  The clock does not change a foam,
so isotopic foams are moved one to the other by such a family.

## Main results

* `GaugeAnalysis.FoamIsotopy.contDiff_flatten`: the flattened family is smooth on all of space-time.
* `GaugeAnalysis.FoamIsotopy.exists_flat_of_isSlabFamily`,
  `GaugeAnalysis.FoamIsotopy.exists_flat_of_isIsotopic`: isotopic foams differ by an isotopy of
  space-time supported in the slab.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace GaugeAnalysis.FoamIsotopy

open InstantonWeb

/-- An event with its time replaced by the time that the clock shows. -/
def atClock (ε : ℝ) (p : ℝ × SpaceTime) : ℝ × SpaceTime :=
  (p.1, (clock ε p.2.1, p.2.2))

/-- A family conjugated by the clock, and continued by the identity in time outside the slab. -/
def flatten (ε : ℝ) (h : ℝ × SpaceTime → SpaceTime) (p : ℝ × SpaceTime) : SpaceTime :=
  (if p.2.1 ∈ Icc (0 : ℝ) 1 then clockInv ε (h (atClock ε p)).1 else p.2.1,
    (h (atClock ε p)).2)

variable {ε : ℝ} {h k : ℝ × SpaceTime → SpaceTime}

/-- The events at clock time lie in the slab. -/
theorem atClock_mem (hε : 0 < ε) (hε' : ε < 1 / 2) (p : ℝ × SpaceTime) :
    atClock ε p ∈ (univ : Set ℝ) ×ˢ Foam.slab :=
  ⟨mem_univ _, clock_mem_Icc hε hε' _, mem_univ _⟩

/-- Reading at clock time is smooth. -/
theorem contDiff_atClock (ε : ℝ) : ContDiff ℝ ∞ (atClock ε) :=
  contDiff_fst.prodMk (((contDiff_clock ε).comp (contDiff_fst.comp contDiff_snd)).prodMk
    (contDiff_snd.comp contDiff_snd))

/-- The flattened family fixes the events outside the open slab. -/
theorem flatten_of_not_mem (hε : 0 < ε) (hε' : ε < 1 / 2) (H : IsSlabFamily h k) (s : ℝ)
    {q : SpaceTime} (hq : q.1 ∉ Ioo (0 : ℝ) 1) : flatten ε h (s, q) = q := by
  have hc : clock ε q.1 = 0 ∧ q.1 ≤ 0 ∨ clock ε q.1 = 1 ∧ 1 ≤ q.1 := by
    rcases le_or_gt q.1 0 with h0 | h0
    · exact Or.inl ⟨clock_of_nonpos hε hε' h0, h0⟩
    · have h1 : 1 ≤ q.1 := le_of_not_gt fun h1 => hq ⟨h0, h1⟩
      exact Or.inr ⟨clock_of_one_le hε hε' h1, h1⟩
  have hfix : h (atClock ε (s, q)) = (clock ε q.1, q.2) :=
    H.fixed s _ (atClock_mem hε hε' (s, q)).2 (hc.imp And.left And.left)
  refine Prod.ext ?_ (by simp only [flatten]; rw [hfix])
  simp only [flatten, hfix]
  split_ifs with hI
  · exact clockInv_clock hε hε' hI
  · rfl

/-- The flattened family of the inverses undoes the flattened family. -/
theorem flatten_flatten (hε : 0 < ε) (hε' : ε < 1 / 2) (H : IsSlabFamily h k) (s : ℝ)
    (q : SpaceTime) : flatten ε k (s, flatten ε h (s, q)) = q := by
  by_cases hq : q.1 ∈ Icc (0 : ℝ) 1
  · have hm := H.mapsTo_left s _ (atClock_mem hε hε' (s, q)).2
    have hh : h (atClock ε (s, q)) = h (s, (clock ε q.1, q.2)) := rfl
    obtain ⟨h1, h2⟩ := clock_clockInv hε hε' (hh ▸ hm.1)
    have e : atClock ε (s, flatten ε h (s, q)) = (s, h (s, (clock ε q.1, q.2))) := by
      simp only [flatten, atClock, if_pos hq]
      rw [h2]
    have e' : (flatten ε h (s, q)).1 ∈ Icc (0 : ℝ) 1 := by
      simp only [flatten, if_pos hq]
      exact h1
    conv_lhs => rw [flatten]
    simp only [e, if_pos e']
    rw [H.left_inv s (clock ε q.1, q.2) (atClock_mem hε hε' (s, q)).2]
    exact Prod.ext (clockInv_clock hε hε' hq) rfl
  · have hq' : q.1 ∉ Ioo (0 : ℝ) 1 := fun h => hq (Ioo_subset_Icc_self h)
    rw [flatten_of_not_mem hε hε' H s hq', flatten_of_not_mem hε hε' H.symm s hq']

/-- Flattening commutes with the mirror image in time. -/
theorem flatten_mirrorFamily (hε : 0 < ε) (hε' : ε < 1 / 2) (H : IsSlabFamily h k)
    (p : ℝ × SpaceTime) : flatten ε (mirrorFamily h) p = mirrorFamily (flatten ε h) p := by
  obtain ⟨s, t, x⟩ := p
  have e : atClock ε (s, mirrorTime (t, x)) = (s, (1 - clock ε t, x)) := by
    simp [atClock, mirrorTime, clock_one_sub]
  have hm : h (s, (1 - clock ε t, x)) ∈ Foam.slab :=
    H.mapsTo_left s _ (mirrorTime_mem (atClock_mem hε hε' (s, (t, x))).2)
  have hl : mirrorFamily h (atClock ε (s, (t, x))) = mirrorTime (h (s, (1 - clock ε t, x))) := rfl
  have hiff : 1 - t ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1 :=
    ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  conv_rhs => rw [mirrorFamily, flatten]
  rw [flatten, hl]
  simp only [e]
  simp only [mirrorTime]
  refine Prod.ext ?_ rfl
  change (if t ∈ Icc (0 : ℝ) 1 then clockInv ε (1 - (h (s, (1 - clock ε t, x))).1) else t) =
    1 - (if 1 - t ∈ Icc (0 : ℝ) 1 then clockInv ε (h (s, (1 - clock ε t, x))).1 else 1 - t)
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · rw [if_pos ht, if_pos (hiff.2 ht)]
    exact clockInv_one_sub hε hε' hm.1
  · rw [if_neg ht, if_neg (mt hiff.1 ht)]
    ring

/-- The flattened family is smooth near the non-positive times. -/
theorem contDiffAt_flatten_left (hε : 0 < ε) (hε' : ε < 1 / 2) (H : IsSlabFamily h k)
    {p : ℝ × SpaceTime} (hp : p.2.1 ≤ 0) :
    ContDiffAt ℝ ∞ (fun z => (flatten ε h z).1) p := by
  let A : ℝ × SpaceTime → ℝ := fun z => Real.log (slope h (atClock ε z))
  have hA : ContDiff ℝ ∞ A :=
    (H.contDiffOn_slope.comp_contDiff (contDiff_atClock ε) (atClock_mem hε hε')).log
      fun z => (H.slope_pos (atClock_mem hε hε' z)).ne'
  let w : ℝ × SpaceTime → ℝ := fun z => 1 - expNegInvGlue z.2.1 * A z
  let den : ℝ × SpaceTime → ℝ := fun z => 1 + z.2.1 * Real.log (w z)
  have hw : ContDiff ℝ ∞ w :=
    contDiff_const.sub ((expNegInvGlue.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul hA)
  have hwp : w p = 1 := by simp [w, expNegInvGlue.zero_of_nonpos hp]
  have htime : ContDiffAt ℝ ∞ (fun z : ℝ × SpaceTime => z.2.1) p :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have hden : ContDiffAt ℝ ∞ den p :=
    contDiffAt_const.add (htime.mul (hw.contDiffAt.log (by rw [hwp]; exact one_ne_zero)))
  have hdenp : den p = 1 := by simp [den, hwp]
  have hform : ContDiffAt ℝ ∞ (fun z => z.2.1 / den z) p :=
    htime.div hden (by rw [hdenp]; exact one_ne_zero)
  refine hform.congr_of_eventuallyEq ?_
  have e1 : ∀ᶠ z in 𝓝 p, z.2.1 < ε / 2 :=
    htime.continuousAt.eventually (eventually_lt_nhds (by linarith))
  have e2 : ∀ᶠ z in 𝓝 p, 0 < w z :=
    hw.continuous.continuousAt.eventually (eventually_gt_nhds (by linarith))
  have e3 : ∀ᶠ z in 𝓝 p, 0 < den z :=
    hden.continuousAt.eventually (eventually_gt_nhds (by linarith))
  have e4 : ∀ᶠ z in 𝓝 p, z.2.1 / den z < ε / 2 :=
    hform.continuousAt.eventually (eventually_lt_nhds (by simp only [hdenp, div_one]; linarith))
  filter_upwards [e1, e2, e3, e4] with z hz1 hz2 hz3 hz4
  rcases le_or_gt z.2.1 0 with hz | hz
  · have hw1 : w z = 1 := by simp [w, expNegInvGlue.zero_of_nonpos hz]
    rw [show den z = 1 by simp [den, hw1], div_one]
    exact congrArg Prod.fst
      (flatten_of_not_mem hε hε' H z.1 (q := z.2) fun hI => absurd hI.1 (not_lt.2 hz))
  · have hI : z.2.1 ∈ Icc (0 : ℝ) 1 := ⟨hz.le, by linarith⟩
    simp only [flatten, if_pos hI]
    rw [H.time_eq_mul_slope (atClock_mem hε hε' z)]
    have hpos := H.slope_pos (atClock_mem hε hε' z)
    have e : clock ε (z.2.1 / den z) = clock ε z.2.1 * slope h (atClock ε z) := by
      rw [clock_of_le hε hε' hz4.le, clock_of_le hε hε' hz1.le, doubleExp_div hz hz2 hz3,
        Real.exp_log hpos]
    change clockInv ε (clock ε z.2.1 * slope h (atClock ε z)) = z.2.1 / den z
    rw [← e]
    exact clockInv_clock hε hε' ⟨(div_pos hz hz3).le, by linarith⟩

/-- **The flattened family is smooth on all of space-time.** -/
theorem contDiff_flatten (hε : 0 < ε) (hε' : ε < 1 / 2) (H : IsSlabFamily h k) :
    ContDiff ℝ ∞ (flatten ε h) := by
  have hX : ContDiff ℝ ∞ (fun p => h (atClock ε p)) :=
    H.smooth_left.comp_contDiff (contDiff_atClock ε) (atClock_mem hε hε')
  refine ContDiff.prodMk (contDiff_iff_contDiffAt.2 fun p => ?_) hX.snd
  rcases le_or_gt p.2.1 0 with h0 | h0
  · exact contDiffAt_flatten_left hε hε' H h0
  rcases le_or_gt 1 p.2.1 with h1 | h1
  · have hm := contDiffAt_flatten_left hε hε' H.mirror
      (p := (p.1, mirrorTime p.2)) (by simp only [mirrorTime]; linarith)
    have e : (fun z => (flatten ε h z).1) =
        fun z => 1 - (flatten ε (mirrorFamily h) (z.1, mirrorTime z.2)).1 := by
      funext z
      rw [flatten_mirrorFamily hε hε' H]
      simp [mirrorFamily, mirrorTime]
    change ContDiffAt ℝ ∞ (fun z => (flatten ε h z).1) p
    rw [e]
    exact contDiffAt_const.sub (hm.comp (f := fun z : ℝ × SpaceTime => (z.1, mirrorTime z.2)) p
      (contDiff_fst.prodMk (contDiff_mirrorTime.comp contDiff_snd)).contDiffAt)
  · have hin : (h (atClock ε p)).1 ∈ Ioo (0 : ℝ) 1 := by
      have hc : clock ε p.2.1 ∈ Ioo (0 : ℝ) 1 := by
        have hm := strictMonoOn_clock hε hε'
        exact ⟨clock_of_nonpos hε hε' le_rfl ▸ hm (left_mem_Icc.2 zero_le_one) ⟨h0.le, h1.le⟩ h0,
          clock_of_one_le hε hε' le_rfl ▸ hm ⟨h0.le, h1.le⟩ (right_mem_Icc.2 zero_le_one) h1⟩
      have hm : h (atClock ε p) ∈ Foam.slab := H.mapsTo_left _ _ (atClock_mem hε hε' p).2
      refine ⟨H.time_pos (atClock_mem hε hε' p).2 hc.1, hm.1.2.lt_of_ne fun e => hc.2.ne ?_⟩
      have hk := H.symm.fixed p.1 _ hm (Or.inr e)
      rw [show k (p.1, h (atClock ε p)) = (atClock ε p).2 from
        H.left_inv _ _ (atClock_mem hε hε' p).2] at hk
      exact (congrArg Prod.fst hk).trans e
    refine ((contDiffAt_clockInv hε hε' hin).comp p hX.contDiffAt.fst).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds
      (Icc_mem_nhds h0 h1)] with z hz
    simp only [Function.comp_apply]
    rw [if_pos (show z.2.1 ∈ Icc (0 : ℝ) 1 from hz)]

/-- **A family which carries a foam onto another is made flat**: there is a smooth family of
diffeomorphisms of space-time, each the identity outside the open slab, that starts at the identity
and at time one carries the first foam onto the second.  It moves finitely many given events inside
the slab as the first family does. -/
theorem exists_flat_of_isSlabFamily {K₀ K₁ : Web} {F F' : Foam K₀ K₁} (H : IsSlabFamily h k)
    (h0 : ∀ q ∈ Foam.slab, h (0, q) = q) (himg : (fun q => h (1, q)) '' F.carrier = F'.carrier)
    {Z : Set SpaceTime} (hZ : Z.Finite)
    (hZi : ∀ q ∈ Z, q.1 ∈ Ioo (0 : ℝ) 1 ∧ (h (1, q)).1 ∈ Ioo (0 : ℝ) 1) :
    ∃ f g : ℝ × SpaceTime → SpaceTime, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
      (∀ s q, g (s, f (s, q)) = q ∧ f (s, g (s, q)) = q) ∧
      (∀ s q, q.1 ∉ Ioo (0 : ℝ) 1 → f (s, q) = q) ∧ (∀ q, f (0, q) = q) ∧
      (∀ q, f (1, q) ∈ F'.carrier ↔ q ∈ F.carrier) ∧ ∀ q ∈ Z, f (1, q) = h (1, q) := by
  obtain ⟨a, ha, hca⟩ := F.exists_collar
  obtain ⟨b, hb, hcb⟩ := F'.exists_collar
  have hsmall {c : ℝ} (hc : 0 < c) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < c :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hc)
  have hmem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), t ∈ Icc ε (1 - ε) := by
    filter_upwards [hsmall ht.1, hsmall (sub_pos.2 ht.2)] with ε h1 h2
    exact ⟨h1.le, by linarith⟩
  obtain ⟨ε, hε, hεa, hεb, hε', hεZ⟩ := (eventually_mem_nhdsWithin.and ((hsmall ha).and
    ((hsmall hb).and ((hsmall one_half_pos).and ((eventually_all_finite hZ).2 fun q hq =>
      (hmem (hZi q hq).1).and (hmem (hZi q hq).2)))))).exists
  have hclockF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (clock ε t, x) ∈ F.carrier ↔ (t, x) ∈ F.carrier :=
    fun t ht x => mem_clock_iff F hε hε' (fun t x h h' => (hca t x).1 h (by linarith))
      (fun t x h h' => (hca t x).2 (by linarith) h') ht x
  have hclockF' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (clock ε t, x) ∈ F'.carrier ↔ (t, x) ∈ F'.carrier :=
    fun t ht x => mem_clock_iff F' hε hε' (fun t x h h' => (hcb t x).1 h (by linarith))
      (fun t x h h' => (hcb t x).2 (by linarith) h') ht x
  refine ⟨flatten ε h, flatten ε k, contDiff_flatten hε hε' H, contDiff_flatten hε hε' H.symm,
    fun s q => ⟨flatten_flatten hε hε' H s q, flatten_flatten hε hε' H.symm s q⟩,
    fun s q hq => flatten_of_not_mem hε hε' H s hq, fun q => ?_, fun q => ?_, fun q hq => ?_⟩
  · by_cases hq : q.1 ∈ Icc (0 : ℝ) 1
    · have e : h (atClock ε (0, q)) = (clock ε q.1, q.2) := h0 _ (atClock_mem hε hε' (0, q)).2
      simp only [flatten, if_pos hq]
      rw [e]
      exact Prod.ext (clockInv_clock hε hε' hq) rfl
    · exact flatten_of_not_mem hε hε' H 0 fun h => hq (Ioo_subset_Icc_self h)
  · by_cases hq : q.1 ∈ Icc (0 : ℝ) 1
    · have hmem : (clock ε q.1, q.2) ∈ Foam.slab := (atClock_mem hε hε' (1, q)).2
      obtain ⟨h1, h2⟩ := clock_clockInv hε hε' (H.mapsTo_left 1 _ hmem).1
      simp only [flatten, if_pos hq, atClock]
      rw [← hclockF' _ h1, h2, ← himg]
      refine Iff.trans ?_ (hclockF q.1 hq q.2)
      refine ⟨?_, fun hq => ⟨_, hq, rfl⟩⟩
      rintro ⟨z, hz, hze⟩
      have := congrArg (fun y => k (1, y)) (show h (1, z) = h (1, (clock ε q.1, q.2)) from hze)
      rw [H.left_inv 1 z (F.subset_slab hz), H.left_inv 1 _ hmem] at this
      rwa [← this]
    · rw [flatten_of_not_mem hε hε' H 1 fun h => hq (Ioo_subset_Icc_self h)]
      exact iff_of_false (fun h => hq (F'.subset_slab h).1) fun h => hq (F.subset_slab h).1
  · have h1 : atClock ε (1, q) = (1, q) := by
      simp only [atClock, clock_of_mem hε (hεZ q hq).1]
    have h2 : clockInv ε (h (1, q)).1 = (h (1, q)).1 := by
      conv_lhs => rw [← clock_of_mem hε (hεZ q hq).2]
      exact clockInv_clock hε hε' (Ioo_subset_Icc_self (hZi q hq).2)
    rw [flatten, h1, if_pos (Ioo_subset_Icc_self (hZi q hq).1), h2]

/-- An isotopy of foams is a family of diffeomorphisms of the slab. -/
theorem isSlabFamily_of_isotopy (hh : ContDiffOn ℝ ∞ h (univ ×ˢ Foam.slab))
    (hk : ContDiffOn ℝ ∞ k (univ ×ˢ Foam.slab))
    (hs : ∀ s, MapsTo (fun q => h (s, q)) Foam.slab Foam.slab ∧
      MapsTo (fun q => k (s, q)) Foam.slab Foam.slab ∧
      ∀ q ∈ Foam.slab, k (s, h (s, q)) = q ∧ h (s, k (s, q)) = q ∧
        (q.1 = 0 ∨ q.1 = 1 → h (s, q) = q)) : IsSlabFamily h k :=
  ⟨hh, hk, fun s _ hq => (hs s).1 hq, fun s _ hq => (hs s).2.1 hq,
    fun s q hq => ((hs s).2.2 q hq).1, fun s q hq => ((hs s).2.2 q hq).2.1,
    fun s q hq => ((hs s).2.2 q hq).2.2⟩

/-- **Isotopic foams differ by an isotopy of space-time supported in the slab.**  It is a smooth
family of diffeomorphisms of space-time, each the identity outside the open slab, that starts at
the identity and at time one carries the first foam onto the second. -/
theorem exists_flat_of_isIsotopic {K₀ K₁ : Web} {F F' : Foam K₀ K₁} (hF : F.IsIsotopic F') :
    ∃ h k : ℝ × SpaceTime → SpaceTime, ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ k ∧
      (∀ s q, k (s, h (s, q)) = q ∧ h (s, k (s, q)) = q) ∧
      (∀ s q, q.1 ∉ Ioo (0 : ℝ) 1 → h (s, q) = q) ∧ (∀ q, h (0, q) = q) ∧
      ∀ q, h (1, q) ∈ F'.carrier ↔ q ∈ F.carrier := by
  obtain ⟨h, k, hh, hk, hs, h0, himg⟩ := hF
  obtain ⟨f, g, h1, h2, h3, h4, h5, h6, -⟩ := exists_flat_of_isSlabFamily
    (isSlabFamily_of_isotopy hh hk hs) h0 himg finite_empty fun _ hq => hq.elim
  exact ⟨f, g, h1, h2, h3, h4, h5, h6⟩

end GaugeAnalysis.FoamIsotopy

end
