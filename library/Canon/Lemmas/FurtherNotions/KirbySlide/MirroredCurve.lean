/-
Closed plane curves made of an arc and its mirror image.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Stack.PeriodicGlue
import Canon.Lemmas.FurtherNotions.KirbySlide.Upright

/-!
# Curves that are symmetric about the real axis

An arc of the plane whose ends lie on the real axis is closed up by its mirror image.  If the real
part increases along the arc, then the curve is embedded, and a family of such arcs gives an isotopy
of closed curves.

## Main definitions and results

* `FurtherNotions.KirbySlide.mirrored F`: the closed curves made of the arcs of a family.
* `FurtherNotions.KirbySlide.IsHalfLoop.isIsotopicIn_mirrored`: their isotopy.
-/

open Set Function TopologicalSpace Filter FiniteTypeFoundations
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbySlide

/-- The closed curves, of period `1`, that run along the arcs of the family `F` and back along their
mirror images. -/
def mirrored (F : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ :=
  periodicGlue F fun p => (starRingEnd ℂ) (F (1 - p.1, p.2))

/-- The arcs of the family `F` are closed up smoothly by their mirror images. -/
structure IsHalfLoop (F : ℝ × ℝ → ℂ) (δ : ℝ) : Prop where
  pos : 0 < δ
  le_half : δ ≤ 1 / 2
  apply_neg : ∀ t u, |t| < δ → F (-t, u) = (starRingEnd ℂ) (F (t, u))
  apply_one_add : ∀ t u, |t| < δ → F (1 + t, u) = (starRingEnd ℂ) (F (1 - t, u))
  contDiffAt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, ContDiffAt ℝ ∞ F (t, u)

namespace IsHalfLoop

variable {F : ℝ × ℝ → ℂ} {δ : ℝ}

/-- The arcs are continued smoothly by their mirror images, run through backwards. -/
theorem continues (hF : IsHalfLoop F δ) :
    Continues F (fun p => (starRingEnd ℂ) (F (1 - p.1, p.2))) δ :=
  ⟨hF.pos, hF.le_half, fun t u ht => ⟨hF.apply_one_add t u ht, by
    show (starRingEnd ℂ) (F (1 - (1 + t), u)) = F (t, u)
    rw [sub_add_cancel_left, hF.apply_neg t u ht, Complex.conj_conj]⟩⟩

/-- On the first half of each period the closed curve runs along the arc. -/
theorem mirrored_left (hF : IsHalfLoop F δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (n : ℤ) (u : ℝ) :
    mirrored F (t / 2 + n, u) = F (t, u) := by
  have h := (hF.continues.eventuallyEq_left ht n u).self_of_nhds
  rw [mirrored, h]
  simp only [add_sub_cancel_right]
  ring_nf

/-- On the second half of each period the closed curve runs back along the mirror image of the arc.
-/
theorem mirrored_right (hF : IsHalfLoop F δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (n : ℤ) (u : ℝ) :
    mirrored F ((t + 1) / 2 + n, u) = (starRingEnd ℂ) (F (1 - t, u)) := by
  have h := (hF.continues.eventuallyEq_right ht n u).self_of_nhds
  rw [mirrored, h]
  simp only [add_sub_cancel_right]
  ring_nf

/-- The closed curves form a smooth family. -/
theorem contDiff_mirrored (hF : IsHalfLoop F δ) : ContDiff ℝ ∞ (mirrored F) := by
  refine contDiff_iff_contDiffAt.2 fun ⟨s, u⟩ => ?_
  rcases exists_half s with ⟨n, t, ht, rfl⟩ | ⟨n, t, ht, rfl⟩
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (hF.continues.eventuallyEq_left ht n u)
    refine ContDiffAt.comp (g := F) (f := fun p : ℝ × ℝ => (2 * (p.1 - n), p.2)) _ ?_ (by fun_prop)
    have e : 2 * (t / 2 + (n : ℝ) - n) = t := by ring
    simp only [e]
    exact hF.contDiffAt t ht u
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (hF.continues.eventuallyEq_right ht n u)
    refine Complex.conjCLE.contDiff.contDiffAt.comp _ (ContDiffAt.comp (g := F)
      (f := fun p : ℝ × ℝ => (1 - (2 * (p.1 - n) - 1), p.2)) _ ?_ (by fun_prop))
    have e : 1 - (2 * ((t + 1) / 2 + (n : ℝ) - n) - 1) = 1 - t := by ring
    simp only [e]
    exact hF.contDiffAt (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ u

/-- The closed curve consists of the arc and its mirror image. -/
theorem range_mirrored (hF : IsHalfLoop F δ) (u : ℝ) : (range fun s => mirrored F (s, u)) =
    (fun t => F (t, u)) '' Icc 0 1 ∪ (fun t => (starRingEnd ℂ) (F (t, u))) '' Icc 0 1 := by
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    rcases exists_half s with ⟨n, t, ht, rfl⟩ | ⟨n, t, ht, rfl⟩
    · exact .inl ⟨t, ht, (hF.mirrored_left ht n u).symm⟩
    · exact .inr ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, (hF.mirrored_right ht n u).symm⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨_, hF.mirrored_left ht 0 u⟩
    · refine ⟨_, (hF.mirrored_right (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        0 u).trans ?_⟩
      rw [sub_sub_cancel]

/-- If the real part increases along the arc, which meets the real axis only at its ends, then the
closed curve runs through each of its points once in a period. -/
theorem mirrored_inj (hF : IsHalfLoop F δ) {u : ℝ}
    (hre : StrictMonoOn (fun t => (F (t, u)).re) (Icc 0 1))
    (him : ∀ t ∈ Ioo (0 : ℝ) 1, (F (t, u)).im ≠ 0) {s s' : ℝ}
    (h : mirrored F (s, u) = mirrored F (s', u)) : ∃ k : ℤ, s' = s + k := by
  have key : ∀ {t t' : ℝ}, t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      F (t, u) = (starRingEnd ℂ) (F (1 - t', u)) → t = 1 - t' ∧ (t = 0 ∨ t = 1) := by
    intro t t' ht ht' e
    have h1 : t = 1 - t' := hre.injOn ht ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
      ((congrArg Complex.re e).trans (Complex.conj_re _))
    refine ⟨h1, ?_⟩
    by_contra h2
    rw [not_or] at h2
    have h3 := him t ⟨lt_of_le_of_ne ht.1 (Ne.symm h2.1), lt_of_le_of_ne ht.2 h2.2⟩
    rw [← h1] at e
    have h4 := (congrArg Complex.im e).trans (Complex.conj_im _)
    exact h3 (by linarith)
  rcases exists_half s with ⟨n, t, ht, rfl⟩ | ⟨n, t, ht, rfl⟩ <;>
    rcases exists_half s' with ⟨n', t', ht', rfl⟩ | ⟨n', t', ht', rfl⟩
  · rw [hF.mirrored_left ht, hF.mirrored_left ht'] at h
    have h1 : t = t' := hre.injOn ht ht' (congrArg Complex.re h)
    exact ⟨n' - n, by push_cast; linarith⟩
  · rw [hF.mirrored_left ht, hF.mirrored_right ht'] at h
    obtain ⟨h1, h2 | h2⟩ := key ht ht' h
    · exact ⟨n' - n + 1, by push_cast; linarith⟩
    · exact ⟨n' - n, by push_cast; linarith⟩
  · rw [hF.mirrored_right ht, hF.mirrored_left ht'] at h
    obtain ⟨h1, h2 | h2⟩ := key ht' ht h.symm
    · exact ⟨n' - n - 1, by push_cast; linarith⟩
    · exact ⟨n' - n, by push_cast; linarith⟩
  · rw [hF.mirrored_right ht, hF.mirrored_right ht'] at h
    have h1 := hre.injOn ⟨by linarith [ht.2], by linarith [ht.1]⟩
      ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
      (congrArg Complex.re ((starRingEnd ℂ).injective h))
    exact ⟨n' - n, by push_cast; linarith⟩

/-- If the arc has nonzero speed, then the closed curve has nonzero speed. -/
theorem deriv_mirrored_ne_zero (hF : IsHalfLoop F δ) {u : ℝ}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun t => F (t, u)) t ≠ 0) (s : ℝ) :
    deriv (fun s => mirrored F (s, u)) s ≠ 0 := by
  have hline : Continuous fun s : ℝ => (s, u) := by fun_prop
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => F (t, u)) (deriv (fun t => F (t, u)) t) t := fun t ht => by
    have h : DifferentiableAt ℝ (fun t => F (t, u)) t :=
      ((hF.contDiffAt t ht u).differentiableAt (by simp)).comp t
        (by fun_prop : DifferentiableAt ℝ (fun t : ℝ => (t, u)) t)
    exact h.hasDerivAt
  rcases exists_half s with ⟨n, t, ht, rfl⟩ | ⟨n, t, ht, rfl⟩
  · have h1 := (hF.continues.eventuallyEq_left ht n u).comp_tendsto (hline.tendsto _)
    have h2 : HasDerivAt (fun s : ℝ => 2 * (s - n)) 2 (t / 2 + n) := by
      simpa using ((hasDerivAt_id' (t / 2 + (n : ℝ))).sub_const (n : ℝ)).const_mul 2
    have h3 := HasDerivAt.scomp_of_eq (t / 2 + (n : ℝ)) (hdiff t ht) h2 (by ring)
    rw [show deriv (fun s => mirrored F (s, u)) (t / 2 + n) = _ from h1.deriv_eq.trans h3.deriv]
    exact smul_ne_zero two_ne_zero (hd t ht)
  · have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 := (hF.continues.eventuallyEq_right ht n u).comp_tendsto (hline.tendsto _)
    have h2 : HasDerivAt (fun s : ℝ => 1 - (2 * (s - n) - 1)) (-2) ((t + 1) / 2 + n) := by
      simpa using ((((hasDerivAt_id' ((t + 1) / 2 + (n : ℝ))).sub_const (n : ℝ)).const_mul
        2).sub_const 1).const_sub 1
    have h3 := HasDerivAt.scomp_of_eq ((t + 1) / 2 + (n : ℝ)) (hdiff _ ht') h2 (by ring)
    have h4 := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt _ h3
    rw [show deriv (fun s => mirrored F (s, u)) ((t + 1) / 2 + n) = _ from
      h1.deriv_eq.trans h4.deriv]
    exact (map_ne_zero_iff _ Complex.conjCLE.injective).2 (smul_ne_zero (by norm_num) (hd _ ht'))

variable {W : Opens ℂ} {w : ℝ}

/-- **An isotopy of curves that are symmetric about the real axis.** -/
theorem isIsotopicIn_mirrored (hF : IsHalfLoop F δ) (hw : 0 < w) (hw1 : w < 1)
    (hre : ∀ u ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun t => (F (t, u)).re) (Icc 0 1))
    (him : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (F (t, u)).im ≠ 0)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun t => F (t, u)) t ≠ 0)
    (hW : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, F (t, u) ∈ W ∧ (starRingEnd ℂ) (F (t, u)) ∈ W) :
    IsIsotopicIn (thick W) ((range fun s => mirrored F (s, 0)) ×ˢ Icc (-w) w)
      ((range fun s => mirrored F (s, 1)) ×ˢ Icc (-w) w) := by
  refine isIsotopicIn_prod_Icc (c := fun u s => mirrored F (s, u)) hw hw1
    (hF.contDiff_mirrored.comp (contDiff_snd.prodMk contDiff_fst))
    (fun u s => periodicGlue_periodic _ _ s u)
    (fun u hu s => hF.deriv_mirrored_ne_zero (hd u hu) s)
    (fun u hu s s' h => hF.mirrored_inj (hre u hu) (him u hu) h) fun u hu s => ?_
  rcases exists_half s with ⟨n, t, ht, rfl⟩ | ⟨n, t, ht, rfl⟩
  · rw [hF.mirrored_left ht]
    exact (hW u hu t ht).1
  · rw [hF.mirrored_right ht]
    exact (hW u hu _ ⟨by linarith [ht.2], by linarith [ht.1]⟩).2

end IsHalfLoop

end FurtherNotions.KirbySlide

end
