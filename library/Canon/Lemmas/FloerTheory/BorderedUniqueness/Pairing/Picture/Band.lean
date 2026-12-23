/-
Plane sets between two graphs.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Connected.Basic

/-!
# Plane sets between two graphs

A plane set between two continuous graphs over an open interval is an open disc.  An open plane
set whose horizontal slices are intervals and whose heights form an interval is preconnected.

## Main statements

* `FloerTheory.BorderedUniqueness.nonempty_homeomorph_ball_of_between`: a band is a disc.
* `FloerTheory.BorderedUniqueness.isPreconnected_of_slices`: connectedness from slices.
-/

open Set Metric

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- An open interval is the line. -/
theorem nonempty_real_homeomorph_Ioo {a b : ℝ} (hab : a < b) : Nonempty (ℝ ≃ₜ Ioo a b) := by
  have hr : (0 : ℝ) < (b - a) / 2 := by linarith
  have h := OpenPartialHomeomorph.univBall_target (E := ℝ) ((a + b) / 2) hr
  rw [← Real.Ioo_eq_ball] at h
  exact ⟨((Homeomorph.Set.univ ℝ).symm.trans
    (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source _ _).symm)).trans
      ((OpenPartialHomeomorph.univBall ((a + b) / 2) ((b - a) / 2)).toHomeomorphSourceTarget.trans
        (Homeomorph.setCongr h))⟩

/-- **A band between two graphs is a disc.** -/
theorem nonempty_homeomorph_ball_of_between {a b : ℝ} (hab : a < b) {lo hi : ℝ → ℝ}
    (hlo : Continuous lo) (hhi : Continuous hi) (h : ∀ y ∈ Ioo a b, lo y < hi y)
    {S : Set (ℝ × ℝ)}
    (hS : ∀ p, p ∈ S ↔ p.2 ∈ Ioo a b ∧ p.1 ∈ Ioo (lo p.2) (hi p.2)) :
    Nonempty (S ≃ₜ ball (0 : ℂ) 1) := by
  have hw : ∀ p ∈ S, 0 < hi p.2 - lo p.2 := fun p hp => sub_pos.2 (h _ ((hS p).1 hp).1)
  let e : S ≃ₜ Ioo (0 : ℝ) 1 × Ioo a b :=
    { toFun := fun p => (⟨(p.1.1 - lo p.1.2) / (hi p.1.2 - lo p.1.2), by
          obtain ⟨-, h1, h2⟩ := (hS p.1).1 p.2
          rw [mem_Ioo, div_pos_iff_of_pos_right (hw _ p.2), div_lt_one (hw _ p.2)]
          constructor <;> linarith⟩, ⟨p.1.2, ((hS p.1).1 p.2).1⟩)
      invFun := fun q => ⟨(lo q.2 + q.1 * (hi q.2 - lo q.2), (q.2 : ℝ)), by
          have hpos := sub_pos.2 (h _ q.2.2)
          refine (hS _).2 ⟨q.2.2, ?_, ?_⟩ <;> nlinarith [q.1.2.1, q.1.2.2]⟩
      left_inv := fun p => by
        refine Subtype.ext (Prod.ext ?_ rfl)
        simp only
        rw [div_mul_cancel₀ _ (hw _ p.2).ne']
        ring
      right_inv := fun q => by
        refine Prod.ext (Subtype.ext ?_) rfl
        simp only
        rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_pos.2 (h _ q.2.2)).ne']
      continuous_toFun := by
        refine Continuous.prodMk (Continuous.subtype_mk ?_ _)
          (Continuous.subtype_mk (by fun_prop) _)
        exact Continuous.div (by fun_prop) (by fun_prop) fun p => (hw _ p.2).ne'
      continuous_invFun := by fun_prop }
  obtain ⟨f⟩ := nonempty_real_homeomorph_Ioo (zero_lt_one' ℝ)
  obtain ⟨g⟩ := nonempty_real_homeomorph_Ioo hab
  exact ⟨e.trans (((f.symm.prodCongr g.symm).trans Complex.equivRealProdCLM.toHomeomorph.symm).trans
    Homeomorph.unitBall)⟩

/-- **An open set of intervals over an interval is connected.** -/
theorem isPreconnected_of_slices {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hsnd : IsPreconnected (Prod.snd '' U)) (hfibre : ∀ y, {t | (t, y) ∈ U}.OrdConnected) :
    IsPreconnected U := by
  intro u v hu hv huv hUu hUv
  by_contra hne
  obtain ⟨y, -, ⟨p, hp, rfl⟩, q, hq, hpq⟩ := hsnd (Prod.snd '' (U ∩ u)) (Prod.snd '' (U ∩ v))
    (isOpenMap_snd _ (hU.inter hu)) (isOpenMap_snd _ (hU.inter hv))
    (by
      rintro y ⟨p, hp, rfl⟩
      exact (huv hp).imp (fun h => ⟨p, ⟨hp, h⟩, rfl⟩) fun h => ⟨p, ⟨hp, h⟩, rfl⟩)
    (by obtain ⟨p, hp⟩ := hUu; exact ⟨p.2, ⟨p, hp.1, rfl⟩, p, hp, rfl⟩)
    (by obtain ⟨p, hp⟩ := hUv; exact ⟨p.2, ⟨p, hp.1, rfl⟩, p, hp, rfl⟩)
  have hc : Continuous fun t : ℝ => (t, p.2) := by fun_prop
  obtain ⟨t, ht, htu, htv⟩ := (hfibre p.2).isPreconnected _ _ (hu.preimage hc) (hv.preimage hc)
    (fun t ht => huv ht) ⟨p.1, hp.1, hp.2⟩
    ⟨q.1, by rw [Set.mem_ofPred_eq, ← hpq]; exact hq.1,
      by rw [Set.mem_preimage, ← hpq]; exact hq.2⟩
  exact hne ⟨(t, p.2), ht, htu, htv⟩

end FloerTheory.BorderedUniqueness
