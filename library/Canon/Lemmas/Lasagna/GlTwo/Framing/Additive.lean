/-
The framing numbers of the links of a lasagna diagram.
-/
import Canon.Lemmas.Lasagna.GlTwo.Framing.Capping
import Canon.Lemmas.Lasagna.GlTwo.Framing.DiagramCollars
import Mathlib.Data.Fintype.Option

/-!
# Framing numbers in a diagram

The surface of a lasagna diagram, capped in its collars, gives the additivity of the framing
number: that of the output link is the sum of those of the input links.

## Main results

* `Lasagna.GlTwo.exists_pole_off_links`: a pole off the links of all the ends.
* `Lasagna.GlTwo.framingNumber_eq_sum`: the additivity.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter Module

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- A pole off finitely many framed links. -/
theorem exists_pole_off_links {E : Type} [Finite E] {K : E → SphereLink}
    (P : ∀ e, FramedLoops (K e)) : ∃ c, ∀ e i t, (P e).link i t ≠ turnedPole c := by
  let v : Option (Σ e, Fin (P e).n) → ℝ → R4 := fun k =>
    k.elim (fun _ => EuclideanSpace.single 3 (-1 : ℝ)) fun q => (P q.1).curve q.2
  have hv : ∀ k, ContDiff ℝ 1 (v k) := by
    rintro (_ | q)
    · exact contDiff_const
    · exact ((P q.1).contDiff_curve q.2).of_le (by simp)
  obtain ⟨p, hp, -, hoff⟩ := GeneralPosition.exists_mem_sphere_notMem_range hv (by simp)
    (norm_eq_of_mem_sphere Knot.spherePole) one_pos
  obtain ⟨c, hc⟩ := exists_turnedPole_eq (b := ⟨p, mem_sphere_zero_iff_norm.2 hp⟩) fun h =>
    hoff none ⟨0, (eq_south_of_norm_eq_one hp h).symm⟩
  exact ⟨c, fun e i t h => hoff (some ⟨e, i⟩) ⟨t, congrArg Subtype.val (h.trans hc)⟩⟩

/-- **The framing number of the output link of a diagram is the sum of those of the inputs.** -/
theorem framingNumber_eq_sum {ι : Type} [Fintype ι] {L : ι → SphereLink} {T : SphereLink}
    (D : Lasagna.Diagram L T) : framingNumber T = ∑ i, framingNumber (L i) := by
  classical
  obtain ⟨S, _, _, _, _, _, oS, f, ν, hf, hinj, hd, hν, hproj, hne, hcar, hbd, hfr, hnor⟩ :=
    D.surface.exists_parametrization'
  let P : ∀ e : Option ι, FramedLoops (endLink L T e) := fun e =>
    (nonempty_framedLoops (endLink L T e)).some
  obtain ⟨c, hc⟩ := exists_pole_off_links P
  let φ := (Fintype.equivFin (Σ e : Option ι, Fin (P e).n)).symm
  have hlift : ∀ k t, ∃ s, f s = endLoop D (φ k) t := fun k t => by
    obtain ⟨s, -, hs⟩ := hbd ▸ endLoop_mem_boundary D (φ k) t
    exact ⟨s, hs⟩
  choose G hG using hlift
  choose η hη U hU using exists_width D c
  have hC := isCapped_ends D hf hinj hd hν hproj hne hcar hbd hfr hnor hG hc hη hU
  obtain ⟨a, ha, hnum⟩ := (hC.eventually_sum_linking_eq_zero.and (eventually_all.2 fun e =>
    (P e).eventually_sum_linkingIntegral_eq (hc e))).exists
  -- the pairs of one end give its framing number
  let F : (k l : Σ e : Option ι, Fin (P e).n) → ℝ := fun k l => if k.1 = l.1 then
    endSign k.1 * (Knot.linkingIntegral ((P k.1).seen c k.2)
      (fun t => (P l.1).seen c l.2 t + a • (P l.1).seenField c l.2 t) / (4 * Real.pi)) else 0
  have h0 : ∑ k, ∑ l, F k l = 0 := by
    rw [← φ.sum_comp]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => (φ.sum_comp _).symm) ?_
    exact ha
  have h1 : ∑ k, ∑ l, F k l = ∑ e, endSign e * (framingNumber (endLink L T e) : ℝ) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← hnum e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_sigma, Finset.sum_eq_single e, Finset.mul_sum]
    · exact Finset.sum_congr rfl fun j _ => if_pos rfl
    · exact fun e' _ he => Finset.sum_eq_zero fun j _ => if_neg (Ne.symm he)
    · simp
  rw [h1, Fintype.sum_option] at h0
  simp only [endSign, endLink, Option.elim, neg_mul, one_mul] at h0
  have h2 : (framingNumber T : ℝ) = ∑ i, (framingNumber (L i) : ℝ) := by linarith
  exact_mod_cast h2

end Lasagna.GlTwo

end
