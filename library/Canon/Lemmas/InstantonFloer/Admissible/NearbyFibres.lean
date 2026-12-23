/-
A closed curve of odd degree on a surface crosses a parallel copy of the surface transversely.
-/
import Canon.InstantonFloer.Admissible.SuturedHomology
import Canon.Lemmas.InstantonFloer.Admissible.TurnedFibres
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.DualCollar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Laws
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.FibreType
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.SeamCollar
import Canon.Lemmas.Surface.EulerType

/-!
# Parallel copies of a surface

A surface in a closed 3-manifold is the fibre over `1` of a map to the circle.  The fibres near it
are copies of the surface, and almost all of them are transverse to a given closed curve.  So a
closed curve that is odd on the surface crosses some copy of it transversely, an odd number of times,
even if it touches the surface itself.

## Main results

* `Supplements.isCollar_turn`: the collar of a nearby fibre.
* `Supplements.exists_isOddSurface`: the transverse copy, of the same genus.
-/

noncomputable section

open Set Complex
open scoped Manifold ContDiff

namespace Supplements

open InstantonFloer.Admissible FurtherProofs.InstantonKnot FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A collar of a fibre is one of the fibres next to it. -/
theorem isCollar_turn {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    {E : N → ℂ} {J : S × ℝ → N} {ρ α : ℝ} (hJ : IsCollar E J ρ) (hρ : ρ ≤ Real.pi)
    (hE : ∀ x, ‖E x‖ = 1) (hα : |α| < ρ) :
    IsCollar (fun x => Circle.exp (-α) * E x) (fun p => J (p.1, p.2 + α)) (ρ - |α|) := by
  have h1 : ∀ {t}, t ∈ Ioo (-(ρ - |α|)) (ρ - |α|) → t + α ∈ Ioo (-ρ) ρ := fun ht =>
    abs_lt.1 ((abs_add_le _ _).trans_lt (by linarith [abs_lt.2 ht]))
  have hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      fun p : S × ℝ => (p.1, p.2 + α) :=
    ((Diffeomorph.refl (𝓡 2) S ∞).prodCongr
      ⟨Equiv.addRight α, (contDiff_id.add contDiff_const).contMDiff,
        (contDiff_id.add contDiff_const).contMDiff⟩).isLocalDiffeomorph
  refine ⟨sub_pos.2 hα, hJ.contMDiff.comp hs.contMDiff, fun p hp p' hp' h => ?_, fun s t ht => ?_,
    fun s t ht => ?_, fun x hx => ?_⟩
  · have := hJ.injOn (show (p.1, p.2 + α) ∈ univ ×ˢ Ioo (-ρ) ρ from ⟨mem_univ _, h1 hp.2⟩)
      (show (p'.1, p'.2 + α) ∈ univ ×ˢ Ioo (-ρ) ρ from ⟨mem_univ _, h1 hp'.2⟩) h
    exact Prod.ext (Prod.ext_iff.1 this).1 (add_right_cancel (Prod.ext_iff.1 this).2)
  · exact (hs (s, t)).comp _ _ (hJ.isLocalDiffeomorphAt s (t + α) (h1 ht))
  · rw [hJ.apply_eq s _ (h1 ht), Circle.coe_exp, ← Complex.exp_add]
    push_cast
    ring_nf
  · have h2 := norm_mul_exp_arg_mul_I (Circle.exp (-α) * E x)
    set β := arg (Circle.exp (-α) * E x)
    rw [norm_mul, Circle.norm_coe, hE, one_mul, ofReal_one, one_mul, Circle.coe_exp] at h2
    have h3 : |β + α| < ρ := abs_lt.2 (h1 (abs_lt.1 hx))
    have h4 : arg (E x) = β + α := by
      rw [show E x = exp ((β + α : ℝ) * I) by
        rw [ofReal_add, add_mul, Complex.exp_add, h2, mul_right_comm, ← Complex.exp_add]
        simp, arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
      exact ⟨by linarith [(abs_lt.1 h3).1], by linarith [(abs_lt.1 h3).2]⟩
    simpa only [h4] using hJ.exists_eq x (h4.symm ▸ h3)

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {w : Set N} {R : FibreSurface (𝓡 3) N}

/-- **A transverse copy of a surface.**  If a closed curve is odd on a connected surface, then it
crosses a copy of it, of the same genus, transversely in an odd number of points. -/
theorem exists_isOddSurface (o : Manifold.Orientation (𝓡 3) N) (hR : IsConnected R.carrier)
    {z : Circle} (h : IsTransverseCurve (𝓡 3) (fun y => z * R.map y) w)
    (ho : Odd (w ∩ {y | z * R.map y = 1}).ncard) :
    ∃ (z : Circle) (g : ℕ), IsOddSurface w (fun y => z * R.map y) g ∧ (g : ℤ) = R.genus := by
  have hE : IsCircleMap R.map := ⟨R.2.2.1, R.2.2.2.1⟩
  have hc : R.carrier = {y | R.map y = 1} := R.2.1
  have hreg : ∀ y, R.map y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) R.map y ≠ 0 := fun y hy =>
    mfderiv_ne_zero hy (R.2.2.2.2 y hy)
  rw [hc] at hR
  obtain ⟨S, _, _, _, _, _, _, J, ρ, hJ, hρ⟩ := exists_isCollar hE.contMDiff hE.norm_eq_one hreg hR
  obtain ⟨n, c, hw⟩ := exists_isCircles h
  obtain ⟨α, ⟨hα0, hαρ⟩, hα⟩ := hw.exists_isTransverseCurve hE hJ.pos
  have hα' : IsTransverseCurve (𝓡 3) (fun y => Circle.exp (-α) * R.map y) w := by
    simpa only [Circle.coe_exp, ofReal_neg] using hα
  have hJ' := isCollar_turn hJ hρ.le hE.norm_eq_one (α := α) (by rwa [abs_of_pos hα0])
  have hE' := isCircleMap_turn hE (Circle.exp (-α))
  obtain ⟨g, hg⟩ := exists_isOfType_fibre o hE hreg hR
  obtain ⟨e⟩ := hJ.nonempty_homeomorph
  obtain ⟨e'⟩ := hJ'.nonempty_homeomorph
  refine ⟨Circle.exp (-α), g, ⟨hE', fun y hy => hJ'.mfderiv_ne_zero hE'.contMDiff hy,
    hg.of_homeomorph (e.symm.trans e'), hα', (odd_ncard_turn_iff hE hα' h).2 ho⟩, ?_⟩
  rw [FibreSurface.genus, hc, hg.eulerCharacteristic_eq_of_punctured]
  push_cast
  omega

end Supplements
