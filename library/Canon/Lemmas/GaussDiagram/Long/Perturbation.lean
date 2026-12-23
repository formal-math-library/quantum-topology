/-
The based Gauss diagrams at the two ends of a moving curve are joined by moves.
-/
import Canon.Lemmas.GaussDiagram.Long.Generic
import Canon.Lemmas.GaussDiagram.Long.Interval
import Canon.Lemmas.Reidemeister.Smooth.GenericIsotopy

/-!
# Moves along an isotopy on an interval

A smooth family of injective immersed space curves, whose defects of the shadow keep away from the
ends of a short interval and whose two end times are regular, is perturbed between the end times
to a generic family.  So the based Gauss diagrams of its ends are joined by moves.

## Main results

* `LongLine.eqvGen_of_isotopy`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff
open Diagram (vertProj vertProjL)
open Reidemeister.Smooth (pertLink damping GenericJets)

noncomputable section

namespace LongLine

variable {F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {a b : ℝ}

/-- The coefficient vectors of the perturbations. -/
abbrev Coeff : Type := Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)

/-- The perturbed family, damped outside the times between `0` and `1`. -/
def perturbed (F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (p : Coeff) (u t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  pertLink 43 23 damping (fun u (_ : Fin 1) t => F u t) p u 0 t

/-- The perturbed family is smooth in the coefficients, the time and the parameter. -/
theorem contDiff_perturbed (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) :
    ContDiff ℝ ∞ fun z : (Coeff × ℝ) × ℝ => perturbed F z.1.1 z.1.2 z.2 :=
  Reidemeister.Smooth.contDiff_pertLink 43 23 Reidemeister.Smooth.contDiff_damping
    (F := fun u (_ : Fin 1) t => F u t) (fun _ => hF) 0

/-- With zero coefficients the family is not perturbed. -/
theorem perturbed_zero (F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    perturbed F 0 u = F u := by
  funext t
  simp [perturbed, Reidemeister.Smooth.pertLink_zero]

/-- At the end times the family is not perturbed. -/
theorem perturbed_of_notMem (F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (p : Coeff) {u : ℝ}
    (hu : u ∉ Ioo (0 : ℝ) 1) : perturbed F p u = F u :=
  funext fun _ => Reidemeister.Smooth.pertLink_of_eq_zero 43 23 _ p
    ((Reidemeister.Smooth.damping_eq_zero_iff u).2 hu) _ _

/-- For small coefficients all times between `0` and `1` are proper. -/
theorem eventually_isProperTime_perturbed (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2)
    (hinj : ∀ u, Function.Injective (F u)) (hder : ∀ u t, deriv (F u) t ≠ 0)
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, IsProperTime F a b u) :
    ∀ᶠ p in 𝓝 (0 : Coeff), ∀ u ∈ Icc (0 : ℝ) 1, IsProperTime (perturbed F p) a b u := by
  have hsp := (contDiff_perturbed hF).of_le (m := 1) (by simp)
  have hc₃ := Reidemeister.continuous_dslope_of_contDiff hsp
  have hc₂ : Continuous fun z : (Coeff × ℝ) × ℝ × ℝ =>
      dslope (fun t => vertProj (perturbed F z.1.1 z.1.2 t)) z.2.1 z.2.2 :=
    Reidemeister.continuous_dslope_of_contDiff
      (h := fun z : (Coeff × ℝ) × ℝ => vertProj (perturbed F z.1.1 z.1.2 z.2))
      (vertProjL.contDiff.comp hsp)
  have e₃ : ∀ᶠ p in 𝓝 (0 : Coeff), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (Icc a b ×ˢ Icc a b),
      dslope (perturbed F p z.1) z.2.1 z.2.2 ≠ 0 := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
      |>.eventually_forall_of_forall_eventually fun z _ => ?_
    have hat : dslope (fun x => perturbed F (0 : Coeff) z.1 x) z.2.1 z.2.2 ≠ 0 := by
      rw [perturbed_zero F z.1]
      rcases eq_or_ne z.2.1 z.2.2 with h | h
      · rw [← h, dslope_same]
        exact hder _ _
      · exact fun h0 => h (hinj _ ((dslope_eq_zero_iff_of_ne h).1 h0))
    have hc : Continuous fun x : Coeff × ℝ × ℝ × ℝ =>
        dslope (perturbed F x.1 x.2.1) x.2.2.1 x.2.2.2 :=
      hc₃.comp (by fun_prop :
        Continuous fun x : Coeff × ℝ × ℝ × ℝ => ((x.1, x.2.1), x.2.2))
    exact (hc.continuousAt (x := ((0 : Coeff), z))).eventually_ne hat
  have e₂ : ∀ᶠ p in 𝓝 (0 : Coeff),
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ ((Icc a b ×ˢ Icc a b) \ (Ioo a b ×ˢ Ioo a b)),
        dslope (fun t => vertProj (perturbed F p z.1 t)) z.2.1 z.2.2 ≠ 0 := by
    refine (isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).diff
      (isOpen_Ioo.prod isOpen_Ioo))) |>.eventually_forall_of_forall_eventually fun z hz => ?_
    have hat : dslope (fun t => vertProj (perturbed F (0 : Coeff) z.1 t)) z.2.1 z.2.2 ≠ 0 := by
      rw [perturbed_zero F z.1]
      exact fun h0 => hz.2.2 ((hp _ hz.1).interior _ hz.2.1.1 _ hz.2.1.2 h0)
    have hc : Continuous fun x : Coeff × ℝ × ℝ × ℝ =>
        dslope (fun t => vertProj (perturbed F x.1 x.2.1 t)) x.2.2.1 x.2.2.2 :=
      hc₂.comp (by fun_prop :
        Continuous fun x : Coeff × ℝ × ℝ × ℝ => ((x.1, x.2.1), x.2.2))
    exact (hc.continuousAt (x := ((0 : Coeff), z))).eventually_ne hat
  filter_upwards [e₃, e₂] with p h₃ h₂ u hu
  refine ⟨fun s hs t ht heq => ?_, fun s hs t ht h0 => ?_⟩
  · by_contra hne
    exact h₃ (u, s, t) ⟨hu, hs, ht⟩ ((dslope_eq_zero_iff_of_ne hne).2 heq)
  · by_contra hout
    exact h₂ (u, s, t) ⟨hu, ⟨hs, ht⟩, hout⟩ h0

/-- **The ends of an isotopy are joined by moves.** -/
theorem eqvGen_of_isotopy (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2)
    (hinj : ∀ u, Function.Injective (F u)) (hder : ∀ u t, deriv (F u) t ≠ 0)
    (hab : b - a < 2 * Real.pi) (hp : ∀ u ∈ Icc (0 : ℝ) 1, IsProperTime F a b u)
    (h0 : IsRegularTime F a b 0) (h1 : IsRegularTime F a b 1) {D D' : BasedGaussDiagram}
    (hD : D.HasCode (crossAt F a b 0) (posAt F 0))
    (hD' : D'.HasCode (crossAt F a b 1) (posAt F 1)) :
    Relation.EqvGen BasedGaussDiagram.IsReidemeisterMove D D' := by
  have hinj' : ∀ u (i j : Fin 1) s t, F u s = F u t →
      i = j ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) := fun u i j s t h =>
    ⟨Subsingleton.elim i j, 0, by simp [hinj u h]⟩
  have hae := Reidemeister.Smooth.ae_genericJets (S := 43) (D := 23) (by norm_num) le_rfl
    (F := fun u (_ : Fin 1) t => F u t) (c := fun u (_ : Fin 1) t => vertProj (F u t))
    Reidemeister.Smooth.contDiff_damping (fun _ => hF) (fun _ => vertProjL.contDiff.comp hF)
    hinj' (fun u _ t => hder u t) (Measure.addHaar : Measure Coeff)
  obtain ⟨p, hprop, hgen⟩ := Reidemeister.Smooth.exists_and_of_eventually_of_ae
    (Measure.addHaar : Measure Coeff) 0 (eventually_isProperTime_perturbed hF hinj hder hp) hae
  have hG : ContDiff ℝ ∞ fun q : ℝ × ℝ => perturbed F p q.1 q.2 :=
    Reidemeister.Smooth.contDiff_pertLink_right 43 23 Reidemeister.Smooth.contDiff_damping
      (F := fun u (_ : Fin 1) t => F u t) (fun _ => hF) p 0
  have hjets : GenericJets (fun u (_ : Fin 1) t => shadow (perturbed F p) u t)
      {u | damping u ≠ 0} := by
    have e : (fun u (_ : Fin 1) t => shadow (perturbed F p) u t) =
        Reidemeister.Smooth.pertCurve 43 23 (fun u (_ : Fin 1) (_ : ℝ) => damping u)
          (fun u (_ : Fin 1) t => F u t) (fun u (_ : Fin 1) t => vertProj (F u t)) p := by
      funext u i t
      rw [Subsingleton.elim i 0]
      exact Reidemeister.Smooth.vertProj_pertLink _ _ _ _ p u 0 t
    rw [e]
    exact hgen
  have e0 : perturbed F p 0 = F 0 := perturbed_of_notMem F p (by simp)
  have e1 : perturbed F p 1 = F 1 := perturbed_of_notMem F p (by simp)
  have s0 : shadow (perturbed F p) 0 = shadow F 0 := by
    unfold shadow
    rw [e0]
  have s1 : shadow (perturbed F p) 1 = shadow F 1 := by
    unfold shadow
    rw [e1]
  have c0 : crossAt (perturbed F p) a b 0 = crossAt F a b 0 := by
    funext s t
    simp only [crossAt, s0, e0]
  have c1 : crossAt (perturbed F p) a b 1 = crossAt F a b 1 := by
    funext s t
    simp only [crossAt, s1, e1]
  have r0 : IsRegularTime (perturbed F p) a b 0 :=
    ⟨hprop 0 (by simp), by rw [s0]; exact h0.deriv_ne_zero,
      by rw [c0, s0]; exact h0.transversal, by rw [s0]; exact h0.no_triple⟩
  have r1 : IsRegularTime (perturbed F p) a b 1 :=
    ⟨hprop 1 (by simp), by rw [s1]; exact h1.deriv_ne_zero,
      by rw [c1, s1]; exact h1.transversal, by rw [s1]; exact h1.no_triple⟩
  refine eqvGen_of_forall_sameCode hG zero_le_one (fun u hu => ?_) r0 r1 ?_ ?_
  · by_cases hu' : u ∈ Ioo (0 : ℝ) 1
    · exact sameCode_of_genericJets hjets hab
        (fun h => (Reidemeister.Smooth.damping_eq_zero_iff u).1 h hu') (hprop u hu) hG
    · rcases not_and_or.1 hu' with h | h
      · obtain rfl : u = 0 := le_antisymm (not_lt.1 h) hu.1
        exact r0.sameCode hG
      · obtain rfl : u = 1 := le_antisymm hu.2 (not_lt.1 h)
        exact r1.sameCode hG
  · have : posAt (perturbed F p) 0 = posAt F 0 := by
      funext s t
      simp only [posAt, s0]
    rwa [c0, this]
  · have : posAt (perturbed F p) 1 = posAt F 1 := by
      funext s t
      simp only [posAt, s1]
    rwa [c1, this]

end LongLine

end
