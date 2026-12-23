import Canon.Lemmas.Manifold3.SlopeCurve
import Canon.Lemmas.Surface.SimpleLoopTorus
import Canon.Manifold3.SlopeCurve
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedDiagrams

/-!
# Simple closed curves of a given slope in the punctured torus

The proofs say that a simple closed curve in the punctured torus has the slope `(r, s)` when it
turns at all around the torus and the map `(x, y) ↦ x ^ s / y ^ r` has a periodic logarithm along
it.
For coprime `r` and `s` this means that it is a curve of the slope `(r, s)` of the torus, in the
official sense.

## Main results

* `Published2.Links.SlopeClass.hasSlopeClass_iff_isCurveOfSlope`: for coprime `r` and `s`.
* `Published2.Links.SlopeClass.hasSlopeClass_mul_iff`: a common factor does not matter.
-/

open Set Topology Canon.Skein.Torus Canon
open scoped Manifold

noncomputable section

namespace Published2.Links.SlopeClass

/-- A loop of the circle has a periodic logarithm exactly if its degree is zero. -/
theorem hasPeriodicLift_iff (f : C(Circle, Circle)) :
    (HasPeriodicLift fun t => f (Circle.exp (2 * Real.pi * t))) ↔ Circle.degree f = 0 := by
  constructor
  · rintro ⟨θ, hθ, hp, hl⟩
    refine Circle.degree_eq_of_lift (F := fun s => θ (s / (2 * Real.pi))) (by fun_prop)
      (fun s => ?_) (t := 0) ?_
    · exact (hl _).trans (by simp only [mul_div_cancel₀ _ Real.two_pi_pos.ne'])
    · rw [zero_add, div_self Real.two_pi_pos.ne', zero_div, Int.cast_zero, zero_mul, add_zero]
      simpa using hp 0
  · intro h
    obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero h
    exact ⟨fun t => φ (Circle.exp (2 * Real.pi * t)), by fun_prop,
      fun t => by simp [mul_add, Circle.exp_add], fun t => (hφ _).symm⟩

/-- A simple closed curve in the punctured torus is an embedded circle of the torus. -/
theorem exists_circleMap (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) :
    ∃ c : C(Circle, Circle × Circle), (∀ t : ℝ, c (Circle.exp (2 * Real.pi * t)) = γ t) ∧
      IsEmbedding c ∧ range c = Subtype.val '' γ.range := by
  have hp : Function.Periodic (fun t => (γ t : Torus)) 1 := fun t => congrArg _ (γ.periodic t)
  have hc : Continuous hp.lift := continuous_quot_lift _
    (continuous_subtype_val.comp γ.contMDiff_toFun.continuous)
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  have he : ∀ t : ℝ, e t = Circle.exp (2 * Real.pi * t) := fun t => by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  let c : C(Circle, Circle × Circle) := ⟨hp.lift ∘ e.symm, hc.comp e.symm.continuous⟩
  have h : ∀ t : ℝ, c (Circle.exp (2 * Real.pi * t)) = γ t := fun t => by
    rw [← he]
    exact congrArg hp.lift (e.symm_apply_apply t)
  have hsurj : Function.Surjective fun t : ℝ => Circle.exp (2 * Real.pi * t) := fun z => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    exact ⟨s / (2 * Real.pi), by simp only [mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩
  refine ⟨c, h, (c.continuous.isClosedEmbedding fun z w hzw => ?_).isEmbedding, ?_⟩
  · obtain ⟨s, rfl⟩ := hsurj z
    obtain ⟨t, rfl⟩ := hsurj w
    obtain ⟨n, rfl⟩ := γ.injective_mod s t (Subtype.ext ((h s).symm.trans (hzw.trans (h t))))
    exact Circle.exp_eq_exp.2 ⟨-n, by push_cast; ring⟩
  · rw [← hsurj.range_comp, SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext h)

/-- The proofs' condition in terms of the class of the curve in the torus: it is a non-zero vector
proportional to `(r, s)`. -/
theorem hasSlopeClass_iff {γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured}
    {c : C(Circle, Circle × Circle)} (hc : ∀ t : ℝ, c (Circle.exp (2 * Real.pi * t)) = γ t)
    (r s : ℤ) : HasSlopeClass r s γ ↔
      s * Torus.loopClass c 0 = r * Torus.loopClass c 1 ∧ Torus.loopClass c ≠ 0 := by
  have h1 := hasPeriodicLift_iff (ContinuousMap.fst.comp c)
  have h2 := hasPeriodicLift_iff (ContinuousMap.snd.comp c)
  have h3 := hasPeriodicLift_iff ⟨fun z => (ContinuousMap.fst.comp c) z ^ s *
    (ContinuousMap.snd.comp c) z ^ (-r), ((continuous_zpow s).comp
      (ContinuousMap.fst.comp c).continuous).mul ((continuous_zpow (-r)).comp
        (ContinuousMap.snd.comp c).continuous)⟩
  rw [Circle.degree_zpow_mul_zpow] at h3
  simp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply, ContinuousMap.fst_apply,
    ContinuousMap.snd_apply, hc, zpow_neg] at h1 h2 h3
  have h0 : Torus.loopClass c = 0 ↔ IsNullClass γ := by
    rw [IsNullClass, h1, h2, funext_iff, Fin.forall_fin_two]
    rfl
  rw [HasSlopeClass, ← h0]
  refine and_congr (h3.trans ?_) Iff.rfl
  rw [Torus.loopClass_zero, Torus.loopClass_one, neg_mul, ← sub_eq_add_neg, sub_eq_zero]

/-- A common factor of `r` and `s` does not matter to the proofs' condition. -/
theorem hasSlopeClass_mul_iff {k : ℤ} (hk : k ≠ 0) (r s : ℤ)
    (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) :
    HasSlopeClass (k * r) (k * s) γ ↔ HasSlopeClass r s γ := by
  obtain ⟨c, hc, -⟩ := exists_circleMap γ
  rw [hasSlopeClass_iff hc, hasSlopeClass_iff hc, mul_assoc, mul_assoc, mul_right_inj' hk]

/-- **Slopes in the punctured torus.**  For coprime `r` and `s`, a simple closed curve in the
punctured torus has the slope `(r, s)` in the sense of the proofs exactly if it is a curve of slope
`α` in the torus, in the official sense, for the element `α` of the fundamental group that turns `r`
times along the first and `s` times along the second circle. -/
theorem hasSlopeClass_iff_isCurveOfSlope {r s : ℤ} (h : IsCoprime r s) {z w : Circle}
    {α : FundamentalGroup (Circle × Circle) (z, w)}
    (hα : FundamentalGroup.torusEquiv z w α = (Multiplicative.ofAdd r, Multiplicative.ofAdd s))
    (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) :
    HasSlopeClass r s γ ↔ Manifold3.IsCurveOfSlope α (Subtype.val '' γ.range) := by
  obtain ⟨c, hc, he, hr⟩ := exists_circleMap γ
  rw [hasSlopeClass_iff hc]
  constructor
  · rintro ⟨h1, h0⟩
    have hne : α ≠ 1 := by
      rintro rfl
      rw [map_one] at hα
      obtain rfl : r = 0 := Multiplicative.ofAdd.injective (congrArg Prod.fst hα).symm
      obtain rfl : s = 0 := Multiplicative.ofAdd.injective (congrArg Prod.snd hα).symm
      exact not_isCoprime_zero_zero h
    refine ⟨hne, ?_⟩
    have key : (Torus.loopClass c 0 = r ∧ Torus.loopClass c 1 = s) ∨
        (Torus.loopClass c 0 = -r ∧ Torus.loopClass c 1 = -s) := by
      have h2 := Surface.SimpleLoop.isCoprime_loopClass_of_injective c he.injective h0
      generalize Torus.loopClass c 0 = a at h1 h2
      generalize Torus.loopClass c 1 = b at h1 h2
      obtain ⟨u, v, huv⟩ := h
      have ha : a = (a * u + b * v) * r := by linear_combination -a * huv + v * h1
      have hb : b = (a * u + b * v) * s := by linear_combination -b * huv - u * h1
      rcases Int.isUnit_iff.1 (h2.isUnit_of_dvd' ⟨r, ha⟩ ⟨s, hb⟩) with e | e
      · exact .inl ⟨by simpa [e] using ha, by simpa [e] using hb⟩
      · exact .inr ⟨by simpa [e] using ha, by simpa [e] using hb⟩
    rcases key with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨c, he, hr, (Torus.representsLoop_iff_torusEquiv c α).2 (by rw [hα, ha, hb])⟩
    · have := FundamentalGroup.exists_embedding_representsLoop_inv (α := α⁻¹) ⟨c, he, hr,
        (Torus.representsLoop_iff_torusEquiv c α⁻¹).2 (by rw [map_inv, hα, ha, hb]; rfl)⟩
      rwa [inv_inv] at this
  · rintro ⟨-, δ, hδ, hδr, hrep⟩
    rw [Torus.representsLoop_iff_torusEquiv, hα] at hrep
    have ha : r = Torus.loopClass δ 0 := Multiplicative.ofAdd.injective (congrArg Prod.fst hrep)
    have hb : s = Torus.loopClass δ 1 := Multiplicative.ofAdd.injective (congrArg Prod.snd hrep)
    have h0 : Torus.loopClass δ ≠ 0 := fun h0 => by
      rw [ha, hb, h0] at h
      exact not_isCoprime_zero_zero h
    rcases Torus.loopClass_eq_or_eq_neg_of_range_eq hδ he (hδr.trans hr.symm) with e | e
    · exact ⟨by rw [e, ha, hb, mul_comm], e ▸ h0⟩
    · exact ⟨by rw [e, ha, hb, Pi.neg_apply, Pi.neg_apply]; ring, e ▸ neg_ne_zero.2 h0⟩

end Published2.Links.SlopeClass
