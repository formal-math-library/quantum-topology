/-
The triple of a circle of the torus and a small translate of it.
-/
import Canon.Lemmas.FurtherTheory.TwoHandle.FramedUnknot
import Canon.Lemmas.FurtherTheory.TwoHandle.TranslateCurves

/-!
# The triple of a small translate on the torus

The circles `x = π / 2` and `y = 0` and the wave `y = sin x` over the second are the triple of a
cobordism without handles of the three-sphere.

## Main results

* `FloerAnalysis.TorusTranslate.isTwoHandleTriple_iff`: the triple has no component.
* `FloerAnalysis.TorusTranslate.isTripleSignature_iff`: its signature is zero.
-/

open scoped Manifold ContDiff Real Topology
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.TorusTranslate

open TorusCircles FramedUnknot

/-- The height of the wave is never `π`. -/
theorem exp_mul_im_ne (r : unitInterval) (u : Circle) :
    Circle.exp ((r : ℝ) * (u : ℂ).im) ≠ Circle.exp π := fun h => by
  have h1 := abs_le.1 ((Complex.abs_im_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u))
  have h2 := r.2
  have h3 : Circle.exp (π - (r : ℝ) * (u : ℂ).im) = 1 := by rw [Circle.exp_sub, h, div_self']
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h3
  have h4 : (r : ℝ) * (u : ℂ).im ≤ 1 := by nlinarith [h2.1, h2.2, h1.1, h1.2]
  have h5 : -1 ≤ (r : ℝ) * (u : ℂ).im := by nlinarith [h2.1, h2.2, h1.1, h1.2]
  have hpi := Real.pi_gt_three
  have h6 : (0 : ℝ) < n := by nlinarith
  have h7 : (n : ℝ) < 1 := by nlinarith
  have h8 : (0 : ℤ) < n := by exact_mod_cast h6
  have h9 : n < (1 : ℤ) := by exact_mod_cast h7
  omega

/-- **The circles are a pointed triple.** -/
theorem isPointedTriple : IsPointedTriple dual curveA wave point := by
  have hA : ∀ i s, velocity (dual i) s = Complex.I := velocity_longitudeCurve _
  have hB : ∀ i s, velocity (curveA i) s = 1 := velocity_meridianCurve 1
  have hpi : Circle.exp (π / 2) ≠ Circle.exp π := fun h => by
    have := congrArg (fun w : Circle => (w : ℂ).im) h
    norm_num [Circle.coe_exp, Complex.exp_im] at this
  refine ⟨Surface.isOfType_torus, ?_, ?_, ?_, fun i j s t _ => ?_, fun i j s t _ => ?_,
    fun i j s t e => ?_, ?_⟩
  · refine attaching (isSmoothEmbedding_longitudeCurve _ 0) (fun p hp q hq => ?_)
      fun h => hpi (mem_range_longitudeCurve.1 h).symm
    rw [← circleSet_fin_one]
    exact mem_compl_longitude (fun h => hp (mem_range_longitudeCurve.2 h))
      fun h => hq (mem_range_longitudeCurve.2 h)
  · exact (FramedUnknot.isPointedTriple 0).2.1
  · refine attaching (isSmoothEmbedding_graphCurve wave_exp Real.contDiff_sin 0)
      (fun _ hp _ hq => (isPreconnected_compl_graphCurve (by fun_prop)
        0).subset_connectedComponentIn hq Subset.rfl hp) fun h => ?_
    have h' : Circle.exp π = Circle.exp ((Circle.exp π : Circle) : ℂ).im := mem_range_graphCurve.1 h
    exact exp_mul_im_ne 1 (Circle.exp π) (by simpa using h'.symm)
  · rw [crossingSign, hA, hB]
    simp
  · obtain ⟨x, rfl⟩ := Circle.exp_surjective t
    rw [crossingSign, hA, velocity_wave]
    simp
  · obtain ⟨x, rfl⟩ := Circle.exp_surjective t
    obtain rfl := Subsingleton.elim 0 i
    obtain rfl := Subsingleton.elim 0 j
    have hcos : Real.cos x ≠ 0 := by
      have h := (curveA_eq_wave_iff.1 e).2
      intro h0
      have hre : ((Circle.exp x : Circle) : ℂ).re = 0 := by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, h0]
      rcases h with h | h <;> norm_num [h, Circle.coe_exp] at hre
    rw [crossingSign, hB, velocity_wave]
    rcases lt_or_gt_of_ne hcos with h | h <;> simp [-Complex.ofReal_cos, h]
  · simp only [circleSet_fin_one]
    rw [inter_assoc, inter_eq]
    refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
    obtain ⟨h1, rfl | rfl⟩ := hq
    · exact exp_half_pi_ne_one (mem_range_longitudeCurve.1 h1).symm
    · exact hpi (mem_range_longitudeCurve.1 h1).symm

/-- **The triple of the translate has no component**, and no other number. -/
theorem isTwoHandleTriple_iff (n : ℕ) : IsTwoHandleTriple dual curveA wave point n ↔ n = 0 := by
  constructor
  · rintro ⟨-, σ, L, rfl, -, hL, -⟩
    refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun i hi => ?_)
    have h := hL i hi
    rw [Subsingleton.elim i 0, Subsingleton.elim (σ 0) 0, ncard_inter] at h
    omega
  · rintro rfl
    refine ⟨isPointedTriple, 1, ∅, rfl, fun i j hj => absurd (Subsingleton.elim _ _) hj,
      fun i hi => absurd hi (Finset.notMem_empty i), fun i _ => ⟨?_,
        fun p => AngleTorus.mk p.2 (Circle.exp ((p.1 : ℝ) * (p.2 : ℂ).im)), ?_, fun u => ?_, ?_, ?_,
        fun p => ?_⟩⟩
    · rw [Subsingleton.elim i 0]
      exact ncard_inter
    · exact AngleTorus.continuous_mk continuous_snd (Circle.exp.continuous.comp (by fun_prop))
    · simp [curveA, meridianCurve]
    · exact fun u v h => congrArg Prod.fst h
    · exact congrArg range (funext fun u => by simp [wave, graphCurve])
    · simp only [otherCircles_fin_one, union_self, mem_insert_iff, mem_empty_iff_false, or_false]
      exact fun h => exp_mul_im_ne p.1 p.2 (congrArg Prod.snd h)

/-- The circle and its translate cross once in each direction. -/
theorem algebraicIntersection_eq_zero : algebraicIntersection (curveA 0) (wave 0) = 0 := by
  have hset : {p : Circle × Circle | curveA 0 p.1 = wave 0 p.2} =
      {((1 : Circle), (1 : Circle)), (Circle.exp π, Circle.exp π)} := by
    ext p
    refine curveA_eq_wave_iff.trans ⟨fun ⟨h, h'⟩ => ?_, ?_⟩
    · exact h'.imp (fun e => Prod.ext (h.trans e) e) fun e => Prod.ext (h.trans e) e
    · rintro (rfl | rfl)
      exacts [⟨rfl, Or.inl rfl⟩, ⟨rfl, Or.inr rfl⟩]
  have hne : ((1 : Circle), (1 : Circle)) ≠ (Circle.exp π, Circle.exp π) := fun h =>
    exp_pi_ne_one (congrArg Prod.fst h).symm
  have hB : ∀ i s, velocity (curveA i) s = 1 := velocity_meridianCurve 1
  rw [algebraicIntersection, hset, finsum_mem_pair hne, crossingSign, crossingSign, hB, hB,
    velocity_wave, ← Circle.exp_zero, velocity_wave]
  simp

/-- **The signature of the translate is zero.** -/
theorem isTripleSignature_iff (σ : ℤ) : IsTripleSignature dual curveA wave point σ ↔ σ = 0 := by
  have h := isPointedTriple.isTripleSignature_zero fun i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, algebraicIntersection_eq_zero]
  exact ⟨fun hσ => isPointedTriple.existsUnique_isTripleSignature.unique hσ h, fun e => e ▸ h⟩

end FloerAnalysis.TorusTranslate

end
