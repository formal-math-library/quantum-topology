/-
The pairing of maps to the circle depends on their classes only.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Pairing
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.ConnectedLevel
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Laws

/-!
# The pairing and homotopies

Homotopic maps to the circle differ by the exponential of a function, so they have the same pairings
on a closed surface.  A map to the circle either has a continuous angle or winds along some closed
curve.

## Main results

* `FurtherProofs.PropertyP.exists_angle_of_homotopy`
* `FurtherProofs.PropertyP.circlePairing_congr`
* `FurtherProofs.PropertyP.exists_hasDegree_loopDegree`
* `FurtherProofs.PropertyP.exists_angle_or_hasDegree`
-/

noncomputable section

open Set Function Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {X : Type*} [TopologicalSpace X]

/-- The ends of a homotopy of maps to the circle differ by the exponential of a function. -/
theorem exists_angle_of_homotopy {F : ℝ → X → ℂ} (hF : ContinuousOn (uncurry F) (Icc 0 1 ×ˢ univ))
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖F t x‖ = 1) :
    ∃ u : X → ℝ, Continuous u ∧ ∀ x, F 0 x * exp (u x * I) = F 1 x := by
  have hc : Continuous fun p : unitInterval × X => F p.1 p.2 :=
    hF.comp_continuous (by fun_prop : Continuous fun p : unitInterval × X => ((p.1 : ℝ), p.2))
      fun p => ⟨p.1.2, mem_univ _⟩
  let H : C(unitInterval × X, Circle) :=
    ⟨fun p => ⟨F p.1 p.2, mem_sphere_zero_iff_norm.2 (h1 _ p.1.2 _)⟩, hc.subtype_mk _⟩
  let f : unitInterval → C(X, Circle) := fun t => ⟨fun x => H (t, x), by fun_prop⟩
  have h2 : Bruschlinsky.IsNull (f 1 / f 0) :=
    Bruschlinsky.IsNull.of_homotopy ⟨fun p => H p / H (0, p.2), by fun_prop⟩
      (u := 1) (fun x => div_self' _) (fun x => rfl) Bruschlinsky.isNull_one
  obtain ⟨u, hu⟩ := h2
  refine ⟨u, u.continuous, fun x => ?_⟩
  have h3 : f 1 x = f 0 x * Circle.exp (u x) := by
    rw [← hu x]
    exact (mul_div_cancel _ _).symm
  have h4 := congrArg ((↑) : Circle → ℂ) h3
  rw [Circle.coe_mul, Circle.coe_exp] at h4
  exact h4.symm

/-- A class of loops is given by a closed curve, along which every map to the circle has the degree
that it takes on the class. -/
theorem exists_hasDegree_loopDegree {x : X} (a : FundamentalGroup X x) :
    ∃ c : ℝ → X, IsClosedCurve univ c ∧ ∀ u : C(X, Circle),
      HasDegree (fun y => (u y : ℂ)) c (Bruschlinsky.loopDegree x u a).toAdd := by
  induction a using Path.Homotopic.Quotient.ind with | mk α => ?_
  let c : ℝ → X := fun t => α.extend (Int.fract t)
  have hc : Continuous c := α.continuous_extend.continuousOn.comp_fract''
    (α.extend_zero.trans α.extend_one.symm)
  have hc1 : Periodic c 1 := fun t => by simp only [c, Int.fract_add_one]
  refine ⟨c, ⟨hc, hc1, fun _ => mem_univ _⟩, fun w => ?_⟩
  -- the angle along the curve
  obtain ⟨G, hG⟩ := Bruschlinsky.isNull_of_contractibleSpace (w.comp ⟨c, hc⟩)
  have hG1 : ∀ t, ∃ m : ℤ, G (t + 1) = G t + m * (2 * Real.pi) := fun t => by
    refine Circle.exp_eq_exp.1 ?_
    rw [← hG, ← hG]
    exact congrArg w (hc1 t)
  choose m hm using hG1
  have hmc : Continuous m := by
    refine Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 ?_
    have h2 : (fun t => ((m t : ℤ) : ℝ)) = fun t => (G (t + 1) - G t) / (2 * Real.pi) :=
      funext fun t => by
        rw [hm]
        field_simp
        ring
    show Continuous fun t => ((m t : ℤ) : ℝ)
    rw [h2]
    fun_prop
  have hm0 : ∀ t, m t = m 0 := fun t => PreconnectedSpace.constant inferInstance hmc
  have hI : ∀ t : unitInterval, c t = α t := fun t => by
    rcases t.2.2.eq_or_lt with h2 | h2
    · rw [show t = 1 from Subtype.ext h2, α.target]
      simp [c]
    · simp only [c, Int.fract_eq_self.2 ⟨t.2.1, h2⟩]
      exact α.extend_apply t.2
  have h0 : Bruschlinsky.loopDegree x w (Path.Homotopic.Quotient.mk α) = .ofAdd (m 0) :=
    (Circle.fundamentalGroupEquiv_apply_eq_iff (α.map w.continuous) ⟨fun t => G t, by fun_prop⟩
      (fun t => (hG t).symm.trans (congrArg w (hI t))) (m 0)).2 (by simpa using hm 0)
  rw [h0]
  refine ⟨fun t => G t / (2 * Real.pi), by fun_prop, fun t => ?_, fun t => ?_⟩
  · simp only
    rw [hm, hm0, add_div, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
    rfl
  · have h2 := congrArg ((↑) : Circle → ℂ) (hG t)
    rw [Circle.coe_exp] at h2
    refine h2.trans (congrArg exp ?_)
    push_cast
    field_simp

/-- A map to the circle has a continuous angle or winds along some closed curve. -/
theorem exists_angle_or_hasDegree [PathConnectedSpace X] [LocallyPathConnectedSpace X] {f : X → ℂ}
    (hf : Continuous f) (h1 : ∀ x, ‖f x‖ = 1) :
    (∃ u : X → ℝ, Continuous u ∧ ∀ x, f x = exp (u x * I)) ∨
      ∃ (c : ℝ → X) (n : ℤ), IsClosedCurve univ c ∧ n ≠ 0 ∧ HasDegree f c n := by
  let w : C(X, Circle) := ⟨fun x => ⟨f x, mem_sphere_zero_iff_norm.2 (h1 x)⟩, hf.subtype_mk _⟩
  obtain ⟨x₀⟩ := PathConnectedSpace.nonempty (X := X)
  by_cases h : Bruschlinsky.loopDegree x₀ w = 1
  · obtain ⟨u, hu⟩ := Bruschlinsky.isNull_of_loopDegree_eq_one x₀ h
    refine Or.inl ⟨u, u.continuous, fun x => ?_⟩
    rw [← Circle.coe_exp, ← hu x]
    rfl
  · obtain ⟨a, ha⟩ := not_forall.1 fun h2 => h (MonoidHom.ext h2)
    obtain ⟨c, hc, hd⟩ := exists_hasDegree_loopDegree a
    exact Or.inr ⟨c, _, hc, ha, hd w⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] (o : Manifold.Orientation (𝓡 2) S)
  {b : S → ℂ}

/-- **The pairing does not change under a homotopy of the first map.** -/
theorem circlePairing_congr {F : ℝ → S → ℂ} (hF : ContinuousOn (uncurry F) (Icc 0 1 ×ˢ univ))
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖F t x‖ = 1) (hF0 : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (F 0))
    (hF1 : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (F 1)) (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b)
    (hb1 : ∀ s, ‖b s‖ = 1) : circlePairing o (F 1) b = circlePairing o (F 0) b := by
  obtain ⟨u, hu, hu1⟩ := exists_angle_of_homotopy hF h1
  have h0 : ∀ x, ‖F 0 x‖ = 1 := h1 0 (left_mem_Icc.2 zero_le_one)
  have hus := contMDiff_of_mul_exp_eq hF0 hF1 (fun x => norm_ne_zero_iff.1 (by simp [h0])) hu hu1
  rw [← circlePairing_mul_exp_left o hus hF0 h0 hb hb1]
  exact congrArg (circlePairing o · b) (funext fun s => (hu1 s).symm)

/-- The pairing does not change under a homotopy of the second map. -/
theorem circlePairing_congr_right {F : ℝ → S → ℂ} (hF : ContinuousOn (uncurry F) (Icc 0 1 ×ˢ univ))
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖F t x‖ = 1) (hF0 : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (F 0))
    (hF1 : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (F 1)) (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b)
    (hb1 : ∀ s, ‖b s‖ = 1) : circlePairing o b (F 1) = circlePairing o b (F 0) := by
  rw [circlePairing_swap o hF1 (h1 1 (right_mem_Icc.2 zero_le_one)) hb hb1,
    circlePairing_swap o hF0 (h1 0 (left_mem_Icc.2 zero_le_one)) hb hb1,
    circlePairing_congr o hF h1 hF0 hF1 hb hb1]

end FurtherProofs.PropertyP

end
