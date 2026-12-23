/-
Lemmas only: tubes about the single strands from lifted tubes about the cycles.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.LiftedTubes

/-!
# Tubes about single strands

Lifted tubes about the closed strands, turned along each cycle by a number of turns, are cut into
tubes about the single strands: one unit of the parameter is one strand, and the tube of the next
strand continues it one level higher.

## Main definitions

* `FloerLinks.GrigsbyNi.IsStrandTube`

## Main results

* `FloerLinks.GrigsbyNi.exists_isStrandTube`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Knot Braid.ClosedBraid
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

variable {n : ℕ}

/-- The tube about each strand is the tube about its cycle, turned by `c` of the cycle, at the place
of the strand in the cycle. -/
structure IsStrandTube (E : StrandFamily n) (τ : Fin (numCycles E.next) → ℝ × ℂ → ℂ × ℝ)
    (c : Fin (numCycles E.next) → ℤ) (tube : Fin n → ℝ × ℂ → ℂ × ℝ) : Prop where
  /-- The formula. -/
  exists_eq : ∀ i, ∃ (j : Fin (numCycles E.next)) (e : ℤ),
    (E.next ^ e) (cycleMin E.next j) = i ∧ ∀ (s : ℝ) (w : ℂ), tube i (s, w) =
      ((τ j (2 * π / Function.minimalPeriod E.next (cycleMin E.next j) * (s + e),
          (Circle.exp (c j * (2 * π / Function.minimalPeriod E.next (cycleMin E.next j) * (s + e))) :
            ℂ) * w)).1,
        (τ j (2 * π / Function.minimalPeriod E.next (cycleMin E.next j) * (s + e),
          (Circle.exp (c j * (2 * π / Function.minimalPeriod E.next (cycleMin E.next j) * (s + e))) :
            ℂ) * w)).2 - e)
  /-- Every point of a lifted tube is on the tube of some strand. -/
  exists_strand : ∀ (j : Fin (numCycles E.next)) (θ : ℝ) (w : ℂ), ∃ (i : Fin n) (s : ℝ) (v : ℂ),
    ‖v‖ = ‖w‖ ∧ τ j (θ, w) = tube i (s, v)

variable {E : StrandFamily n} {ρ : ℝ} {τ : Fin (numCycles E.next) → ℝ × ℂ → ℂ × ℝ}
  {c : Fin (numCycles E.next) → ℤ} {tube : Fin n → ℝ × ℂ → ℂ × ℝ}

/-- Whole turns of the angle raise a lifted tube by multiples of the period. -/
theorem IsLiftedTube.add_int_mul (hτ : IsLiftedTube E ρ τ) (j : Fin (numCycles E.next)) (θ : ℝ)
    (w : ℂ) (l : ℤ) :
    τ j (θ + l * (2 * π), w) = ((τ j (θ, w)).1,
      (τ j (θ, w)).2 + l * Function.minimalPeriod E.next (cycleMin E.next j)) := by
  set P : ℝ := (Function.minimalPeriod E.next (cycleMin E.next j) : ℝ)
  have h : Periodic (fun x => ((τ j (x, w)).1, (τ j (x, w)).2 - P * (x / (2 * π)))) (2 * π) :=
    fun x => by
      simp only [hτ.add_two_pi]
      refine Prod.ext rfl ?_
      field_simp
      ring
  have e := h.int_mul l θ
  simp only [Prod.mk.injEq] at e
  refine Prod.ext e.1 ?_
  have h2 := e.2
  rw [add_div, mul_div_cancel_right₀ _ Real.two_pi_pos.ne'] at h2
  simp only
  linarith

/-- **Tubes about the single strands exist** for every choice of turns. -/
theorem exists_isStrandTube (hτ : IsLiftedTube E ρ τ) (c : Fin (numCycles E.next) → ℤ) :
    ∃ tube, IsStrandTube E τ c tube := by
  choose j hj using fun i => (existsUnique_sameCycle_cycleMin E.next i).exists
  choose e he using hj
  set P : Fin (numCycles E.next) → ℝ := fun j =>
    (Function.minimalPeriod E.next (cycleMin E.next j) : ℝ)
  have hP : ∀ j, P j ≠ 0 := fun j => Nat.cast_ne_zero.2 (minimalPeriod_pos E.next _).ne'
  refine ⟨fun i p => ((τ (j i) (2 * π / P (j i) * (p.1 + e i),
      (Circle.exp (c (j i) * (2 * π / P (j i) * (p.1 + e i))) : ℂ) * p.2)).1,
    (τ (j i) (2 * π / P (j i) * (p.1 + e i),
      (Circle.exp (c (j i) * (2 * π / P (j i) * (p.1 + e i))) : ℂ) * p.2)).2 - e i),
    ⟨fun i => ⟨j i, e i, he i, fun _ _ => rfl⟩, fun l θ w => ?_⟩⟩
  -- take the strand whose place in the cycle is the integer part
  set i := cycleMin E.next l
  have hji : j i = l := eq_of_sameCycle_base (existsUnique_sameCycle_cycleMin E.next) ⟨e i, he i⟩
  have hei : ∃ q : ℤ, (e i : ℝ) = q * P l := by
    have h := he i
    rw [hji] at h
    obtain ⟨q, hq⟩ := minimalPeriod_dvd_of_zpow_apply E.next i h
    exact ⟨q, by rw [hq]; push_cast; ring⟩
  obtain ⟨q, hq⟩ := hei
  set s := P l / (2 * π) * θ
  refine ⟨i, s, (Circle.exp (-(c l * (θ + q * (2 * π)))) : ℂ) * w, ?_, ?_⟩
  · rw [norm_mul, Circle.norm_coe, one_mul]
  have hθ : 2 * π / P l * (s + e i) = θ + q * (2 * π) := by
    rw [hq]
    simp only [s]
    have := hP l
    field_simp
  have hexp : ∀ x : ℝ, (Circle.exp x : ℂ) * ((Circle.exp (-x) : ℂ) * w) = w := fun x => by
    rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero,
      Circle.coe_one, one_mul]
  show τ l (θ, w) = ((τ (j i) _).1, (τ (j i) _).2 - e i)
  rw [hji]
  simp only
  rw [hθ, hexp, hτ.add_int_mul, hq]
  exact Prod.ext rfl (by simp [P])

/-- The core of the tube of a strand is the strand. -/
theorem IsStrandTube.core (h : IsStrandTube E τ c tube) (hτ : IsLiftedTube E ρ τ) (i : Fin n)
    (s : ℝ) : tube i (s, 0) = E.curve 0 i s := by
  obtain ⟨j, e, he, ht⟩ := h.exists_eq i
  set P : ℝ := (Function.minimalPeriod E.next (cycleMin E.next j) : ℝ)
  have hP : P ≠ 0 := Nat.cast_ne_zero.2 (minimalPeriod_pos E.next _).ne'
  rw [ht, mul_zero, hτ.core, closedLift,
    show P / (2 * π) * (2 * π / P * (s + e)) = s + e by field_simp, E.curve_add_int, he]
  exact Prod.ext rfl (by simp)

/-- The tube of the next strand continues the tube of a strand one level higher. -/
theorem IsStrandTube.add_one (h : IsStrandTube E τ c tube) (hτ : IsLiftedTube E ρ τ) (i : Fin n)
    (s : ℝ) (w : ℂ) : tube i (s + 1, w) =
      ((tube (E.next i) (s, w)).1, (tube (E.next i) (s, w)).2 + 1) := by
  obtain ⟨j, e, he, ht⟩ := h.exists_eq i
  obtain ⟨j', e', he', ht'⟩ := h.exists_eq (E.next i)
  have h1 : (E.next ^ (e + 1)) (cycleMin E.next j) = E.next i := by
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, he]
  have hdiff : (E.next ^ (-e' + (e + 1))) (cycleMin E.next j) = cycleMin E.next j' := by
    rw [zpow_add, Equiv.Perm.mul_apply, h1, ← he', ← Equiv.Perm.mul_apply, ← zpow_add,
      neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  obtain rfl : j = j' :=
    eq_of_sameCycle_base (existsUnique_sameCycle_cycleMin E.next) ⟨_, hdiff⟩
  obtain ⟨q, hq⟩ := minimalPeriod_dvd_of_zpow_apply E.next _ hdiff
  set P : ℝ := (Function.minimalPeriod E.next (cycleMin E.next j) : ℝ)
  have hP : P ≠ 0 := Nat.cast_ne_zero.2 (minimalPeriod_pos E.next _).ne'
  have he1 : (e : ℝ) + 1 = e' + q * P := by
    have := congrArg (fun x : ℤ => (x : ℝ)) hq
    push_cast at this
    linarith
  set x := 2 * π / P * (s + e') with hx
  have hx1 : 2 * π / P * (s + 1 + e) = x + q * (2 * π) := by
    rw [hx, show s + 1 + (e : ℝ) = s + e' + q * P by linarith]
    field_simp
  have hexp : Circle.exp (c j * (x + q * (2 * π))) = Circle.exp (c j * x) :=
    Circle.exp_eq_exp.2 ⟨c j * q, by push_cast; ring⟩
  rw [ht, ht', hx1, hexp, hτ.add_int_mul]
  exact Prod.ext rfl (by simp only; linarith)

/-- A tube of a strand stays inside the radius of the lifted tubes. -/
theorem IsStrandTube.norm_lt (h : IsStrandTube E τ c tube) (hτ : IsLiftedTube E ρ τ) (i : Fin n)
    (p : ℝ × ℂ) : ‖(tube i p).1‖ < ρ := by
  obtain ⟨j, e, -, ht⟩ := h.exists_eq i
  obtain ⟨s, w⟩ := p
  rw [ht]
  exact hτ.norm_lt j _

/-- The tubes of the strands are embedded. -/
theorem IsStrandTube.injective (h : IsStrandTube E τ c tube) (hτ : IsLiftedTube E ρ τ) (i i' : Fin n)
    (p p' : ℝ × ℂ) (hp : tube i p = tube i' p') : i = i' ∧ p = p' := by
  obtain ⟨j, e, he, ht⟩ := h.exists_eq i
  obtain ⟨j', e', he', ht'⟩ := h.exists_eq i'
  obtain ⟨s, w⟩ := p
  obtain ⟨s', w'⟩ := p'
  rw [ht, ht', Prod.mk.injEq] at hp
  obtain ⟨rfl, hw, l, hl⟩ := hτ.injective j j' _ _ (e' - e) (Prod.ext hp.1.symm (by
    rw [Int.cast_sub]
    linarith [hp.2]))
  set P : ℝ := (Function.minimalPeriod E.next (cycleMin E.next j) : ℝ)
  have hP : P ≠ 0 := Nat.cast_ne_zero.2 (minimalPeriod_pos E.next _).ne'
  simp only at hw hl
  have hexp : Circle.exp (c j * (2 * π / P * (s + e))) = Circle.exp (c j * (2 * π / P * (s' + e'))) :=
    Circle.exp_eq_exp.2 ⟨c j * l, by push_cast; linear_combination (c j : ℝ) * hl⟩
  rw [hexp] at hw
  obtain rfl : w = w' := mul_left_cancel₀ (Circle.coe_ne_zero _) hw
  -- compare the heights over the whole turns
  have hh := hτ.add_int_mul j (2 * π / P * (s' + e'))
    ((Circle.exp (c j * (2 * π / P * (s' + e'))) : ℂ) * w) l
  rw [← sub_eq_iff_eq_add'.1 hl, ← hexp] at hh
  have h2 := congrArg Prod.snd hh
  simp only at h2
  have hlP : (l : ℝ) * P = e - e' := by
    rw [← hexp] at hp
    linarith [hp.2, h2]
  have hs : s = s' := by
    have h3 : s + e = s' + e' + l * P := by
      field_simp at hl
      nlinarith [hl, Real.pi_pos]
    linarith
  refine ⟨?_, Prod.ext hs rfl⟩
  have hq : e = e' + l * (Function.minimalPeriod E.next (cycleMin E.next j) : ℤ) :=
    Int.cast_injective (α := ℝ) (by push_cast; linarith [hlP])
  rw [← he, ← he', hq, zpow_add, Equiv.Perm.mul_apply, mul_comm l, zpow_mul, zpow_natCast]
  exact congrArg (E.next ^ e')
    (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (pow_minimalPeriod_apply E.next _) l)

/-- The tubes of the strands are smooth. -/
theorem IsStrandTube.contDiff (h : IsStrandTube E τ c tube) (hτ : IsLiftedTube E ρ τ) (i : Fin n) :
    ContDiff ℝ ∞ (tube i) := by
  obtain ⟨j, e, -, ht⟩ := h.exists_eq i
  rw [show tube i = fun p : ℝ × ℂ => _ from funext fun p => ht p.1 p.2]
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℂ =>
      2 * π / (Function.minimalPeriod E.next (cycleMin E.next j) : ℝ) * (p.1 + e) :=
    contDiff_const.mul (contDiff_fst.add contDiff_const)
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℂ => τ j
      (2 * π / (Function.minimalPeriod E.next (cycleMin E.next j) : ℝ) * (p.1 + e),
        (Circle.exp (c j * (2 * π / Function.minimalPeriod E.next (cycleMin E.next j) * (p.1 + e))) :
          ℂ) * p.2) := by
    refine (hτ.contDiff j).comp (hθ.prodMk (ContDiff.mul ?_ contDiff_snd))
    simp only [Circle.coe_exp]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hθ)).mul contDiff_const).cexp
  exact hg.fst.prodMk (hg.snd.sub contDiff_const)

/-- The tubes of the strands are positive. -/
theorem IsStrandTube.det_pos (h : IsStrandTube E τ c tube) (hτ : IsLiftedTube E ρ τ) (i : Fin n)
    (p : ℝ × ℂ) : 0 < ((fderiv ℝ (tube i) p).comp
      (ContinuousLinearEquiv.prodComm ℝ ℂ ℝ : ℂ × ℝ →L[ℝ] ℝ × ℂ)).det := by
  obtain ⟨j, e, -, ht⟩ := h.exists_eq i
  set P : ℝ := (Function.minimalPeriod E.next (cycleMin E.next j) : ℝ)
  have hP : 0 < P := Nat.cast_pos.2 (minimalPeriod_pos E.next _)
  set a : ℝ := 2 * π / P
  have ha : 0 < a := div_pos Real.two_pi_pos hP
  set g : ℝ × ℂ → ℝ × ℂ := fun q =>
    (a * (q.1 + e), (Circle.exp (c j * (a * (q.1 + e))) : ℂ) * q.2)
  set u : ℂ := (Circle.exp (c j * (a * (p.1 + e))) : ℂ)
  set b : ℂ := ((c j * a : ℝ) : ℂ) * Complex.I
  have hg : HasFDerivAt g ((a • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (u • ContinuousLinearMap.snd ℝ ℝ ℂ +
        p.2 • (u * b) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)))) p := by
    refine HasFDerivAt.prodMk ((hasFDerivAt_fst.add_const (e : ℝ)).const_mul a) ?_
    have h1 : HasFDerivAt (fun q : ℝ × ℂ => (Circle.exp (c j * (a * (q.1 + e))) : ℂ))
        ((u * b) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ))) p := by
      have h0 := ((Complex.ofRealCLM.hasFDerivAt.comp p
        (((hasFDerivAt_fst (p := p)).add_const (e : ℝ)).const_mul a |>.const_mul (c j : ℝ))).mul_const
          Complex.I).cexp
      refine (h0.congr_of_eventuallyEq ?_).congr_fderiv ?_
      · exact Eventually.of_forall fun q => by
          simp only [Circle.coe_exp, comp_apply, Complex.ofRealCLM_apply]
      · refine ContinuousLinearMap.ext fun v => ?_
        simp only [u, b, Circle.coe_exp, comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
          _root_.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst']
        push_cast
        ring
    exact h1.mul hasFDerivAt_snd
  have hτd : DifferentiableAt ℝ (fun q => angleCoords (τ j q)) (g p) :=
    (angleCoords.contDiff.comp (hτ.contDiff j)).differentiable (by simp) _
  have htube : HasFDerivAt (tube i) ((angleCoords.symm : ℝ × ℂ →L[ℝ] ℂ × ℝ).comp
      ((fderiv ℝ (fun q => angleCoords (τ j q)) (g p)).comp
        (fderiv ℝ g p))) p := by
    have he : tube i = fun q => angleCoords.symm (angleCoords (τ j (g q))) - ((0 : ℂ), (e : ℝ)) :=
      funext fun q => by
        rw [angleCoords.symm_apply_apply, ← Prod.mk.eta (p := q), ht]
        exact Prod.ext (by simp [g, a, P]) (by simp [g, a, P])
    rw [he]
    exact ((angleCoords.symm : ℝ × ℂ →L[ℝ] ℂ × ℝ).hasFDerivAt.comp p
      (hτd.hasFDerivAt.comp p hg.differentiableAt.hasFDerivAt)).sub_const _
  rw [htube.fderiv]
  set D := fderiv ℝ (fun q => angleCoords (τ j q)) (g p)
  have hDg : 0 < (fderiv ℝ g p).det := by
    rw [hg.fderiv]
    refine lt_of_lt_of_eq ha ((Manifold3.det_eq_det_matrix _).trans ?_).symm
    have hu : u.re * u.re + u.im * u.im = 1 := by
      have := Circle.normSq_coe (Circle.exp (c j * (a * (p.1 + e))))
      rwa [Complex.normSq_apply] at this
    rw [Matrix.det_fin_three]
    simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
      Manifold3.realComplexBasis_two, Manifold3.realComplexBasis_repr_zero,
      Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two]
    linear_combination a * hu
  let S : (ℝ × ℂ) ≃ₗ[ℝ] ℝ × ℂ := (LinearEquiv.smulOfUnit (Units.mk0 (2 * π)
    Real.two_pi_pos.ne')⁻¹).prodCongr (LinearEquiv.refl ℝ ℂ)
  have hS : 0 < LinearMap.det (S : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ) := by
    show 0 < LinearMap.det (((2 * π)⁻¹ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).prodMap
      (LinearMap.id : ℂ →ₗ[ℝ] ℂ))
    rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id]
    simp [Real.pi_pos]
  set W : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ :=
    ((D.comp (fderiv ℝ g p)) : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ).comp (S : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ)
  have hW : 0 < LinearMap.det W := by
    rw [LinearMap.det_comp]
    refine mul_pos ?_ hS
    show 0 < LinearMap.det ((D : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ).comp (fderiv ℝ g p : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ))
    rw [LinearMap.det_comp]
    exact mul_pos (hτ.det_pos j _) hDg
  refine lt_of_lt_of_eq hW (((LinearMap.det_conj W angleCoords.symm.toLinearEquiv).symm.trans ?_))
  congr 1
  refine LinearMap.ext fun v => ?_
  show angleCoords.symm (D (fderiv ℝ g p (S (angleCoords v)))) =
    angleCoords.symm (D (fderiv ℝ g p (v.2, v.1)))
  rw [show S (angleCoords v) = (v.2, v.1) from ?_]
  refine Prod.ext ?_ rfl
  show (2 * π)⁻¹ • (2 * π * v.2) = v.2
  rw [smul_eq_mul, inv_mul_cancel_left₀ Real.two_pi_pos.ne']

end FloerLinks.GrigsbyNi

end
