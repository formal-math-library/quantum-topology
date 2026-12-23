/-
Non-degenerate critical points with strong marking.
-/
import Canon.Lemmas.InstantonFloer.Webs.SliceHessian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.BundleFrame

/-!
# The Hessian with strong marking

A parallel section of the adjoint bundle of a marked connection gives an automorphism of the marked
connection, which is trivial only if the section vanishes: in each fibre the unit quaternion
`(1 + n) / (1 - n)`, where `n` is the imaginary quaternion of the value of the section.  With strong
marking there are no automorphisms other than the identity.  So a critical point is then
non-degenerate exactly if the Hessian has no kernel among the one-forms in Coulomb gauge, which are
the tangent vectors of the space of marked connections up to isomorphism.

## Main results

* `InstantonWeb.MarkedConnection.eq_zero_of_covDeriv_eq_zero`: parallel sections.
* `InstantonWeb.MarkedConnection.isNondegenerate_iff`: non-degenerate critical points.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set InstantonWeb.FlatModel GaugeAnalysis FarTopology.Excision.ParallelFrame
open FurtherProofs.InstantonKnot FurtherProofs.InstantonKnot.Official

noncomputable section

namespace InstantonWeb

/-- The unit quaternion `(1 + n) / (1 - n)` of the imaginary quaternion `n` of a skew map. -/
private def cayley (a : End3) : ℍ[ℝ] := (1 + spinValue a) * (1 - spinValue a)⁻¹

private theorem one_sub_ne (a : End3) : (1 - spinValue a : ℍ[ℝ]) ≠ 0 := fun h => by
  have := congrArg QuaternionAlgebra.re h
  simp [spin_re] at this

private theorem norm_cayley (a : End3) : ‖cayley a‖ = 1 := by
  have h : (1 + spinValue a : ℍ[ℝ]) = star (1 - spinValue a) := by
    rw [star_sub, star_one, Quaternion.star_eq_neg.2 (spin_re a), sub_neg_eq_add]
  rw [cayley, norm_mul, norm_inv, h, norm_star]
  exact mul_inv_cancel₀ (norm_ne_zero_iff.2 (one_sub_ne a))

private theorem contDiff_cayley : ContDiff ℝ ∞ cayley := by
  have h : ContDiff ℝ ∞ spinValue := spinCLM.contDiff
  refine (contDiff_const.add h).mul (contDiff_iff_contDiffAt.2 fun a => ?_)
  have h1 := contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 _ (one_sub_ne a))
  rw [Ring.inverse_eq_inv'] at h1
  exact h1.comp a (contDiffAt_const.sub h.contDiffAt)

private theorem cayley_conj {p : ℍ[ℝ]} {T : End3} (hp : LiftsRotation p T) {a : End3}
    (ha : star a = -a) : cayley (T * a * star T) = p * cayley a * star p := by
  obtain ⟨h1, h2⟩ := unit_mul_star hp.1
  have h3 : (1 - p * spinValue a * star p : ℍ[ℝ]) = p * (1 - spinValue a) * star p := by
    rw [mul_sub, sub_mul, mul_one, h1]
  have h4 : (1 + p * spinValue a * star p : ℍ[ℝ]) = p * (1 + spinValue a) * star p := by
    rw [mul_add, add_mul, mul_one, h1]
  have h5 : star p = p⁻¹ := eq_inv_of_mul_eq_one_right h1
  rw [cayley, cayley, spinValue_conj hp ha, h3, h4, mul_inv_rev, mul_inv_rev, h5, inv_inv]
  simp only [mul_assoc]
  rw [← mul_assoc p⁻¹ p, ← h5, h2, one_mul]

private theorem derivation_cayley {R : Type*} [Ring R] {n m : R} (h : (1 - n) * m = 1)
    (h' : m * (1 - n) = 1) (b : R) :
    (1 + n) * - -(m * (n * b - b * n) * m) + (n * b - b * n) * m =
      (1 + n) * m * b - b * ((1 + n) * m) := by
  have e : m * (n * b - b * n) * m = m * b - b * m := by
    calc m * (n * b - b * n) * m = m * b * ((1 - n) * m) - m * (1 - n) * b * m := by noncomm_ring
      _ = m * b - b * m := by rw [h, h', mul_one, one_mul]
  rw [neg_neg, e]
  noncomm_ring

private theorem fderiv_cayley {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {γ : Z → End3}
    {z v : Z} (hγ : DifferentiableAt ℝ γ z) (h1 : star (γ z) = -γ z) {b : End3} (hb : star b = -b)
    (h : fderiv ℝ γ z v = γ z * b - b * γ z) :
    fderiv ℝ (fun r => cayley (γ r)) z v =
      cayley (γ z) * spinValue b - spinValue b * cayley (γ z) := by
  have hs : HasFDerivAt (fun r => spinValue (γ r)) (spinCLM.comp (fderiv ℝ γ z)) z :=
    spinCLM.hasFDerivAt.comp z hγ.hasFDerivAt
  have hi := (hasFDerivAt_inv' (𝕜 := ℝ) (one_sub_ne (γ z))).comp z (hs.const_sub 1)
  have hm := (hs.const_add 1).mul' hi
  have hd : spinCLM (fderiv ℝ γ z v) =
      spinValue (γ z) * spinValue b - spinValue b * spinValue (γ z) := by
    rw [h, spinCLM_apply, spin_bracket h1 hb]
  refine (congrArg (fun T : Z →L[ℝ] ℍ[ℝ] => T v) hm.fderiv).trans ?_
  have hx := mul_inv_cancel₀ (one_sub_ne (γ z))
  have hx' := inv_mul_cancel₀ (one_sub_ne (γ z))
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    _root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, smul_eq_mul, hd, cayley, Function.comp_apply, map_neg]
  exact derivation_cayley hx hx' _

private theorem spinValue_eq_zero_of_conjTurn {a : End3} (h : conjTurn (cayley a) = 1) :
    spinValue a = 0 := by
  have h1 := liftsRotation_conjTurn (norm_cayley a)
  rw [h] at h1
  have hx := inv_mul_cancel₀ (one_sub_ne a)
  rcases eq_or_neg_of_conj_eq h1.1 norm_one fun v => (h1.2 v).symm.trans (liftsRotation_one.2 v)
    with e | e
  · have h2 := congrArg (· * (1 - spinValue a)) e
    simp only [cayley, mul_assoc, hx, mul_one, one_mul] at h2
    rw [sub_eq_add_neg, add_right_inj] at h2
    exact (smul_eq_zero.1 ((two_smul ℝ _).trans
      (add_eq_zero_iff_eq_neg.2 h2))).resolve_left two_ne_zero
  · have h2 := congrArg (fun q : ℍ[ℝ] => (q * (1 - spinValue a)).re) e
    simp only [cayley, mul_assoc, hx, mul_one] at h2
    simp [spin_re] at h2
    linarith

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S}

/-- **Parallel sections.**  If a marked connection has no automorphism other than the identity, its
parallel sections vanish. -/
theorem MarkedConnection.eq_zero_of_covDeriv_eq_zero (c : MarkedConnection A U w)
    (h : ∀ τ, c.IsIso c τ → ∀ i, ∀ x ∈ A.domain i, τ i x = 1) {γ : FrameZeroForm A}
    (hγ : c.bundle.IsZeroForm γ) (h0 : ∀ i, ∀ x ∈ A.domain i, covDeriv c.form γ i x = 0) :
    γ = 0 := by
  obtain ⟨hs, hout, hskew, hnat⟩ := hγ
  have hc : ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y → A.chart i x = A.chart j y →
      γ j y = c.bundle.transition i j x y * γ i x * star (c.bundle.transition i j x y) :=
    fun i j x y hx hy he => by
      obtain ⟨V, ψ, hV, hxV, hVi, hψx, hVj, hψ, hch⟩ := A.exists_lift i j x hx.1 y hy.1 he
      have h1 := hnat i j V ψ ⟨hV, hVi, hVj, hψ, hch⟩ x hxV hx.2
      rw [hψx] at h1
      obtain ⟨q, hq⟩ := exists_lifts (c.bundle.isRotation i j x y hx hy he)
      rw [← h1, mul_assoc, (lifts_star hq).2, mul_one]
  set τ : FrameZeroForm A := fun i x => conjTurn (cayley (γ i x))
  have hτ (i : A.Index) (x : Coord n) : LiftsRotation (cayley (γ i x)) (τ i x) :=
    liftsRotation_conjTurn (norm_cayley _)
  have hiso : c.IsIso c τ := by
    refine ⟨⟨fun i => (contDiff_conjTurn.comp contDiff_cayley).comp_contDiffOn (hs i),
      fun i x _ => isRotation_of_lifts (hτ i x), fun i j x y hx hy he => ?_⟩,
      fun i x hx μ => ?_, fun p q x y => c.spin.lift p q x y * cayley (γ p.1 x), ?_, ?_, ?_⟩
    · obtain ⟨q, hq⟩ := exists_lifts (c.bundle.isRotation i j x y hx hy he)
      have h1 := lifts_mul (lifts_mul hq (hτ i x)) (lifts_star hq).1
      rw [← cayley_conj hq (hskew i x), ← hc i j x y hx hy he] at h1
      rw [eq_of_lifts (hτ j y) h1, mul_assoc, star_mul_self_of_lifts hq, mul_one]
    · have h1 : pderiv μ (γ i) x = γ i x * c.form i x μ - c.form i x μ * γ i x := by
        have h2 : pderiv μ (γ i) x + (c.form i x μ * γ i x - γ i x * c.form i x μ) = 0 :=
          congrFun (h0 i x hx) μ
        rw [eq_neg_of_add_eq_zero_left h2, neg_sub]
      have hd : DifferentiableAt ℝ (γ i) x :=
        ((hs i).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt (by simp)
      have hb := c.isConnection.2.2.1 i x μ
      have h2 := fderiv_conjTurn ((contDiff_cayley.differentiable (by simp) _).comp x hd)
        (spin_re _) (spin_re _) (fderiv_cayley hd (hskew i x) hb h1)
      rw [skewOf_spinValue hb] at h2
      change c.form i x μ * τ i x = τ i x * c.form i x μ - fderiv ℝ (τ i) x _
      rw [show fderiv ℝ (τ i) x (EuclideanSpace.single μ 1) = _ from h2]
      exact (sub_sub_cancel _ _).symm
    · intro p hp q hq x hx y hy he _
      exact lifts_mul (c.spin.liftsRotation p hp q hq x hx y hy he) (hτ _ _)
    · intro p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e1 e2 e3 _
      have h1 := c.spin.liftsRotation p hp p' hp' x hx x' hx' e1
      have h2 : cayley (γ p'.1 x') * c.spin.lift p p' x x' =
          c.spin.lift p p' x x' * cayley (γ p.1 x) := by
        rw [hc _ _ _ _ ((c.spin.isOpen_piece p hp).2 x hx).1
          ((c.spin.isOpen_piece p' hp').2 x' hx').1 e1, cayley_conj h1 (hskew _ _), mul_assoc,
          (unit_mul_star h1.1).2, mul_one]
      rw [mul_assoc, h2, ← mul_assoc, c.spin.lift_comp p hp p' hp' q' hq' x hx x' hx' y' hy' e1
        (e1.symm.trans e3), ← mul_assoc, c.spin.lift_comp p hp q hq q' hq' x hx y hy y' hy' e2
        (e2.symm.trans e3)]
    · intro p hp q hq V ψ hV
      exact ((c.spin.continuousOn_lift p hp q hq V ψ hV).mono fun r hr => ⟨hr.1, hr.2.1⟩).mul
        (contDiff_cayley.continuous.comp_continuousOn
          ((hs p.1).continuousOn.mono fun r hr => hV.2.1 hr.1.1))
  funext i x
  by_cases hx : x ∈ A.domain i
  · exact spinValue_eq_zero (hskew i x) (spinValue_eq_zero_of_conjTurn (h τ hiso i x hx))
  · exact hout i x hx

/-- **Non-degenerate critical points with strong marking.**  If a marked connection on a closed
oriented bifold that is a critical point of the perturbed Chern-Simons functional has no
automorphism other than the identity, it is non-degenerate exactly if the Hessian has no kernel
among the one-forms in Coulomb gauge. -/
theorem MarkedConnection.isNondegenerate_iff
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M] [BoundarylessManifold I M] {A : BifoldAtlas 3 I M S} (ho : A.IsOriented)
    {g : BifoldMetric A} {π : Perturbation A U w} {c : MarkedConnection A U w}
    (hc : c.form ∈ criticalForms g π c.spin)
    (h : ∀ τ, c.IsIso c τ → ∀ i, ∀ x ∈ A.domain i, τ i x = 1) :
    IsNondegenerate g π c.spin c.form ↔ ∀ b, c.bundle.IsOneForm b →
      (∀ i, ∀ x ∈ A.domain i, covAdjoint g c.form b i x = 0) →
      (∀ i, ∀ x ∈ A.domain i, starTwo g (covCurl c.form b) i x +
        π.gradientDeriv g c.spin c.form b i x = 0) → b = 0 :=
  (isNondegenerate_iff_coulomb ho hc).trans (and_iff_right fun _ hγ h0 =>
    c.eq_zero_of_covDeriv_eq_zero h hγ h0)

end InstantonWeb
