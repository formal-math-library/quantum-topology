/-
Residues of functions with given periods and the symplectic form of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Compatible
import Canon.Lemmas.FurtherProofs.LaszloSection.VacuumForm
import Canon.QuantumRep.SUn.Representation

/-!
# The residue pairing and the symplectic form

On the conjugate of the curve of a point of Teichmüller space two matrix functions, holomorphic off
the marked point, have the periods of two cocycles of a unitary representation.  The residue of
their expansions at the marked point is the pairing of the cocycles on the relator.  For tangent
cocycles of an irreducible representation it is a multiple of the symplectic form of the moduli
space at the tangent vectors of the cocycles.

## Main results

* `FurtherProofs.LaszloSection.residueForm_eq_sum`
* `FurtherProofs.LaszloSection.residueForm_eq_form`
-/

open FurtherTheory.Faithful FlatConnection LaszloLoops LaszloRoute Matrix QuantumRep.SUn
open Filter Topology
open scoped Manifold MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherProofs.LaszloSection

variable {g N : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- The coefficient of a one-form on the conjugate curve is given by the integrals over small
circles round the marked point. -/
theorem coeff_zero_eq_of_circleIntegral (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {F : ℂ → ℂ}
    (hF : IsHolomorphicOffOrbit (mirrorMarking h) F) {c : LaurentSeries ℂ}
    (hc : c.IsExpansionAtZero fun s => s * F (Complex.I + s)) {a : ℂ}
    (ha : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∮ z in C(Complex.I, ε), F z = 2 * π * Complex.I * a) :
    c.coeff 0 = a := by
  have h3 : LaurentSeries.IsExpansionAtZero (HahnSeries.single (-1) (1 : ℂ) * c)
      fun s => F (Complex.I + s) := by
    refine ((LaurentSeries.isExpansionAtZero_monomial (-1) 1).mul_series hc).of_eventuallyEq ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Pi.mul_apply, one_mul, _root_.zpow_neg_one, inv_mul_cancel_left₀ hs]
  obtain ⟨Y, _, _, Q, _, _, _, hQ⟩ := exists_isUniformisation_mirrorMarking hg hh
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_nhdsWithin_iff.1 hQ.eventually_notMem_markedOrbit)
  have hO : IsOpen ({z : ℂ | 0 < z.im} \ markedOrbit (mirrorMarking h)) := by
    rw [← offMarked_mirrorHom hg hh]
    exact isOpen_offMarked (isProperCocompact_mirrorHom hg hh)
  have h5 : TopologicalRecursion.HasCircleResidue (fun s => F (Complex.I + s)) 0 a := by
    filter_upwards [ha, Ioo_mem_nhdsGT hδ] with ε h5 hε
    have h7 : (∮ s in C(0, ε), F (Complex.I + s)) = ∮ z in C(Complex.I, ε), F z := by
      simp only [circleIntegral, deriv_circleMap, circleMap, zero_add]
    refine ⟨ContinuousOn.circleIntegrable hε.1.le fun s hs => ?_, h7.trans h5⟩
    have hs' := h4 s (Metric.sphere_subset_closedBall.trans
      (Metric.closedBall_subset_ball hε.2) hs) (ne_of_mem_of_not_mem hs (by simp [hε.1.ne]))
    exact ((hF.differentiableAt (hO.mem_nhds hs')).comp s
      (by fun_prop)).continuousAt.continuousWithinAt
  have h8 := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (x := c) (a := 0) (b := -1)
  rw [zero_add, one_mul] at h8
  rw [← h8, ← h3.residue_eq, h5.residue_eq]

variable {U : FreeGroup (Fin g × Fin 2) →* specialUnitaryGroup (Fin N) ℂ}
  {c c' : FreeGroup (Fin g × Fin 2) → Matrix (Fin N) (Fin N) ℂ}

/-- **The residue pairing** of two matrix functions with the periods of two skew-Hermitian cocycles
of a representation is the pairing of the cocycles on the relator. -/
theorem residueForm_eq_sum (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hU : ∀ A, (U (FreeGroup.mk (surfaceWord g))).1 * A = A * (U (FreeGroup.mk (surfaceWord g))).1)
    (hc : ∀ v w, c (v * w) = c v + (U v).1 * c w * star (U v).1)
    (hc' : ∀ v w, c' (v * w) = c' v + (U v).1 * c' w * star (U v).1)
    (hs : ∀ w, star (c w) = -c w) (hs' : ∀ w, star (c' w) = -c' w)
    (hr : c (FreeGroup.mk (surfaceWord g)) = 0) (hr' : c' (FreeGroup.mk (surfaceWord g)) = 0)
    {X X' : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    (hX : IsPeriodExpansion h (fun x => (U (.of x)).1) (fun x => c (.of x)) X)
    (hX' : IsPeriodExpansion h (fun x => (U (.of x)).1) (fun x => c' (.of x)) X') :
    residueForm X X' = -(4 * π * Complex.I) *
      (let P := fun l => FreeGroup.mk ((surfaceWord g).take l)
      1 / (16 * π ^ 2) * (∑ l ∈ Finset.range (surfaceWord g).length,
        (c (P l) * c' (P (l + 1)) - c' (P l) * c (P (l + 1))).trace).re : ℝ) := by
  obtain ⟨α, hα, hX⟩ := hX
  obtain ⟨β, hβ, hX'⟩ := hX'
  have hO : IsOpen ({z : ℂ | 0 < z.im} \ markedOrbit (mirrorMarking h)) := by
    rw [← offMarked_mirrorHom hg hh]
    exact isOpen_offMarked (isProperCocompact_mirrorHom hg hh)
  have hd : DifferentiableOn ℂ α ({z : ℂ | 0 < z.im} \ markedOrbit (mirrorMarking h)) :=
    differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => hα.isHolomorphicOffOrbit i j
  have hF : IsHolomorphicOffOrbit (mirrorMarking h) fun z => (β z * deriv α z).trace := by
    have h2 := fun i => differentiableOn_pi.1 (differentiableOn_pi.1 (hd.deriv hO) i)
    simp only [IsHolomorphicOffOrbit, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ =>
      (hβ.isHolomorphicOffOrbit i j).fun_mul (h2 j i)
  refine coeff_zero_eq_of_circleIntegral hg hh hF ?_ ?_
  · obtain ⟨Y, _, _, P, _, _, _, hP⟩ := exists_isUniformisation_mirrorMarking hg hh
    have h3 : IsMatrixExpansion (eulerMatrix X) fun s => s • deriv α (Complex.I + s) := by
      intro i j
      refine (hX i j).eulerDerivation.of_eventuallyEq ?_
      filter_upwards [hP.eventually_notMem_markedOrbit] with s hs
      have h4 := (hd.differentiableAt (hO.mem_nhds hs)).hasDerivAt
      change s * deriv (fun s => α (Complex.I + s) i j) s = s * deriv α (Complex.I + s) i j
      rw [deriv_comp_const_add (f := fun z => α z i j),
        (hasDerivAt_pi.1 (hasDerivAt_pi.1 h4 i) j).deriv]
    refine (isExpansionAtZero_trace (h3.mul hX')).of_eventuallyEq (.of_forall fun s => ?_)
    beta_reduce
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]
  · filter_upwards [circleIntegral_trace_mul_deriv hg hh hU hc' hc hr' hr hβ hα] with ε h2
    have h3 (s : ℝ) : (1 / 2 * s : ℂ) =
        2 * π * Complex.I * (-(4 * π * Complex.I) * (1 / (16 * π ^ 2) * s : ℝ)) := by
      have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast
      field_simp
      rw [Complex.I_sq]
      ring
    refine h2.trans ((congrArg (1 / 2 * ·) (Complex.ext (Complex.ofReal_re _).symm ?_)).trans
      (h3 _))
    refine (Complex.conj_eq_iff_im.1 ?_).trans (Complex.ofReal_im _).symm
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, star_sub,
      star_mul, star_mul, hs, hs', hs, hs', neg_mul_neg, neg_mul_neg, Matrix.trace_sub,
      Matrix.trace_sub]
    exact congrArg₂ (· - ·) (Matrix.trace_mul_comm _ _) (Matrix.trace_mul_comm _ _)

/-- **The residue pairing is the symplectic form.** -/
theorem residueForm_eq_form (Q : QuantumModuli g N 0) (hh : IsTeichmullerPoint h)
    {ρ : IrreducibleRep g N 0} : letI := Q.charted
    ∀ L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g N)), IsTangentMap ρ L →
      ∀ (c c' : ρ.tangentCocycles) (X X' : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)),
        IsPeriodExpansion h (Rep.value ρ.1) (fun x => c.1 (FreeGroup.of x)) X →
        IsPeriodExpansion h (Rep.value ρ.1) (fun x => c'.1 (FreeGroup.of x)) X' →
          residueForm X X' = -(2 * π * Complex.I) * Q.form ρ.toModuli (L c) (L c') := by
  let := Q.charted
  intro L hL c c' X X' hX hX'
  have hN : (ampleMultiple N 0 : ℝ) = 1 := by
    rw [ampleMultiple, ZMod.val_zero, Nat.gcd_zero_right, Nat.div_self Q.rank_pos, Nat.cast_one]
  have h1 : Q.form ρ.toModuli (L c) (L c') = 2 * atiyahBottPairing c c' := by
    refine (IsAtiyahBottForm.apply_tangentMap hL Q.symplecticForm_eq c c').trans ?_
    rw [hN, mul_one]
  have h2 : Rep.value ρ.1 = fun x => (FreeGroup.lift (fun x => ρ.1.1 (some x)) (.of x)).1 := by
    funext x
    simp [Rep.value]
  have h3 : residueForm X X' = -(4 * π * Complex.I) * atiyahBottPairing c c' :=
    residueForm_eq_sum (U := FreeGroup.lift fun x => ρ.1.1 (some x)) Q.two_le_genus hh (fun A => by
      rw [show ((FreeGroup.lift fun x => ρ.1.1 (some x)) _).1 = _ from ρ.holonomy_relator]
      simp [specialUnitaryCentre]) c.2.2.1 c'.2.2.1 (fun w => (c.2.1 w).1) (fun w => (c'.2.1 w).1)
        c.2.2.2 c'.2.2.2 (h2 ▸ hX) (h2 ▸ hX')
  rw [h3, h1]
  push_cast
  ring

end FurtherProofs.LaszloSection
