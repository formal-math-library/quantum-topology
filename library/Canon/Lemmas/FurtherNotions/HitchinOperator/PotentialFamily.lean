/-
The functions of order zero of Hitchin's operators and the variations of the densities.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Potential
import Canon.Lemmas.FurtherNotions.HitchinOperator.PrimitiveReal

/-!
# The functions of order zero and the variations of the densities

Where closed one-forms on the irreducible locus of a moduli space are exact the functions of order
zero of Hitchin's operators can be chosen such that their real parts are the derivatives, in the
coordinate directions of Teichmüller space, of the logarithms of the densities, up to constants.

## Main results

* `FurtherNotions.HitchinOperator.exists_isPotentialFamily_re`
-/

open FurtherTheory.Faithful QuantumRep.SUn Disproofs
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.HitchinOperator

variable {g n N r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ} (hφ : IsDensityFamily Q C r φ)

include hφ

/-- The complex structures and the densities over the coordinate space of Teichmüller space, in a
Hamiltonian frame. -/
theorem isHamiltonianFamily_moduli {ι : Type*} [Fintype ι]
    {H : ι → irreducibleModuli g n d → ℝ}
    {X Y : ι → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
    {W : ι → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
    (hF : letI := Q.charted; letI := Q.isManifold;
      IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H X Y W) (a : Fin N) :
    letI := Q.charted; letI := Q.isManifold
    IsHamiltonianFamily Q.projIrr Q.θ (curvatureMap Q) H X Y W
      (fun y m => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m)
      (fun y => coordVariation Q C y a) φ
      (fun y m => deriv (fun τ : ℝ => φ (y + τ • EuclideanSpace.single a 1) m) 0)
      (EuclideanSpace.single a 1) := by
  let := Q.charted
  let := Q.isManifold
  have hJ := fun i j => contMDiff_dFunction_complexStructure
    (hasHolomorphicFamilies_charted Q.toPrequantumModuli) C.isTeichmullerPoint_lift C.contDiff_lift
    (hF.contMDiff_function j) (hF.contMDiff_dual i)
  exact
    { frame := hF
      contMDiff_form := contMDiff_curvatureMap_dual hF
      contMDiff_complexStructure := hJ
      contMDiff_variation := contMDiff_coordVariation hF hJ a
      contMDiff_density := hφ.contMDiff
      contMDiff_deriv_density := contMDiff_lineDeriv_family hφ.contMDiff _
      isLinearMap := fun y m => isLinearMap_complexStructure (C.isTeichmullerPoint_lift y) m
      sq := fun y m => (Q.complexStructureData (C.lift y) (C.isTeichmullerPoint_lift y) m).2.1
      hasDerivAt_complexStructure := fun y m v =>
        hasDerivAt_coordVariation (differentiable_complexStructure hF hJ) y a m v
      hasDerivAt_density := fun y m => by
        have h1 : ContDiff ℝ ∞ fun y => φ y m := contMDiff_iff_contDiff.1
          (hφ.contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := m))))
        have h2 : ContDiff ℝ ∞ fun τ : ℝ => φ (y + τ • EuclideanSpace.single a 1) m :=
          h1.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
        exact (h2.differentiable (by simp) 0).hasDerivAt }

/-- The holomorphic charts of the moduli space with the density, without variation. -/
theorem isHitchinChart_zero (y : EuclideanSpace ℝ (Fin N))
    {c : OpenPartialHomeomorph (irreducibleModuli g n d) (Fin r → ℂ)}
    (hc : letI := Q.charted; IsHolomorphicChart (𝓡 (moduliDim g n))
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y)) c) :
    letI := Q.charted; letI := Q.isManifold
    IsHitchinChart (curvatureMap Q)
      (fun m => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m) 0 (φ y) 0
      (Nat.gcd n d.val) c 0 := by
  let := Q.charted
  let := Q.isManifold
  have h0 : ∀ B : (Fin r → ℂ) → (Fin r → ℂ) →L[ℝ] (Fin r → ℂ) →L[ℝ] ℝ, ∀ x a b,
      variationMatrix B 0 x a b = 0 := fun B x a b => by simp [variationMatrix]
  exact hc.isHitchinChart (isKahlerForm_form Q (C.isTeichmullerPoint_lift y)) (fun _ _ _ => rfl)
    (hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) contMDiff_const
    (fun x hx => hφ.levi_logDensity y _ _ (hc.isHolomorphicParam hx))
    { contDiffOn := fun _ _ => contDiffOn_const
      symm := fun _ _ => rfl
      holomorphic := fun x _ a b e => by simp [typePart]
      variation := fun x _ v e => by simp [h0] } fun x _ e => by simp [h0, typePart]

/-- **The functions of order zero of Hitchin's operators** can be chosen such that their real parts
are the variations of the logarithms of the densities, up to constants, where closed one-forms are
exact. -/
theorem exists_isPotentialFamily_re [PreconnectedSpace (irreducibleModuli g n d)]
    (hr : moduliDim g n = 2 * r)
    (hexact : letI := Q.charted
      letI := Q.isManifold
      ∀ γ : (m : irreducibleModuli g n d) → TangentSpace (𝓡 (moduliDim g n)) m [⋀^Fin 1]→L[ℝ] ℝ,
        Manifold.IsSmoothForm (𝓡 (moduliDim g n)) γ →
        Manifold.extDeriv (𝓡 (moduliDim g n)) γ = 0 → ∃ f : irreducibleModuli g n d → ℝ,
          ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ f ∧
            ∀ m w, mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ) f m w = γ m ![w]) :
    letI := Q.charted
    ∃ ψ, IsPotentialFamily Q C r φ ψ ∧ ∀ y a m v,
      (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) (ψ y a) m v).re =
        rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, ℝ)
          (fun m => deriv (fun τ : ℝ => φ (y + τ • EuclideanSpace.single a 1) m) 0) m v := by
  let := Q.charted
  let := Q.isManifold
  have := t2Space_moduli (g := g) (n := n) (d := d)
  obtain ⟨q, H, hH, h0, -⟩ := exists_functions_twistModuli Q
  obtain ⟨X, Y, W, hF⟩ := exists_isHamiltonianFrame Q hH h0
  have hfam := fun a : Fin N => isHamiltonianFamily_moduli hφ hF a
  have key := fun a => (hfam a).exists_primitive (κ := Fin r) (l := Nat.gcd n d.val)
    (isCircleConnection Q.toPrequantumModuli) (surjective_projIrr Q) (Ω₀ := Q.symplecticForm)
    Q.curvature (fun _ _ _ => rfl) (fun y m => by
      obtain ⟨c, hmc, hc⟩ := exists_isHolomorphicChart
        (HasHolomorphicCoordinates.hasHolomorphicFunctionsAt
          (hasHolomorphicFamilies_charted Q.toPrequantumModuli).hasHolomorphicCoordinates
            (C.isTeichmullerPoint_lift y) m) (finrank_euclideanSpace_fin.trans hr)
      exact ⟨c, hmc, isHitchinChart_zero hφ y hc⟩) fun γ hγ hγ' => by
        obtain ⟨f, hf, hfγ⟩ := hexact γ hγ hγ'
        exact ⟨f, hf.mdifferentiable (by simp), hfγ⟩
  choose F hFs hF' using key
  have hFy : ∀ y a, ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ (F a y) := fun y a =>
    (hFs a).comp (f := fun m : irreducibleModuli g n d => (y, m))
      (contMDiff_const.prodMk contMDiff_id)
  refine ⟨fun y a m => 2 * F a y m, ⟨fun a => contMDiff_complex_mul contMDiff_const (hFs a),
    fun y a c G hc hG x hx b => ?_⟩, fun y a m v => ?_⟩
  · have h1 := (hfam a).typePart_primitive (isCircleConnection Q.toPrequantumModuli)
      (surjective_projIrr Q) (Ω₀ := Q.symplecticForm) Q.curvature (fun _ _ _ => rfl)
      (isHitchinChart_zero hφ y hc) (hFy y a) (hF' a y)
      (μ := fun a b x => variationMatrix (chartForm (curvatureMap Q) c) G x a b)
      ((isKahlerForm_form Q (C.isTeichmullerPoint_lift y)).contDiffOn_variationMatrix
        (fun _ _ _ => rfl) hc hG.contDiffOn) hG.variation hx b
    have h2 : DifferentiableAt ℝ (fun x => F a y (c.symm x)) x :=
      ((hFy y a).contMDiffAt.comp _ (hc.contMDiffOn_symm.contMDiffAt
        (c.open_target.mem_nhds hx))).contDiffAt.differentiableAt (by simp)
    have h3 : ∀ v, fderiv ℝ (fun x => 2 * F a y (c.symm x)) x v =
        2 * fderiv ℝ (fun x => F a y (c.symm x)) x v := fun v => by
      rw [(h2.hasFDerivAt.const_mul (2 : ℂ)).fderiv]
      rfl
    rw [typePart, h3, h3]
    rw [typePart] at h1
    linear_combination 2 * h1
  · have h1 := re_sum_connVariation (hfam a) (eq_zero_of_curvatureMap Q) y m v
    have h2 : rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) (fun m => 2 * F a y m) m v =
        2 * rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) (F a y) m v :=
      congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ => L v)
        ((ContinuousLinearMap.mul ℝ ℂ 2).hasMFDerivAt.comp m
          ((hFy y a).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [h2, hF', ← Complex.ofReal_ofNat, Complex.re_ofReal_mul, h1]
    ring

end FurtherNotions.HitchinOperator

end
