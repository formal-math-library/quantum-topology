import Canon.Lemmas.FurtherTheory.Faithful.Kernel.FlatRatio
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Global

/-!
# One formula for Hitchin's operators of all levels

Hitchin's operators over the moduli space are given, up to a factor that depends on the level, by
one second order operator and one function.

## Main results

* `FurtherTheory.Faithful.hasLevelFormula`: the formula, once the operators have the properties of
  the operators of Hitchin's connection.
-/

open FlatConnection QuantumRep.SUn Disproofs
open scoped Manifold ContDiff MatrixGroups Topology ComplexConjugate

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}

/-- The covariant derivative of a section at a point where it is holomorphic comes from a linear
form on the tangent space of the moduli space that is complex linear. -/
theorem exists_linearMap_of_isHolomorphicAt {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {hh : IsTeichmullerPoint h} {k : ℕ+} {s : IrrTotal Q → ℂ} {p : IrrTotal Q}
    (hs : Q.IsHolomorphicAt h hh k s p) :
    ∃ L : EuclideanSpace ℝ (Fin (moduliDim g n)) →ₗ[ℝ] ℂ,
      (∀ v, L (Q.dproj p v) = Q.cov k s p v) ∧
        ∀ w, L (Q.complexStructure h hh (Q.projIrr p) w) = Complex.I * L w := by
  obtain ⟨D, hD⟩ := exists_linearMap_cov k s p
  obtain ⟨P, hP⟩ := exists_linearMap_dproj (Q := Q) p
  obtain ⟨J, hJ⟩ := exists_linearMap_complexStructure (Q := Q) hh (Q.projIrr p)
  obtain ⟨S, hS⟩ := P.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun X => (Q.surjective_mfderiv_proj p X).imp fun v hv =>
      (hP v).trans hv)
  have hSP : ∀ w, P (S w) = w := fun w => LinearMap.congr_fun hS w
  have hker : ∀ v, P v = 0 → D v = 0 := fun v hv => by
    have h1 : Q.cov k s p v = Complex.I * Q.cov k s p 0 := hs 0 v (by
      rw [← hP, ← hP, ← hJ, hv, map_zero, map_zero])
    rw [hD, h1, ← hD, map_zero, mul_zero]
  have hL : ∀ v, D (S (P v)) = D v := fun v => by
    rw [← sub_eq_zero, ← map_sub]
    exact hker _ (by rw [map_sub, hSP, sub_self])
  refine ⟨D ∘ₗ S, fun v => ?_, fun w => ?_⟩
  · rw [← hP, LinearMap.comp_apply, hL, hD]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hD, hD]
    refine hs _ _ ?_
    rw [← hP, ← hP, hSP, hSP]

variable {H : Fin r → irreducibleModuli g n d → ℝ}
  {X Y : Fin r → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : Fin r → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  (hF : letI := Q.charted; letI := Q.isManifold;
    IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H X Y W)
  (hJ : letI := Q.charted; ∀ i j,
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => Q.dFunction (H j) q.2
        (Q.complexStructure (C.lift q.1) (C.isTeichmullerPoint_lift q.1) q.2 (Y i q.2)))

include hF

/-- The combinations of the Hamiltonian fields with the conjugates of the coefficients of Hitchin's
operator are of type `(0, 1)`. -/
theorem sum_conj_hitchinCoeff_mul {J' : irreducibleModuli g n d →
      EuclideanSpace ℝ (Fin (moduliDim g n)) → EuclideanSpace ℝ (Fin (moduliDim g n))}
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {m : irreducibleModuli g n d} {L : EuclideanSpace ℝ (Fin (moduliDim g n)) →ₗ[ℝ] ℂ}
    (hL : ∀ w, L (Q.complexStructure h hh m w) = Complex.I * L w) (i : Fin r) :
    ∑ j, conj (hitchinCoeff (curvatureMap Q) Y (fun m => Q.complexStructure h hh m) J' i j m) *
      L (X j m) = 0 := by
  let := Q.charted
  let := Q.isManifold
  have h1 : ∀ v, ∑ j, (curvatureMap Q m v (Y j m) : ℂ) * L (X j m) = L v := fun v => by
    conv_rhs => rw [← hF.sum_form_smul (eq_zero_of_curvatureMap Q m) v]
    simp only [map_sum, map_smul, Complex.real_smul]
  have h2 : ∀ v w, curvatureMap Q m v (Q.complexStructure h hh m w) =
      -curvatureMap Q m (Q.complexStructure h hh m v) w := fun v w => by
    have h3 : Q.complexStructure h hh m (Q.complexStructure h hh m w) = -w :=
      (Q.complexStructureData h hh m).2.1 w
    have h4 : ∀ v w, curvatureMap Q m v w = 2 * Real.pi * Q.form m v w := fun _ _ => rfl
    rw [h4, ← form_complexStructure Q h hh, h3, ← h4, map_neg]
  have h3 : ∀ j,
      conj (hitchinCoeff (curvatureMap Q) Y (fun m => Q.complexStructure h hh m) J' i j m) *
        L (X j m) = 2⁻¹ * ((curvatureMap Q m (J' m (Y i m)) (Y j m) : ℂ) * L (X j m)) +
          2⁻¹ * Complex.I * ((curvatureMap Q m (Q.complexStructure h hh m (J' m (Y i m)))
            (Y j m) : ℂ) * L (X j m)) := fun j => by
    simp only [hitchinCoeff, hitchinTensor, h2, map_div₀, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I, map_ofNat]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun j _ => h3 j, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, h1, h1, hL]
  linear_combination 2⁻¹ * L (J' m (Y i m)) * Complex.I_mul_I

include hJ

/-- **One formula for all levels.** -/
theorem hasLevelFormula {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ}
    (hφ : letI := Q.charted;
      ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
        fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => φ q.1 q.2)
    {ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ}
    (hψ : letI := Q.charted; ∀ a,
      ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ, ℂ) ∞
        fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => ψ q.1 a q.2)
    (hU : ∀ k : ℕ+, IsCoordinateFamily Q C k (moduliOperator Q C X Y W φ ψ k)) :
    HasLevelFormula Q := by
  let := Q.charted
  let := Q.isManifold
  intro c hc
  have hy : ContDiff ℝ ∞ fun t => C.coord (c t) := C.contDiff_coord hc.1 hc.2
  have ha : ∀ b, ContDiff ℝ ∞ fun t => (C.dcoord (c t) (markingVelocity c t) b : ℂ) := fun b => by
    have h1 : ∀ t, C.dcoord (c t) (markingVelocity c t) = deriv (fun t => C.coord (c t)) t :=
      fun t => (C.hasDerivAt_coord hc t).deriv.symm
    simp only [h1]
    exact Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.comp
      (contDiff_infty_iff_deriv.1 hy).2)
  let K : Fin N → Fin r → Fin r → EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℂ :=
    fun b i j y => hitchinCoeff (curvatureMap Q) Y
      (fun m => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m)
      (coordVariation Q C y b) i j
  let D : Fin N → Fin r → EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℂ :=
    fun b j y => hitchinDrift (curvatureMap Q) X Y
      (fun m => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m)
      (coordVariation Q C y b) (φ y) j
  have hK : ∀ b i j, ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ, ℂ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => K b i j q.1 q.2 := fun b i j =>
    hF.contMDiff_hitchinCoeff (T := EuclideanSpace ℝ (Fin N))
      (J := fun y => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y))
      (J' := fun y => coordVariation Q C y b) (contMDiff_curvatureMap_dual hF) hJ
      (contMDiff_coordVariation hF hJ b) i j
  have hD : ∀ b j, ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ, ℂ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => D b j q.1 q.2 := fun b j =>
    hF.contMDiff_hitchinDrift (T := EuclideanSpace ℝ (Fin N))
      (J := fun y => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y))
      (J' := fun y => coordVariation Q C y b) (contMDiff_curvatureMap_dual hF) hJ
      (contMDiff_coordVariation hF hJ b) hφ j
  have hsum : ∀ {f : Fin N → EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℂ},
      (∀ b, ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ, ℂ) ∞
        fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => f b q.1 q.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × IrrTotal Q =>
        ∑ b, (C.dcoord (c q.1) (markingVelocity c q.1) b : ℂ) *
          f b (C.coord (c q.1)) (Q.projIrr q.2) := fun hf =>
    contMDiff_finsetSum fun b _ => contMDiff_complex_mul ((ha b).contMDiff.comp contMDiff_fst)
      ((hf b).comp ((hy.contMDiff.comp contMDiff_fst).prodMk
        (ContMDiff.comp Q.contMDiff_proj contMDiff_snd)))
  refine ⟨r, W, fun i j q => ∑ b, (C.dcoord (c q.1) (markingVelocity c q.1) b : ℂ) *
      K b i j (C.coord (c q.1)) (Q.projIrr q.2),
    fun j q => ∑ b, (C.dcoord (c q.1) (markingVelocity c q.1) b : ℂ) *
      D b j (C.coord (c q.1)) (Q.projIrr q.2),
    fun q => ∑ b, (C.dcoord (c q.1) (markingVelocity c q.1) b : ℂ) *
      ψ (C.coord (c q.1)) b (Q.projIrr q.2), hF.contMDiff_lift, fun i j => hsum fun b => hK b i j,
    fun j => hsum fun b => hD b j,
    hsum (f := fun b y => ψ y b) hψ, fun k => ?_⟩
  obtain ⟨u, hu, huU⟩ := exists_hasHeatLaws_of_isCoordinateFamily
    (fun h h' e => complexStructure_congr Q e) (differentiable_complexStructure hF hJ) (hU k)
  refine ⟨u, hu, fun t s hs => ?_⟩
  have hol : ∀ p, ∃ L : EuclideanSpace ℝ (Fin (moduliDim g n)) →ₗ[ℝ] ℂ,
      (∀ j, fieldDeriv (W j) s p = L (X j (Q.projIrr p))) ∧
        ∀ b i, ∑ j, conj (K b i j (C.coord (c t)) (Q.projIrr p)) * L (X j (Q.projIrr p)) = 0 :=
    fun p => by
    obtain ⟨L, hL, hLJ⟩ := exists_linearMap_of_isHolomorphicAt
      ((isHolomorphicAt_lift_iff (C := C) (fun h h' e => complexStructure_congr Q e) (hc.1 t) k s
        p).2 (hs.2.1 p))
    refine ⟨L, fun j => ?_, fun b i => sum_conj_hitchinCoeff_mul hF _ hLJ i⟩
    have h1 : Q.dproj p (W j p) = X j (Q.projIrr p) := hF.proj_lift j p
    have h2 : Q.θ p (W j p) = 0 := hF.form_lift j p
    refine Eq.trans ?_ ((hL (W j p)).symm.trans (congrArg L h1))
    change _ = fieldDeriv (W j) s p + _
    rw [h2]
    simp
  have hsymm : ∀ b i j y m, K b i j y m = K b j i y m := fun b i j y m => by
    have h1 : ∀ v w, curvatureMap Q m v w = 2 * Real.pi * Q.form m v w := fun _ _ => rfl
    have hd := differentiable_complexStructure hF hJ
    simp only [K, hitchinCoeff, hitchinTensor, h1]
    rw [form_coordVariation_comm hd y b m (Y i m) (Y j m),
      form_coordVariation_complexStructure_comm hd y b m (Y i m) (Y j m)]
  have hconj : ∀ (v : EuclideanSpace ℝ (Fin N)) (f : Fin N → ℂ),
      conj (∑ b, (v b : ℂ) * f b) = ∑ b, (v b : ℂ) * conj (f b) := fun v f => by
    simp only [map_sum, map_mul, Complex.conj_ofReal]
  refine ⟨fun i p => ?_, fun j p => ?_, fun p => ?_, fun p => ?_⟩
  · obtain ⟨L, hL, h0⟩ := hol p
    simp only [hconj, hL, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum, h0, mul_zero]
  · obtain ⟨L, hL, h0⟩ := hol p
    simp only [hconj, hL, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum, hsymm _ _ j, h0, mul_zero]
  · obtain ⟨L, hL, h0⟩ := hol p
    simp only [hconj, hL, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    refine mul_eq_zero_of_right _ ?_
    simp only [D, hitchinDrift, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [mul_right_comm _ (conj _) (L _), ← Finset.sum_mul]
    exact mul_eq_zero_of_left (h0 b i) _
  · rw [huU _ _ s hs.1, Finset.sum_apply]
    have h1 : ∀ b, ((C.dcoord (c t) (markingVelocity c t) b : ℂ) •
        moduliOperator Q C X Y W φ ψ k (C.coord (c t)) b s) p =
          (C.dcoord (c t) (markingVelocity c t) b : ℂ) * (-secondOrderOperator W
            (fun i j p => K b i j (C.coord (c t)) (Q.projIrr p))
            (fun j p => D b j (C.coord (c t)) (Q.projIrr p))
            (fun p => (k : ℕ) * ψ (C.coord (c t)) b (Q.projIrr p)) s p /
              (4 * ((k : ℕ) + (Nat.gcd n d.val : ℕ)))) := fun b => rfl
    have hKs : ∀ b i, ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ fun q : IrrTotal Q =>
        ∑ j, K b i j (C.coord (c t)) (Q.projIrr q) * fieldDeriv (W j) s q := fun b i =>
      contMDiff_finsetSum fun j _ => contMDiff_complex_mul (contMDiff_moduliCoeff hF hJ _ b i j)
        (contMDiff_fieldDeriv hs.1.1 (hF.contMDiff_lift j))
    have h2 : ∀ (v : EuclideanSpace ℝ (Fin N)) i, fieldDeriv (W i) (fun q => ∑ j, (∑ b, (v b : ℂ) *
        K b i j (C.coord (c t)) (Q.projIrr q)) * fieldDeriv (W j) s q) p =
          ∑ b, (v b : ℂ) * fieldDeriv (W i) (fun q => ∑ j, K b i j (C.coord (c t)) (Q.projIrr q) *
            fieldDeriv (W j) s q) p := fun v i => by
      have h3 : (fun q => ∑ j, (∑ b, (v b : ℂ) * K b i j (C.coord (c t)) (Q.projIrr q)) *
          fieldDeriv (W j) s q) = fun q => ∑ b, (v b : ℂ) *
            ∑ j, K b i j (C.coord (c t)) (Q.projIrr q) * fieldDeriv (W j) s q := funext fun q => by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [h3, fieldDeriv_sum (W i) _ fun b => (contMDiff_complex_mul contMDiff_const
        (hKs b i)).mdifferentiableAt (by simp)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [fieldDeriv_mul (W i) mdifferentiableAt_const ((hKs b i).mdifferentiableAt (by simp)),
        fieldDeriv_const, zero_mul, add_zero]
    simp only [h1, secondOrderOperator, h2]
    have h4 : ∀ (v : Fin N → ℂ) (T D : Fin N → Fin r → ℂ) (w : Fin r → ℂ) (e : Fin N → ℂ)
        (a z b : ℂ), ∑ x, v x * (-(∑ i, T x i + ∑ i, D x i * w i + a * e x * z) / b) =
          -(∑ i, ∑ x, v x * T x i + ∑ i, (∑ x, v x * D x i) * w i +
            a * ((∑ x, v x * e x) * z)) / b := fun v T D w e a z b => by
      have e1 : ∑ i, ∑ x, v x * T x i = ∑ x, v x * ∑ i, T x i := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      have e2 : ∑ i, (∑ x, v x * D x i) * w i = ∑ x, v x * ∑ i, D x i * w i := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [e1, e2, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by ring
    exact h4 _ _ _ _ _ _ _ _

end FurtherTheory.Faithful

end
