/-
The functions of order zero of Hitchin's operators and rotated tangent vectors.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.HitchinTensor
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.FurtherNotions.HitchinOperator.ChartConnection
import Canon.Lemmas.FurtherNotions.HitchinOperator.PotentialFamily

/-!
# The functions of order zero along rotated tangent vectors

The function of order zero of Hitchin's operator for a tangent vector `v` of Teichmüller space is,
up to a constant, the derivative of the logarithm of the density along the part of type `(1, 0)` of
`2v`, where closed one-forms on the irreducible locus of the moduli space are exact and holomorphic
functions on it are constant.

## Main results

* `FurtherNotions.HitchinOperator.isHolomorphicFunctionAt_sum_potential`
* `FurtherNotions.HitchinOperator.exists_sum_potential_eq`
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn Disproofs
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherNotions.HitchinOperator

/-- The differential of a linear combination of complex functions. -/
theorem dComplex_sum_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {ι : Type*} [Fintype ι] {f : ι → M → ℂ}
    (hf : ∀ a, ContMDiff I 𝓘(ℝ, ℂ) ∞ (f a)) (b : ι → ℂ) (x : M) (v : E) :
    dComplex I (fun x => ∑ a, b a * f a x) x v = ∑ a, b a * dComplex I (f a) x v := by
  let L : (ι → ℂ) →L[ℝ] ℂ := ∑ a, (ContinuousLinearMap.mul ℝ ℂ (b a)).comp (.proj a)
  have hL : ∀ z, L z = ∑ a, b a * z a := fun z => by simp [L]
  have h1 := dComplex_comp (I := I) (z := fun x a => f a x) (F := L) (m := x) (fun a => hf a x)
    L.differentiableAt v
  simpa only [hL, L.fderiv] using h1

section Chart

variable {m r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  {J : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ} {φ : M → ℝ}
  {c : OpenPartialHomeomorph M (Fin r → ℂ)} (hc : IsHolomorphicChart (𝓡 m) J c) {ι : Type*}
  [Fintype ι] {G : ι → Matrix (Fin r) (Fin r) ((Fin r → ℂ) → ℂ)} {ψ : ι → M → ℂ}
  (hG : ∀ a i j, ContDiffOn ℝ ∞ (fun x => variationMatrix (chartForm Ω c) (G a) x i j) c.target)
  (hψ : ∀ a, ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞ (ψ a))
  (hs : ∀ a, SolvesPotentialEquation Ω c (G a) φ (ψ a)) {b : ι → ℂ}
  (hb : ∀ x ∈ c.target, ∀ i j, ∑ a, b a * variationMatrix (chartForm Ω c) (G a) x i j = 0)

include hc hG hψ hs hb

/-- A combination of solutions of the equations for the function of order zero is holomorphic when
that of the tensors is zero. -/
theorem typePart_sum_potential {x : Fin r → ℂ} (hx : x ∈ c.target) (e : Fin r) :
    typePart Complex.I (fderiv ℝ (fun x => ∑ a, b a * ψ a (c.symm x)) x) (Pi.single e 1) = 0 := by
  have h1 : ∀ a, HasFDerivAt (fun x => ψ a (c.symm x)) (fderiv ℝ (fun x => ψ a (c.symm x)) x) x :=
    fun a => (((hψ a).comp_contMDiffOn hc.contMDiffOn_symm).contMDiffAt
      (c.open_target.mem_nhds hx)).contDiffAt.differentiableAt (by simp) |>.hasFDerivAt
  have h2 : ∀ a i, HasFDerivAt (fun x => variationMatrix (chartForm Ω c) (G a) x e i)
      (fderiv ℝ (fun x => variationMatrix (chartForm Ω c) (G a) x e i) x) x := fun a i =>
    ((hG a e i).contDiffAt (c.open_target.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt
  have h3 : ∀ i v, ∑ a, b a * fderiv ℝ (fun x => variationMatrix (chartForm Ω c) (G a) x e i) x v =
      0 := fun i v => by
    have h4 := (HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => (h2 a i).const_mul (b a)).fderiv
    have h5 : (fun x => ∑ a, b a * variationMatrix (chartForm Ω c) (G a) x e i) =ᶠ[𝓝 x]
        fun _ => 0 := by
      filter_upwards [c.open_target.mem_nhds hx] with y hy using hb y hy e i
    rw [h5.fderiv_eq, fderiv_fun_const] at h4
    simpa [sum_apply] using (congrArg (fun L : (Fin r → ℂ) →L[ℝ] ℂ => L v) h4).symm
  have h6 := (HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => (h1 a).const_mul (b a)).fderiv
  have h7 : typePart Complex.I (fderiv ℝ (fun x => ∑ a, b a * ψ a (c.symm x)) x) (Pi.single e 1) =
      ∑ a, b a * typePart Complex.I (fderiv ℝ (fun x => ψ a (c.symm x)) x) (Pi.single e 1) := by
    rw [h6]
    simp only [typePart, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h8 : ∀ i, ∑ a, b a * (typePart (-Complex.I)
      (fderiv ℝ (fun x => variationMatrix (chartForm Ω c) (G a) x e i) x) (Pi.single i 1) +
        densityForm (chartForm Ω c) (fun x => φ (c.symm x)) i x *
          variationMatrix (chartForm Ω c) (G a) x e i) = 0 := fun i => by
    have h9 := congrArg₂ (fun s t => 2⁻¹ * (s + -Complex.I * t)) (h3 i (Pi.single i 1))
      (h3 i (Complex.I • Pi.single i 1))
    have h10 := congrArg (densityForm (chartForm Ω c) (fun x => φ (c.symm x)) i x * ·) (hb x hx e i)
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib] at h9 h10
    rw [mul_zero] at h10
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_)
      (Finset.sum_add_distrib.trans ((congrArg₂ (· + ·) h9 h10).trans (by simp)))
    rw [typePart]
    ring
  rw [h7, Finset.sum_congr rfl fun a _ => congrArg (b a * ·) (hs a x hx e)]
  simp only [Finset.mul_sum, mul_left_comm (b _)]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h8, mul_zero, Finset.sum_const_zero]

/-- **A combination of the functions of order zero** is holomorphic when that of the tensors is
zero. -/
theorem isHolomorphicFunctionAt_sum_potential {x : M} (hx : x ∈ c.source) :
    IsHolomorphicFunctionAt (𝓡 m) J (fun x => ∑ a, b a * ψ a x) x := by
  have h1 : ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞ fun x => ∑ a, b a * ψ a x :=
    contMDiff_finsetSum fun a _ =>
      (ContinuousLinearMap.mul ℝ ℂ (b a)).contDiff.comp_contMDiff (hψ a)
  refine ⟨h1 x, fun v => ?_⟩
  let L := fderiv ℝ (fun x => ∑ a, b a * ψ a (c.symm x)) (c x)
  have h2 : ∀ u, L (Complex.I • u) = Complex.I * L u := fun u => by
    have h3 := (typePart_eq_sum L.toLinearMap u).2
    have h4 : ∀ i, typePart Complex.I L.toLinearMap (Pi.single i 1) = 0 :=
      typePart_sum_potential hc hG hψ hs hb (c.map_source hx)
    simp only [h4, mul_zero, Finset.sum_const_zero] at h3
    have h5 : 2⁻¹ * (L u + Complex.I * L (Complex.I • u)) = 0 := h3
    linear_combination (-2 * Complex.I) * h5 + L (Complex.I • u) * Complex.I_mul_I
  have h3 : ∀ v, L (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c x v) =
      dComplex (𝓡 m) (fun x => ∑ a, b a * ψ a x) x v := fun v => by
    have h4 := fderiv_comp_symm hc (c.map_source hx) (h1 _) v
    rwa [c.left_inv hx] at h4
  rw [← h3, ← h3, ← h2]
  exact congrArg L (hc.rawDeriv_J hx v)

end Chart

variable {g n N r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ}
  {ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ}
  [ConnectedSpace (irreducibleModuli g n d)] (hr : moduliDim g n = 2 * r)
  (hexact : letI := Q.charted
    letI := Q.isManifold
    ∀ γ : (m : irreducibleModuli g n d) → TangentSpace (𝓡 (moduliDim g n)) m [⋀^Fin 1]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡 (moduliDim g n)) γ →
      Manifold.extDeriv (𝓡 (moduliDim g n)) γ = 0 → ∃ f : irreducibleModuli g n d → ℝ,
        ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ f ∧
          ∀ m w, mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ) f m w = γ m ![w])
  (hconst : letI := Q.charted
    ∀ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
      (a : irreducibleModuli g n d → ℂ), (∀ m, IsHolomorphicFunctionAt (𝓡 (moduliDim g n))
        (Q.complexStructure h hh) a m) → ∃ c, ∀ m, a m = c)
  (hφ : IsDensityFamily Q C r φ) (hψ : IsPotentialFamily Q C r φ ψ)

include hr hexact hconst hφ hψ

/-- The real part of any function of order zero is the variation of the logarithm of the density,
up to a constant. -/
theorem re_rawDeriv_potential (y : EuclideanSpace ℝ (Fin N)) (a : Fin N)
    (m : irreducibleModuli g n d) (v : EuclideanSpace ℝ (Fin (moduliDim g n))) : letI := Q.charted
    (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) (ψ y a) m v).re =
      rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, ℝ)
        (fun m => deriv (fun τ : ℝ => φ (y + τ • EuclideanSpace.single a 1) m) 0) m v := by
  let := Q.charted
  let := Q.isManifold
  have hh := C.isTeichmullerPoint_lift y
  have hJ := fun m => HasHolomorphicCoordinates.hasHolomorphicFunctionsAt
    (hasHolomorphicFamilies_charted Q.toPrequantumModuli).hasHolomorphicCoordinates hh m
  obtain ⟨ψ₀, hψ₀, hre⟩ := exists_isPotentialFamily_re hφ hr hexact
  have hψs : ∀ i : Fin 2, ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ (![ψ y a, ψ₀ y a] i) := by
    have h1 : ∀ {ψ}, IsPotentialFamily Q C r φ ψ →
        ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ (ψ y a) := fun hψ =>
      (hψ.contMDiff a).comp (f := fun m : irreducibleModuli g n d => (y, m))
        (contMDiff_const.prodMk contMDiff_id)
    exact Fin.forall_fin_two.2 ⟨h1 hψ, h1 hψ₀⟩
  obtain ⟨b, hb⟩ := hconst _ hh
      (fun m => ∑ i : Fin 2, ![1, -1] i * ![ψ y a, ψ₀ y a] i m) fun m => by
    obtain ⟨c, hm, hc⟩ := exists_isHolomorphicChart (hJ m) (finrank_euclideanSpace_fin.trans hr)
    obtain ⟨G, hG⟩ := hasVariationTensors r Q C y a c hc
    exact isHolomorphicFunctionAt_sum_potential hc (G := fun _ => G) (fun _ =>
      (isKahlerForm_form Q hh).contDiffOn_variationMatrix (fun _ _ _ => rfl) hc hG.contDiffOn)
        hψs (Fin.forall_fin_two.2 ⟨hψ.solves y a c G hc hG, hψ₀.solves y a c G hc hG⟩)
          (fun x hx i j => by simp) hm
  have h1 := dComplex_sum_mul hψs ![1, -1] m v
  rw [funext hb, dComplex_const] at h1
  have h2 : (0 : ℂ) = 1 * rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) (ψ y a) m v +
      -1 * rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) (ψ₀ y a) m v := h1.trans (Fin.sum_univ_two _)
  refine (congrArg Complex.re ?_).trans (hre y a m v)
  linear_combination -h2

/-- **The function of order zero along a tangent vector** `v` of Teichmüller space is, up to a
constant, the derivative of the logarithm of the density along `v - √-1 w`, where `w` is `v` turned
by the complex structure. -/
theorem exists_sum_potential_eq {y : EuclideanSpace ℝ (Fin N)} {v w : Fin N → ℝ}
    (hvw : ∀ m X, ∑ a, w a • coordVariation Q C y a m X =
      Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m
        (∑ a, v a • coordVariation Q C y a m X)) :
    ∃ b : ℂ, ∀ m, ∑ a, (v a : ℂ) * ψ y a m = ∑ a, ((v a : ℂ) - Complex.I * w a) *
      (deriv (fun τ : ℝ => φ (y + τ • EuclideanSpace.single a 1) m) 0 : ℝ) + b := by
  let := Q.charted
  let := Q.isManifold
  have hh := C.isTeichmullerPoint_lift y
  have hJ := fun m => HasHolomorphicCoordinates.hasHolomorphicFunctionsAt
    (hasHolomorphicFamilies_charted Q.toPrequantumModuli).hasHolomorphicCoordinates hh m
  have hψs : ∀ a, ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ (ψ y a) := fun a =>
    (hψ.contMDiff a).comp (f := fun m : irreducibleModuli g n d => (y, m))
      (contMDiff_const.prodMk contMDiff_id)
  -- a holomorphic function
  obtain ⟨b, hb⟩ := hconst _ hh
      (fun m => ∑ a, ((w a : ℂ) - Complex.I * v a) * ψ y a m) fun m => by
    obtain ⟨c, hm, hc⟩ := exists_isHolomorphicChart (hJ m) (finrank_euclideanSpace_fin.trans hr)
    choose G hG using fun a => hasVariationTensors r Q C y a c hc
    refine isHolomorphicFunctionAt_sum_potential hc (fun a i j =>
      (isKahlerForm_form Q hh).contDiffOn_variationMatrix (fun _ _ _ => rfl) hc (hG a).contDiffOn
        i j) hψs (fun a => hψ.solves y a c (G a) hc (hG a)) (fun x hx i j => ?_) hm
    obtain ⟨u, hu⟩ : ∃ u, rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ) c (c.symm x) u =
      Pi.single i 1 := ⟨_, rawDeriv_chart_symm (contMDiffOn_chart hc) hc.contMDiffOn_symm hx _⟩
    have h1 : ∀ a, variationMatrix (chartForm (curvatureMap Q) c) (G a) x i j =
        rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ) c (c.symm x)
          (coordVariation Q C y a (c.symm x) u) j := fun a => by
      have h2 := (hG a).variation (c.symm x) (c.map_target hx) u j
      rw [hu, c.right_inv hx] at h2
      rw [h2, Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
      simp
    have h2 := congrArg (fun v => rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ) c (c.symm x) v j)
      (hvw (c.symm x) u)
    have h3 := congrFun (hc.rawDeriv_J (c.map_target hx)
      (∑ a, v a • coordVariation Q C y a (c.symm x) u)) j
    have h4 := h2.trans h3
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
      ← h1] at h4
    simp only [sub_mul, Finset.sum_sub_distrib, h4, mul_assoc, ← Finset.mul_sum, sub_self]
  -- the difference has no differential
  have hφs : ∀ a, ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ fun m =>
      deriv (fun τ : ℝ => φ (y + τ • EuclideanSpace.single a 1) m) 0 := fun a =>
    (contMDiff_lineDeriv_family hφ.contMDiff _).comp
      (f := fun m : irreducibleModuli g n d => (y, m)) (contMDiff_const.prodMk contMDiff_id)
  have hφc : ∀ a, ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ fun m =>
      ((deriv (fun τ : ℝ => φ (y + τ • EuclideanSpace.single a 1) m) 0 : ℝ) : ℂ) := fun a =>
    Complex.ofRealCLM.contDiff.comp_contMDiff (hφs a)
  have hsum : ∀ {f : Fin N → irreducibleModuli g n d → ℂ}, (∀ a, ContMDiff (𝓡 (moduliDim g n))
      𝓘(ℝ, ℂ) ∞ (f a)) → ∀ b : Fin N → ℂ,
        ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ fun m => ∑ a, b a * f a m := fun hf b =>
    contMDiff_finsetSum fun a _ =>
      (ContinuousLinearMap.mul ℝ ℂ (b a)).contDiff.comp_contMDiff (hf a)
  have h1 := hsum hψs fun a => v a
  have h2 := hsum hφc fun a => v a - Complex.I * w a
  have key : ∀ m, mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) (fun m => ∑ a, (v a : ℂ) * ψ y a m -
      ∑ a, ((v a : ℂ) - Complex.I * w a) *
        (deriv (fun τ : ℝ => φ (y + τ • EuclideanSpace.single a 1) m) 0 : ℝ)) m = 0 := fun m => by
    refine ContinuousLinearMap.ext fun X => ?_
    have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ => L X)
      ((h1.mdifferentiableAt (by simp) (x := m)).hasMFDerivAt.sub
        (h2.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    refine h3.trans ((congrArg₂ (· - ·) (dComplex_sum_mul hψs _ m X)
      (dComplex_sum_mul hφc _ m X)).trans ?_)
    have h4 := dComplex_sum_mul hψs (fun a => (w a : ℂ) - Complex.I * v a) m X
    rw [funext hb, dComplex_const] at h4
    have h5 : ∀ a, dComplex (𝓡 (moduliDim g n)) (fun m =>
        ((deriv (fun τ : ℝ => φ (y + τ • EuclideanSpace.single a 1) m) 0 : ℝ) : ℂ)) m X =
          ((dComplex (𝓡 (moduliDim g n)) (ψ y a) m X).re : ℂ) := fun a =>
      (rawDeriv_ofReal_comp ((hφs a).mdifferentiableAt (by simp)) X).trans
        (congrArg _ (re_rawDeriv_potential hr hexact hconst hφ hψ y a m X).symm)
    simp only [h5]
    have h6 : ∀ a, (v a : ℂ) * dComplex (𝓡 (moduliDim g n)) (ψ y a) m X - ((v a : ℂ) -
        Complex.I * w a) * ((dComplex (𝓡 (moduliDim g n)) (ψ y a) m X).re : ℂ) = Complex.I *
          ((((w a : ℂ) - Complex.I * v a) * dComplex (𝓡 (moduliDim g n)) (ψ y a) m X).re : ℂ) :=
      fun a => by apply Complex.ext <;> simp; ring
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun a _ => h6 a, ← Finset.mul_sum,
      ← Complex.ofReal_sum, ← Complex.re_sum, ← h4]
    exact mul_eq_zero_of_right _ (Complex.ofReal_eq_zero.2 rfl)
  obtain ⟨m₀⟩ := ‹ConnectedSpace (irreducibleModuli g n d)›.toNonempty
  refine ⟨∑ a, (v a : ℂ) * ψ y a m₀ - ∑ a, ((v a : ℂ) - Complex.I * w a) *
    (deriv (fun τ : ℝ => φ (y + τ • EuclideanSpace.single a 1) m₀) 0 : ℝ), fun m => ?_⟩
  exact sub_eq_iff_eq_add'.1 (Manifold.eq_of_mfderiv_eq_zero_of_isPreconnected isOpen_univ
    isPreconnected_univ (fun m _ => (h1.sub h2).mdifferentiableAt (by simp)) (fun m _ => key m)
    (Set.mem_univ m) (Set.mem_univ m₀))

end FurtherNotions.HitchinOperator

end
