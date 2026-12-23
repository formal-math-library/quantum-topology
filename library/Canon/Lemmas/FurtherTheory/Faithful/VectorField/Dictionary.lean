/-
Holomorphic families of tangent vectors of the irreducible locus and families of one-forms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Generators
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.QuantumDensity
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.ModuliFrame
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Along
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.FrameForms

/-!
# Holomorphic families of tangent vectors and one-forms

Along a holomorphic family of points of the irreducible locus let tangent vectors be given.  They
depend holomorphically on the parameter exactly when the twisted one-forms that represent them have
antiholomorphic derivatives that are exact, up to the commutator with an antiholomorphic connection.

## Main definitions

* `FurtherTheory.Faithful.IsLocalFrame`: frames of connection forms along a family.

## Main results

* `FurtherTheory.Faithful.IsConnectionFrame.exists_cderiv_conjugate_eq`: the derivative in a frame.
* `FurtherTheory.Faithful.IsHolomorphicAlong.exists_cderiv_eq`: the forms of a holomorphic family.
* `FurtherTheory.Faithful.IsGaugeFamily.exists_cderiv_eq`: the same over gauge transformations.
* `FurtherTheory.Faithful.isHolomorphicAlong_of_cderiv_eq`: the converse.
-/

open Complex Matrix Set Filter Function Topology FlatConnection QuantumRep.SUn
open LowDimensionalTopology.TwistedHodge Disproofs
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n m : ℕ} {d : ZMod n}

/-- Complex differentiable maps are smooth. -/
theorem contDiffAt_of_eventually_differentiableAt {V W : Type} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {f : V → W} {a : V} (hf : ∀ᶠ b in 𝓝 a, DifferentiableAt ℂ f b) :
    ContDiffAt ℝ ∞ f a := by
  obtain ⟨U, hU, hUo, ha⟩ := eventually_nhds_iff.1 hf
  exact ((StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn hUo
    fun b hb => (hU b hb).differentiableWithinAt) a ha).contDiffAt.restrict_scalars ℝ

/-- The equations of Cauchy and Riemann. -/
theorem differentiableAt_iff_cderiv_eq_zero {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {f : V → W} {a : V} (hf : DifferentiableAt ℝ f a) :
    DifferentiableAt ℂ f a ↔ ∀ v, cderiv (v, I • v) f a = 0 := by
  refine ⟨fun h v => ?_, fun h => differentiableAt_of_fderiv_I_smul hf fun v => ?_⟩
  · rw [cderiv, h.fderiv_restrictScalars ℝ]
    simp [smul_smul]
  · have h1 := congrArg (I • ·) (h v)
    simp only [cderiv, smul_add, smul_smul, I_mul_I, neg_smul, one_smul, smul_zero] at h1
    exact (sub_eq_zero.1 ((sub_eq_add_neg _ _).trans h1)).symm

/-- The coefficients of a smooth family of functions in a smooth frame are smooth. -/
theorem contDiffAt_coefficients {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a : V}
    {N : ℕ} {e : Fin N → V → X → ℂ} (he : ∀ i x, ContDiffAt ℝ ∞ (fun b => e i b x) a)
    (hli : LinearIndependent ℂ fun i => e i a) {τ : V → Fin N → ℂ}
    (hτ : ∀ x, ContDiffAt ℝ ∞ (fun b => ∑ i, τ b i * e i b x) a) : ContDiffAt ℝ ∞ τ a := by
  obtain ⟨x, hx⟩ := exists_isUnit_values hli
  set A : V → Matrix (Fin N) (Fin N) ℂ := fun b => Matrix.of fun i j => e i b (x j) with hA
  have hAs : ContDiffAt ℝ ∞ A a := contDiffAt_matrix_iff.2 fun i j => he i (x j)
  obtain ⟨u, hu⟩ := hx
  have hAi : ContDiffAt ℝ ∞ (fun b => (A b)⁻¹) a := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact ContDiffAt.comp (g := Ring.inverse) (f := A) a
      (by rw [show A a = u from hu.symm]; exact contDiffAt_ringInverse ℝ u) hAs
  have hU : ∀ᶠ b in 𝓝 a, IsUnit (A b) := hAs.continuousAt.eventually
    (Units.isOpen.mem_nhds ⟨u, hu⟩)
  refine ContDiffAt.congr_of_eventuallyEq (f := fun b i => ∑ j, (∑ l, τ b l * e l b (x j)) *
    (A b)⁻¹ j i) (contDiffAt_pi.2 fun i => ContDiffAt.sum fun j _ => (hτ (x j)).mul
      (contDiffAt_matrix_iff.1 hAi j i)) ?_
  filter_upwards [hU] with b hb
  have h1 : Matrix.vecMul (Matrix.vecMul (τ b) (A b)) (A b)⁻¹ = τ b := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hb),
      Matrix.vecMul_one]
  exact h1.symm

section Conjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ξ : E × E} {a : E}
  {k : E → specialUnitaryGroup (Fin n) ℂ}

/-- The derivative of a conjugate family of matrices. -/
theorem cderiv_conj_matrix (hk : DifferentiableAt ℝ (fun b => (k b).1) a)
    {f : E → Matrix (Fin n) (Fin n) ℂ} (hf : DifferentiableAt ℝ f a) :
    cderiv ξ (fun b => (k b).1 * f b * star (k b).1) a =
      (k a).1 * cderiv ξ f a * star (k a).1 +
        (cderiv ξ (fun b => (k b).1) a * star (k a).1 * ((k a).1 * f a * star (k a).1) -
          (k a).1 * f a * star (k a).1 * (cderiv ξ (fun b => (k b).1) a * star (k a).1)) := by
  have hks : DifferentiableAt ℝ (fun b => star (k b).1) a :=
    (starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] _).differentiableAt.comp a hk
  have h1 := star_mul_self_special (k a)
  have h2 : cderiv ξ (fun b => star (k b).1) a =
      -(star (k a).1 * (cderiv ξ (fun b => (k b).1) a * star (k a).1)) := by
    have e := cderiv_mul (ξ := ξ) hks hk
    simp only [star_mul_self_special, cderiv_const] at e
    rw [← mul_assoc, ← neg_mul, ← eq_neg_of_add_eq_zero_left e.symm, mul_assoc,
      mul_eq_one_comm.1 h1, mul_one]
  have h3 : DifferentiableAt ℝ (fun b => (k b).1 * f b) a := hk.mul hf
  rw [cderiv_mul h3 hks, cderiv_mul hk hf, h2]
  simp only [mul_assoc, add_mul, mul_neg]
  rw [← mul_assoc (star (k a).1) (k a).1, h1, one_mul]
  abel

/-- The logarithmic derivatives of a conjugate family of representations. -/
theorem logVariation_conjugate (hk : DifferentiableAt ℝ (fun b => (k b).1) a)
    {F G : E → IrreducibleRep g n d} {x : Fin g × Fin 2}
    (hG : DifferentiableAt ℝ (fun b => (G b).holonomy (FreeGroup.of x)) a)
    (hF : ∀ᶠ b in 𝓝 a, F b = conjugate (k b) (G b)) :
    logVariation F ξ a x = (k a).1 * logVariation G ξ a x * star (k a).1 +
      (cderiv ξ (fun b => (k b).1) a * star (k a).1 -
        (F a).holonomy (FreeGroup.of x) * (cderiv ξ (fun b => (k b).1) a * star (k a).1) *
          star ((F a).holonomy (FreeGroup.of x))) := by
  have h1 := star_mul_self_special (k a)
  have h2 := (F a).holonomy_mul_star (FreeGroup.of x)
  have h3 : cderiv ξ (fun b => (F b).holonomy (FreeGroup.of x)) a =
      cderiv ξ (fun b => (k b).1 * (G b).holonomy (FreeGroup.of x) * star (k b).1) a :=
    cderiv_congr (hF.mono fun b hb => by beta_reduce; rw [hb, holonomy_conjugate])
  rw [logVariation, h3, cderiv_conj_matrix hk hG, ← holonomy_conjugate, ← hF.self_of_nhds, add_mul,
    sub_mul, mul_assoc (cderiv ξ (fun b => (k b).1) a * _) _ (star _), h2, mul_one]
  congr 1
  rw [hF.self_of_nhds, holonomy_conjugate, logVariation]
  simp only [star_mul, star_star, mul_assoc]
  rw [← mul_assoc (star (k a).1) (k a).1, h1, one_mul]

/-- Conjugate affine sections. -/
theorem isAffineSection_conjugate {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {ρ : IrreducibleRep g n d} {c : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ}
    {P : ℂ → Matrix (Fin n) (Fin n) ℂ} (hP : IsAffineSection h ρ c P)
    (k : specialUnitaryGroup (Fin n) ℂ) :
    IsAffineSection h (conjugate k ρ) (fun x => k.1 * c x * star k.1)
      fun z => k.1 * P z * star k.1 := by
  refine ⟨((ContinuousLinearMap.mulLeftRight ℂ (Matrix (Fin n) (Fin n) ℂ) k.1
    (star k.1)).restrictScalars ℝ).contDiff.comp_contDiffOn hP.contDiffOn, fun x z hz => ?_⟩
  rw [hP.apply_moebius x z hz, holonomy_conjugate]
  simp only [star_mul, star_star, mul_assoc, mul_add, add_mul]
  rw [← mul_assoc (star k.1) k.1, star_mul_self_special, one_mul, ← mul_assoc (star k.1) k.1,
    star_mul_self_special, one_mul]

end Conjugate

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {R : (Fin m → ℂ) → IrreducibleRep g n d}
  {U : Set (Fin m → ℂ)} {B : Fin m → (Fin m → ℂ) × ℂ → Matrix (Fin n) (Fin n) ℂ}

open IsConnectionFrame in
/-- **The antiholomorphic derivative of a conjugate family of forms**: up to an exact form and the
commutator with an antiholomorphic connection it is that of the coefficients. -/
theorem IsConnectionFrame.exists_cderiv_conjugate_eq (hB : IsConnectionFrame h R U B) (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) {F : V → IrreducibleRep g n d} {s : V → Fin m → ℂ}
    {k : V → specialUnitaryGroup (Fin n) ℂ} {a : V} (hs : DifferentiableAt ℂ s a) (ha : s a ∈ U)
    (hk : DifferentiableAt ℝ (fun b => (k b).1) a)
    (hF : ∀ᶠ b in 𝓝 a, F b = conjugate (k b) (R (s b))) {τ : V → Fin m → ℂ}
    (hτ : DifferentiableAt ℝ τ a) {v : V} {E : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hE : IsAffineSection h (F a) (logVariation F (v, I • v) a) E)
    (hE0 : ∀ z ∈ upperHalfPlaneSet, dz E z = 0) :
    ∃ e, IsAffineSection h (F a) 0 e ∧ ∀ z ∈ upperHalfPlaneSet,
      cderiv (v, I • v)
          (fun b => (k b).1 * (∑ j, τ b j • form B j (s b, z)) * star (k b).1) a =
        (k a).1 * (∑ j, cderiv (v, I • v) (fun b => τ b j) a • form B j (s a, z)) * star (k a).1 +
          dz e z + (E z * ((k a).1 * (∑ j, τ a j • form B j (s a, z)) * star (k a).1) -
            (k a).1 * (∑ j, τ a j • form B j (s a, z)) * star (k a).1 * E z) := by
  obtain ⟨ι, hι, -⟩ := exists_surfaceHom hg hh
  obtain ⟨K, N, hK, hN, hN0, hd⟩ := hB.exists_cderiv_eq hι hs ha hτ v
  set κ := cderiv (v, I • v) (fun b => (k b).1) a * star (k a).1 with hκ
  have hFa := hF.self_of_nhds
  have hK' := isAffineSection_conjugate hK (k a)
  have hN' := isAffineSection_conjugate hN (k a)
  rw [← hFa] at hK' hN'
  refine ⟨_, by simpa [Pi.zero_def] using hK', fun z hz => ?_⟩
  -- the difference of the two antiholomorphic connections is scalar
  have hM : IsAffineSection h (F a) 0 fun w => κ + (k a).1 * N w * star (k a).1 - E w := by
    have h1 : IsAffineSection h (F a) (fun x => κ - (F a).holonomy (FreeGroup.of x) * κ *
        star ((F a).holonomy (FreeGroup.of x))) fun _ => κ :=
      ⟨contDiffOn_const, fun x z _ => (sub_add_cancel _ _).symm⟩
    convert (h1.add hN').sub hE using 1
    funext x
    rw [Pi.sub_apply, Pi.add_apply, logVariation_conjugate hk
      ((((hB.isSmoothFamilyAt _ ha).contDiffAt_matrix _).differentiableAt (by simp)).comp a
        (hs.restrictScalars ℝ)) hF, Pi.zero_apply]
    abel
  have hM0 : ∀ w ∈ upperHalfPlaneSet,
      dz (fun w => κ + (k a).1 * N w * star (k a).1 - E w) w = 0 := fun w hw => by
    rw [dz_sub ((hN'.differentiableAt hw).const_add _) (hE.differentiableAt hw), hE0 w hw, sub_zero,
      dz, fderiv_const_add]
    refine (dz_clm (ContinuousLinearMap.mulLeftRight ℂ (Matrix (Fin n) (Fin n) ℂ) (k a).1
      (star (k a).1)) (hN.differentiableAt hw)).1.trans ?_
    rw [hN0 w hw, map_zero]
  obtain ⟨μ, hμ⟩ := (hM.dz_eq_zero_of_differentiableOn hg hh
    ((differentiableOn_const 0).congr hM0) hz).2
  have hf : DifferentiableAt ℝ (fun b => ∑ j, τ b j • form B j (s b, z)) a :=
    DifferentiableAt.fun_sum fun j _ => (differentiableAt_pi.1 hτ j).smul
      (DifferentiableAt.comp (g := form B j) (f := fun b => (s b, z)) a
        ((hB.contDiffAt_form j ⟨ha, hz⟩).differentiableAt (by simp))
        ((hs.restrictScalars ℝ).prodMk (differentiableAt_const z)))
  have h1 : dz (fun w => (k a).1 * K w * star (k a).1) z = (k a).1 * dz K z * star (k a).1 :=
    (dz_clm (ContinuousLinearMap.mulLeftRight ℂ (Matrix (Fin n) (Fin n) ℂ) (k a).1
      (star (k a).1)) (hK.differentiableAt hz)).1
  have h2 : κ = μ • 1 + E z - (k a).1 * N z * star (k a).1 := by
    rw [← hμ]
    abel
  rw [cderiv_conj_matrix hk hf, hd z hz, h1, ← hκ, h2]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have h3 : ∀ A C : Matrix (Fin n) (Fin n) ℂ, (k a).1 * A * star (k a).1 *
      ((k a).1 * C * star (k a).1) = (k a).1 * (A * C) * star (k a).1 := fun A C => by
    simp only [mul_assoc]
    rw [← mul_assoc (star (k a).1) (k a).1, star_mul_self_special, one_mul]
  rw [h3, h3]
  abel

/-- Conjugates of combinations of the forms of a connection frame are holomorphic. -/
theorem IsConnectionFrame.differentiableOn_conj (hB : IsConnectionFrame h R U B) {r : Fin m → ℂ}
    (hr : r ∈ U) (c : Fin m → ℂ) (k : specialUnitaryGroup (Fin n) ℂ) : DifferentiableOn ℂ
      (fun z => k.1 * (∑ j, c j • IsConnectionFrame.form B j (r, z)) * star k.1)
        upperHalfPlaneSet := by
  have hd := fun j => differentiableOn_of_isAdjointDifferential (hB.isAdjointDifferential_form j hr)
  exact (ContinuousLinearMap.mulLeftRight ℂ (Matrix (Fin n) (Fin n) ℂ) k.1
    (star k.1)).differentiable.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => (hd j).fun_const_smul (c j))

/-- The tangent vector with given coordinates in a holomorphic chart. -/
theorem IsHolomorphicChart.rawDeriv_symm_vectorIn {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] {J : M → E → E}
    {z : OpenPartialHomeomorph M (Fin m → ℂ)} (hz : IsHolomorphicChart 𝓘(ℝ, E) J z) {y : M}
    (hy : y ∈ z.source) (v : E) :
    rawDeriv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, E) z.symm (z y) (vectorIn 𝓘(ℝ, E) z y v) = v := by
  have h1 : vectorIn 𝓘(ℝ, E) z y v = rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ) z y v := funext fun a =>
    congrArg (fun L : E →L[ℝ] ℂ => L v) ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin m => ℂ) a).hasMFDerivAt.comp y
        (hz.mdifferentiable.mdifferentiableAt hy).hasMFDerivAt).mfderiv
  rw [h1]
  exact congrArg (fun L : E →L[ℝ] E => L v) (hz.mdifferentiable.symm_comp_deriv hy)

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  {J : irreducibleModuli g n d →
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
  {F : V → IrreducibleRep g n d} {a : V}

/-- Near the parameter `a` the family `F` is conjugate, by the matrices `k`, to the family `R` with
connection forms `B` over the holomorphic coordinates `ζ` of the irreducible locus. -/
structure IsLocalFrame (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (J : irreducibleModuli g n d →
      EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)))
    (F : V → IrreducibleRep g n d) (a : V)
    (ζ : OpenPartialHomeomorph (irreducibleModuli g n d) (Fin m → ℂ))
    (R : (Fin m → ℂ) → IrreducibleRep g n d) (U : Set (Fin m → ℂ))
    (B : Fin m → (Fin m → ℂ) × ℂ → Matrix (Fin n) (Fin n) ℂ)
    (k : V → specialUnitaryGroup (Fin n) ℂ) : Prop where
  isHolomorphicChart : IsHolomorphicChart (𝓡 (moduliDim g n)) (fun x => J x) ζ
  isConnectionFrame : IsConnectionFrame h R U B
  toModuli_eq : ∀ s ∈ U, (R s).toModuli = ζ.symm s
  mem_source : (F a).toModuli ∈ ζ.source
  mem : ζ (F a).toModuli ∈ U
  contDiffAt : ContDiffAt ℝ ∞ (fun b => (k b).1) a
  eq_conjugate : ∀ᶠ b in 𝓝 a, F b = conjugate (k b) (R (ζ (F b).toModuli))

variable [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] (hA : IsModuliAtlas g n d)
  (hg : 2 ≤ g) {hh : IsTeichmullerPoint h}
  (hJ : ∀ x, IsRotationBy (IsHarmonicPair h hh x) (J x))
  (hC : ∀ x, HasHolomorphicFunctionsAt (𝓡 (moduliDim g n)) (fun x => J x) x)

include hA hg hJ hC

/-- Local frames exist. -/
theorem exists_isLocalFrame (hF : ∀ b, IsSmoothFamilyAt 𝓘(ℝ, V) F b) (a : V) :
    ∃ (m : ℕ) (ζ : OpenPartialHomeomorph (irreducibleModuli g n d) (Fin m → ℂ))
      (R : (Fin m → ℂ) → IrreducibleRep g n d) (U : Set (Fin m → ℂ))
      (B : Fin m → (Fin m → ℂ) × ℂ → Matrix (Fin n) (Fin n) ℂ)
      (k : V → specialUnitaryGroup (Fin n) ℂ), IsLocalFrame h J F a ζ R U B k := by
  obtain ⟨ζ, hm, hζ⟩ := exists_isHolomorphicChart (hC (F a).toModuli)
    (finrank_eq_two_mul (hC (F a).toModuli))
  obtain ⟨R, U, B, hU, hB, hR⟩ := exists_isConnectionFrame hA hg hh hJ
    (hζ.isHolomorphicParam (ζ.map_source hm))
  have hs : ContMDiffAt 𝓘(ℝ, V) (𝓡 (moduliDim g n)) ∞ (fun b => (F b).toModuli) a :=
    hA.contMDiffAt_toModuli (by lia) (hF a)
  have hζs : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, Fin _ → ℂ) ∞ (fun b => ζ (F b).toModuli) a :=
    ContMDiffAt.comp a (contMDiffAt_pi_space.2 fun j => (hζ.holomorphic _ hm j).1) hs
  have hR' : ∀ᶠ b in 𝓝 a, (R (ζ (F b).toModuli)).toModuli = (F b).toModuli := by
    filter_upwards [hζs.continuousAt.eventually (hB.isOpen.mem_nhds hU),
      hs.continuousAt.eventually (ζ.open_source.mem_nhds hm)] with b h1 h2
    rw [hR _ h1, ζ.left_inv h2]
  have hRs : IsSmoothFamilyAt 𝓘(ℝ, V) (fun b => R (ζ (F b).toModuli)) a :=
    (hB.isSmoothFamilyAt _ hU).comp (f := fun b => ζ (F b).toModuli) hζs
  obtain ⟨k, hk, hkF⟩ := exists_conjugator (by lia) hRs (hF a) hR'
  exact ⟨_, ζ, R, U, B, k, hζ, hB, hR, hm, hU, contDiffAt_matrix_iff.2 fun i j =>
    (hk i j).contDiffAt, hkF.mono fun b hb => irreducibleRep_ext fun x => by
      rw [holonomy_conjugate, hb]⟩

omit hC in
open IsConnectionFrame in
/-- **The holomorphic forms of tangent vectors in a local frame** have the coordinates of the
vectors as coefficients. -/
theorem IsLocalFrame.eventually_eq {ζ : OpenPartialHomeomorph (irreducibleModuli g n d) (Fin m → ℂ)}
    {k : V → specialUnitaryGroup (Fin n) ℂ} (hL : IsLocalFrame h J F a ζ R U B k)
    (hF : ContinuousAt (fun b => (F b).toModuli) a) :
    ∀ᶠ b in 𝓝 a, (F b).toModuli ∈ ζ.source ∧ ζ (F b).toModuli ∈ U ∧
      ∀ v φ, IsAdjointDifferential h (F b) φ → IsTangentForm h (F b) v φ →
        ∀ z ∈ upperHalfPlaneSet, φ z = (k b).1 *
          (∑ j, vectorIn (𝓡 (moduliDim g n)) ζ (F b).toModuli v j •
            form B j (ζ (F b).toModuli, z)) * star (k b).1 := by
  have hs : ContinuousAt (fun b => ζ (F b).toModuli) a :=
    ContinuousAt.comp (g := ζ) (f := fun b => (F b).toModuli) (ζ.continuousAt hL.mem_source) hF
  filter_upwards [hL.eq_conjugate, hF.eventually (ζ.open_source.mem_nhds hL.mem_source),
    hs.eventually (hL.isConnectionFrame.isOpen.mem_nhds hL.mem)] with b hb hm hU
  refine ⟨hm, hU, fun v φ hφ hv => ?_⟩
  have hB := hL.isConnectionFrame
  have hg0 : 0 < g := by lia
  set s := ζ (F b).toModuli
  have hRs : (R s).toModuli = (F b).toModuli := by rw [hL.toModuli_eq s hU, ζ.left_inv hm]
  have hd : (fun q => (R q).toModuli) =ᶠ[𝓝 s] ζ.symm :=
    eventually_of_mem (hB.isOpen.mem_nhds hU) hL.toModuli_eq
  obtain ⟨L, hLs⟩ := hA.exists_isTangentMap hg0 (R s)
  obtain ⟨L', hLb⟩ := hA.exists_isTangentMap hg0 (conjugate (k b) (R s))
  have h1 := IsTangentForm.sum hg hh hLs (hJ _) (D := rawDeriv 𝓘(ℝ, Fin m → ℂ)
    (𝓡 (moduliDim g n)) ζ.symm s) (f := fun j z => form B j (s, z)) (fun w => by
      rw [hL.toModuli_eq s hU]
      exact hL.isHolomorphicChart.rawDeriv_symm_I_smul (ζ.map_source hm) w) (fun j => by
      have e := hB.isTangentForm hA hg0 hU j
      rwa [hd.mfderiv_eq] at e) (vectorIn (𝓡 (moduliDim g n)) ζ (F b).toModuli v)
  rw [hL.isHolomorphicChart.rawDeriv_symm_vectorIn hm] at h1
  have h2 := h1.conjugate (k b) hLb
  rw [← hb] at h2
  exact hv.eqOn hg hh h2 (differentiableOn_of_isAdjointDifferential hφ)
    (hB.differentiableOn_conj hU _ (k b))

section Holomorphic

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {F : V → IrreducibleRep g n d} (hF : ∀ b, IsSmoothFamilyAt 𝓘(ℝ, V) F b)
  (hFJ : IsHolomorphicInto (𝓡 (moduliDim g n)) (fun x => J x) fun b => (F b).toModuli)
  {σ : V → EuclideanSpace ℝ (Fin (moduliDim g n))} {φ : V → ℂ → Matrix (Fin n) (Fin n) ℂ}
  (hφ : ∀ b, IsAdjointDifferential h (F b) (φ b)) (hφσ : ∀ b, IsTangentForm h (F b) (σ b) (φ b))

include hF hFJ hφ hφσ

/-- **The forms of a holomorphic family of tangent vectors** are smooth, and their antiholomorphic
derivatives are exact up to the commutator with an antiholomorphic connection. -/
theorem IsHolomorphicAlong.exists_cderiv_eq
    (hσ : IsHolomorphicAlong (𝓡 (moduliDim g n)) (fun x => J x) (fun b => (F b).toModuli) σ) :
    ContDiffOn ℝ ∞ (uncurry φ) (univ ×ˢ upperHalfPlaneSet) ∧ ∀ a v E,
      IsAffineSection h (F a) (logVariation F (v, I • v) a) E →
        (∀ z ∈ upperHalfPlaneSet, dz E z = 0) → ∃ e, IsAffineSection h (F a) 0 e ∧
          ∀ z ∈ upperHalfPlaneSet, cderiv (v, I • v) (fun b => φ b z) a -
            (E z * φ a z - φ a z * E z) = dz e z := by
  have key : ∀ a, (∀ z ∈ upperHalfPlaneSet, ContDiffAt ℝ ∞ (uncurry φ) (a, z)) ∧ ∀ v E,
      IsAffineSection h (F a) (logVariation F (v, I • v) a) E →
        (∀ z ∈ upperHalfPlaneSet, dz E z = 0) → ∃ e, IsAffineSection h (F a) 0 e ∧
          ∀ z ∈ upperHalfPlaneSet, cderiv (v, I • v) (fun b => φ b z) a -
            (E z * φ a z - φ a z * E z) = dz e z := fun a => by
    obtain ⟨m, ζ, R, U, B, k, hL⟩ := exists_isLocalFrame hA hg hJ hC hF a
    have hB := hL.isConnectionFrame
    have hev := hL.eventually_eq hA hg hJ hFJ.1.continuousAt
    set s : V → Fin m → ℂ := fun b => ζ (F b).toModuli with hs
    set τ : V → Fin m → ℂ := fun b => vectorIn (𝓡 (moduliDim g n)) ζ (F b).toModuli (σ b) with hτ
    have hsd : ∀ᶠ b in 𝓝 a, DifferentiableAt ℂ s b := hev.mono fun b hb =>
      differentiableAt_pi.2 fun j => hFJ.2 _ b (hL.isHolomorphicChart.eventually hb.1 j)
    have hτd : ∀ᶠ b in 𝓝 a, DifferentiableAt ℂ τ b := hev.mono fun b hb =>
      differentiableAt_pi.2 fun j => hσ _ b (hL.isHolomorphicChart.eventually hb.1 j)
    have hφ' : ∀ᶠ b in 𝓝 a, ∀ z ∈ upperHalfPlaneSet, φ b z =
        (k b).1 * (∑ j, τ b j • IsConnectionFrame.form B j (s b, z)) * star (k b).1 :=
      hev.mono fun b hb => hb.2.2 (σ b) (φ b) (hφ b) (hφσ b)
    refine ⟨fun z hz => ?_, fun v E hE hE0 => ?_⟩
    · have h1 : uncurry φ =ᶠ[𝓝 (a, z)] fun p => (k p.1).1 *
          (∑ j, τ p.1 j • IsConnectionFrame.form B j (s p.1, p.2)) * star (k p.1).1 := by
        filter_upwards [(continuous_fst.tendsto (a, z)).eventually hφ',
          (continuous_snd.tendsto (a, z)).eventually (isOpen_upperHalfPlaneSet.mem_nhds hz)]
          with p h1 h2 using h1 p.2 h2
      have hk : ContDiffAt ℝ ∞ (fun p : V × ℂ => (k p.1).1) (a, z) :=
        ContDiffAt.comp (g := fun b => (k b).1) (a, z) hL.contDiffAt contDiffAt_fst
      have hτ' := contDiffAt_of_eventually_differentiableAt hτd
      have hs' := contDiffAt_of_eventually_differentiableAt hsd
      refine ContDiffAt.congr_of_eventuallyEq ?_ h1
      refine (hk.mul (ContDiffAt.sum fun j _ => ContDiffAt.smul
        (ContDiffAt.comp (g := fun b => τ b j) (a, z) (contDiffAt_pi.1 hτ' j) contDiffAt_fst)
        (ContDiffAt.comp (f := fun p : V × ℂ => (s p.1, p.2)) (a, z)
          (hB.contDiffAt_form j ⟨hL.mem, hz⟩) ((ContDiffAt.comp (g := s) (a, z) hs'
            contDiffAt_fst).prodMk contDiffAt_snd)))).mul ?_
      exact (starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] _).contDiff.contDiffAt.comp (a, z) hk
    · have hτa := hτd.self_of_nhds
      obtain ⟨e, he, hez⟩ := hB.exists_cderiv_conjugate_eq hg hh hsd.self_of_nhds hL.mem
        (hL.contDiffAt.differentiableAt (by simp)) hL.eq_conjugate (hτa.restrictScalars ℝ) hE hE0
      refine ⟨e, he, fun z hz => ?_⟩
      rw [cderiv_congr (hφ'.mono fun b hb => hb z hz), hez z hz, hφ'.self_of_nhds z hz,
        Finset.sum_eq_zero fun j _ => by
          have hj := differentiableAt_pi.1 hτa j
          rw [(differentiableAt_iff_cderiv_eq_zero (hj.restrictScalars ℝ)).1 hj, zero_smul]]
      simp
  exact ⟨fun p hp => ((key p.1).1 p.2 hp.2).contDiffWithinAt, fun a => (key a).2⟩

omit hF hFJ in
/-- The forms of a holomorphic family of tangent vectors along a family of representations that
comes from gauge transformations with holomorphic connection forms. -/
theorem IsGaugeFamily.exists_cderiv_eq {ρ₀ : IrreducibleRep g n d}
    {u : V → ℂ → Matrix (Fin n) (Fin n) ℂ} (hu : IsGaugeFamily h ρ₀ F u)
    (hβ : ∀ z ∈ upperHalfPlaneSet, Differentiable ℂ fun a => (u a z)⁻¹ * dz (u a) z)
    (hσ : IsHolomorphicAlong (𝓡 (moduliDim g n)) (fun x => J x) (fun b => (F b).toModuli) σ) :
    ContDiffOn ℝ ∞ (uncurry φ) (univ ×ˢ upperHalfPlaneSet) ∧ ∀ a v, ∃ e,
      IsAffineSection h (F a) 0 e ∧ ∀ z ∈ upperHalfPlaneSet, cderiv (v, I • v) (fun b => φ b z) a -
        (gaugeVariation u (v, I • v) a z * φ a z - φ a z * gaugeVariation u (v, I • v) a z) =
          dz e z := by
  have h1 := hσ.exists_cderiv_eq hA hg hJ hC hu.isSmoothFamilyAt
    (hu.isHolomorphicInto hA hg hJ hβ) hφ hφσ
  refine ⟨h1.1, fun a v => h1.2 a v _ (hu.isAffineSection (v, I • v) a) fun z hz => ?_⟩
  rw [hu.dz_gaugeVariation _ a hz, (differentiableAt_iff_cderiv_eq_zero
    ((hβ z hz a).restrictScalars ℝ)).1 (hβ z hz a), mul_zero, zero_mul]

/-- **Tangent vectors with holomorphic forms** whose antiholomorphic derivatives are exact, up to
the commutator with an antiholomorphic connection, depend holomorphically on the parameter. -/
theorem isHolomorphicAlong_of_cderiv_eq
    (hφs : ContDiffOn ℝ ∞ (uncurry φ) (univ ×ˢ upperHalfPlaneSet))
    {E : V → V → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hE : ∀ a v, IsAffineSection h (F a) (logVariation F (v, I • v) a) (E a v))
    (hE0 : ∀ a v, ∀ z ∈ upperHalfPlaneSet, dz (E a v) z = 0)
    (hex : ∀ a v, ∃ e, IsAffineSection h (F a) 0 e ∧ ∀ z ∈ upperHalfPlaneSet,
      cderiv (v, I • v) (fun b => φ b z) a - (E a v z * φ a z - φ a z * E a v z) = dz e z) :
    IsHolomorphicAlong (𝓡 (moduliDim g n)) (fun x => J x) (fun b => (F b).toModuli) σ := by
  intro f a hf
  obtain ⟨m, ζ, R, U, B, k, hL⟩ := exists_isLocalFrame hA hg hJ hC hF a
  have hB := hL.isConnectionFrame
  have hz := hL.isHolomorphicChart
  have hev := hL.eventually_eq hA hg hJ hFJ.1.continuousAt
  set s : V → Fin m → ℂ := fun b => ζ (F b).toModuli with hs
  set τ : V → Fin m → ℂ := fun b => vectorIn (𝓡 (moduliDim g n)) ζ (F b).toModuli (σ b) with hτ
  have hsd : ∀ᶠ b in 𝓝 a, DifferentiableAt ℂ s b := hev.mono fun b hb =>
    differentiableAt_pi.2 fun j => hFJ.2 _ b (hz.eventually hb.1 j)
  have hφ' : ∀ᶠ b in 𝓝 a, ∀ z ∈ upperHalfPlaneSet, φ b z =
      (k b).1 * (∑ j, τ b j • IsConnectionFrame.form B j (s b, z)) * star (k b).1 :=
    hev.mono fun b hb => hb.2.2 (σ b) (φ b) (hφ b) (hφσ b)
  -- the coordinates of the tangent vectors are smooth
  have hτs : ContDiffAt ℝ ∞ τ a := by
    have hs' := contDiffAt_of_eventually_differentiableAt hsd
    refine contDiffAt_coefficients (X := upperHalfPlaneSet × Fin n × Fin n)
      (e := fun j b x => IsConnectionFrame.form B j (s b, x.1) x.2.1 x.2.2) (fun j x => ?_)
      (Fintype.linearIndependent_iff.2 fun c hc j => ?_) fun x => ?_
    · exact contDiffAt_matrix_iff.1 (ContDiffAt.comp (f := fun b => (s b, (x.1 : ℂ))) a
        (hB.contDiffAt_form j ⟨hL.mem, x.1.2⟩) (hs'.prodMk contDiffAt_const)) x.2.1 x.2.2
    · refine congrFun (hB.eq_zero (s a) hL.mem c fun z hz => ?_) j
      simp only [← hB.form_eq_dz _ (show s a ∈ U from hL.mem) hz]
      refine Matrix.ext fun p q => ?_
      simpa [Matrix.sum_apply] using congrFun hc (⟨z, hz⟩, p, q)
    · have hk : ContDiffAt ℝ ∞ (fun b => star (k b).1 * φ b x.1 * (k b).1) a :=
        (((starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] _).contDiff.contDiffAt.comp a
          hL.contDiffAt).mul (ContDiffAt.comp (g := uncurry φ) (f := fun b => (b, (x.1 : ℂ))) a
            (hφs.contDiffAt ((isOpen_univ.prod isOpen_upperHalfPlaneSet).mem_nhds
              ⟨mem_univ a, x.1.2⟩)) (by fun_prop))).mul hL.contDiffAt
      refine (contDiffAt_matrix_iff.1 hk x.2.1 x.2.2).congr_of_eventuallyEq ?_
      filter_upwards [hφ'] with b hb
      rw [hb x.1 x.1.2]
      have h1 := star_mul_self_special (k b)
      simp only [mul_assoc, h1, mul_one]
      rw [← mul_assoc, h1, one_mul]
      simp [Matrix.sum_apply]
  have hτd : DifferentiableAt ℂ τ a := by
    have hτr := hτs.differentiableAt (by simp)
    refine (differentiableAt_iff_cderiv_eq_zero hτr).2 fun v => ?_
    obtain ⟨e, he, hez⟩ := hex a v
    obtain ⟨e', he', hez'⟩ := hB.exists_cderiv_conjugate_eq hg hh hsd.self_of_nhds hL.mem
      (hL.contDiffAt.differentiableAt (by simp)) hL.eq_conjugate hτr (hE a v) (hE0 a v)
    set c : Fin m → ℂ := fun j => cderiv (v, I • v) (fun b => τ b j) a with hc
    have h1 : ∀ z ∈ upperHalfPlaneSet, dz (fun w => e w - e' w) z = (k a).1 *
        (∑ j, c j • IsConnectionFrame.form B j (s a, z)) * star (k a).1 := fun z hz => by
      rw [dz_sub (he.differentiableAt hz) (he'.differentiableAt hz), ← hez z hz,
        cderiv_congr (hφ'.mono fun b hb => hb z hz), hez' z hz, hφ'.self_of_nhds z hz]
      abel
    have h2 := he.sub he'
    rw [sub_self] at h2
    have h3 : c = 0 := hB.eq_zero (s a) hL.mem c fun z hz => by
      have h4 := (h2.dz_eq_zero_of_differentiableOn hg hh
        ((hB.differentiableOn_conj hL.mem c (k a)).congr h1) hz).1
      rw [h1 z hz] at h4
      have h5 := congrArg (fun A => star (k a).1 * A * (k a).1) h4
      have h6 := star_mul_self_special (k a)
      simp only [mul_assoc, h6, mul_one, mul_zero, zero_mul] at h5
      rw [← mul_assoc, h6, one_mul] at h5
      simpa only [hB.form_eq_dz _ (show s a ∈ U from hL.mem) hz] using h5
    funext j
    exact (cderiv_clm (ContinuousLinearMap.proj j) hτr).symm.trans (congrFun h3 j)
  have h1 : (fun b => dComplex (𝓡 (moduliDim g n)) f (F b).toModuli (σ b)) =ᶠ[𝓝 a]
      fun b => fderiv ℂ (fun c => f (ζ.symm c)) (s b) (τ b) := by
    filter_upwards [hFJ.1.continuousAt.eventually hf, hev] with b hb hb'
    rw [hz.dComplex_eq hb'.1 hb.1, (hz.differentiableAt hb'.1 hb).fderiv_restrictScalars ℝ]
    rfl
  exact (((hz.analyticAt hL.mem_source hf).fderiv.differentiableAt.comp a
    hsd.self_of_nhds).clm_apply hτd).congr_of_eventuallyEq h1

end Holomorphic

end FurtherTheory.Faithful
