/-
The metric of the moduli space as the Gram matrix of twisted holomorphic forms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Quantum
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.GramMatrix
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Kahler
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.PeriodPairing

/-!
# The metric of the moduli space

The derivative of a family of representations along a parameter is, up to a coboundary, the cocycle
of the periods of the derivative of a holomorphic matrix function that moves under the surface group
as the family does.  So the matrix of the metric of the moduli space in complex coordinates is a
multiple of the Gram matrix of these derivatives.

## Main results

* `FurtherTheory.Faithful.isCoboundary_sub_of_hasDerivAt`
* `FurtherTheory.Faithful.IsConnectionFrame.kahlerMatrix_eq`
-/

open Complex Matrix Set MeasureTheory FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator Real Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : IrreducibleRep g n d}

/-- A function without derivative `∂̄` has the complex derivative `∂`. -/
theorem hasDerivAt_of_dzbar_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : ℂ → V}
    {z : ℂ} (hf : DifferentiableAt ℝ f z) (h : dzbar f z = 0) : HasDerivAt f (dz f z) z := by
  simpa using (hasFDerivAt_of_restrictScalars
    (f' := (ContinuousLinearMap.id ℂ ℂ).smulRight (dz f z)) ℝ hf.hasFDerivAt
      (ContinuousLinearMap.ext fun v => by simp [fderiv_apply_eq_dz, h])).hasDerivAt

/-- The periods of a twisted form are the differences of the skew parts of a holomorphic
primitive. -/
theorem harmonicPeriod_eq_of_hasDerivAt (hh : IsTeichmullerPoint h)
    {f A : ℂ → Matrix (Fin n) (Fin n) ℂ} (hf : IsAdjointDifferential h ρ f)
    (hA : ∀ z ∈ upperHalfPlaneSet, HasDerivAt (fun w => toVec (A w)) (toVec (f z)) z)
    (y : SurfaceGroupExtension g) : harmonicPeriod h hh hf y =
      A (moebius (h y) I) - star (A (moebius (h y) I)) - (A I - star (A I)) := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  let σ : EuclideanSpace ℂ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n × Fin n) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => toVec (star (toVec.symm v))
        map_add' := fun v w => by simp
        map_smul' := fun r v => by
          rw [← Complex.coe_smul, map_smul, star_smul, map_smul, RingHom.id_apply]
          simp }
  have hσ : ∀ B, σ (toVec B) = toVec (star B) := fun B => by simp [σ]
  have hs : ContDiffOn ℝ ∞ (fun w => toVec (A w)) upperHalfPlaneSet :=
    (DifferentiableOn.contDiffOn (fun w hw => (hA w hw).differentiableAt.differentiableWithinAt)
      isOpen_upperHalfPlaneSet).restrict_scalars ℝ
  have key := segmentPeriod_eq_sub (f := f) (P := fun w => toVec (A w) - σ (toVec (A w)))
    (hs.sub (σ.contDiff.comp_contDiffOn hs)) (fun w hw => by
      have h1 := (hA w hw).hasFDerivAt.restrictScalars ℝ
      refine dz_eq_of_hasFDerivAt (h1.sub (σ.hasFDerivAt.comp w h1)) fun v => ?_
      have h2 : σ (v • toVec (f w)) = conj v • toVec (star (f w)) := by
        rw [← map_smul, hσ, star_smul, map_smul]
        rfl
      simpa [sub_eq_add_neg] using h2) hI (moebius_mem (h y) hI)
  refine Eq.trans ?_ (key.trans ?_)
  · rw [harmonicPeriod, ← moebius_coe, UpperHalfPlane.coe_I]
  · simp only [hσ, ← map_sub, LinearEquiv.symm_apply_apply]

/-- A holomorphic matrix function that moves under the marked generators by `β` gives the class of
the cocycle `β - βᴴ`: it is that of the periods of the derivative. -/
theorem isCoboundary_sub_of_hasDerivAt (hh : IsTeichmullerPoint h)
    {f A : ℂ → Matrix (Fin n) (Fin n) ℂ} (hf : IsAdjointDifferential h ρ f)
    (hA : ∀ z ∈ upperHalfPlaneSet, HasDerivAt (fun w => toVec (A w)) (toVec (f z)) z)
    (hA0 : Matrix.trace (A I) = 0) {β : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ}
    (hβ : ∀ x, A (moebius (markedGenerator h x) I) = β x +
      ρ.holonomy (FreeGroup.of x) * A I * star (ρ.holonomy (FreeGroup.of x)))
    {c c' : ρ.tangentCocycles} (hc : ∀ x, c.1 (FreeGroup.of x) = β x - star (β x))
    (hc' : ∀ x, c'.1 (FreeGroup.of x) = harmonicPeriod h hh hf (PresentedGroup.of (some x))) :
    IsCoboundary (c - c') := by
  refine isCoboundary_of_generators (X := A I - star (A I)) (by simp) (by
    simp [star_eq_conjTranspose, hA0]) fun x => ?_
  have h1 := hβ x
  rw [markedGenerator] at h1
  refine (congrArg₂ (· - ·) (hc x) ((hc' x).trans
    (harmonicPeriod_eq_of_hasDerivAt hh hf hA _))).trans ?_
  rw [h1]
  simp only [star_add, star_mul, star_star, mul_sub, sub_mul, mul_assoc]
  abel

/-- The derivative of a smooth family of classes of representations is the tangent vector of the
derivative of the family. -/
theorem IsTangentMap.exists_mfderiv_eq {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
    {F : P → IrreducibleRep g n d} {p : P}
    {L : (F p).tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hL : IsTangentMap (F p) L) (hF : ∀ᶠ q in 𝓝 p, IsSmoothFamilyAt 𝓘(ℝ, P) F q)
    (hd : MDifferentiableAt 𝓘(ℝ, P) (𝓡 (moduliDim g n)) (fun q => (F q).toModuli) p) (v : P) :
    ∃ c : (F p).tangentCocycles,
      (mfderiv 𝓘(ℝ, P) (𝓡 (moduliDim g n)) (fun q => (F q).toModuli) p v :
        EuclideanSpace ℝ (Fin (moduliDim g n))) = L c ∧
      ∀ w, c.1 w = fderiv ℝ (fun r => (F r).holonomy w) p v * star ((F p).holonomy w) := by
  refine ⟨_, hL.mfderiv_family hF hd v, fun w => ?_⟩
  rw [← holonomy_inv]
  rfl

/-- **The metric of the moduli space** in complex coordinates is a multiple of the Gram matrix of
the twisted forms of the coordinates. -/
theorem IsConnectionFrame.kahlerMatrix_eq {m : ℕ} {F : (Fin m → ℂ) → IrreducibleRep g n d}
    {U : Set (Fin m → ℂ)} {B : Fin m → (Fin m → ℂ) × ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hB : IsConnectionFrame h F U B) (Q : QuantumModuli g n d) (hh : IsTeichmullerPoint h)
    {ι : RelatorGroup g →* SL(2, ℝ)} (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    (hp : IsProperCocompact ι) {χ : ℂ → ℝ} (hχ : IsCutoff ι χ) {s : Fin m → ℂ} (hs : s ∈ U) :
    (letI := Q.charted; kahlerMatrix (𝓡 (moduliDim g n)) Q.form (fun q => (F q).toModuli) s) =
      ((ampleMultiple n d / π : ℝ) : ℂ) • formGram B χ s := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hF : ∀ᶠ q in 𝓝 s, IsSmoothFamilyAt 𝓘(ℝ, Fin m → ℂ) F q :=
    Filter.eventually_of_mem (hB.isOpen.mem_nhds hs) hB.isSmoothFamilyAt
  obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff (two_pos.trans_le hg) (F s)
  have hd : MDifferentiableAt 𝓘(ℝ, Fin m → ℂ) (𝓡 (moduliDim g n)) (fun q => (F q).toModuli) s :=
    (IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff (two_pos.trans_le hg)
      hF.self_of_nhds).mdifferentiableAt (by simp)
  -- the cocycles of the periods of the forms
  set f : Fin m → ℂ → Matrix (Fin n) (Fin n) ℂ := fun a z => form B a (s, z)
  have hf : ∀ a, IsAdjointDifferential h (F s) (f a) := fun a => hB.isAdjointDifferential_form a hs
  have hper : ∀ {f : ℂ → Matrix (Fin n) (Fin n) ℂ} (hf : IsAdjointDifferential h (F s) f),
      ∃ c : (F s).tangentCocycles, ∀ x, c.1 (FreeGroup.of x) =
        harmonicPeriod h hh hf (PresentedGroup.of (some x)) := fun hf => by
    obtain ⟨c, hc⟩ := exists_periodCocycle hg hh hf
    exact ⟨c, fun x => by rw [hc, FreeGroup.map.of]; rfl⟩
  choose p hp using fun a => hper (hf a)
  choose p' hp' using fun a => hper (hf a).negStar
  have htr : ∀ a, (B a (s, I)).trace = 0 := fun a => hB.trace_eq_zero a (s, I) ⟨hs, hI⟩
  have hA : ∀ a, ∀ z ∈ upperHalfPlaneSet,
      HasDerivAt (fun w => toVec (B a (s, w))) (toVec (f a z)) z := fun a z hz => by
    have h1 : DifferentiableAt ℝ (fun w => B a (s, w)) z := DifferentiableAt.comp (g := B a)
      (f := fun w => (s, w)) z ((hB.contDiffAt a ⟨hs, hz⟩).differentiableAt (by simp)) (by fun_prop)
    let T : Matrix (Fin n) (Fin n) ℂ →L[ℂ] EuclideanSpace ℂ (Fin n × Fin n) :=
      LinearMap.toContinuousLinearMap toVec.toLinearMap
    have h2 := dz_clm T h1
    rw [hB.dzbar_eq_zero a s hs z hz, map_zero, ← hB.form_eq_dz a hs hz] at h2
    exact (hasDerivAt_of_dzbar_eq_zero ((T.restrictScalars ℝ).differentiableAt.comp z h1)
      h2.2).congr_deriv h2.1
  choose V hV hVF using fun v => hL.exists_mfderiv_eq hF hd v
  have hskew : ∀ v w, star ((V v).1 w) = -(V v).1 w := fun v w => ((V v).2.1 w).1
  have hβ : ∀ a x, B a (s, moebius (markedGenerator h x) I) =
      (2⁻¹ : ℂ) • ((V (Pi.single a 1)).1 (FreeGroup.of x) -
        I • (V (I • Pi.single a 1)).1 (FreeGroup.of x)) +
      (F s).holonomy (FreeGroup.of x) * B a (s, I) * star ((F s).holonomy (FreeGroup.of x)) :=
    fun a x => by
    rw [hB.apply_moebius a s hs x I hI, hVF, hVF, dHol, wirtinger, smul_mul_assoc, add_mul,
      smul_mul_assoc, neg_smul, ← sub_eq_add_neg]
  have hL' : ∀ {c c' : (F s).tangentCocycles}, IsCoboundary (c - c') → L c = L c' := fun h =>
    sub_eq_zero.1 ((map_sub L _ _).symm.trans ((hL.eq_zero_iff _).2 h))
  have h1 : ∀ a, (mfderiv 𝓘(ℝ, Fin m → ℂ) (𝓡 (moduliDim g n)) (fun q => (F q).toModuli) s
      (Pi.single a 1) : EuclideanSpace ℝ (Fin (moduliDim g n))) = L (p a) := fun a =>
    (hV _).trans (hL' (isCoboundary_sub_of_hasDerivAt hh (hf a) (hA a)
      (htr a) (hβ a) (fun x => by
        simp only [star_smul, star_sub, hskew]
        simp
        module) (hp a)))
  have h2 : ∀ a, (mfderiv 𝓘(ℝ, Fin m → ℂ) (𝓡 (moduliDim g n)) (fun q => (F q).toModuli) s
      (I • Pi.single a 1 : Fin m → ℂ) : EuclideanSpace ℝ (Fin (moduliDim g n))) = L (p' a) :=
    fun a => (hV _).trans (hL' (isCoboundary_sub_of_hasDerivAt hh (hf a).negStar
      (A := fun z => I • B a (s, z)) (fun z hz => (hA a z hz).const_smul I)
      (by simp [htr])
      (fun x => by rw [hβ, smul_add, mul_smul_comm, smul_mul_assoc]) (fun x => by
        simp only [star_smul, star_sub, hskew, smul_smul, smul_sub, mul_left_comm I, I_mul_I]
        simp
        module) (hp' a)))
  -- the pairing of the cocycles
  ext a c
  have hv : ∀ a, ContinuousOn (fun z => toVec (f a z)) upperHalfPlaneSet := fun a =>
    (differentiableOn_euclidean.2 fun q => (hf a).1 q.1 q.2).continuousOn
  have hint : Integrable fun z => (χ z : ℂ) * inner ℂ (toVec (f c z)) (toVec (f a z)) :=
    integrable_cutoff hχ (ContinuousOn.inner (𝕜 := ℂ) (hv c) (hv a))
  have hK : formGram B χ s a c = ∫ z, (χ z : ℂ) * inner ℂ (toVec (f c z)) (toVec (f a z)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun z => by
      beta_reduce
      rw [inner_toVec, Matrix.trace_mul_comm, Complex.real_smul])
  set K := formGram B χ s a c
  have hre : K.re = ∫ z, χ z * (inner ℂ (toVec (f c z)) (toVec (f a z))).re :=
    (congrArg re hK).trans ((reCLM.integral_comp_comm hint).symm.trans (by simp))
  have him : K.im = ∫ z, χ z * (inner ℂ (toVec (f c z)) (toVec (f a z))).im :=
    (congrArg im hK).trans ((imCLM.integral_comp_comm hint).symm.trans (by simp))
  have hAB := IsAtiyahBottForm.apply_tangentMap hL Q.symplecticForm_eq
  have e1 : Q.form (F s).toModuli (L (p a)) (L (p c)) = -(ampleMultiple n d / π ^ 2) * K.im := by
    refine (hAB _ _).trans ?_
    rw [atiyahBottPairing_harmonicPeriod hg hh hι ‹_› hχ (hf a) (hf c) (hp a) (hp c), him]
    field_simp
  have e2 : Q.form (F s).toModuli (L (p a)) (L (p' c)) = ampleMultiple n d / π ^ 2 * K.re := by
    refine (hAB _ _).trans ?_
    have e : ∀ z, (inner ℂ (toVec (negStarDifferential (f c) z)) (toVec (f a z))).im =
        -(inner ℂ (toVec (f c z)) (toVec (f a z))).re := fun z => by
      simp [negStarDifferential]
    rw [atiyahBottPairing_harmonicPeriod hg hh hι ‹_› hχ (hf a) (hf c).negStar (hp a) (hp' c),
      hre]
    simp only [e, mul_neg, integral_neg]
    field_simp
  have e3 : kahlerMatrix (𝓡 (moduliDim g n)) Q.form (fun q => (F q).toModuli) s a c =
      π * (Q.form (F s).toModuli (L (p a)) (L (p' c)) -
        I * Q.form (F s).toModuli (L (p a)) (L (p c))) := by
    simp only [kahlerMatrix, Matrix.of_apply]
    rw [h1, h1, h2]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [e3, e1, e2, Matrix.smul_apply, smul_eq_mul]
  change _ = _ * K
  conv_rhs => rw [← re_add_im K]
  push_cast
  field_simp
  ring

end FurtherTheory.Faithful
