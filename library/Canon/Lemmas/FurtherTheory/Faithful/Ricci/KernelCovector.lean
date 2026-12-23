/-
The constant term of the Cauchy kernels as a covector of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.SymplecticForm
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.KernelForm
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.SurfaceFamily

/-!
# The covector of the Cauchy kernel

The harmonic primitives of the tangent cocycles make the antilinear form of the constant term of the
Cauchy kernel a covector at every class of irreducible representations.  It does not depend on the
choice of the representation in the class.

## Main results

* `FurtherTheory.Faithful.IsHarmonicPrimitive.conjugate`: harmonic primitives at a conjugate
  representation.
* `FurtherTheory.Faithful.exists_kernelCovector`
-/

open Complex Matrix Set Filter Topology FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : IrreducibleRep g n d}
  {c c' : FreeGroup (Fin g × Fin 2) → Matrix (Fin n) (Fin n) ℂ}
  {Ψ Ψ' : ℂ → EuclideanSpace ℂ (Fin n × Fin n)}

namespace IsHarmonicPrimitive

/-- The sum of two harmonic primitives. -/
theorem add (hΨ : IsHarmonicPrimitive h ρ c Ψ) (hΨ' : IsHarmonicPrimitive h ρ c' Ψ') :
    IsHarmonicPrimitive h ρ (c + c') fun z => Ψ z + Ψ' z where
  contDiffOn := hΨ.contDiffOn.add hΨ'.contDiffOn
  starVec_eq z hz := by rw [map_add, hΨ.starVec_eq z hz, hΨ'.starVec_eq z hz, neg_add]
  mem z hz := Submodule.add_mem _ (hΨ.mem z hz) (hΨ'.mem z hz)
  affine w z hz := by
    beta_reduce
    rw [hΨ.affine w z hz, hΨ'.affine w z hz, Pi.add_apply, map_add, map_add]
    exact add_add_add_comm _ _ _ _
  differentiableOn := (hΨ.differentiableOn.add hΨ'.differentiableOn).congr fun z hz =>
    (dz_add (differentiableAt_of_contDiffOn hΨ.contDiffOn hz)
      (differentiableAt_of_contDiffOn hΨ'.contDiffOn hz)).1

/-- A real multiple of a harmonic primitive. -/
theorem smul (hΨ : IsHarmonicPrimitive h ρ c Ψ) (a : ℝ) :
    IsHarmonicPrimitive h ρ (a • c) fun z => (a : ℂ) • Ψ z where
  contDiffOn := hΨ.contDiffOn.const_smul _
  starVec_eq z hz := by rw [starVec_smul, hΨ.starVec_eq z hz, conj_ofReal, smul_neg]
  mem z hz := Submodule.smul_mem _ _ (hΨ.mem z hz)
  affine w z hz := by
    beta_reduce
    rw [hΨ.affine w z hz, smul_add, Pi.smul_apply, ← Complex.coe_smul, map_smul, map_smul]
  differentiableOn := (hΨ.differentiableOn.const_smul (a : ℂ)).congr fun z hz =>
    (dz_const_smul _ (differentiableAt_of_contDiffOn hΨ.contDiffOn hz)).1

/-- The harmonic primitive at a conjugate representation. -/
theorem conjugate (hΨ : IsHarmonicPrimitive h ρ c Ψ) (k : specialUnitaryGroup (Fin n) ℂ) :
    IsHarmonicPrimitive h (Faithful.conjugate k ρ) (fun w => k.1 * c w * star k.1)
      fun z => sandwich k.1 (star k.1) (Ψ z) where
  contDiffOn := ((sandwich k.1 (star k.1)).restrictScalars ℝ).contDiff.comp_contDiffOn hΨ.contDiffOn
  starVec_eq z hz := by
    have e := hΨ.starVec_eq z hz
    obtain ⟨A, hA⟩ := toVec.surjective (Ψ z)
    rw [← hA, starVec_toVec] at e
    rw [← hA, ← map_neg, ← e, sandwich_toVec, sandwich_toVec, starVec_toVec, StarMul.star_mul,
      StarMul.star_mul, star_star, mul_assoc]
  mem z hz := by
    have e := hΨ.mem z hz
    obtain ⟨A, hA⟩ := toVec.surjective (Ψ z)
    rw [← hA, mem_traceFreeSpace, LinearEquiv.symm_apply_apply] at e
    rw [← hA, sandwich_toVec, mem_traceFreeSpace, LinearEquiv.symm_apply_apply, trace_mul_cycle,
      star_mul_self_special, one_mul, e]
  affine w z hz := by
    have e := hΨ.affine w z hz
    obtain ⟨A, hA⟩ := toVec.surjective (Ψ z)
    rw [MonoidHom.comp_apply, ← hA, adjointRep_mk] at e
    beta_reduce
    rw [e, ← hA, map_add, sandwich_toVec, sandwich_toVec, sandwich_toVec, MonoidHom.comp_apply,
      adjointRep_mk, holonomy_conjugate]
    congr 2
    simp only [StarMul.star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star k.1) k.1, ← mul_assoc (star k.1) k.1, star_mul_self_special, one_mul,
      one_mul]
  differentiableOn := ((sandwich k.1 (star k.1)).differentiable.comp_differentiableOn
    hΨ.differentiableOn).congr fun z hz =>
      (dz_clm (sandwich k.1 (star k.1)) (differentiableAt_of_contDiffOn hΨ.contDiffOn hz)).1

end IsHarmonicPrimitive

/-- The harmonic primitive of a coboundary is constant. -/
theorem isHarmonicPrimitive_const {X : Matrix (Fin n) (Fin n) ℂ} (hX : star X = -X)
    (hX0 : X.trace = 0) (hc : ∀ w, c w = X - ρ.holonomy w * X * star (ρ.holonomy w)) :
    IsHarmonicPrimitive h ρ c fun _ => toVec X where
  contDiffOn := contDiffOn_const
  starVec_eq z hz := by rw [starVec_toVec, hX, map_neg]
  mem z hz := by rwa [mem_traceFreeSpace, LinearEquiv.symm_apply_apply]
  affine w z hz := by
    beta_reduce
    rw [MonoidHom.comp_apply, adjointRep_mk, hc, ← map_add, sub_add_cancel]
  differentiableOn := (differentiableOn_const 0).congr fun z _ => by simp [dz]

/-- Every tangent cocycle has a harmonic primitive. -/
theorem exists_isHarmonicPrimitive (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (c : ρ.tangentCocycles) : ∃ Ψ, IsHarmonicPrimitive h ρ c.1 Ψ := by
  have hS : IsSurfaceFamily (fun _ : ℝ => h) (fun _ => ρ) univ :=
    ⟨isOpen_univ, fun _ _ => hh, fun _ _ _ _ _ => contDiffAt_const,
      fun _ _ => isSmoothFamilyAt_const ρ _⟩
  obtain ⟨Ψ, -, hΨ⟩ := hS.exists_harmonicPrimitive hg (c := fun _ => c.1) (fun _ _ => c.2)
    fun _ _ _ _ _ => contDiffAt_const
  exact ⟨Ψ 0, hΨ 0 trivial⟩

/-- The derivative of the harmonic primitive is unique. -/
theorem IsHarmonicPrimitive.dz_eqOn (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hΨ : IsHarmonicPrimitive h ρ c Ψ) (hΨ' : IsHarmonicPrimitive h ρ c Ψ') :
    EqOn (dz Ψ) (dz Ψ') upperHalfPlaneSet := fun _ hz =>
  (dz_congr (eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) (hΨ.eqOn hg hh hΨ'))).1

/-- The Cauchy kernel of a conjugate representation. -/
theorem IsCauchyKernel.conjugate {ι : RelatorGroup g →* SL(2, ℝ)}
    {K : ℂ → ℂ → MatrixVec n →L[ℂ] MatrixVec n}
    (hK : IsCauchyKernel ι (adjointRep ρ) (traceFreeCLM n) K) (k : specialUnitaryGroup (Fin n) ℂ) :
    IsCauchyKernel ι (adjointRep (Faithful.conjugate k ρ)) (traceFreeCLM n) fun z w =>
      sandwich k.1 (star k.1) ∘L K z w ∘L sandwich (star k.1) k.1 := by
  have hk : k.1 * star k.1 = 1 := mul_eq_one_comm.1 (star_mul_self_special k)
  have e1 : (adjointIso k : MatrixVec n →L[ℂ] MatrixVec n) = sandwich k.1 (star k.1) := by
    ext1 v
    obtain ⟨Y, rfl⟩ := toVec.surjective v
    exact (adjointIso_toVec _ _).trans (sandwich_toVec _ _ _).symm
  have e2 : ((adjointIso k).symm : MatrixVec n →L[ℂ] MatrixVec n) = sandwich (star k.1) k.1 := by
    ext1 v
    obtain ⟨Y, rfl⟩ := toVec.surjective v
    refine (adjointIso k).injective (((adjointIso k).apply_symm_apply _).trans ?_)
    rw [sandwich_toVec, adjointIso_toVec]
    simp only [mul_assoc, hk, mul_one]
    rw [← mul_assoc, hk, one_mul]
  rw [← e1, ← e2]
  refine hK.map (adjointIso k) (fun γ v => ?_) fun v => ?_
  · obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
    obtain ⟨Y, rfl⟩ := toVec.surjective v
    rw [adjointRep_mk, adjointIso_toVec, adjointIso_toVec, adjointRep_mk, holonomy_conjugate]
    congr 1
    simp only [StarMul.star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star k.1) k.1, ← mul_assoc (star k.1) k.1, star_mul_self_special, one_mul,
      one_mul]
  · obtain ⟨Y, rfl⟩ := toVec.surjective v
    rw [traceFreeCLM_toVec, adjointIso_toVec, adjointIso_toVec, traceFreeCLM_toVec, trace_mul_cycle,
      star_mul_self_special, one_mul, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
      hk]

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]

/-- **The covector of the Cauchy kernel** at a class of irreducible representations. -/
theorem exists_kernelCovector (hA : IsModuliAtlas g n d) (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (m : irreducibleModuli g n d) :
    ∃ b : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ,
      ∀ (ρ : IrreducibleRep g n d) L (c : ρ.tangentCocycles) Ψ χ K, ρ.toModuli = m →
        IsTangentMap ρ L → IsHarmonicPrimitive h ρ c.1 Ψ → IsCutoff (markingHom h) χ →
        IsCauchyKernel (markingHom h) (adjointRep ρ) (traceFreeCLM n) K →
        b (L c) = -2 * (kernelForm χ (fun z => K z z) fun z => toVec.symm (dz Ψ z)).re := by
  have hp := isProperCocompact_markingHom hg hh
  obtain ⟨ρ₀, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  obtain ⟨L₀, hL₀⟩ := hA.exists_isTangentMap (by omega) ρ₀
  obtain ⟨χ₀, hχ₀⟩ := exists_isCutoff hp
  obtain ⟨K₀, hK₀⟩ : ∃ K, IsCauchyKernel (markingHom h) (adjointRep ρ₀) (traceFreeCLM n) K := by
    obtain ⟨K, B, hK⟩ := (isKernelFamily_adjointRep (P := ℝ) hg isOpen_univ
      (ι := fun _ => markingHom h) (F := fun _ => ρ₀) (fun _ _ => hp)
      (fun _ _ _ _ _ => contDiffAt_const)
      fun _ _ _ _ _ => contMDiffAt_const).exists_isCauchyFamily
    exact ⟨K 0, hK.isCauchyKernel 0 trivial⟩
  choose Ψ₀ hΨ₀ using fun c : ρ₀.tangentCocycles => exists_isHarmonicPrimitive hg hh c
  have hf := fun c => continuousOn_of_isAdjointDifferential (hΨ₀ c).isAdjointDifferential
  let ℓ : ρ₀.tangentCocycles →ₗ[ℝ] ℝ :=
    { toFun := fun c => -2 * (kernelForm χ₀ (fun z => K₀ z z) fun z => toVec.symm (dz (Ψ₀ c) z)).re
      map_add' := fun c c' => by
        rw [← mul_add, ← Complex.add_re, ← kernelForm_add hχ₀ hK₀.continuousOn_self (hf c) (hf c')]
        congr 2
        refine kernelForm_congr hχ₀ (eqOn_refl _ _) fun z hz => ?_
        beta_reduce
        rw [(hΨ₀ (c + c')).dz_eqOn hg hh ((hΨ₀ c).add (hΨ₀ c')) hz, ← map_add]
        exact congrArg _ (dz_add (differentiableAt_of_contDiffOn (hΨ₀ c).contDiffOn hz)
          (differentiableAt_of_contDiffOn (hΨ₀ c').contDiffOn hz)).1
      map_smul' := fun a c => by
        rw [kernelForm_congr hχ₀ (eqOn_refl _ _) (f' := fun z => (a : ℂ) • toVec.symm (dz (Ψ₀ c) z))
          fun z hz => ?_, kernelForm_smul, conj_ofReal, re_ofReal_mul, RingHom.id_apply,
          smul_eq_mul, mul_left_comm]
        beta_reduce
        rw [(hΨ₀ (a • c)).dz_eqOn hg hh ((hΨ₀ c).smul a) hz, ← map_smul]
        exact congrArg _
          (dz_const_smul _ (differentiableAt_of_contDiffOn (hΨ₀ c).contDiffOn hz)).1 }
  have hℓ : ∀ c, L₀ c = 0 → ℓ c = 0 := fun c hc => by
    obtain ⟨X, hX, hX0, hX'⟩ := (hL₀.eq_zero_iff c).1 hc
    change -2 * (kernelForm χ₀ (fun z => K₀ z z) fun z => toVec.symm (dz (Ψ₀ c) z)).re = 0
    rw [kernelForm_congr hχ₀ (eqOn_refl _ _) (f' := fun z => (0 : ℂ) • toVec.symm (dz (Ψ₀ c) z))
      fun z hz => ?_, kernelForm_smul, map_zero, zero_mul, zero_re, mul_zero]
    beta_reduce
    rw [(hΨ₀ c).dz_eqOn hg hh (isHarmonicPrimitive_const hX hX0 hX') hz, zero_smul]
    simp [dz]
  obtain ⟨S, hS⟩ := L₀.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hL₀.surjective)
  refine ⟨(ℓ ∘ₗ S).toContinuousLinearMap, fun ρ L c Ψ χ K hρ hL hΨ hχ hK => ?_⟩
  obtain ⟨k, rfl⟩ := toModuli_eq_iff.1 hρ
  have hk : k.1 * star k.1 = 1 := mul_eq_one_comm.1 (star_mul_self_special k)
  have h1 : ℓ (S (L c)) = ℓ (conjugateCocycle k c) := by
    rw [← sub_eq_zero, ← map_sub]
    refine hℓ _ ?_
    rw [map_sub, hL.apply_conjugateCocycle hL₀, sub_eq_zero]
    exact DFunLike.congr_fun hS (L c)
  refine h1.trans (congrArg (fun x : ℂ => -2 * x.re) ?_)
  rw [← hK.kernelForm_congr_cutoff hg (markingHom_of hg hh) hp hΨ.isAdjointDifferential hχ₀ hχ,
    ← kernelForm_sandwich χ₀ (fun z => K z z) (fun z => toVec.symm (dz Ψ z)) hk]
  refine kernelForm_congr hχ₀ (fun z hz => ?_) fun z hz => ?_
  · exact hK₀.apply_self_eq (hK.conjugate k) hp (fun v => traceFreeCLM_eq_zero hg hp) hz
  · beta_reduce
    rw [(hΨ₀ (conjugateCocycle k c)).dz_eqOn hg hh (hΨ.conjugate k) hz]
    refine toVec.injective ?_
    rw [LinearEquiv.apply_symm_apply, ← sandwich_toVec, LinearEquiv.apply_symm_apply]
    exact (dz_clm (sandwich k.1 (star k.1))
      (differentiableAt_of_contDiffOn hΨ.contDiffOn hz)).1

end FurtherTheory.Faithful
