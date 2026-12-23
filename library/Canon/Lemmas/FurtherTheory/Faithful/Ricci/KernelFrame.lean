/-
The one-forms of the Cauchy kernels in complex coordinates of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.AntiInvariant
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.KernelOneForm
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.ModuliFrame
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.FrameForms

/-!
# The one-form of the Cauchy kernel in complex coordinates

Along a frame of connection forms, the component of type `(0, 1)` of the one-form of the Cauchy
kernel is the integral of the constant term of the kernel against the adjoint of the form of the
coordinate vector.

## Main results

* `FurtherTheory.Faithful.IsConnectionFrame.isTangentForm_sum`: the forms of all vectors.
* `FurtherTheory.Faithful.exists_kernelFrameForm`
-/

open Complex Matrix Set Filter Topology FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open Manifold
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n m : ℕ} {d : ZMod n}
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]

/-- **The forms of the vectors** in complex coordinates are the combinations of the forms of a
connection frame. -/
theorem IsConnectionFrame.isTangentForm_sum {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {F : (Fin m → ℂ) → IrreducibleRep g n d} {U : Set (Fin m → ℂ)}
    {B : Fin m → (Fin m → ℂ) × ℂ → Matrix (Fin n) (Fin n) ℂ} (hB : IsConnectionFrame h F U B)
    (hA : IsModuliAtlas g n d) (hg : 0 < g) {s : Fin m → ℂ} (hs : s ∈ U) (v : Fin m → ℂ) :
    IsTangentForm h (F s) (mfderiv 𝓘(ℝ, Fin m → ℂ) (𝓡 (moduliDim g n)) (fun q => (F q).toModuli) s
      v) fun z => ∑ k, v k • IsConnectionFrame.form B k (s, z) := by
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap hg (F s)
  have h1 := IsAffineSection.sum (t := Finset.univ) fun k _ => (hB.isAffineSection hs k).const_smul
    (v k)
  have h2 := IsAffineSection.sum (t := Finset.univ) fun k _ =>
    (hB.isAffineSection_neg_star hs k).const_smul (conj (v k))
  refine (IsTangentForm.of_family (v := v) hL (eventually_of_mem (hB.isOpen.mem_nhds hs)
    hB.isSmoothFamilyAt) ((hA.contMDiffAt_toModuli hg (hB.isSmoothFamilyAt s hs)).mdifferentiableAt
      (by simp)) (P := fun z => ∑ k, v k • B k (s, z) + ∑ k, conj (v k) • -star (B k (s, z)))
        ?_).congr fun z hz => ?_
  · convert h1.add h2 using 1
    funext x
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    simp only [logVariation, Pi.smul_apply, ← smul_mul_assoc, ← Finset.sum_mul, ← add_mul]
    simp only [(cderiv_holVector _ _ _).1, (cderiv_holVector _ _ _).2, ← dHol_eq_sum, ← dBar_eq_sum]
    congr 1
    simp only [cderiv, wirtinger, map_zero, smul_zero, add_zero]
    module
  · refine (dz_add (h1.differentiableAt hz) (h2.differentiableAt hz)).1.trans ?_
    rw [dz_sum_smul v fun k => (hB.isAffineSection hs k).differentiableAt hz,
      dz_sum_smul _ fun k => (hB.isAffineSection_neg_star hs k).differentiableAt hz]
    simp only [hB.dz_neg_star hs _ hz, smul_zero, Finset.sum_const_zero, add_zero,
      hB.form_eq_dz _ hs hz]

/-- **The one-forms of the Cauchy kernels in complex coordinates**: their components of type
`(0, 1)` are the integrals of the constant terms of the kernels. -/
theorem exists_kernelFrameForm (hA : IsModuliAtlas g n d) (hg : 2 ≤ g) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {h : V → SurfaceGroupExtension g →* SL(2, ℝ)} (hh : ∀ y, IsTeichmullerPoint (h y))
    (hs : ∀ x i j, ContDiff ℝ ∞ fun y => (markedGenerator (h y) x).1 i j) :
    ∃ β : V → (x : irreducibleModuli g n d) →
        TangentSpace (𝓡 (moduliDim g n)) x [⋀^Fin 1]→L[ℝ] ℝ,
      IsSmoothFormFamily (𝓡 (moduliDim g n)) β ∧
      ∀ (y : V) (m : ℕ) (F : (Fin m → ℂ) → IrreducibleRep g n d) (U : Set (Fin m → ℂ))
        (B : Fin m → (Fin m → ℂ) × ℂ → Matrix (Fin n) (Fin n) ℂ)
        (hB : IsConnectionFrame (h y) F U B) (χ : ℂ → ℝ), IsCutoff (markingHom (h y)) χ →
        ∃ N, (hB.formFrame (markingHom_of hg (hh y))).IsPoleKernel χ N ∧ ∀ s ∈ U, ∀ a,
          barPart (pullback 𝓘(ℝ, Fin m → ℂ) (𝓡 (moduliDim g n)) (fun q => (F q).toModuli) (β y))
            (Pi.single a 1) s =
              -kernelForm χ (fun z => N s z z) fun z => IsConnectionFrame.form B a (s, z) := by
  obtain ⟨β, hβ, hβ'⟩ := exists_kernelOneForm hA hg hh hs
  refine ⟨β, hβ, fun y m F U B hB χ hχ => ?_⟩
  have hp := isProperCocompact_markingHom hg (hh y)
  have hF := isKernelFamily_adjointRep hg hB.isOpen (ι := fun _ => markingHom (h y))
    (fun _ _ => hp) (fun _ _ _ _ _ => contDiffAt_const) hB.isSmoothFamilyAt
  obtain ⟨K, B', hK⟩ := hF.exists_isCauchyFamily
  refine ⟨K, (hB.formFrame _).isPoleKernel hp hχ hF hK, fun s hs a => ?_⟩
  have key : ∀ v b, IsTangentForm (h y) (F s) v b → DifferentiableOn ℂ b upperHalfPlaneSet →
      β y (F s).toModuli ![v] = -2 * (kernelForm χ (fun z => K s z z) b).re := fun v b hb hd => by
    obtain ⟨L, c, P, hL, rfl, hP, hPd⟩ := id hb
    obtain ⟨Ψ, hΨ⟩ := exists_isHarmonicPrimitive hg (hh y) c
    rw [hβ' y _ L c Ψ χ (K s) hL hΨ hχ (hK.isCauchyKernel s hs)]
    have h1 : IsTangentForm (h y) (F s) (L c) fun z => matCLM n (dz Ψ z) :=
      ⟨L, c, _, hL, rfl, hΨ.isAffineSection, fun z hz =>
        (dz_clm _ (differentiableAt_of_contDiffOn hΨ.contDiffOn hz)).1⟩
    have h2 := (matCLM n).differentiable.comp_differentiableOn hΨ.differentiableOn
    exact congrArg (fun x : ℂ => -2 * x.re)
      (kernelForm_congr hχ (eqOn_refl _ _) (h1.eqOn hg (hh y) hb h2 hd))
  have hf := differentiableOn_of_isAdjointDifferential (hB.isAdjointDifferential_form a hs)
  let b : (Fin m → ℂ) → (Fin m → ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
    pullback 𝓘(ℝ, Fin m → ℂ) (𝓡 (moduliDim g n)) (fun q => (F q).toModuli) (β y)
  have h1 : ∀ l : ℂ, b s ![l • Pi.single a 1] = -2 * (conj l * kernelForm χ (fun z => K s z z)
      fun z => IsConnectionFrame.form B a (s, z)).re := fun l => by
    rw [← kernelForm_smul]
    refine Eq.trans ?_ (key _ _ ((hB.isTangentForm_sum hA (by omega) hs
      (l • Pi.single a 1)).congr fun z _ => ?_) (hf.const_smul l))
    · exact congrArg (β y (F s).toModuli) (funext fun i => by fin_cases i; rfl)
    · simp [Pi.single_apply]
  have h2 := h1 1
  rw [one_smul] at h2
  change barPart b _ _ = _
  rw [barPart, h1, h2]
  apply Complex.ext <;> simp

end FurtherTheory.Faithful
