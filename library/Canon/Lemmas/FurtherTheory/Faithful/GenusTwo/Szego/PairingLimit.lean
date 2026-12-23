/-
The tensor of a variation of the complex structure on the determinants of the Szegő kernel.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.HiggsField
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.KernelLimit
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.PairingFormula
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.FrameForms

/-!
# The tensor of a variation on the determinants of the Szegő kernel

The tensor of a variation of the complex structure of the moduli space, at the differentials of two
determinants of the Szegő kernel, is a function on the irreducible classes.  It extends to a
continuous function of all classes without spinors.

## Main results

* `FurtherTheory.Faithful.IsHiggsForm.eq_formInner`: the one-form of a field as an inner product.
* `FurtherTheory.Faithful.dComplex_szegoDet_eq_formInner`: the differentials of the determinants.
* `FurtherTheory.Faithful.exists_continuousOn_variationPairing`: the extension.
-/

open Complex FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge Filter Function MeasureTheory
open Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherTheory.Faithful

/-- **The one-form of a field** of twisted holomorphic forms is the inner product with the forms of
the tangent vectors. -/
theorem IsHiggsForm.eq_formInner {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} {O : Set (irreducibleModuli g n d)}
    {b : IrreducibleRep g n d → ℂ → Matrix (Fin n) (Fin n) ℂ}
    {β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ}
    (hβ : IsHiggsForm Q h O b β) (hh : IsTeichmullerPoint h) {ρ : IrreducibleRep g n d}
    (hρ : ρ.toModuli ∈ O) (hb : IsAdjointDifferential h ρ (b ρ)) {χ : ℂ → ℝ}
    (hχ : IsCutoff (markingHom h) χ) {v : EuclideanSpace ℝ (Fin (moduliDim g n))}
    {e : ℂ → Matrix (Fin n) (Fin n) ℂ} (hv : letI := Q.charted; IsTangentForm h ρ v e) :
    β ρ.toModuli v = formInner χ (fun z => -(π : ℂ)⁻¹ • b ρ z) e := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  obtain ⟨γ, p, hγ, rfl, hp, rfl⟩ := exists_curve_isAffineSection Q hh ρ v
  obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff (two_pos.trans_le hg) (γ 0)
  have h1 : star (fun x => velocity γ (FreeGroup.of x)) = -fun x => velocity γ (FreeGroup.of x) :=
    funext fun x => ((hγ.velocityCocycle rfl).2.1 (FreeGroup.of x)).1
  have h2 : IsAffineSection h (γ 0) (fun x => velocity γ (FreeGroup.of x)) fun z => -star (p z) :=
    by simpa [h1] using hp.star.const_smul (-1)
  have h3 : IsTangentForm h (γ 0) _ (dz fun z => -star (p z)) :=
    ⟨L, hγ.velocityCocycle rfl, _, hL, (hL.mfderiv_eq γ hγ rfl).symm, h2, fun _ _ => rfl⟩
  rw [hβ γ χ p _ hγ hρ (markingHom_of hg hh) hχ hp,
    conj_higgsPairing hχ fun z => hp.differentiableAt,
    IsTangentForm.formInner_eq (markingHom_of hg hh) (isProperCocompact_markingHom hg hh) hχ hb h3
      hv, ← conj_formInner χ fun z => -(π : ℂ)⁻¹ • b (γ 0) z, formInner_smul, map_mul,
    conj_formInner]
  simp

variable {g N : ℕ}

/-- **The differentials of the determinants** of the Szegő kernel as inner products. -/
theorem dComplex_szegoDet_eq_formInner (Q : QuantumModuli g 2 0)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) {χ : ℂ → ℝ}
    (hχ : IsCutoff (markingHom h) χ) {z w : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (hn : ∀ γ, moebius (markingHom h γ) w ≠ z)
    {ρ : IrreducibleRep g 2 0} (hρ : ρ.toModuli.1 ∉ spinorLocus h)
    {v : EuclideanSpace ℝ (Fin (moduliDim g 2))} {e : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hv : letI := Q.charted; IsTangentForm h ρ v e) : letI := Q.charted
    dComplex (𝓡 (moduliDim g 2)) (fun x : irreducibleModuli g 2 0 => conj (szegoDet h z w x.1))
      ρ.toModuli v = formInner χ (fun x => -(π : ℂ)⁻¹ •
        szegoHiggs (szegoKernel (markingHom h) (surfaceHom ρ.1)) z w x) e := by
  let := Q.charted
  have h1 := isHiggsField_szegoHiggs Q.two_le_genus hh hz hw hn
  obtain ⟨β, -, hβ⟩ := exists_higgsForm Q h hh h1
  have h2 : IsHiggsForm Q h (Subtype.val ⁻¹' (spinorLocus h)ᶜ)
    (fun ρ => szegoHiggs (szegoKernel (markingHom h) (surfaceHom ρ.1)) z w) β := hβ
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g 2)) →L[ℝ] ℂ => L v)
    (dComplex_szegoDet Q hh hz hw hn h2 hρ)).trans
      (h2.eq_formInner hh hρ (h1.isAdjointDifferential ρ hρ) hχ hv)

/-- The products of two compositions of the Szegő kernel, integrated over the surface, are a
continuous function of the flat bundle. -/
theorem continuousOn_integral_szegoHiggs {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) {χ : ℂ → ℝ} (hχ : IsCutoff (markingHom h) χ) {μ : ℂ → ℂ}
    (hμ : ContinuousOn μ upperHalfPlaneSet) {z w z' w' : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (hn : ∀ γ, moebius (markingHom h γ) w ≠ z)
    (hz' : z' ∈ upperHalfPlaneSet) (hw' : w' ∈ upperHalfPlaneSet)
    (hn' : ∀ γ, moebius (markingHom h γ) w' ≠ z') :
    ContinuousOn (fun ρ : centralHolonomyVariety g _ (specialUnitaryCentre 2 0) =>
      ∫ x, χ x • (μ x * conj (szegoHiggs (szegoKernel (markingHom h) (surfaceHom ρ)) z' w' x *
        szegoHiggs (szegoKernel (markingHom h) (surfaceHom ρ)) z w x).trace))
      {ρ | HasNoSpinor (markingHom h) (surfaceHom ρ)} := by
  refine continuousOn_integral_of_compact_support hχ.hasCompactSupport ?_ fun ρ x _ hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  rintro ⟨ρ, x⟩ ⟨hρ, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hx : x ∈ upperHalfPlaneSet
  · have h1 := (continuousAt_szegoHiggs hg hh hρ hz' hw' hn' hx).mul
      (continuousAt_szegoHiggs hg hh hρ hz hw hn hx)
    have h2 : ContinuousAt μ x := hμ.continuousAt (isOpen_upperHalfPlaneSet.mem_nhds hx)
    exact (hχ.contDiff.continuous.continuousAt.comp continuousAt_snd).smul
      ((h2.comp continuousAt_snd).mul (Complex.continuous_conj.continuousAt.comp
        (continuous_id.matrix_trace.continuousAt.comp h1)))
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    have h1 : x ∉ tsupport χ := fun hm => hx (hχ.tsupport_subset hm)
    filter_upwards [continuousAt_snd.eventually ((isClosed_tsupport χ).isOpen_compl.mem_nhds h1)]
      with p hp
    simp [uncurry, image_eq_zero_of_notMem_tsupport hp]

/-- **The tensor of a variation** at the differentials of two determinants of the Szegő kernel
extends continuously to the classes without spinors. -/
theorem exists_continuousOn_variationPairing (Q : QuantumModuli g 2 0)
    (C : TeichmullerCoordinates g N) (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) {z w z' w' : ℂ}
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet)
    (hn : ∀ γ, moebius (markingHom (C.lift y) γ) w ≠ z) (hz' : z' ∈ upperHalfPlaneSet)
    (hw' : w' ∈ upperHalfPlaneSet) (hn' : ∀ γ, moebius (markingHom (C.lift y) γ) w' ≠ z') :
    ∃ G : SpecialUnitaryModuli g 2 0 → ℂ, ContinuousOn G (spinorLocus (C.lift y))ᶜ ∧
      ∀ x : irreducibleModuli g 2 0, x.1 ∉ spinorLocus (C.lift y) →
        letI := Q.charted
        variationPairing Q C y i x
          (dComplex (𝓡 (moduliDim g 2))
            (fun x : irreducibleModuli g 2 0 => conj (szegoDet (C.lift y) z w x.1)) x)
          (dComplex (𝓡 (moduliDim g 2))
            (fun x : irreducibleModuli g 2 0 => conj (szegoDet (C.lift y) z' w' x.1)) x) =
          G x.1 := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  have hh := C.isTeichmullerPoint_lift y
  have hp := isProperCocompact_markingHom hg hh
  have hfree := eq_one_of_moebius_markingHom hg hh
  obtain ⟨χ, hχ⟩ := exists_isCutoff hp
  set h := C.lift y
  set b : ℂ → ℂ → centralHolonomyVariety g _ (specialUnitaryCentre 2 0) → ℂ →
    Matrix (Fin 2) (Fin 2) ℂ := fun z w ρ =>
      szegoHiggs (szegoKernel (markingHom h) (surfaceHom ρ)) z w
  set H : centralHolonomyVariety g _ (specialUnitaryCentre 2 0) → ℂ := fun ρ =>
    ∫ x, χ x • (coordVelocity C y i χ x * conj (b z' w' ρ x * b z w ρ x).trace)
  have hH : ∀ ρ, HasNoSpinor (markingHom h) (surfaceHom ρ) →
      H (Quotient.out (Quotient.mk'' ρ : SpecialUnitaryModuli g 2 0)) = H ρ := fun ρ hρ => by
    obtain ⟨k, hk⟩ := Quotient.exact (Quotient.out_eq'
      (Quotient.mk'' ρ : SpecialUnitaryModuli g 2 0))
    have hk' := surfaceHom_smul ρ k
    rw [← hk]
    have h1 := (mk_notMem_spinorLocus (h := h)).1 (by
      rw [show (Quotient.mk'' (k • ρ) : SpecialUnitaryModuli g 2 0) = Quotient.mk'' ρ from
        Quotient.sound ⟨k, rfl⟩]
      exact mk_notMem_spinorLocus.2 hρ)
    have hS := hρ.isSzegoKernel hp hfree
    have hk1 : star (ConjAct.ofConjAct k).1 * (ConjAct.ofConjAct k).1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.1 (ConjAct.ofConjAct k).2.1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ upperHalfPlaneSet
    · have h2 := hS.szegoHiggs_conj (h1.isSzegoKernel hp hfree) hp hfree _ hk' hz hw hn hx
      have h3 := hS.szegoHiggs_conj (h1.isSzegoKernel hp hfree) hp hfree _ hk' hz' hw' hn' hx
      simp only [b, h2, h3]
      rw [← mul_assoc, ← mul_assoc, mul_assoc _ (star _) _, hk1, mul_one, Matrix.trace_mul_comm]
      simp only [← mul_assoc, hk1, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hx (hχ.tsupport_subset hm)]
  set κ : ℂ := π / ampleMultiple 2 (0 : ZMod 2) * (π : ℂ)⁻¹ ^ 2
  refine ⟨fun m => κ * H (Quotient.out m), fun m hm => ?_, fun m hm => ?_⟩
  · obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_mk.surjective m
    have h1 := eventually_hasNoSpinor hg hh (mk_notMem_spinorLocus.1 hm)
    have h2 := (continuousOn_integral_szegoHiggs hg hh hχ
      (contDiffOn_coordVelocity (i := i) hg hχ).continuousOn hz hw hn hz' hw' hn').continuousAt h1
    refine (isOpenQuotientMap_mk.continuousAt_comp_iff.1
      (((continuousAt_const (y := κ)).mul h2).congr ?_)).continuousWithinAt
    filter_upwards [h1] with ρ' hρ'
    exact congrArg (κ * ·) (hH ρ' hρ').symm
  · obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
    have h1 := IsAdjointDifferential.const_smul ((isHiggsField_szegoHiggs hg hh hz hw
      hn).isAdjointDifferential ρ hm) (-(π : ℂ)⁻¹)
    have h2 := IsAdjointDifferential.const_smul ((isHiggsField_szegoHiggs hg hh hz' hw'
      hn').isAdjointDifferential ρ hm) (-(π : ℂ)⁻¹)
    rw [variationPairing_eq hχ h1 h2
      (fun v e he => dComplex_szegoDet_eq_formInner Q hh hχ hz hw hn hm he)
      fun v e he => dComplex_szegoDet_eq_formInner Q hh hχ hz' hw' hn' hm he]
    refine Eq.trans ?_ (congrArg _ (hH ρ.1 (mk_notMem_spinorLocus.1 hm))).symm
    rw [mul_assoc]
    refine congrArg _ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [Matrix.trace_smul]
    ring

end FurtherTheory.Faithful

end
