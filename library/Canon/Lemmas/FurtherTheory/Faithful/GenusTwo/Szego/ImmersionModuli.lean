/-
Three values of the Szegő kernel are an immersion of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Family
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Immersion
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Moduli
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Holomorphic
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TangentForm

/-!
# The Szegő kernel as an immersion of the moduli space

A velocity of representations with a holomorphic primitive is the velocity of a curve of conjugate
representations.  So the three values of the determinant of the Szegő kernel have injective
differential on the irreducible classes.

## Main results

* `FurtherTheory.Faithful.IsTangentMap.eq_zero_of_holomorphic`: a cocycle with a holomorphic
  primitive has tangent vector zero;
* `FurtherTheory.Faithful.Szego.eq_zero_of_dComplex`: the immersion.
-/

open Complex FlatConnection Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

section General

variable {g n : ℕ} {d : ZMod n} {ρ : IrreducibleRep g n d}
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}

/-- **A cocycle with a holomorphic primitive has tangent vector zero.** -/
theorem IsTangentMap.eq_zero_of_holomorphic (hL : IsTangentMap ρ L) (hg : 2 ≤ g)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) {c : ρ.tangentCocycles}
    {H : ℂ → Matrix (Fin n) (Fin n) ℂ} (hH : DifferentiableOn ℂ H upperHalfPlaneSet)
    (hc : ∀ x, ∀ z ∈ upperHalfPlaneSet, H (moebius (markedGenerator h x) z) =
      c.1 (FreeGroup.of x) + ρ.holonomy (FreeGroup.of x) * H z *
        star (ρ.holonomy (FreeGroup.of x))) : L c = 0 := by
  have h0 : IsTangentForm h ρ 0 fun _ => 0 := ⟨L, 0, fun _ => 0, hL, map_zero L,
    ⟨contDiffOn_const, fun x z _ => by simp⟩, fun z _ => by simp [dz]⟩
  refine IsTangentForm.eq hg hh ⟨L, c, fun z => -star (H z), hL, rfl, ⟨?_, fun x z hz => ?_⟩,
    fun z hz => ?_⟩ h0 fun _ _ => rfl
  · exact ((starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] _).contDiff.comp_contDiffOn
      ((hH.contDiffOn isOpen_upperHalfPlaneSet).restrict_scalars ℝ)).neg
  · rw [hc x z hz, star_add, (c.2.1 (FreeGroup.of x)).1, star_mul, star_mul, star_star, neg_add,
      neg_neg, mul_neg, neg_mul, mul_assoc]
  · have h1 := (hH.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).hasDerivAt
    exact (dz_eq_of_hasFDerivAt (a := 0) (b := -star (deriv H z))
      ((-(starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] _).toContinuousLinearMap).hasFDerivAt.comp z
        (h1.hasFDerivAt.restrictScalars ℝ)) fun v => by simp [star_smul]).1

end General

namespace Szego

variable {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}

/-- The representation of the surface group at a word. -/
theorem surfaceHom_mk (ρ : IrreducibleRep 2 2 0) (w : FreeGroup (Fin 2 × Fin 2)) :
    (surfaceHom ρ.1 (PresentedGroup.mk _ w)).1 = ρ.holonomy w := by
  have h1 : (surfaceHom ρ.1).comp (PresentedGroup.mk _) = FreeGroup.lift fun x => ρ.1.1 (some x) :=
    FreeGroup.ext_hom _ _ fun x => by
      rw [FreeGroup.lift_apply_of]
      exact surfaceHom_of ρ.1 x
  exact congrArg Subtype.val (DFunLike.congr_fun h1 w)

/-- The Szegő kernels of a smooth curve of representations are smooth. -/
theorem exists_kernel_of_curve (hh : IsTeichmullerPoint h) {γ : ℝ → IrreducibleRep 2 2 0}
    (hγ : IsSmoothRepCurve γ) (h0 : HasNoSpinor (markingHom h) (surfaceHom (γ 0).1)) :
    ∃ S : ℝ → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ᶠ t in 𝓝 0, IsSzegoKernel (markingHom h) (surfaceHom (γ t).1) (S t)) ∧
      ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, (∀ γ, moebius (markingHom h γ) w ≠ z) →
        ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℂ => S p.1 p.2.1 p.2.2) (0, z, w) := by
  have hpc := isProperCocompact_markingHom le_rfl hh
  have hfree := eq_one_of_moebius_markingHom le_rfl hh
  have hF : IsSpinorFamily univ (0 : ℝ) (fun _ => markingHom h) fun t => surfaceHom (γ t).1 := by
    refine ⟨mem_univ _, hpc, fun γ i k => ⟨fun _ => _, contDiffAt_const, fun _ _ => rfl⟩,
      fun γ' i k => ?_⟩
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ'
    exact ⟨fun t => (γ t).holonomy w i k,
      ((isSmoothRepCurve_iff.1 hγ 0).contMDiffAt_holonomy w i k).contDiffAt,
      fun t _ => by rw [surfaceHom_mk]⟩
  have hS : ∀ᶠ t in 𝓝 (0 : ℝ), IsSzegoKernel (markingHom h) (surfaceHom (γ t).1)
      (szegoKernel (markingHom h) (surfaceHom (γ t).1)) := by
    have := hF.eventually_hasNoSpinor h0
    rw [nhdsWithin_univ] at this
    exact this.mono fun t ht => ht.isSzegoKernel hpc hfree
  refine ⟨_, hS, fun z hz w hw hn => contDiffAt_of_entries fun i k => ?_⟩
  exact (hF.isSmoothWithin_szegoKernel hfree h0 (by rwa [nhdsWithin_univ]) hz hw hn i k).contDiffAt
    (by simp)

/-- **The coordinates of the moduli space are an immersion** at irreducible classes without
spinors. -/
theorem eq_zero_of_dComplex (Q : QuantumModuli 2 2 0) (hh : IsTeichmullerPoint h) {x : Fin 3 → ℂ}
    {m : Fin 3 → ℂ → ℂ} (hx : IsTriple (markingHom h) x m) {y : irreducibleModuli 2 2 0}
    (hy : y.1 ∉ spinorLocus h) :
    letI := Q.charted
    (∀ k, MDifferentiableAt (𝓡 (moduliDim 2 2)) 𝓘(ℝ, ℂ)
      (fun y : irreducibleModuli 2 2 0 => conj (szegoDet h (x (k + 1)) (x (k + 2)) y.1)) y) →
    ∀ v, (∀ k, dComplex (𝓡 (moduliDim 2 2))
      (fun y : irreducibleModuli 2 2 0 => conj (szegoDet h (x (k + 1)) (x (k + 2)) y.1)) y v = 0) →
      v = 0 := by
  let := Q.charted
  let := Q.isManifold
  intro hd v hv
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective y
  have hA : IsModuliAtlas 2 2 0 := Q.smooth_iff
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap two_pos ρ
  obtain ⟨c, rfl⟩ := hL.surjective v
  obtain ⟨γ, hγ, rfl, hc⟩ := exists_curve ρ c
  obtain ⟨S, hS, hs⟩ := exists_kernel_of_curve hh hγ (mk_notMem_spinorLocus.1 hy)
  have hpc := isProperCocompact_markingHom le_rfl hh
  have hfree := eq_one_of_moebius_markingHom le_rfl hh
  have hγd : MDifferentiableAt 𝓘(ℝ) (𝓡 (moduliDim 2 2)) (fun t => (γ t).toModuli) 0 :=
    (hA.contMDiffAt_toModuli two_pos (isSmoothRepCurve_iff.1 hγ 0)).mdifferentiableAt (by simp)
  have hval : ∀ k, HasDerivAt (fun t => values x (S t) k) 0 0 := fun k => by
    have h2 : HasDerivAt (fun t => conj (szegoDet h (x (k + 1)) (x (k + 2)) (γ t).toModuli.1))
        0 0 := by
      refine ((hd k).comp (0 : ℝ) hγd).differentiableAt.hasDerivAt.congr_deriv ?_
      have h3 := congrArg (fun A : ℝ →L[ℝ] ℂ => A 1) (mfderiv_comp (0 : ℝ) (hd k) hγd)
      rw [mfderiv_eq_fderiv] at h3
      refine (fderiv_apply_one_eq_deriv.symm.trans h3).trans (Eq.trans ?_ (hv k))
      rw [← show hγ.velocityCocycle rfl = c from Subtype.ext hc, ← hL.mfderiv_eq γ hγ rfl]
      rfl
    refine (h2.star.congr_deriv (star_zero _)).congr_of_eventuallyEq ?_
    filter_upwards [hS] with t ht
    exact (szegoDet_mk le_rfl hh ht (hx.mem _) (hx.mem _)).symm.trans (star_star _).symm
  have hirr : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ δ, (surfaceHom (γ 0).1 δ).1 * M = M * (surfaceHom (γ 0).1 δ).1) → ∃ c : ℂ, M = c • 1 :=
    fun M hM => exists_eq_smul_one (isIrreducible_tuple (γ 0)) fun x => by
      have h1 : (tuple (γ 0) x).1 = (γ 0).holonomy (FreeGroup.of x) := values_tuple (γ 0) x
      rw [h1, ← surfaceHom_mk]
      exact hM _
  have hF : ∀ δ, DifferentiableAt ℝ (fun t => (surfaceHom (γ t).1 δ).1) 0 := fun δ => by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ δ
    simp only [surfaceHom_mk]
    exact (contDiffAt_of_entries fun i k =>
      ((isSmoothRepCurve_iff.1 hγ 0).contMDiffAt_holonomy w i k).contDiffAt).differentiableAt
      (by simp)
  obtain ⟨H, hH, hHγ⟩ := exists_primitive_of_values hpc hfree (finrank_differentials hpc) hS hs hF
    hirr hx hval
  refine hL.eq_zero_of_holomorphic le_rfl hh (H := H) (fun z hz =>
    (analyticAt_matrix (hH z hz)).differentiableAt.differentiableWithinAt) fun x z hz => ?_
  have h1 := hHγ (PresentedGroup.mk _ (FreeGroup.of x)) z hz
  have h2 : deriv (fun t => (γ t).holonomy (FreeGroup.of x)) 0 =
      Matrix.of fun i j => deriv (fun t => (γ t).holonomy (FreeGroup.of x) i j) 0 := by
    have h3 := (hF (PresentedGroup.mk _ (FreeGroup.of x))).hasDerivAt
    simp only [surfaceHom_mk] at h3
    ext i j
    exact ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      h3).deriv.symm
  simp only [surfaceHom_mk] at h1
  rw [h2] at h1
  rw [← markingHom_of le_rfl hh, ← hc]
  exact h1

end Szego

end FurtherTheory.Faithful
