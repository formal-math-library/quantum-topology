/-
The complex of the bigon in the first symmetric product of the plane, when the basepoint misses
the bigon.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.HeegaardFloer.BigonDifferential
import Canon.Lemmas.HeegaardFloer.CoefficientDiffeomorph
import Canon.Lemmas.HeegaardFloer.ComplexTransport
import Canon.Lemmas.HeegaardFloer.ModuliTransport

/-!
# A contraction of the complex of the bigon

The real axis and the unit circle without `-i` bound one bigon, from `-1` to `1`.  When the
basepoint is off the bigon the bigon is counted without the variable, so the complex `CF⁻` of the
two curves in the first symmetric product of the plane is contractible
(`HeegaardFloer.exists_homotopy_bigon_symmetricProduct`).
-/

open Complex

open scoped Manifold ContDiff

namespace HeegaardFloer

open PlaneModel

/-- For a basepoint off the bigon the complex `CF⁻` of the real axis and the unit circle without
`-i`, in the first symmetric product of the plane with its complex structure, is contractible:
the identity is null-homotopic. -/
theorem exists_homotopy_bigon_symmetricProduct {v : ℂ}
    (hv : ‖v‖ < 1 ∧ v.im < 0 ∨ 1 < ‖v‖ ∧ v.im ≠ 0) :
    ∃ h : (↥(torus (fun _ : Fin 1 => {p : ℂ | p.im = 0}) ∩
        torus (fun _ : Fin 1 => {p : ℂ | ‖p‖ = 1 ∧ p ≠ -I})) →₀ MvPolynomial (Fin 1) (ZMod 2))
        →ₗ[MvPolynomial (Fin 1) (ZMod 2)] _,
      ∀ c, minusDifferential (fun _ : Fin 1 => {p : ℂ | p.im = 0})
          (fun _ : Fin 1 => {p : ℂ | ‖p‖ = 1 ∧ p ≠ -I}) (fun _ : Fin 1 => v)
          (fun _ _ => (I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ) (h c) +
        h (minusDifferential (fun _ : Fin 1 => {p : ℂ | p.im = 0})
          (fun _ : Fin 1 => {p : ℂ | ‖p‖ = 1 ∧ p ≠ -I}) (fun _ : Fin 1 => v)
          (fun _ _ => (I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ) c) = c := by
  classical
  set δ := minusDifferential.model (fun p : Fin 1 → ℂ => p) (fun _ => {p : ℂ | p.im = 0})
    (fun _ => {p : ℂ | ‖p‖ = 1 ∧ p ≠ -I}) (fun _ : Fin 1 => v) standardStructure with hδ
  have hplus : δ (Finsupp.single genPlus 1) = 0 := by
    rw [hδ]
    unfold minusDifferential.model
    rw [Finsupp.linearCombination_single, one_smul]
    refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
    rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
    · simp [diskCount_reversed]
    · simp [diskCount_same]
  have hminus : δ (Finsupp.single genMinus 1) = Finsupp.single genPlus 1 := by
    rw [hδ]
    unfold minusDifferential.model
    rw [Finsupp.linearCombination_single, one_smul, finsum_eq_single _ genPlus]
    · congr 1
      rw [finsum_eq_single _ (0 : Fin 1 →₀ ℕ), diskCount_bigon_of_pos
        ⟨fun μ hμ => (hasClassMaslovIndex_bigon_iff bigonClass μ).1 hμ, fun _ n => by
          simpa using hasClassMultiplicity_bigonClass_iff_of_off hv (n := n)⟩]
      · simp
      · intro k hk
        rw [diskCount_bigon_of_neg, map_zero]
        rintro ⟨-, h⟩
        refine hk (Finsupp.ext fun i => ?_)
        rw [Subsingleton.elim i 0, Finsupp.zero_apply]
        exact_mod_cast (hasClassMultiplicity_bigonClass_iff_of_off hv (n := ((k 0 : ℕ) : ℤ))).1
          ((h 0 _).2 rfl)
    · intro y hy
      rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
      · simp [diskCount_same]
      · exact (hy rfl).elim
  set g := Finsupp.linearCombination (MvPolynomial (Fin 1) (ZMod 2)) fun x =>
    if x = genPlus then
      (Finsupp.single genMinus 1 :
        ↥(realAxisTorus ∩ puncturedCircleTorus) →₀ MvPolynomial (Fin 1) (ZMod 2))
    else 0 with hg
  have hmp : (fun _ : Fin 1 => (-1 : ℂ)) ≠ fun _ => 1 := fun h =>
    genMinus_ne_genPlus (Subtype.ext h)
  have hid : δ ∘ₗ g + g ∘ₗ δ = LinearMap.id := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    rcases eq_genMinus_or_eq_genPlus x with rfl | rfl <;>
      simp [hg, hminus, hplus, hmp]
  set L : (↥(realAxisTorus ∩ puncturedCircleTorus) →₀ MvPolynomial (Fin 1) (ZMod 2))
      ≃ₗ[MvPolynomial (Fin 1) (ZMod 2)] _ :=
    Finsupp.domLCongr (ComplexTransport.generatorEquiv (CoefficientDiffeomorph.plane ω).toEquiv
      (CoefficientDiffeomorph.plane_apply ω) (fun _ : Fin 1 => {p : ℂ | p.im = 0})
      (fun _ : Fin 1 => {p : ℂ | ‖p‖ = 1 ∧ p ≠ -I})) with hL
  refine ⟨L.toLinearMap ∘ₗ g ∘ₗ L.symm.toLinearMap, fun c => ?_⟩
  obtain ⟨c, rfl⟩ := L.surjective c
  have htr : ∀ e, minusDifferential (fun _ : Fin 1 => {p : ℂ | p.im = 0})
      (fun _ : Fin 1 => {p : ℂ | ‖p‖ = 1 ∧ p ≠ -I}) (fun _ : Fin 1 => v)
      (fun _ _ => (I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ) (L e) = L (δ e) :=
    ComplexTransport.minusDifferential_model_domLCongr (CoefficientDiffeomorph.plane ω)
      (CoefficientDiffeomorph.plane_apply ω) _ _ (ModuliTransport.intertwines_smul_I _) _
  have h1 : L.symm (L c) = c := L.symm_apply_apply c
  have h2 : L.symm (L (δ c)) = δ c := L.symm_apply_apply _
  refine (congrArg₂ (· + ·) ?_ ?_).trans
    ((map_add L (δ (g c)) (g (δ c))).symm.trans (congrArg L (LinearMap.congr_fun hid c)))
  · exact (congrArg _ (congrArg (fun e => L (g e)) h1)).trans (htr (g c))
  · exact (congrArg (fun e => L (g (L.symm e))) (htr c)).trans (congrArg (fun e => L (g e)) h2)

end HeegaardFloer
