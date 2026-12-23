/-
Eigenvalue systems of transfer series come from simple factors.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.FactorSystem

/-!
# Eigenvalues of transfer series come from simple factors

The series matrices of a transfer matrix commute with the matrices of the maps of modules, so a
system of joint eigenvalues of those of `W`, over any ring under `ℂ⟦y⟧`, is one of a simple
subquotient of `W`.

## Main statements

* `GarsideBaxter.Transfer.toMatrix_mul_transferSeriesMatrix`.
* `GarsideBaxter.Transfer.exists_factor_transferSeriesMatrix`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine
open scoped ModuleCat

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The series matrices are intertwined by the matrices of maps of modules. -/
theorem toMatrix_mul_transferSeriesMatrix (hq : ¬ IsOfFinOrder q)
    (Θ : (Option I → ℕ) → TensorProduct ℂ (borel C q) (QuantumLoop C q)) (h : ℂ)
    (L : ModuleCat.{0} (borel C q)) {A B : TypeOneModule C q} (f : A →ₗ[QuantumAffine C q] B)
    {n p : ℕ} (bA : Basis (Fin n) ℂ A) (bB : Basis (Fin p) ℂ B) (m : ℕ) :
    (LinearMap.toMatrix bA bB (f.restrictScalars ℂ)).map MvPowerSeries.C *
        (loweringSeries C bA (twistedTrace C q Θ h L A m)) =
      (loweringSeries C bB (twistedTrace C q Θ h L B m)) *
        (LinearMap.toMatrix bA bB (f.restrictScalars ℂ)).map MvPowerSeries.C := by
  refine Matrix.ext fun r c => MvPowerSeries.ext fun k => ?_
  set y : I → ℤ := fun j => -∑ i, C.cartan j i * (k i : ℤ)
  have key : LinearMap.toMatrix bA bB (f.restrictScalars ℂ) *
      LinearMap.toMatrix bA bA (twistedTrace C q Θ h L A m y) =
      LinearMap.toMatrix bB bB (twistedTrace C q Θ h L B m y) *
        LinearMap.toMatrix bA bB (f.restrictScalars ℂ) := by
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    exact congrArg _ (LinearMap.ext fun w => transferCoefficient_natural hq Θ h L m y f w)
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, MvPowerSeries.coeff_mul_C,
    MvPowerSeries.coeff_C_mul]
  calc _ = (LinearMap.toMatrix bA bB (f.restrictScalars ℂ) *
        LinearMap.toMatrix bA bA (twistedTrace C q Θ h L A m y)) r c := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun a _ => by
          rw [LinearMap.toMatrix_apply bA bA, coeff_transferSeriesMatrix]
    _ = _ := by
        rw [key, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun a _ => by
          rw [LinearMap.toMatrix_apply bB bB, coeff_transferSeriesMatrix]

/-- **A system of eigenvalues of the series comes from a simple factor.** -/
theorem exists_factor_transferSeriesMatrix (hq : ¬ IsOfFinOrder q)
    (Θ : (Option I → ℕ) → TensorProduct ℂ (borel C q) (QuantumLoop C q)) (h : ℂ)
    (L : ModuleCat.{0} (borel C q)) {F : Type*} [CommRing F] [Algebra (MvPowerSeries I ℂ) F]
    (W : TypeOneModule C q) {D : ℕ} (b : Basis (Fin D) ℂ W) {μ : ℕ → F} {w : Fin D → F}
    (hw : w ≠ 0)
    (hμ : ∀ m, ((loweringSeries C b (twistedTrace C q Θ h L W m)).map
      (algebraMap (MvPowerSeries I ℂ) F)).mulVec w = μ m • w) :
    ∃ (N : Submodule (QuantumAffine C q) W) (R : Submodule (QuantumAffine C q) (W.ofQuotient N)),
      IsSimpleModule (QuantumAffine C q) R ∧
      ∃ (d : ℕ) (bR : Basis (Fin d) ℂ ((W.ofQuotient N).ofSubmodule hq R)) (u : Fin d → F),
        u ≠ 0 ∧
          ∀ m, ((loweringSeries C bR
              (twistedTrace C q Θ h L ((W.ofQuotient N).ofSubmodule hq R) m)).map
            (algebraMap (MvPowerSeries I ℂ) F)).mulVec u = μ m • u := by
  classical
  let E := fun M : TypeOneModule C q => (⊤ : Submodule ℂ M)
  let mat := fun (M : TypeOneModule C q) {n : ℕ} (bM : Basis (Fin n) ℂ M) (m : ℕ) =>
    (loweringSeries C bM (twistedTrace C q Θ h L M m)).map (algebraMap (MvPowerSeries I ℂ) F)
  let g : ℂ →+* F := (algebraMap (MvPowerSeries I ℂ) F).comp MvPowerSeries.C
  have hE : ∀ {A B : TypeOneModule C q} (f : A →ₗ[QuantumAffine C q] B) {a : A},
      a ∈ E A → f a ∈ E B := fun _ _ _ => Submodule.mem_top
  -- the matrices of maps intertwine
  have hnat : ∀ {A B : TypeOneModule C q} (f : A →ₗ[QuantumAffine C q] B) {n p : ℕ}
      (bA : Basis (Fin n) ℂ (E A)) (bB : Basis (Fin p) ℂ (E B)) (m : ℕ),
      (LinearMap.toMatrix bA bB (restrictMap E hE f)).map g *
          mat A (bA.map Submodule.topEquiv) m =
        mat B (bB.map Submodule.topEquiv) m *
          (LinearMap.toMatrix bA bB (restrictMap E hE f)).map g := fun {A B} f {n p} bA bB m => by
    have hmat : LinearMap.toMatrix bA bB (restrictMap E hE f) = LinearMap.toMatrix
        (bA.map Submodule.topEquiv) (bB.map Submodule.topEquiv) (f.restrictScalars ℂ) := by
      ext r c
      simp [E, LinearMap.toMatrix_apply, restrictMap, Submodule.topEquiv]
      rfl
    rw [hmat]
    have e := congrArg (·.map (algebraMap (MvPowerSeries I ℂ) F))
      (toMatrix_mul_transferSeriesMatrix hq Θ h L f (bA.map Submodule.topEquiv)
        (bB.map Submodule.topEquiv) m)
    simpa only [mat, g, Matrix.map_mul, Matrix.map_map, RingHom.coe_comp] using e
  have hb : (b.map Submodule.topEquiv.symm).map Submodule.topEquiv = b := by
    ext i
    simp
  obtain ⟨N, R, hR, H⟩ := exists_factor_eigen E hE hq
    (fun hf b _ => ⟨_, Submodule.mem_top, (hf b).choose_spec⟩) (fun _ _ _ => Submodule.mem_top) g
    (fun M m => mat M ((finBasis ℂ (E M)).map Submodule.topEquiv) m) (fun f m => hnat f _ _ m) W
    (b.map Submodule.topEquiv.symm) (B := fun m => mat W b m)
    (fun f m => by
      have e := hnat f (b.map Submodule.topEquiv.symm) (finBasis ℂ _) m
      rwa [hb] at e)
    hw hμ
  let bR := finBasis ℂ (E ((W.ofQuotient N).ofSubmodule hq R))
  exact ⟨N, R, hR, _, bR.map Submodule.topEquiv,
    H bR (fun m => mat _ (bR.map Submodule.topEquiv) m) fun f m => hnat f _ _ m⟩

end GarsideBaxter.Transfer
