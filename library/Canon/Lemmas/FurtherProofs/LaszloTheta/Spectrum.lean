/-
Bundles with proportional values of the vacua have equations with one characteristic polynomial.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Ratio
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Equations on sections and proportional values

Two systems of covectors give an operator on the values of the sections of a glued bundle.  If the
values of all vacua at the orbit vectors of two gluings are proportional then the operators of the
two bundles have the same characteristic polynomial.

## Main results

* `LaszloTheta.IsThetaForm.charpoly_eq`.
-/

noncomputable section

open Filter Topology
open scoped MatrixGroups
open FlatConnection LaszloLoops Module QuantumRep.SUn UpperHalfPlane

namespace LaszloTheta

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {N n q r : ℕ} {x : Fin q → ℍ}

/-- The equations depend linearly on the covectors. -/
theorem sectionEquations_smul_sub {M : ℕ} (R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ) (s : ℂ)
    (lam lam' : Fin q → Fin r → ℂ) : sectionEquations h R n x (s • lam - lam') =
      s • sectionEquations h R n x lam - sectionEquations h R n x lam' := by
  refine LinearMap.ext fun u => funext fun i => ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply,
    sectionEquations_apply, sub_smul, Finset.sum_sub_distrib, smul_assoc, ← Finset.smul_sum]

/-- The conditions depend linearly on the covectors. -/
theorem conditions_smul_sub (s : ℂ) (lam lam' : Fin q → Fin r → ℂ)
    (o : regularPairs h n (Fin r × Fin N)) : conditions h N n x (s • lam - lam') o =
      s • conditions h N n x lam o - conditions h N n x lam' o := by
  refine funext fun i => funext fun j => ?_
  simp only [conditions, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

/-- The conditions that take independent values on the functions with poles of order at most `n`. -/
theorem ker_sectionEquations_eq_bot_of_det_ne_zero [NeZero N]
    {lam lam' : Fin q → Fin r → ℂ}
    (hker : (sectionEquations h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) n x lam).ker = ⊥)
    {D : Module.End ℂ (Fin q → Fin N → ℂ)}
    (hD : ∀ o, series h n _ o ∈ regularSeries _ 0 →
      D (conditions h N n x lam o) = conditions h N n x lam' o) (hdet : LinearMap.det D ≠ 0) :
    (sectionEquations h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) n x lam').ker = ⊥ := by
  refine LinearMap.ker_eq_bot'.2 fun u hu => LinearMap.ker_eq_bot'.1 hker u ?_
  choose c hc0 hf hc using fun l => exists_expansion (u l).2 n
  let o : regularPairs h n (Fin r × Fin N) :=
    ⟨(fun a z => (u a.1).1 z 0, fun a => c a.1), fun a => ⟨hf a.1, hc a.1⟩⟩
  have ho : ∀ lam i j, conditions h N n x lam o i j =
      sectionEquations h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) n x lam u i 0 :=
    fun lam i j => by
      rw [sectionEquations_apply]
      simp [conditions, o]
  have h1 := hD o fun a k hk => hc0 a.1 k (by simpa using hk)
  have h2 : conditions h N n x lam' o = 0 := funext fun i => funext fun j => by
    rw [ho, hu]
    rfl
  rw [h2] at h1
  have h3 := LinearMap.ker_eq_bot'.1
    (not_not.1 (mt LinearMap.det_eq_zero_iff_ker_ne_bot.2 hdet)) _ h1
  funext i j
  rw [Subsingleton.elim j 0, ← ho lam i 0, h3]
  rfl

/-- **Bundles with proportional values of the vacua** have equations with the same characteristic
polynomial. -/
theorem IsThetaForm.charpoly_eq {hN : 2 ≤ N}
    {Φ : Submodule ℂ (Fin r → LaurentSeries ℂ) → Module.Dual ℂ (vacuumModule hN r)}
    (hΦ : IsThetaForm hN r Φ) (hn : IsGoodDegree h N n)
    (hI : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < (Complex.I + s).im ∧ Complex.I + s ∉ markedOrbit h)
    (hq : q = r * functionCount h n) (hx : ∀ i, (x i : ℂ) ∉ markedOrbit h)
    {lam lam' : Fin q → Fin r → ℂ}
    (hone : (sectionEquations h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) n x lam).ker = ⊥)
    {R R' : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {w w' : List (RootFactor N)}
    (hw : IsGluingOf h R w) (hw' : IsGluingOf h R' w')
    (hker : (sectionEquations h R n x lam).ker = ⊥)
    (hker' : (sectionEquations h R' n x lam).ker = ⊥)
    {B B' : Module.End ℂ (Fin q → Fin N → ℂ)}
    (hB : B ∘ₗ sectionEquations h R n x lam = sectionEquations h R n x lam')
    (hB' : B' ∘ₗ sectionEquations h R' n x lam = sectionEquations h R' n x lam') {c : ℂ}
    (hc : ∀ φ ∈ vacuaFibre hN r h,
      φ (loopOrbitVector hN r w') = c * φ (loopOrbitVector hN r w)) :
    B.charpoly = B'.charpoly := by
  have hN1 : 1 ≤ N := by omega
  have : NeZero N := ⟨by omega⟩
  obtain ⟨D, hD⟩ := exists_end_conditions N hI hx hone
    (hn.surjective_sectionEquations hN1 hq hone) lam'
  have hW := hn.isCompl_conditionSpace hN1 hI hq hx hone
  have hmem : ∀ {lam : Fin q → Fin r → ℂ},
      IsCompl (conditionSpace h n x lam) (regularSeries (Fin r) 0) →
        Φ (conditionSpace h n x lam) ∈ vacuaFibre hN r h := fun hW =>
    hΦ.mem_vacuaFibre hW fun f c hf hc v hv => smul_mem_conditionSpace hf hc hv
  refine Polynomial.eq_of_infinite_eval_eq _ _ ((Polynomial.finite_setOfPred_isRoot
    D.charpoly_monic.ne_zero).infinite_compl.mono fun s hs => ?_)
  have hs' : LinearMap.det (algebraMap ℂ (Module.End ℂ (Fin q → Fin N → ℂ)) s - D) ≠ 0 := by
    rw [← LinearMap.eval_charpoly]
    exact hs
  have hDs : ∀ o, series h n _ o ∈ regularSeries _ 0 →
      (algebraMap ℂ (Module.End ℂ (Fin q → Fin N → ℂ)) s - D) (conditions h N n x lam o) =
        conditions h N n x (s • lam - lam') o := fun o ho => by
    rw [LinearMap.sub_apply, hD o ho, Module.algebraMap_end_apply, conditions_smul_sub]
  have hBs : ∀ {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ}
      {B : Module.End ℂ (Fin q → Fin N → ℂ)},
      B ∘ₗ sectionEquations h R n x lam = sectionEquations h R n x lam' →
        (algebraMap ℂ (Module.End ℂ (Fin q → Fin N → ℂ)) s - B) ∘ₗ sectionEquations h R n x lam =
          sectionEquations h R n x (s • lam - lam') := fun hB => by
    rw [LinearMap.sub_comp, hB, sectionEquations_smul_sub]
    rfl
  have hone' := ker_sectionEquations_eq_bot_of_det_ne_zero hone hDs hs'
  have hW' := hn.isCompl_conditionSpace hN1 hI hq hx hone'
  have hsurj' := hn.surjective_sectionEquations hN1 hq hone'
  have h1 := hΦ.apply_mul_det hI hw hx hW hW' hsurj' hker (hBs hB) hDs
  have h2 := hΦ.apply_mul_det hI hw' hx hW hW' hsurj' hker' (hBs hB') hDs
  have h3 := hΦ.apply_ne_zero hI hw' hx hW hker'
  rw [hc _ (hmem hW)] at h2 h3
  rw [hc _ (hmem hW'), mul_assoc, h1, ← mul_assoc] at h2
  change _ = _
  rw [LinearMap.eval_charpoly, LinearMap.eval_charpoly]
  exact mul_left_cancel₀ h3 h2

end LaszloTheta
