/-
The values of linear forms at the orbit vectors of words with holomorphic coefficients.
-/
import Canon.Lemmas.FurtherProofs.LaszloRoute.VacuumFrames
import Canon.Lemmas.FurtherProofs.LaszloSection.VacuumRatio
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables

/-!
# Values at words with holomorphic coefficients

The values of a linear form at the orbit vectors of words with holomorphic coefficients are
holomorphic functions of the coefficients.  When the form depends smoothly on a parameter the values
are smooth in both.

## Main results

* `LaszloHitchin.contDiff_of_differentiable`: holomorphic functions of several variables are smooth.
* `LaszloHitchin.differentiableAt_apply_loopOrbitVector`: the values are holomorphic.
* `LaszloHitchin.contDiffAt_apply_wordAt`: the values of a family of forms are smooth.
* `LaszloHitchin.exists_vacuum_family`: every vacuum belongs to a smooth family.
* `LaszloHitchin.exists_forall_apply_eq_pow_mul`: the values at two words that glue one class.
-/

open CFT FarTopology.ConformalBlocks Filter FlatConnection LaszloLoops LaszloRoute Module.End
open LieAlgebra.SpecialLinear QuantumRep.SUn FurtherProofs.LaszloSection Submodule Topology
open scoped ContDiff MatrixGroups

noncomputable section

namespace LaszloHitchin

variable {g N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))} {x₀ : E}

/-- Holomorphic functions of several variables are smooth. -/
theorem contDiff_of_differentiable [FiniteDimensional ℂ E] {f : E → ℂ} (hf : Differentiable ℂ f) :
    ContDiff ℝ ∞ f := by
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have h1 : ContDiff ℂ ∞ (f ∘ e.symm) := contDiffOn_univ.1
    (StableMappingClass.Moduli.contDiffOn_of_differentiableOn isOpen_univ
      (hf.comp e.symm.differentiable).differentiableOn)
  have h2 := (h1.comp e.contDiff).restrict_scalars ℝ
  simpa [Function.comp_def] using h2

/-- The values of a linear form at the vectors of words with holomorphic coefficients are
holomorphic functions of the coefficients. -/
theorem differentiableAt_apply_loopOrbitVector (hN : 2 ≤ N) {K : ℕ}
    (hL : ∀ f ∈ L, DifferentiableAt ℂ f.2.2 x₀) (φ : Module.Dual ℂ (vacuumModule hN K)) :
    DifferentiableAt ℂ (fun x => φ (loopOrbitVector hN K (wordAt L x))) x₀ := by
  let S : Submodule ℂ (E → vacuumModule hN K) :=
    span ℂ {w | ∃ (a : E → ℂ) (v : vacuumModule hN K), DifferentiableAt ℂ a x₀ ∧
      w = fun x => a x • v}
  have hS : ∀ w ∈ S, DifferentiableAt ℂ (fun x => φ (w x)) x₀ := fun w hw => by
    induction hw using span_induction with
    | mem w hw =>
      obtain ⟨a, v, ha, rfl⟩ := hw
      simpa only [map_smul, smul_eq_mul] using ha.mul_const (φ v)
    | zero => simp
    | add x y _ _ hx hy => simpa only [Pi.add_apply, map_add] using hx.fun_add hy
    | smul r x _ hx => simpa only [Pi.smul_apply, map_smul] using hx.fun_const_smul r
  refine hS _ ?_
  clear hS
  induction L with
  | nil => exact subset_span ⟨1, _, differentiableAt_const _, funext fun x => (one_smul _ _).symm⟩
  | cons f L ih =>
    have hf := hL f List.mem_cons_self
    have hD := slRep_rootLoop_pow_apply_eq_zero hN (vacuumWeight hN K) _ _ f.1.2 f.2.1
    let D := (vacuumRep hN K).toLieHom (LieAlgebra.AffineLaurent.rootLoop _ _ _ _ f.1.2 f.2.1)
    have h1 : ∀ (h : ∀ x v, ∃ n, ((f.2.2 x • D) ^ n) v = 0), ∀ w ∈ S,
        (fun x => locExp (f.2.2 x • D) (h x) (w x)) ∈ S := fun h w hw => by
      induction hw using span_induction with
      | mem w hw =>
        obtain ⟨a, v, ha, rfl⟩ := hw
        obtain ⟨m, hm⟩ := hD v
        have h2 : (fun x => locExp (f.2.2 x • D) (h x) (a x • v)) = ∑ k ∈ Finset.range m,
            fun x => (a x * ((k.factorial : ℂ)⁻¹ * f.2.2 x ^ k)) • (D ^ k) v := by
          funext x
          rw [map_smul, locExp_smul_apply hm, Finset.smul_sum, Finset.sum_apply]
          exact Finset.sum_congr rfl fun k _ => smul_smul _ _ _
        rw [h2]
        exact sum_mem fun k _ => subset_span ⟨_, _, ha.mul ((hf.pow k).const_mul _), rfl⟩
      | zero => simpa only [Pi.zero_apply, map_zero, ← Pi.zero_def] using! zero_mem _
      | add x y _ _ hx hy => simpa only [Pi.add_apply, map_add] using! add_mem hx hy
      | smul r x _ hx => simpa only [Pi.smul_apply, map_smul] using! smul_mem _ r hx
    exact h1 _ _ (ih fun f hf => hL f (List.mem_cons_of_mem _ hf))

/-- The values of a smooth family of linear forms at the vectors of words with holomorphic
coefficients are smooth functions of the parameter and the coefficients. -/
theorem contDiffAt_apply_wordAt [FiniteDimensional ℂ E] {T : Type*} [NormedAddCommGroup T]
    [NormedSpace ℝ T] (hN : 2 ≤ N) {K : ℕ} (hL : ∀ f ∈ L, Differentiable ℂ f.2.2)
    {φ : T → Module.Dual ℂ (vacuumModule hN K)} {U : Set T} {y : T} (hU : U ∈ 𝓝 y)
    (hφ : ∀ v, ContDiffOn ℝ ∞ (fun y => φ y v) U) (x : E) :
    ContDiffAt ℝ ∞ (fun q : T × E => φ q.1 (loopOrbitVector hN K (wordAt L q.2))) (y, x) := by
  have h1 := contDiffAt_apply_loopOrbitVector hN (φ := fun q : T × E => φ q.1) (q := (y, x))
    (V := Prod.fst ⁻¹' U) (continuous_fst.continuousAt hU) (fun v => (hφ v).comp contDiffOn_fst
      fun _ h => h) (L := L.map fun f => (f.1, f.2.1, fun q => f.2.2 q.2)) fun f hf => by
    obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hf
    exact ((contDiff_of_differentiable (hL f' hf')).comp contDiff_snd).contDiffAt
  simpa only [wordAt, List.map_map, Function.comp_def] using h1

/-- Every vacuum of one curve of a smooth family belongs to a smooth family of vacua. -/
theorem exists_vacuum_family {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] {hN : 2 ≤ N} (hg : 2 ≤ g)
    {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} (hh : ∀ y, IsTeichmullerPoint (h y))
    (hs : ∀ x i j, ContDiff ℝ ∞ fun y => (markedGenerator (h y) x).1 i j) {K : ℕ} {y₀ : T}
    {φ₀ : Module.Dual ℂ (vacuumModule hN K)} (hφ₀ : φ₀ ∈ vacuaFibre hN K (mirrorMarking (h y₀))) :
    ∃ (U : Set T) (φ : T → Module.Dual ℂ (vacuumModule hN K)), IsOpen U ∧ y₀ ∈ U ∧ φ y₀ = φ₀ ∧
      (∀ y ∈ U, φ y ∈ vacuaFibre hN K (mirrorMarking (h y))) ∧
        ∀ v, ContDiffOn ℝ ∞ (fun y => φ y v) U := by
  obtain ⟨U, d, F, hy₀, hF⟩ := exists_isVacuumFrame hg hN K (Eventually.of_forall hh)
    (Eventually.of_forall fun y x i j => (hs x i j).contDiffAt)
  rw [← hF.span_eq y₀ hy₀] at hφ₀
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hφ₀
  refine ⟨U, fun y => ∑ i, a i • F i y, hF.isOpen, hy₀, ha, fun y hy => ?_, fun v => ?_⟩
  · rw [← hF.span_eq y hy]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    exact ContDiffOn.sum fun i _ => (hF.contDiffOn i v).const_smul (a i)

/-- The values of all vacua at two words that glue one class differ by the powers of a number. -/
theorem exists_forall_apply_eq_pow_mul (hN : 2 ≤ N) (hg : 2 ≤ g)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) {ρ ρ' : Rep g N}
    {w w' : List (RootFactor N)} (hw : Glues h ρ w) (hw' : Glues h ρ' w')
    (hρ : ρ'.toModuli = ρ.toModuli) : ∃ χ : ℂ, χ ≠ 0 ∧
      ∀ K, ∀ φ ∈ vacuaFibre hN K (mirrorMarking h),
        φ (loopOrbitVector hN K w') = χ ^ K * φ (loopOrbitVector hN K w) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨r, hr, A, D, hA⟩ := exists_isGluingData hg hh hw
  obtain ⟨r', hr', A', D', hA'⟩ := exists_isGluingData hg hh (glues_of_toModuli_eq hρ hw')
  obtain ⟨_, -, χ, hχ, hv⟩ := exists_forall_apply_eq_of_isGluingData hN hg hh hr hr' hA hA'
  exact ⟨χ, hχ, fun K φ hφ => (hv K φ hφ).1⟩

end LaszloHitchin

end
