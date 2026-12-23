/-
Highest weight representations of simply connected compact forms.
-/
import Canon.Lie.CompactForm
import Canon.Lemmas.Lie.HighestWeightMatrix
import Canon.Lemmas.Gauge.SimpleGroup
import Canon.Lemmas.Lie.MatrixGroup.ConnectedGenerated
import Canon.Lemmas.Lie.MatrixGroup.Integration
import Canon.Lemmas.Lie.MatrixGroup.Representation
import Mathlib.Analysis.Analytic.Constructions

/-!
# Representations of simply connected compact forms

An irreducible matrix representation of `g` with a highest weight vector is the differential of a
highest weight representation of a simply connected compact form, and an identity of traces holds
on the group exactly when it holds for the exponentials of the real form.

## Main results

* `LieAlgebra.IsKilling.eq_bot_or_eq_top_of_differential`
* `LieAlgebra.IsKilling.IsSimplyConnectedCompactForm.exists_isHighestWeightRepresentation`
* `LieAlgebra.IsKilling.IsSimplyConnectedCompactForm.forall_trace_pow_iff`
-/

open LieModule Module NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LieAlgebra.IsKilling

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {n : Type*} [Fintype n] [DecidableEq n]
  {G : Submonoid (Matrix n n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ}

/-- A representation of the group is irreducible when its differential is: a subspace stable under
the group is stable under the differential. -/
theorem eq_bot_or_eq_top_of_differential (hinj : Function.Injective φ)
    (hrange : LinearMap.range φ = Submodule.span ℂ (Gauge.lieAlgebra G)) {k : ℕ}
    {π : G →* Matrix (Fin k) (Fin k) ℂ} {ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ}
    (hexp : ∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G) (t : ℝ),
      π ⟨exp (t • φ x), hx t⟩ = exp (t • ρ x))
    (hirr : ∀ W : Submodule ℂ (Fin k → ℂ), (∀ x, ∀ w ∈ W, (ρ x).mulVec w ∈ W) → W = ⊥ ∨ W = ⊤)
    (W : Submodule ℂ (Fin k → ℂ)) (hW : ∀ g : G, ∀ w ∈ W, (π g).mulVec w ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  let S : Submodule ℂ L :=
    { carrier := {x | ∀ w ∈ W, (ρ x).mulVec w ∈ W}
      zero_mem' := fun w _ => by simp
      add_mem' := fun hx hy w hw => by
        rw [map_add, Matrix.add_mulVec]; exact add_mem (hx w hw) (hy w hw)
      smul_mem' := fun c _ hx w hw => by
        rw [map_smul, Matrix.smul_mulVec]; exact W.smul_mem c (hx w hw) }
  have hS : LinearMap.range φ ≤ S.map φ := by
    rw [hrange]
    refine Submodule.span_le.2 fun X hX => ?_
    obtain ⟨x, rfl⟩ := (hrange ▸ Submodule.subset_span hX : X ∈ LinearMap.range φ)
    refine ⟨x, fun w hw => ?_, rfl⟩
    let T : Matrix (Fin k) (Fin k) ℂ →L[ℝ] (Fin k → ℂ) := LinearMap.toContinuousLinearMap
      (((Matrix.mulVecBilin ℂ ℂ).flip w).restrictScalars ℝ)
    have hd := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_exp_smul_const (ρ x) (0 : ℝ))
    rw [zero_smul, exp_zero, one_mul] at hd
    refine W.closed_of_finiteDimensional.mem_of_tendsto hd.tendsto_slope ?_
    refine Filter.Eventually.of_forall fun t => ?_
    rw [slope_def_module, sub_zero]
    refine (W.restrictScalars ℝ).smul_mem _ (sub_mem ?_ ?_) <;>
      · show (exp _ : Matrix (Fin k) (Fin k) ℂ).mulVec w ∈ W
        rw [← hexp x hX]
        exact hW _ w hw
  refine hirr W fun x => ?_
  obtain ⟨y, hy, hyx⟩ := hS ⟨x, rfl⟩
  exact hinj hyx ▸ hy

namespace IsSimplyConnectedCompactForm

/-- Every element of the group has an inverse in it. -/
theorem exists_inv (hG : IsSimplyConnectedCompactForm G φ) :
    ∀ g ∈ G, ∃ h ∈ G, g * h = 1 := fun _ hg => by
  obtain ⟨h, hh, -, h2⟩ := Gauge.exists_inv_mem_of_isCompact hG.isUnit hG.isCompact hg
  exact ⟨h, hh, h2⟩

/-- The real form: the elements mapped to the Lie algebra of the group; its complex span is all
of `g`. -/
theorem exists_realForm (hG : IsSimplyConnectedCompactForm G φ) :
    ∃ K : Submodule ℝ L, (∀ x, x ∈ K ↔ φ x ∈ Gauge.lieAlgebra G) ∧
      Submodule.span ℂ (K : Set L) = ⊤ := by
  obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra hG.isCompact.isClosed
  refine ⟨𝔤.comap (φ.restrictScalars ℝ), fun x => h𝔤 _, ?_⟩
  refine Submodule.map_injective_of_injective hG.injective ?_
  rw [Submodule.map_span, Submodule.map_top, hG.range_eq]
  congr 1
  ext X
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h𝔤 _).1 hx
  · intro hX
    obtain ⟨x, rfl⟩ := (hG.range_eq ▸ Submodule.subset_span hX : X ∈ LinearMap.range φ)
    exact ⟨x, (h𝔤 _).2 hX, rfl⟩

/-- A linear map of `g` to matrices, transported to the matrices along `φ`. -/
theorem exists_clm (hG : IsSimplyConnectedCompactForm G φ) {k : ℕ}
    (ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ) :
    ∃ ψ : Matrix n n ℂ →L[ℝ] Matrix (Fin k) (Fin k) ℂ, ∀ x, ψ (φ x) = ρ x := by
  obtain ⟨l, hl⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hG.injective)
  exact ⟨LinearMap.toContinuousLinearMap ((ρ ∘ₗ l).restrictScalars ℝ), fun x =>
    congrArg ρ (LinearMap.congr_fun hl x)⟩

variable [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [IsTriangularizable ℂ H L] {b : (rootSystem H).Base}

/-- An irreducible matrix representation of `g` with a highest weight vector integrates to a
highest weight representation of the simply connected compact form. -/
theorem exists_isHighestWeightRepresentation (hG : IsSimplyConnectedCompactForm G φ) {k : ℕ}
    (hk : 0 < k) (ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ)
    (hρ : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin k → ℂ), (∀ x, ∀ w ∈ W, (ρ x).mulVec w ∈ W) → W = ⊥ ∨ W = ⊤)
    {μ : Dual ℂ H} {v : Fin k → ℂ} (hv : v ≠ 0)
    (hpos : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → ℂ), (ρ x).mulVec v = 0)
    (hwt : ∀ h : H, (ρ (h : L)).mulVec v = μ h • v) :
    ∃ π : G →* Matrix (Fin k) (Fin k) ℂ, IsHighestWeightRepresentation H b φ π μ := by
  have := hG.simplyConnectedSpace
  obtain ⟨ψ, hψ⟩ := hG.exists_clm ρ
  have hrange : ∀ X ∈ Gauge.lieAlgebra G, ∃ x, φ x = X := fun X hX =>
    (hG.range_eq ▸ Submodule.subset_span hX : X ∈ LinearMap.range φ)
  obtain ⟨π, hπ, hexp⟩ := Gauge.exists_monoidHom_forall_exp hG.isCompact.isClosed hG.exists_inv ψ
    fun X hX Y hY => by
      obtain ⟨x, rfl⟩ := hrange X hX
      obtain ⟨y, rfl⟩ := hrange Y hY
      rw [← hG.map_lie, hψ, hψ, hψ, hρ]
  have hd : ∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G) (t : ℝ),
      π ⟨exp (t • φ x), hx t⟩ = exp (t • ρ x) := fun x hx t => by rw [hexp _ hx t, hψ]
  exact ⟨π, hG.map_lie, hG.injective, hG.range_eq,
    Gauge.closure_exp_lieAlgebra_eq hG.isCompact.isClosed hG.exists_inv, hπ, hk,
    eq_bot_or_eq_top_of_differential hG.injective hG.range_eq hd hirr, ρ, hd,
    isHighestWeightModule_toLin' ρ hρ hirr hv hpos hwt⟩

end IsSimplyConnectedCompactForm

variable [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [IsTriangularizable ℂ H L] {b : (rootSystem H).Base}

namespace IsSimplyConnectedCompactForm

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- **Traces on the group are decided by the exponentials of the real form.** -/
theorem forall_trace_pow_iff (hG : IsSimplyConnectedCompactForm G φ) {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (m : ℕ) {k₀ : ℕ} (π₀ : G →* Matrix (Fin k₀) (Fin k₀) ℂ)
    (ρ₀ : L →ₗ[ℂ] Matrix (Fin k₀) (Fin k₀) ℂ)
    (h₀ : ∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G) (t : ℝ),
      π₀ ⟨exp (t • φ x), hx t⟩ = exp (t • ρ₀ x))
    (k : ι → ℕ) (π : ∀ i, G →* Matrix (Fin (k i)) (Fin (k i)) ℂ)
    (ρ : ∀ i, L →ₗ[ℂ] Matrix (Fin (k i)) (Fin (k i)) ℂ)
    (h : ∀ i ∈ S, ∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G) (t : ℝ),
      π i ⟨exp (t • φ x), hx t⟩ = exp (t • ρ i x))
    {K : Submodule ℝ L} (hK : ∀ x, x ∈ K ↔ φ x ∈ Gauge.lieAlgebra G) :
    (∀ g : G, (π₀ (g ^ m)).trace = ∑ i ∈ S, a i * (π i g).trace) ↔
      ∀ x ∈ K, (exp ((m : ℂ) • ρ₀ x)).trace = ∑ i ∈ S, a i * (exp (ρ i x)).trace := by
  have := hG.simplyConnectedSpace
  have hcl := hG.isCompact.isClosed
  obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra hcl
  let +nondep : NormedAlgebra ℚ (Matrix (Fin k₀) (Fin k₀) ℂ) := .restrictScalars ℚ ℝ _
  have hpre : ∀ X : 𝔤, ∃ x ∈ K, φ x = X := fun X => by
    obtain ⟨x, hx⟩ := (hG.range_eq ▸ Submodule.subset_span ((h𝔤 _).1 X.2) :
      (X : Matrix n n ℂ) ∈ LinearMap.range φ)
    exact ⟨x, (hK x).2 (hx ▸ (h𝔤 _).1 X.2), hx⟩
  let E : 𝔤 → G := fun X => ⟨exp (X : Matrix n n ℂ), JonesRep.exp_mem_of_mem_lieSet
    ((h𝔤 _).1 X.2) (H := (G : Set (Matrix n n ℂ)))⟩
  have hE : ∀ {j : ℕ} (π : G →* Matrix (Fin j) (Fin j) ℂ) (ρ : L →ₗ[ℂ] Matrix (Fin j) (Fin j) ℂ),
      (∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G) (t : ℝ),
        π ⟨exp (t • φ x), hx t⟩ = exp (t • ρ x)) →
      ∀ (x : L) (X : 𝔤), φ x = X → π (E X) = exp (ρ x) := fun π ρ hπ x X hx => by
    have h1 := hπ x (hx ▸ (h𝔤 _).1 X.2) 1
    simp only [one_smul, hx] at h1
    exact h1
  have hexpm : ∀ x, exp ((m : ℂ) • ρ₀ x) = exp (ρ₀ x) ^ m := fun x => by
    rw [Nat.cast_smul_eq_nsmul, exp_nsmul]
  constructor
  · intro hG' x hx
    have hX : φ x ∈ 𝔤 := (h𝔤 _).2 ((hK x).1 hx)
    rw [hexpm, ← hE π₀ ρ₀ h₀ x ⟨φ x, hX⟩ rfl, ← map_pow, hG']
    exact Finset.sum_congr rfl fun i hi => by rw [hE (π i) (ρ i) (h i hi) x ⟨φ x, hX⟩ rfl]
  · intro hK' g
    let f : G → ℂ := fun g => (π₀ g ^ m).trace - ∑ i ∈ S, a i * (π i g).trace
    suffices f g = 0 by rw [map_pow]; exact sub_eq_zero.1 this
    refine Gauge.eq_zero_of_forall_analyticOnNhd hcl hG.exists_inv h𝔤 f (fun g => ?_)
      (fun X => ?_) g
    · have hT : ∀ {j : ℕ} (π : G →* Matrix (Fin j) (Fin j) ℂ)
          (ρ : L →ₗ[ℂ] Matrix (Fin j) (Fin j) ℂ), (∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G)
            (t : ℝ), π ⟨exp (t • φ x), hx t⟩ = exp (t • ρ x)) → ∀ (d : ℕ),
          AnalyticOnNhd ℝ (fun X : 𝔤 => (π (g * E X) ^ d).trace) Set.univ := by
        intro j π ρ hπ d X _
        obtain ⟨ψ, hψ⟩ := hG.exists_clm ρ
        have e : (fun X : 𝔤 => (π (g * E X) ^ d).trace) = fun X : 𝔤 =>
            ((π g * exp (ψ.comp (Submodule.subtypeL 𝔤) X)) ^ d).trace := by
          funext Y
          obtain ⟨y, -, hy⟩ := hpre Y
          rw [map_mul, hE π ρ hπ y Y hy, ← hψ y, hy]
          rfl
        rw [e]
        exact ((LinearMap.toContinuousLinearMap
          ((Matrix.traceLinearMap (Fin j) ℂ ℂ).restrictScalars ℝ)).analyticAt _).comp
            ((analyticAt_const.mul ((exp_analytic _).comp
              ((ψ.comp (Submodule.subtypeL 𝔤)).analyticAt X))).pow d)
      show AnalyticOnNhd ℝ (fun X : 𝔤 => (π₀ (g * E X) ^ m).trace -
        ∑ i ∈ S, a i * (π i (g * E X)).trace) Set.univ
      intro X hX
      refine (hT π₀ ρ₀ h₀ m X hX).sub (Finset.analyticAt_fun_sum S fun i hi => ?_)
      refine analyticAt_const.mul ?_
      simpa using hT (π i) (ρ i) (h i hi) 1 X hX
    · obtain ⟨x, hx, hX⟩ := hpre X
      show (π₀ (E X) ^ m).trace - ∑ i ∈ S, a i * (π i (E X)).trace = 0
      rw [sub_eq_zero, hE π₀ ρ₀ h₀ x X hX, ← hexpm, hK' x hx]
      exact Finset.sum_congr rfl fun i hi => by rw [hE (π i) (ρ i) (h i hi) x X hX]

end IsSimplyConnectedCompactForm

end LieAlgebra.IsKilling
