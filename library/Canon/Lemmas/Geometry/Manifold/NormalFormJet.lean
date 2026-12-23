import Canon.Lemmas.Geometry.Manifold.CoordinateJet
import Canon.Geometry.Manifold.GenericMap.Singularity
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Jets of normal forms of maps of `ℝ³`

Tools for locating the jets of explicit maps of `ℝ³` in strata of jet spaces.

* `Manifold.truncate_truncate`, `Manifold.differential_truncate`,
  `Manifold.jet_mem_preimage_truncate`: truncation of jets.
* `Manifold.thomBoardmanStratum_unique`, `Manifold.finrank_of_mem_thomBoardmanStratum_one`:
  the corank of a `1`-jet, and the dimensions of the kernel and of the cokernel of a differential
  of corank one.
* `Manifold.mem_corankLocus_zero_of_ne_zero`, `Manifold.mem_corankLocus_zero_of_injective`,
  `Manifold.zero_mem_corankLocus_iff`: coranks of linear maps.
* `Manifold.differential_jet_zero_of_quadratic`, `Manifold.differential_jet_of_linear`,
  `Manifold.iteratedDerivative_two_jet_of_linear`: the jets of a map `p ↦ L p + B p p` of `ℝ³` at
  the origin, and of a linear map.
* `Manifold.fold_normalForm_eq`, `Manifold.morse2D_normalForm_eq`: the normal forms of the fold
  and of the 2D Morse singularity are a coordinate projection plus a quadratic term.
-/

namespace Manifold

open Set JetSpace
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

omit [FiniteDimensional ℝ E] in
/-- Truncating twice is truncating once. -/
theorem truncate_truncate {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] {k l m : ℕ} (h : l ≤ k) (h' : m ≤ l) (σ : JetSpace I I' M N k) :
    truncate h' (truncate h σ) = truncate (h'.trans h) σ :=
  Quotient.inductionOn σ fun _ => rfl

/-- A `1`-jet lies in one Thom–Boardman stratum only. -/
theorem thomBoardmanStratum_unique {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ (Fin 3 → ℝ) H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {σ : JetSpace I I' M N 1} {r r' : ℕ}
    (h : σ ∈ thomBoardmanStratum r) (h' : σ ∈ thomBoardmanStratum r') : r = r' := by
  simp only [thomBoardmanStratum, LinearMap.corankLocus, mem_ofPred_eq] at h h'
  omega

/-- A nonzero linear map is of corank `0` if the largest possible rank is `1`. -/
theorem mem_corankLocus_zero_of_ne_zero {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {φ : V →ₗ[ℝ] W} (hmin : min (Module.finrank ℝ V) (Module.finrank ℝ W) = 1) (hφ : φ ≠ 0) :
    φ ∈ LinearMap.corankLocus ℝ V W 0 := by
  have h1 : Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ V := LinearMap.finrank_range_le φ
  have h2 : Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ W := Submodule.finrank_le _
  have h3 : 1 ≤ Module.finrank ℝ (LinearMap.range φ) :=
    Submodule.one_le_finrank_iff.2 fun h => hφ (LinearMap.range_eq_bot.1 h)
  simp only [LinearMap.corankLocus, mem_ofPred_eq]
  omega

/-- An injective linear map into a space that is not smaller is of corank `0`. -/
theorem mem_corankLocus_zero_of_injective {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {φ : V →ₗ[ℝ] W} (hle : Module.finrank ℝ V ≤ Module.finrank ℝ W)
    (hφ : Function.Injective φ) : φ ∈ LinearMap.corankLocus ℝ V W 0 := by
  simp only [LinearMap.corankLocus, mem_ofPred_eq]
  rw [LinearMap.finrank_range_of_inj hφ]
  omega

/-- The corank of the zero map is the largest possible rank. -/
theorem zero_mem_corankLocus_iff {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {r : ℕ} :
    (0 : V →ₗ[ℝ] W) ∈ LinearMap.corankLocus ℝ V W r ↔
      r = min (Module.finrank ℝ V) (Module.finrank ℝ W) := by
  simp only [LinearMap.corankLocus, mem_ofPred_eq]
  rw [show LinearMap.range (0 : V →ₗ[ℝ] W) = ⊥ from LinearMap.range_zero, finrank_bot, zero_add]

omit [FiniteDimensional ℝ E] in
/-- The differential of a truncated jet is the differential of the jet. -/
theorem differential_truncate {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] {k l : ℕ} (hl : 1 ≤ l) (h : l ≤ k) (σ : JetSpace I I' M N k) :
    differential hl (truncate h σ) = differential (hl.trans h) σ :=
  Quotient.inductionOn σ fun _ => rfl

/-- Over the corank-one stratum of a three-dimensional source, the kernel `K₁` and the cokernel
`L` of the differential are lines. -/
theorem finrank_of_mem_thomBoardmanStratum_one {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ (Fin 3 → ℝ) H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (hE : Module.finrank ℝ E = 3) {σ : JetSpace I I' M N 2}
    (h : truncate one_le_two σ ∈ thomBoardmanStratum 1) :
    Module.finrank ℝ (kernel one_le_two σ) = 1 ∧
      Module.finrank ℝ (Cokernel one_le_two σ) = 1 := by
  have h' : Module.finrank ℝ (LinearMap.range (differential one_le_two σ :
      E →ₗ[ℝ] (Fin 3 → ℝ))) + 1 = min (Module.finrank ℝ E) (Module.finrank ℝ (Fin 3 → ℝ)) := by
    rw [← differential_truncate le_rfl one_le_two σ]
    exact h
  rw [hE, Module.finrank_fin_fun, min_self] at h'
  have hn := LinearMap.finrank_range_add_finrank_ker
    (differential one_le_two σ : E →ₗ[ℝ] (Fin 3 → ℝ))
  have hq := Submodule.finrank_quotient_add_finrank
    (LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] (Fin 3 → ℝ)))
  rw [Module.finrank_fin_fun] at hq
  refine ⟨?_, ?_⟩
  · change Module.finrank ℝ (LinearMap.ker (differential one_le_two σ : E →ₗ[ℝ] (Fin 3 → ℝ))) = 1
    omega
  · change Module.finrank ℝ ((Fin 3 → ℝ) ⧸
      LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] (Fin 3 → ℝ))) = 1
    omega

/-- The `1`-jet of a map of `ℝ³` whose differential is the projection onto the coordinates in
`s` lies in the corank stratum `S_r` exactly when `s` has `3 - r` elements. -/
theorem mem_thomBoardmanStratum_iff_of_differential
    {τ : JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 1}
    {s : Finset (Fin 3)} (hd : differential le_rfl τ = coordProj s) (r : ℕ) :
    τ ∈ thomBoardmanStratum r ↔ s.card + r = 3 := by
  simp only [thomBoardmanStratum, LinearMap.corankLocus, mem_ofPred_eq]
  rw [hd, finrank_range_coordProj, Module.finrank_fin_fun, min_self]

/-- The bilinear map `(p, q) ↦ pᵢ qⱼ eₖ` of `ℝ³`. -/
noncomputable def coordMonomial (i j k : Fin 3) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight
    ((ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight (Pi.single k (1 : ℝ)))

/-- The coordinates of the values of `(p, q) ↦ pᵢ qⱼ eₖ`. -/
theorem coordMonomial_apply (i j k : Fin 3) (p q : Fin 3 → ℝ) (l : Fin 3) :
    coordMonomial i j k p q l = if l = k then p i * q j else 0 := by
  by_cases h : l = k <;> simp [coordMonomial, h]

/-- The fold `(± x₀², x₁, x₂)` is the projection onto the last two coordinates plus a quadratic
term. -/
theorem fold_normalForm_eq (ε : ℤˣ) (p : Fin 3 → ℝ) :
    GenericMap.SingularityType.fold.normalForm ε p =
      coordProj {1, 2} p + (((ε : ℤ) : ℝ) • coordMonomial 0 0 0) p p := by
  funext l
  fin_cases l <;> simp [coordProj_apply, coordMonomial_apply]
  ring

/-- The 2D Morse singularity `(x₀, ± x₀² ± x₁², x₂)` is the projection onto the coordinates `0`
and `2` plus a quadratic term. -/
theorem morse2D_normalForm_eq (ε : ℤˣ × ℤˣ) (p : Fin 3 → ℝ) :
    GenericMap.SingularityType.morse2D.normalForm ε p =
      coordProj {0, 2} p +
        (((ε.1 : ℤ) : ℝ) • coordMonomial 0 0 1 + ((ε.2 : ℤ) : ℝ) • coordMonomial 1 1 1) p p := by
  funext l
  fin_cases l <;> simp [coordProj_apply, coordMonomial_apply]
  ring

/-- A linear map is a quadratic map without quadratic term. -/
theorem linear_eq_add_zero (L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (p : Fin 3 → ℝ) :
    L p = L p + (0 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) p p := by
  simp

/-- The differential at the origin of the jet of a map `p ↦ L p + B p p` of `ℝ³` is `L`. -/
theorem differential_jet_zero_of_quadratic
    (F : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯)
    {L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)} {B : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)}
    (hq : ∀ p, F p = L p + B p p) {k : ℕ} (hk : 1 ≤ k) :
    differential hk (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) k F 0) = L := by
  rw [differential_jet_quadratic hk F hq]
  simp

/-- The differential of the jet of a linear map of `ℝ³` is the map. -/
theorem differential_jet_of_linear
    (F : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯)
    (L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (hF : ∀ p, F p = L p) (a : Fin 3 → ℝ) {k : ℕ}
    (hk : 1 ≤ k) :
    differential hk (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) k F a) = L := by
  rw [differential_jet_quadratic hk F (fun p => (hF p).trans (linear_eq_add_zero L p))]
  simp

/-- The second derivative of the jet of a linear map of `ℝ³` vanishes. -/
theorem iteratedDerivative_two_jet_of_linear
    (F : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯)
    (L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (hF : ∀ p, F p = L p) (a : Fin 3 → ℝ) {k : ℕ}
    (hk : 2 ≤ k) :
    iteratedDerivative 2 hk (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) k F a) = 0 := by
  ext m
  rw [iteratedDerivative_two_jet_quadratic hk F
    (fun p => (hF p).trans (linear_eq_add_zero L p))]
  simp

/-- The projection onto all coordinates is the identity. -/
theorem coordProj_univ : coordProj (Finset.univ : Finset (Fin 3)) = ContinuousLinearMap.id ℝ _ := by
  ext p l
  simp [coordProj_apply]

/-- The projection onto no coordinate is zero. -/
theorem coordProj_empty : coordProj (∅ : Finset (Fin 3)) = 0 := by
  ext p l
  simp [coordProj_apply]

/-- The `k`-jet of a map lies in the preimage of a set of `l`-jets exactly when its `l`-jet lies
in the set. -/
theorem jet_mem_preimage_truncate {k l : ℕ} (h : l ≤ k)
    (F : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯) (a : Fin 3 → ℝ)
    (T : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) l)) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) k F a ∈ truncate h ⁻¹' T ↔
      jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) l F a ∈ T :=
  Iff.rfl

end Manifold
