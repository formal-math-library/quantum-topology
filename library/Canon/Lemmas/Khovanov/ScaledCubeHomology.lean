import Canon.Khovanov.Homology
import Canon.Lemmas.Khovanov.CubeGaugeGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The Khovanov cube with rescaled edge maps

If every edge map of the Khovanov cube of a diagram is multiplied by a non-zero scalar, and the two
products of the scalars around every square are opposite, the resulting complex has the Khovanov
homology of the bracket in every bidegree, over any field. In particular this holds for the
standard signs times scalars whose products around every square agree, which is the form in which
the cube of resolutions of the Cautis–Kamnitzer kernels meets Khovanov's.

## Main results

* `KhovanovB.nonempty_scaled_homology_linearEquiv`
* `KhovanovB.nonempty_scaled_homology_linearEquiv_of_commute`
-/

namespace KhovanovB

open Diagram Function

variable {K : Type*} [Field K] {D : PD}

/-- The map on chains whose edge maps are the unsigned Khovanov ones times the scalars `a`. -/
noncomputable def scaledDifferential (a : D.State → D.Crossing → K) :
    (EnhancedState D → K) →ₗ[K] (EnhancedState D → K) :=
  Matrix.vecMulLinear (Matrix.of fun x y =>
    ∑ c : D.Crossing, a x.state c * (edgeIncidence mulCoeff comulCoeff D c x y : K))

/-- The rescaling of the chains at every vertex of the cube. -/
noncomputable def vertexScaling (μ : D.State → Kˣ) :
    (EnhancedState D → K) ≃ₗ[K] (EnhancedState D → K) :=
  LinearEquiv.piCongrRight fun x => LinearEquiv.smulOfUnit (μ x.state)

@[simp]
theorem vertexScaling_apply (μ : D.State → Kˣ) (f : EnhancedState D → K) (x : EnhancedState D) :
    vertexScaling μ f x = μ x.state * f x := rfl

/-- Rescaling the vertices keeps the chains of each height and degree. -/
theorem map_vertexScaling_bracketPiece (μ : D.State → Kˣ) (i j : ℤ) :
    (bracketPiece K D i j).map (vertexScaling μ).toLinearMap = bracketPiece K D i j := by
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩ x hx
    exact hf x fun h => hx (by simp [h])
  · intro f hf
    refine ⟨(vertexScaling μ).symm f, fun x hx => hf x fun h => hx ?_, by simp⟩
    apply mul_left_cancel₀ (μ x.state).ne_zero
    rw [← vertexScaling_apply μ, LinearEquiv.apply_symm_apply, h, mul_zero]

/-- Anticommuting scalars become the standard signs after rescaling the vertices. -/
theorem exists_vertexScaling_intertwines (a : D.State → D.Crossing → K)
    (ha : ∀ s c, s c = false → a s c ≠ 0)
    (hanti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      a s c * a (update s c true) c' = -(a s c' * a (update s c' true) c)) :
    ∃ μ : D.State → Kˣ, ∀ f,
      differential K D (vertexScaling μ f) = vertexScaling μ (scaledDifferential a f) := by
  obtain ⟨η, hη, h⟩ := CubeGauge.exists_gauge_field a ha hanti
  refine ⟨fun s => (Units.mk0 (η s) (hη s))⁻¹, fun f => funext fun y => ?_⟩
  simp only [differential, scaledDifferential, vertexScaling_apply, Matrix.vecMulLinear_apply,
    Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => ?_
  by_cases hxy : edgeIncidence mulCoeff comulCoeff D c x y = 0
  · simp [hxy]
  obtain ⟨hc, hy, -⟩ : x.state c = false ∧ y.state = update x.state c true ∧ _ := by
    by_contra hcon
    exact hxy (if_neg hcon)
  have hgauge := h x.state c hc
  have hsign : (edgeSign x.state c : K) = (CubeCommutes.edgeSign x.state c : K) := rfl
  have hx0 := hη x.state
  have hy0 := hη (update x.state c true)
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0, hy, hsign]
  field_simp
  linear_combination (-f x * (edgeIncidence mulCoeff comulCoeff D c x y : K)) * hgauge

/-- **Rescaled Khovanov cubes.** With anticommuting non-zero scalars the homology in every
bidegree is the Khovanov homology of the bracket. -/
theorem nonempty_scaled_homology_linearEquiv (a : D.State → D.Crossing → K)
    (ha : ∀ s c, s c = false → a s c ≠ 0)
    (hanti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      a s c * a (update s c true) c' = -(a s c' * a (update s c' true) c)) (i j : ℤ) :
    Nonempty ((↥(LinearMap.ker (scaledDifferential a) ⊓ bracketPiece K D i j) ⧸
      ((bracketPiece K D (i - 1) j).map (scaledDifferential a)).comap
        (LinearMap.ker (scaledDifferential a) ⊓ bracketPiece K D i j).subtype) ≃ₗ[K]
      bracketHomology K D i j) := by
  obtain ⟨μ, hμ⟩ := exists_vertexScaling_intertwines a ha hanti
  set Φ := vertexScaling (D := D) μ with hΦ
  have hcomp : differential K D ∘ₗ Φ.toLinearMap = Φ.toLinearMap ∘ₗ scaledDifferential a :=
    LinearMap.ext hμ
  have hker : (LinearMap.ker (scaledDifferential a) ⊓ bracketPiece K D i j).map Φ.toLinearMap =
      LinearMap.ker (differential K D) ⊓ bracketPiece K D i j := by
    rw [Submodule.map_inf _ Φ.injective, map_vertexScaling_bracketPiece]
    congr 1
    ext g
    constructor
    · rintro ⟨f, hf, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hf
      rw [LinearMap.mem_ker]
      rw [LinearEquiv.coe_coe, hμ, hf, map_zero]
    · intro hg
      refine ⟨Φ.symm g, ?_, Φ.apply_symm_apply g⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      apply Φ.injective
      rw [← hμ, Φ.apply_symm_apply, map_zero]
      exact hg
  refine ⟨Submodule.Quotient.equiv _ _
    ((Φ.submoduleMap _).trans (LinearEquiv.ofEq _ _ hker)) ?_⟩
  ext g
  constructor
  · rintro ⟨f, ⟨e, he, hef⟩, rfl⟩
    refine ⟨Φ e, ?_, ?_⟩
    · exact (map_vertexScaling_bracketPiece μ (i - 1) j).le ⟨e, he, rfl⟩
    · exact (hμ e).trans (congrArg Φ hef)
  · rintro ⟨e, he, heg⟩
    obtain ⟨e₀, he₀, rfl⟩ := (map_vertexScaling_bracketPiece μ (i - 1) j).ge he
    let θ := (Φ.submoduleMap _).trans (LinearEquiv.ofEq _ _ hker)
    refine ⟨θ.symm g, ⟨e₀, he₀, Φ.injective ?_⟩, θ.apply_symm_apply g⟩
    refine (hμ e₀).symm.trans (heg.trans ?_)
    exact (congrArg Subtype.val (θ.apply_symm_apply g)).symm

/-- The standard signs times scalars whose products around every square agree give the Khovanov
homology of the bracket. -/
theorem nonempty_scaled_homology_linearEquiv_of_commute (l : D.State → D.Crossing → Kˣ)
    (hsq : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      l s c * l (update s c true) c' = l s c' * l (update s c' true) c) (i j : ℤ) :
    let a : D.State → D.Crossing → K := fun s c => edgeSign s c * l s c
    Nonempty ((↥(LinearMap.ker (scaledDifferential a) ⊓ bracketPiece K D i j) ⧸
      ((bracketPiece K D (i - 1) j).map (scaledDifferential a)).comap
        (LinearMap.ker (scaledDifferential a) ⊓ bracketPiece K D i j).subtype) ≃ₗ[K]
      bracketHomology K D i j) := by
  intro a
  refine nonempty_scaled_homology_linearEquiv a (fun s c _ => mul_ne_zero ?_ (l s c).ne_zero) ?_ i j
  · have h : (edgeSign s c : K) * (edgeSign s c : K) = 1 := by
      have h' : edgeSign s c = CubeCommutes.edgeSign s c := rfl
      rw [h', ← Int.cast_mul, CubeRelabel.edgeSign_mul_self, Int.cast_one]
    exact left_ne_zero_of_mul_eq_one h
  · intro s c c' hne hc hc'
    have h : (edgeSign s c : K) * edgeSign (update s c true) c' =
        -((edgeSign s c' : K) * edgeSign (update s c' true) c) := by
      have h' : edgeSign s c * edgeSign (update s c true) c' =
          -(edgeSign s c' * edgeSign (update s c' true) c) :=
        CubeCommutes.edgeSign_antisymm s hne hc hc'
      exact_mod_cast congrArg (Int.cast : ℤ → K) h'
    have hl : (l s c : K) * l (update s c true) c' = l s c' * l (update s c' true) c := by
      exact_mod_cast congrArg Units.val (hsq s c c' hne hc hc')
    simp only [a]
    linear_combination ((l s c : K) * l (update s c true) c') * h -
      ((edgeSign s c' : K) * edgeSign (update s c' true) c) * hl

end KhovanovB
