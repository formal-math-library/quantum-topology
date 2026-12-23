/-
Convex lifts of a hyperconvex curve.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Closed.Linking
import Canon.Lemmas.FurtherNotions.Anosov.ConvexCurve
import Canon.Topology.VectorBundle.Constructions
import Mathlib.LinearAlgebra.Projectivization.Independence

/-!
# Hyperconvex curves

A map from the circle to a projective space is hyperconvex when its lines at any `m` distinct points
span `ℝᵐ`.  A continuous hyperconvex map has a convex lift to `ℝᵐ` over every arc.

## Main results

* `FurtherNotions.Anosov.exists_isConvexCurve`
-/

open Matrix Topology Projectivization GarsideBaxter.Anosov GarsideBaxter.HigherTeichmuller
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace FurtherNotions.Anosov

variable {m : ℕ}

/-- Vectors on independent lines form an invertible matrix. -/
theorem det_ne_zero_of_independent {x : Fin m → ℙ ℝ (Fin m → ℝ)} (h : Independent x)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : ∀ j, ∃ c : ℝ, c ≠ 0 ∧ A.col j = c • (x j).rep) :
    A.det ≠ 0 := by
  choose c hc hA using hA
  have h1 := (independent_iff.1 h).units_smul fun j => Units.mk0 (c j) (hc j)
  have h2 : LinearIndependent ℝ A.col := by
    rwa [show A.col = _ from funext hA]
  exact isUnit_iff_ne_zero.1 ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 h2))

/-- The multiple of the vector `v` with the factor `φ v / |v|²`, which depends only on the line of
`v`. -/
noncomputable def lineVector (φ : (Fin m → ℝ) →ₗ[ℝ] ℝ) : ℙ ℝ (Fin m → ℝ) → Fin m → ℝ :=
  Projectivization.lift (fun v => (φ v.1 / (v.1 ⬝ᵥ v.1)) • v.1) fun v w t h => by
    have ht : t ≠ 0 := fun ht => v.2 (by rw [h, ht, zero_smul])
    simp only [h, map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_smul]
    congr 1
    field_simp

theorem continuous_lineVector (φ : (Fin m → ℝ) →ₗ[ℝ] ℝ) : Continuous (lineVector φ) := by
  refine Continuous.quotient_lift ?_ _
  have hφ := φ.continuous_of_finiteDimensional
  exact ((hφ.comp continuous_subtype_val).div (continuous_subtype_val.dotProduct
    continuous_subtype_val) fun v : {v : Fin m → ℝ // v ≠ 0} =>
      fun h => v.2 (dotProduct_self_eq_zero.1 h)).smul continuous_subtype_val

theorem lineVector_eq (φ : (Fin m → ℝ) →ₗ[ℝ] ℝ) {x : ℙ ℝ (Fin m → ℝ)} (h : φ x.rep ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ lineVector φ x = c • x.rep := by
  refine ⟨_, div_ne_zero h fun h' => x.rep_nonzero (dotProduct_self_eq_zero.1 h'), ?_⟩
  conv_lhs => rw [← x.mk_rep]
  rfl

/-- The determinants of the values of a continuous curve at increasing parameters have one sign, if
they do not vanish. -/
theorem exists_sign {f : ℝ → Fin m → ℝ} (hf : Continuous f) {J : Set ℝ} (hJ : Convex ℝ J)
    (h : ∀ t : Fin m → ℝ, StrictMono t → (∀ i, t i ∈ J) → (curveMatrix f t).det ≠ 0) :
    ∃ ε, IsConvexCurve f J ε := by
  let T : Set (Fin m → ℝ) := {t | StrictMono t ∧ ∀ i, t i ∈ J}
  have hT : IsPreconnected T := by
    refine Convex.isPreconnected fun t ht s hs a b ha hb hab => ⟨fun i j hij => ?_, fun i =>
      hJ (ht.2 i) (hs.2 i) ha hb hab⟩
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab
      simpa [hab] using hs.1 hij
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (ht.1 hij) ha)
        (mul_le_mul_of_nonneg_left (hs.1 hij).le hb)
  have hc : Continuous fun t : Fin m → ℝ => (curveMatrix f t).det :=
    Continuous.matrix_det (continuous_matrix fun i j =>
      (continuous_apply i).comp (hf.comp (continuous_apply j)))
  rcases T.eq_empty_or_nonempty with h0 | ⟨t₀, h₀⟩
  · exact ⟨1, fun t ht htJ => absurd (show t ∈ T from ⟨ht, htJ⟩) (h0 ▸ Set.notMem_empty t)⟩
  · refine ⟨(curveMatrix f t₀).det, fun t ht htJ => ?_⟩
    by_contra! hle
    have h1 : (0 : ℝ) ∈ (fun t : Fin m → ℝ => (curveMatrix f t).det) '' T := by
      rcases mul_nonpos_iff.1 hle with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact hT.intermediate_value ⟨ht, htJ⟩ h₀ hc.continuousOn ⟨h3, h2⟩
      · exact hT.intermediate_value h₀ ⟨ht, htJ⟩ hc.continuousOn ⟨h2, h3⟩
    obtain ⟨s, hs, hs0⟩ := h1
    exact h s hs.1 hs.2 hs0

/-- A point of the circle depends continuously on its slope. -/
theorem continuous_smul_slopePoint (M : SL(2, ℝ)) : Continuous fun t => M • slopePoint t := by
  have h1 : (fun t => M • slopePoint t) = fun t => mk ℝ (M.val *ᵥ ![t, 1]) (mulVec_ne_zero M
      fun h => one_ne_zero (α := ℝ) (congrFun h 1)) :=
    funext fun t => smul_mk_eq M _ _
  rw [h1]
  refine continuous_quot_mk.comp (Continuous.subtype_mk (continuous_const.matrix_mulVec
    (continuous_pi fun i => ?_)) _)
  fin_cases i
  exacts [continuous_id, continuous_const]

variable {ξ : ℙ ℝ (Fin 2 → ℝ) → ℙ ℝ (Fin m → ℝ)}

/-- **A hyperconvex curve has a convex lift over every arc.** -/
theorem exists_isConvexCurve (hξ : Continuous ξ)
    (hconv : ∀ x : Fin m → ℙ ℝ (Fin 2 → ℝ), Function.Injective x → Independent (ξ ∘ x))
    (M : SL(2, ℝ)) (b : ℝ) : ∃ (f : ℝ → Fin m → ℝ) (ε : ℝ), IsConvexCurve f (Set.Iio b) ε ∧
      ∀ t < b, ∃ c : ℝ, c ≠ 0 ∧ f t = c • (ξ (M • slopePoint t)).rep := by
  rcases m with _ | r
  · exact ⟨0, 1, fun t _ _ => by simp, fun t _ => ⟨1, one_ne_zero, Subsingleton.elim _ _⟩⟩
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := of fun i j => (ξ (M • slopePoint (b + j))).rep i
  let φ : (Fin (r + 1) → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj 0).comp A.cramer
  have hinj : ∀ t : Fin (r + 1) → ℝ, Function.Injective t →
      Independent fun j => ξ (M • slopePoint (t j)) := fun t ht =>
    hconv (fun j => M • slopePoint (t j)) fun i j h =>
      ht (slopePoint_injective (MulAction.injective M h))
  have hφ : ∀ t < b, φ (ξ (M • slopePoint t)).rep ≠ 0 := fun t ht => by
    show A.cramer _ 0 ≠ 0
    rw [cramer_apply]
    refine det_ne_zero_of_independent (hinj (fun j => if j = 0 then t else b + j) fun i j h => ?_)
      fun j => ⟨1, one_ne_zero, ?_⟩
    · have h1 : ∀ k : Fin (r + 1), t ≠ b + k := fun k => by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        linarith
      simp only at h
      split_ifs at h with hi hj hj
      · rw [hi, hj]
      · exact absurd h (h1 j)
      · exact absurd h.symm (h1 i)
      · exact Fin.ext (by exact_mod_cast add_left_cancel h)
    · rw [one_smul]
      ext i
      by_cases hj : j = 0
      · simp [hj]
      · simp [hj, A]
  have hlift := fun t ht => lineVector_eq φ (hφ t ht)
  refine ⟨fun t => lineVector φ (ξ (M • slopePoint t)), ?_⟩
  obtain ⟨ε, hε⟩ := exists_sign (f := fun t => lineVector φ (ξ (M • slopePoint t)))
    ((continuous_lineVector φ).comp (hξ.comp (continuous_smul_slopePoint M))) (convex_Iio b)
    fun t ht htb => det_ne_zero_of_independent (hinj t ht.injective) fun j => hlift (t j) (htb j)
  exact ⟨ε, hε, hlift⟩

end FurtherNotions.Anosov
