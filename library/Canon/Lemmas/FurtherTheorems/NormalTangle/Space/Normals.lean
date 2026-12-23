/-
Normal bases of a curve in space.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Space.Box
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Reframing

/-!
# Normal bases of a curve in space

A tangent vector and a framing vector determine a normal basis.

## Main definitions

* `FurtherTheorems.normals`

## Main statements

* `FurtherTheorems.normals_of_basis`: up to a deformation, a normal basis is determined by the tangent
  vector and the framing vector that it determines.
-/

open Set Filter Topology HigherBord
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems

theorem cross_smul_left (r : ℝ) (a b : Space) : cross (r • a) b = r • cross a b := by
  simp [cross]

theorem cross_smul_right (r : ℝ) (a b : Space) : cross a (r • b) = r • cross a b := by
  simp [cross]

theorem cross_cross (a b c : Space) : cross (cross a b) c = ⟪a, c⟫ • b - ⟪b, c⟫ • a := by
  have h := cross_cross_eq_smul_sub_smul a.ofLp b.ofLp c.ofLp
  refine (congrArg (WithLp.toLp 2) h).trans ?_
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- The part of a vector orthogonal to another one. -/
def perp (v w : Space) : Space := w - (⟪v, w⟫ / ⟪v, v⟫) • v

theorem inner_perp {v : Space} (hv : v ≠ 0) (w : Space) : ⟪v, perp v w⟫ = 0 := by
  have h : ⟪v, v⟫ ≠ 0 := inner_self_ne_zero.2 hv
  rw [perp, inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ h, sub_self]

/-- The normal basis determined by a tangent vector `v` and a framing vector `o`: half the part of
`o` orthogonal to `v`, and a vector orthogonal to both.  The two have different lengths, and after
`v` they are a left-handed basis: with these factors a vertical strand framed by `(0, -1, 0)` gets
the standard basis of its sign, read in the cube (`FramedCurves.cubeVec_normals`). -/
def normals (v o : Space) : Fin 2 → Space :=
  ![(1 / 2 : ℝ) • perp v o, (-‖v‖⁻¹) • cross v (perp v o)]

theorem inner_normals {v : Space} (hv : v ≠ 0) (o : Space) (j : Fin 2) :
    ⟪normals v o j, v⟫ = 0 := by
  rw [real_inner_comm]
  fin_cases j
  · simp [normals, real_inner_smul_right, inner_perp hv]
  · simp [normals, real_inner_smul_right, inner_left_cross]

theorem linearIndependent_normals {v o : Space} (hv : v ≠ 0) (ho : ∀ t : ℝ, o ≠ t • v) :
    LinearIndependent ℝ (normals v o) := by
  have h0 : perp v o ≠ 0 := fun h => ho _ (sub_eq_zero.1 h)
  have h1 : cross v (perp v o) ≠ 0 := by
    refine cross_ne_zero ?_
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h2 := congrArg (fun x => ⟪v, x⟫) h
    have h3 := congrArg (fun x => ⟪perp v o, x⟫) h
    simp only [inner_add_right, real_inner_smul_right, inner_perp hv, inner_zero_right, mul_zero,
      add_zero] at h2
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm,
      inner_perp hv,
      mul_zero, zero_add, inner_zero_right] at h3
    exact ⟨(mul_eq_zero.1 h2).resolve_right (inner_self_ne_zero.2 hv),
      (mul_eq_zero.1 h3).resolve_right (inner_self_ne_zero.2 h0)⟩
  refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) (fun j => ?_) fun i j hij => ?_
  · fin_cases j
    · exact smul_ne_zero (by norm_num) h0
    · exact smul_ne_zero (neg_ne_zero.2 (inv_ne_zero (norm_ne_zero_iff.2 hv))) h1
  · have key : ⟪normals v o 0, normals v o 1⟫ = 0 := by
      simp [normals, real_inner_smul_left, real_inner_smul_right, inner_right_cross]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact key
    · exact (real_inner_comm _ _).trans key
    · exact absurd rfl hij

theorem continuousOn_normals {X : Type*} [TopologicalSpace X] {S : Set X} {v o : X → Space}
    (hv : ContinuousOn v S) (ho : ContinuousOn o S) (h0 : ∀ x ∈ S, v x ≠ 0) :
    ContinuousOn (fun x => normals (v x) (o x)) S := by
  have hp : ContinuousOn (fun x => perp (v x) (o x)) S :=
    ho.sub (((hv.inner (𝕜 := ℝ) ho).div (hv.inner (𝕜 := ℝ) hv) fun x hx =>
      inner_self_ne_zero.2 (h0 x hx)).smul hv)
  refine continuousOn_pi.2 fun j => ?_
  fin_cases j
  · exact hp.const_smul (1 / 2 : ℝ)
  · exact ((hv.norm.inv₀ fun x hx => norm_ne_zero_iff.2 (h0 x hx)).neg).smul
      (continuous_cross.comp_continuousOn (hv.prodMk hp))

/-- The normal basis of fields that come from a normal basis. -/
theorem normals_of_basis {g₀ g₁ : Space} (hg : LinearIndependent ℝ ![g₀, g₁]) {c t : ℝ}
    (hc : 0 < c) :
    ∃ α β : ℝ, 0 < α ∧
      normals (c • (-2 : ℝ) • cross g₀ g₁) ((2 : ℝ) • g₀ + t • c • (-2 : ℝ) • cross g₀ g₁) =
      ![g₀, α • g₁ + β • g₀] := by
  set v := c • (-2 : ℝ) • cross g₀ g₁ with hv
  have hx : cross g₀ g₁ ≠ 0 := cross_ne_zero hg
  have hv0 : v ≠ 0 := smul_ne_zero hc.ne' (smul_ne_zero (by norm_num) hx)
  have hg0 : g₀ ≠ 0 := hg.ne_zero 0
  have hvg : ⟪v, g₀⟫ = 0 := by
    rw [hv, real_inner_smul_left, real_inner_smul_left, real_inner_comm, inner_left_cross, mul_zero,
      mul_zero]
  have hp : perp v ((2 : ℝ) • g₀ + t • v) = (2 : ℝ) • g₀ := by
    have h : ⟪v, v⟫ ≠ 0 := inner_self_ne_zero.2 hv0
    rw [perp, inner_add_right, real_inner_smul_right, real_inner_smul_right, hvg, mul_zero,
      zero_add,
      mul_div_cancel_right₀ _ h, add_sub_cancel_right]
  have hn : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv0)
  refine ⟨‖v‖⁻¹ * (4 * c) * ⟪g₀, g₀⟫, -(‖v‖⁻¹ * (4 * c) * ⟪g₁, g₀⟫),
    mul_pos (mul_pos hn (by linarith)) (real_inner_self_pos.2 hg0), ?_⟩
  rw [normals, hp]
  have h1 : cross v ((2 : ℝ) • g₀) = (-(4 * c)) • (⟪g₀, g₀⟫ • g₁ - ⟪g₁, g₀⟫ • g₀) := by
    rw [hv, cross_smul_right, cross_smul_left, cross_smul_left, cross_cross, smul_smul, smul_smul]
    congr 1
    ring
  rw [h1]
  funext j
  fin_cases j
  · simp [smul_smul]
  · simp only [smul_smul, smul_sub]
    change _ - _ = _ + _
    rw [sub_eq_add_neg, ← neg_smul]
    congr 2 <;> ring

end FurtherTheorems
