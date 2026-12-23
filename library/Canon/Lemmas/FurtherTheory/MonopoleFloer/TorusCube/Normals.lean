/-
The unknowns that complete the borders of obstructed paths, up to positive multiples.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Frames
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Rates

/-!
# Outward normals

Along a path from a stable to an unstable class the normal equation is not solvable for every right
side.  All right sides that point to the same side differ by a positive multiple and by a solvable
one.

## Main definitions

* `TorusCube.NeedsUnknowns`: the number of unknowns of a scalar equation.
* `TorusCube.PointsAlong`: spinors on the same side of the boundary.

## Main result

* `TorusCube.IsMovingFrame.exists_sub_smul`: such spinors on the right side of the equation of the
  constants.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter

noncomputable section

namespace FurtherTheory.TorusCube

/-- A solution without right side does not change its sign. -/
theorem HasRatesAt.pos_of_pos {c h x : ℝ → ℝ} {a b : ℝ} (hr : HasRatesAt c h a b)
    (hx : ∀ t, HasDerivAt x (-(c t * x t)) t) {s : ℝ} (hs : 0 < x s) (t : ℝ) : 0 < x t := by
  have h1 (t : ℝ) : HasDerivAt (fun t => x t / h t) 0 t :=
    (hr.hasDerivAt_div (f := 0) (fun t => (hx t).congr_deriv (by simp)) t).congr_deriv (by simp)
  have h2 : x t / h t = x s / h s := is_const_of_deriv_eq_zero
    (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t s
  exact (div_pos_iff_of_pos_right (hr.pos t)).1 (h2 ▸ div_pos hs (hr.pos s))

/-- A slow solution of `x' + c x = f` has the sign of `f` if `c` tends to a positive limit early,
and the other one if `c` tends to a negative limit late. -/
theorem HasRatesAt.sign_of_pos {c h f x : ℝ → ℝ} {a b : ℝ} (hr : HasRatesAt c h a b)
    (hs : IsSlow x) (hf : ∀ t, 0 < f t) (hx : ∀ t, HasDerivAt x (f t - c t * x t) t) (t : ℝ) :
    (0 < a → 0 < x t) ∧ (b < 0 → x t < 0) := by
  have hd := hr.hasDerivAt_div hx
  have hm : StrictMono fun t => x t / h t := strictMono_of_deriv_pos fun t => by
    rw [(hd t).deriv]
    exact div_pos (hf t) (hr.pos t)
  obtain ⟨hL, hL'⟩ := hr.tendsto_div_zero hs
  refine ⟨fun ha => (div_pos_iff_of_pos_right (hr.pos t)).1 ?_, fun hb =>
    lt_of_not_ge fun h0 => (div_nonneg h0 (hr.pos t).le).not_gt ?_⟩
  · exact (hm.monotone.le_of_tendsto (hL' ha) (t - 1)).trans_lt (hm (by linarith))
  · exact (hm (by linarith)).trans_le (hm.monotone.ge_of_tendsto (hL hb) (t + 1))

/-- A solved equation has no other solution without right side and prescribed value. -/
theorem IsSolved.eq_zero {N : ℕ} {c x : ℝ → ℝ} {χ : Fin N → ℝ → ℝ} {E : Prop}
    (h : IsSolved c χ E) (hs : IsSlow x) (hx : ∀ t, HasDerivAt x (-(c t * x t)) t)
    (h0 : E → x 0 = 0) : x = 0 := by
  have s0 : IsSlow (0 : ℝ → ℝ) :=
    ⟨contDiff_const, ⟨1, one_pos, 0, by simp⟩, fun η _ => ⟨0, by simp⟩⟩
  exact congrArg Prod.fst ((h 0 s0 0).unique (y₁ := (x, 0)) (y₂ := (0, 0))
    ⟨hs, fun t => by simpa using hx t, h0⟩ ⟨s0, fun t => by simp, fun _ => rfl⟩)

/-- `N` unknowns are needed for an equation whose coefficient has the limits `a` and `b`, if it does
not grow from negative to positive. -/
def NeedsUnknowns (N : ℕ) (a b : ℝ) : Prop := N = 0 ∧ 0 < a * b ∨ N = 1 ∧ 0 < a ∧ b < 0

/-- The equation with as many unknowns as are needed. -/
theorem HasRatesAt.isSolved_unknowns {N : ℕ} {c h : ℝ → ℝ} {a b : ℝ} (hr : HasRatesAt c h a b)
    (hN : NeedsUnknowns N a b) {χ : Fin N → ℝ → ℝ}
    (hχ : ∀ j, IsSlow (χ j) ∧ (∀ t, 0 ≤ χ j t) ∧ χ j ≠ 0) : IsSolved c χ False := by
  rcases hN with ⟨rfl, h0⟩ | ⟨rfl, h0, h1⟩
  · rw [Subsingleton.elim χ ![]]
    exact hr.isSolved h0 id
  · rw [show χ = ![χ 0] from funext fun i => by rw [Subsingleton.elim i 0]; rfl]
    exact hr.isSolved_unknown h0 h1 id (hχ 0).1 (hχ 0).2.1 (hχ 0).2.2

/-- The slow spinor `q` never points to the other side of the boundary of the blow-up than `p`, and
it is not always tangent to it. -/
def PointsAlong (p q : ℝ → ℍ[ℝ]) : Prop :=
  IsSlow q ∧ (∀ t, 0 ≤ ⟪p t, q t⟫) ∧ ∃ t, ⟪p t, q t⟫ ≠ 0

/-- Non-negative multiples of spinors on one side point to it. -/
theorem pointsAlong_smul {χ : ℝ → ℝ} (hχ : IsSlow χ ∧ (∀ t, 0 ≤ χ t) ∧ χ ≠ 0) {p q : ℝ → ℍ[ℝ]}
    (hq : ContDiff ℝ ∞ q) {C : ℝ} (hC : ∀ t, ‖q t‖ ≤ C) (h : ∀ t, 0 < ⟪p t, q t⟫) :
    PointsAlong p fun t => χ t • q t := by
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hχ.2.2
  refine ⟨hχ.1.of_le (hχ.1.contDiff.smul hq) C fun t => ?_, fun t => ?_, t, ?_⟩
  · rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)
  · rw [real_inner_smul_right]
    exact mul_nonneg (hχ.2.1 t) (h t).le
  · rw [real_inner_smul_right]
    exact mul_ne_zero ht (h t).ne'

namespace IsMovingFrame

variable {p n : ℝ → ℍ[ℝ]} {l μ : ℝ → ℝ} (F : IsMovingFrame p n l μ)
include F

/-- The frame from another time on. -/
theorem comp_add (τ : ℝ) : IsMovingFrame (fun t => p (t + τ)) (fun t => n (t + τ))
    (fun t => l (t + τ)) fun t => μ (t + τ) where
  contDiff := by
    have h : ContDiff ℝ ∞ fun t : ℝ => t + τ := contDiff_id.add contDiff_const
    exact ⟨F.contDiff.1.comp h, F.contDiff.2.1.comp h, F.contDiff.2.2.comp h⟩
  norm_eq_one t := F.norm_eq_one _
  inner_eq_zero t := F.inner_eq_zero _
  unitI_mul_mul t := F.unitI_mul_mul _
  hasDerivAt t := ⟨(F.hasDerivAt (t + τ)).1.comp_add_const t τ,
    (F.hasDerivAt (t + τ)).2.comp_add_const t τ⟩

variable {ν : Fin 3 → ℝ} {β : ℝ} {m : ℝ → Fin 3 → ℝ}

/-- **Spinors on the same side of the boundary** are positive multiples of each other up to
solvable ones. -/
theorem exists_sub_smul {h : ℝ → ℝ} {a b : ℝ} {E₁ : Fin 3 → Prop} {E₂ : Prop}
    (h1 : ∀ k, IsSolved (fun t => 4 * m t k) ![] (E₁ k))
    (h2 : IsSolved (fun t => -2 * l t) ![] E₂)
    (hr : HasRatesAt (fun t => l t + ν ⬝ᵥ m t + β) h a b) {N : ℕ} (hN : NeedsUnknowns N a b)
    {q q' : Fin N → ℝ → ℍ[ℝ]} (hq : ∀ j, PointsAlong p (q j)) (hq' : ∀ j, PointsAlong p (q' j))
    (j : Fin N) : ∃ r > (0 : ℝ), ∃ x : ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ], IsSlow x ∧
      ∀ t, deriv x t + constantHessian ν β (m t) (p t) (x t) = (0, 0, r • q' j t - q j t) := by
  rcases hN with ⟨rfl, -⟩ | ⟨-, ha, hb⟩
  · exact j.elim0
  obtain ⟨hq, h0, hq0⟩ := hq j
  obtain ⟨hq', h0', hq0'⟩ := hq' j
  have hi {q : ℝ → ℍ[ℝ]} (hq : IsSlow q) : IsSlow fun t => ⟪p t, q t⟫ :=
    hq.of_le (F.contDiff.1.inner ℝ hq.contDiff) 1 fun t =>
      (norm_inner_le_norm _ _).trans_eq (by rw [(F.norm_eq_one t).1])
  have hne {q : ℝ → ℍ[ℝ]} (h : ∃ t, ⟪p t, q t⟫ ≠ 0) : (fun t => ⟪p t, q t⟫) ≠ 0 :=
    Function.ne_iff.2 h
  obtain ⟨r, z, hr0, hz, hz'⟩ := hr.exists_sub h0' ha hb (hi hq') (hne hq0') (hi hq) h0 (hne hq0)
  have h3 := hr.isSolved_unknown (E := False) ha hb id (hi hq) h0 (hne hq0)
  have hf : IsSlow fun t => r • q' j t - q j t :=
    (hq'.smul (c := fun _ => r) contDiff_const fun _ => le_rfl).sub hq
  have hf' : IsSlow fun t => ((0 : ℝ), (0 : Fin 3 → ℝ), r • q' j t - q j t) :=
    hf.of_le (contDiff_const.prodMk (contDiff_const.prodMk hf.contDiff)) 1 fun t => by
      simp [Prod.norm_def]
  obtain ⟨⟨x, k⟩, ⟨hx, ex, -⟩, -⟩ := F.existsUnique h1 h2 h3 hf' 0
  have hk : k = 0 := congrArg Prod.snd ((h3 _ (hi hf) 0).unique
    (y₁ := (fun t => ⟪p t, (x t).2.2⟫, k)) (y₂ := (fun t => -z t, 0))
    ⟨isSlow_inner hx F.contDiff.1 fun t => (F.norm_eq_one t).1, fun t => by
      simpa [inner_add_right, real_inner_smul_right, (F.norm_eq_one t).1] using
        (F.hasDerivAt_coordinates (hx.contDiff.differentiable (by simp) t).hasDerivAt (ex t)).2.1,
      False.elim⟩ ⟨hz.of_le hz.contDiff.neg 1 fun t => by simp, fun t =>
        (hz' t).fun_neg.congr_deriv (by
          simp [inner_sub_right, real_inner_smul_right]
          ring), False.elim⟩)
  refine ⟨r, hr0, x, hx, fun t => ?_⟩
  simpa [hk] using ex t

end IsMovingFrame

end FurtherTheory.TorusCube
