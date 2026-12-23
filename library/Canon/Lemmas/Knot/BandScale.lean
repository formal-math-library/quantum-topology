/-
Scaling the docked position to the standard window.
-/
import Canon.Lemmas.Knot.FlatEdge

/-!
# Scaling the docked position to the standard window

After the docking move the surface is, in the window `|x k| ≤ 9 s`, the two half-planes `z = 0`,
`y ≥ 0` and `z = 0`, `y ≤ -2 s`, and the link is their two edges.  The scaling
`x ↦ s⁻¹ • x + (0, 1, 0)` carries this picture to the standard one of the band position: in the
cube of half-side `7` the surface is the two half-planes `z = 0`, `|y| ≥ 1`.  It is the end of
the smooth family of diffeomorphisms `x ↦ exp (-u log s) • x + u • (0, 1, 0)`.

## Main definitions

* `Knot.scaleFamily s u`: the diffeomorphism `x ↦ exp (-u log s) • x + u • (0, 1, 0)` of `ℝ³`.

## Main results

* `Knot.exists_scale_family`: the scaling family carries the docked picture to the standard
  window.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {n : ℕ}

/-! ### The scaling family -/

/-- The scaling family: the diffeomorphism `x ↦ exp (-u log s) • x + u • (0, 1, 0)` of `ℝ³`.
For `u = 0` it is the identity and for `u = 1` it is `x ↦ s⁻¹ • x + (0, 1, 0)`. -/
def scaleFamily (s u : ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun x := Real.exp (-u * Real.log s) • x + u • !₂[(0 : ℝ), 1, 0]
  invFun y := Real.exp (u * Real.log s) • (y - u • !₂[(0 : ℝ), 1, 0])
  left_inv x := by
    simp only [add_sub_cancel_right, smul_smul, ← Real.exp_add]
    simp
  right_inv y := by
    simp only [smul_smul, ← Real.exp_add]
    simp
  contMDiff_toFun :=
    (show ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => Real.exp (-u * Real.log s) • x + u •
        !₂[(0 : ℝ), 1, 0] by
      fun_prop).contMDiff
  contMDiff_invFun :=
    (show ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => Real.exp (u * Real.log s) •
        (y - u • !₂[(0 : ℝ), 1, 0]) by
      fun_prop).contMDiff

/-- The scaling family, applied to a point. -/
theorem scaleFamily_apply (s u : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    scaleFamily s u x = Real.exp (-u * Real.log s) • x + u • !₂[(0 : ℝ), 1, 0] := rfl

/-- The scaling family is jointly smooth. -/
theorem contDiff_scaleFamily (s : ℝ) : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
    scaleFamily s p.1 p.2 := by
  simp only [scaleFamily_apply]
  fun_prop

/-- The scaling family starts at the identity. -/
theorem scaleFamily_zero (s : ℝ) : scaleFamily s 0 = Diffeomorph.refl (𝓡 3)
    (EuclideanSpace ℝ (Fin 3)) ∞ := by
  ext x
  simp [scaleFamily_apply]

/-- The scaling family is a smooth family of diffeomorphisms. -/
theorem isDiffeoFamily_scaleFamily (s : ℝ) : IsDiffeoFamily (scaleFamily s) :=
  ⟨contDiff_scaleFamily s, scaleFamily_zero s⟩

/-- The end of the scaling family is the scaling by `s⁻¹` followed by a translation. -/
theorem scaleFamily_one_apply {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin 3)) :
    scaleFamily s 1 x = s⁻¹ • x + !₂[(0 : ℝ), 1, 0] := by
  rw [scaleFamily_apply, neg_one_mul, Real.exp_neg, Real.exp_log hs, one_smul]

/-- A point lies in the image of a set under the end of the scaling family when its preimage
`s • (p - (0, 1, 0))` lies in the set. -/
theorem mem_image_scaleFamily_one_iff {s : ℝ} (hs : 0 < s) (A : Set (EuclideanSpace ℝ (Fin 3)))
    (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ scaleFamily s 1 '' A ↔ s • (p - !₂[(0 : ℝ), 1, 0]) ∈ A := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [scaleFamily_one_apply hs, add_sub_cancel_right, smul_inv_smul₀ hs.ne']
  · intro h
    refine ⟨_, h, ?_⟩
    rw [scaleFamily_one_apply hs, inv_smul_smul₀ hs.ne', sub_add_cancel]

/-- Scaling to the standard window: if in the window `|x k| ≤ 9 s` the surface `F` is the two
half-planes `z = 0`, `y ≥ 0` and `z = 0`, `y ≤ -2 s`, the link is their two edges, and the
components `i`, `j` run through the points `0` and `(0, -2 s, 0)` in the direction of the first
axis, then a smooth family of diffeomorphisms ends at a diffeomorphism after which, in the cube
of half-side `7`, the surface is the two half-planes `z = 0`, `|y| ≥ 1`, the link is their two
edges, and the components `i`, `j` run through `(0, 1, 0)` and `(0, -1, 0)` in the direction of
the first axis. -/
theorem exists_scale_family {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {i j : Fin n} {s : ℝ}
    (hs : 0 < s)
    (hsurf : F ∩ {x | ∀ k, |x k| ≤ 9 * s} =
      {x | x 2 = 0 ∧ (0 ≤ x 1 ∨ x 1 ≤ -(2 * s))} ∩ {x | ∀ k, |x k| ≤ 9 * s})
    (hcar : L.carrier ∩ {x | ∀ k, |x k| ≤ 9 * s} =
      {x | x 2 = 0 ∧ (x 1 = 0 ∨ x 1 = -(2 * s))} ∩ {x | ∀ k, |x k| ≤ 9 * s})
    (hi : ∃ t₁ κ₁ : ℝ, 0 < κ₁ ∧ L i t₁ = 0 ∧
      deriv (L i) t₁ = κ₁ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    (hj : ∃ t₂ κ₂ : ℝ, 0 < κ₂ ∧ L j t₂ = -(2 * s) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∧
      deriv (L j) t₂ = κ₂ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3), IsDiffeoFamily ψ ∧
      ψ 1 '' F ∩ {p | ∀ k, |p k| ≤ 7} = {p | p 2 = 0 ∧ 1 ≤ |p 1| ∧ ∀ k, |p k| ≤ 7} ∧
      (L.mapDiffeo (ψ 1)).carrier ∩ {p | ∀ k, |p k| ≤ 7} =
        {p | p 2 = 0 ∧ |p 1| = 1 ∧ ∀ k, |p k| ≤ 7} ∧
      (L.mapDiffeo (ψ 1)).carrier ∩ {p | ∀ k, |p k| < 15 / 2} ⊆ {p | p 2 = 0 ∧ |p 1| = 1} ∧
      (∃ t₁ κ₁ : ℝ, 0 < κ₁ ∧ L.mapDiffeo (ψ 1) i t₁ = !₂[0, 1, 0] ∧
        deriv (L.mapDiffeo (ψ 1) i) t₁ = κ₁ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∧
      ∃ t₂ κ₂ : ℝ, 0 < κ₂ ∧ L.mapDiffeo (ψ 1) j t₂ = !₂[0, -1, 0] ∧
        deriv (L.mapDiffeo (ψ 1) j) t₂ = κ₂ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  -- the coordinates of the preimage of a point
  have c0 : ∀ p : EuclideanSpace ℝ (Fin 3), (s • (p - !₂[(0 : ℝ), 1, 0])) 0 = s * p 0 := fun p => by
      simp
  have c1 : ∀ p : EuclideanSpace ℝ (Fin 3), (s • (p - !₂[(0 : ℝ), 1, 0])) 1 = s * (p 1 - 1) := fun p
      => by simp
  have c2 : ∀ p : EuclideanSpace ℝ (Fin 3), (s • (p - !₂[(0 : ℝ), 1, 0])) 2 = s * p 2 := fun p => by
      simp
  -- the preimage of the open cube of half-side `15 / 2` lies in the window
  have key : ∀ p : EuclideanSpace ℝ (Fin 3), (∀ k, |p k| < 15 / 2) →
      ∀ k, |(s • (p - !₂[(0 : ℝ), 1, 0])) k| ≤ 9 * s := by
    intro p hp k
    have h0 := abs_lt.1 (hp 0)
    have h1 := abs_lt.1 (hp 1)
    have h2 := abs_lt.1 (hp 2)
    fin_cases k
    · change |(s • (p - !₂[(0 : ℝ), 1, 0])) 0| ≤ 9 * s
      rw [c0, abs_le]
      constructor <;> nlinarith
    · change |(s • (p - !₂[(0 : ℝ), 1, 0])) 1| ≤ 9 * s
      rw [c1, abs_le]
      constructor <;> nlinarith
    · change |(s • (p - !₂[(0 : ℝ), 1, 0])) 2| ≤ 9 * s
      rw [c2, abs_le]
      constructor <;> nlinarith
  have key7 : ∀ p : EuclideanSpace ℝ (Fin 3), (∀ k, |p k| ≤ 7) →
      ∀ k, |(s • (p - !₂[(0 : ℝ), 1, 0])) k| ≤ 9 * s := fun p hp =>
    key p fun k => lt_of_le_of_lt (hp k) (by norm_num)
  -- the differentiability of the components
  have hdiff : ∀ (k : Fin n) (t : ℝ), DifferentiableAt ℝ (L k) t := fun k t =>
    ((contMDiff_iff_contDiff.1 (L.contMDiff k)).differentiable (by simp)).differentiableAt
  have hfun : ∀ k : Fin n, (L.mapDiffeo (scaleFamily s 1) k : ℝ → EuclideanSpace ℝ (Fin 3)) =
      fun t => s⁻¹ • L k t + !₂[(0 : ℝ), 1, 0] := fun k =>
    funext fun t => scaleFamily_one_apply hs _
  have hderiv : ∀ (k : Fin n) (t : ℝ),
      deriv (L.mapDiffeo (scaleFamily s 1) k) t = s⁻¹ • deriv (L k) t := by
    intro k t
    rw [hfun, deriv_add_const, deriv_fun_const_smul _ (hdiff k t)]
  refine ⟨scaleFamily s, isDiffeoFamily_scaleFamily s, ?_, ?_, ?_, ?_, ?_⟩
  · -- the surface in the cube
    ext p
    rw [mem_inter_iff, mem_image_scaleFamily_one_iff hs]
    constructor
    · rintro ⟨hpF, hp7⟩
      have hx : s • (p - !₂[(0 : ℝ), 1, 0]) ∈ F ∩ {x | ∀ k, |x k| ≤ 9 * s} :=
        ⟨hpF, key7 p hp7⟩
      rw [hsurf] at hx
      obtain ⟨⟨h2, h1⟩, -⟩ := hx
      rw [c2] at h2
      rw [c1] at h1
      refine ⟨(mul_eq_zero.1 h2).resolve_left hs.ne', ?_, hp7⟩
      rw [le_abs']
      rcases h1 with h1 | h1
      · right
        nlinarith
      · left
        nlinarith
    · rintro ⟨h2, h1, hp7⟩
      have hx : s • (p - !₂[(0 : ℝ), 1, 0]) ∈ F ∩ {x | ∀ k, |x k| ≤ 9 * s} := by
        rw [hsurf]
        refine ⟨⟨?_, ?_⟩, key7 p hp7⟩
        · rw [c2, h2, mul_zero]
        · rw [c1]
          rcases le_abs'.1 h1 with h | h
          · right
            nlinarith
          · left
            nlinarith
      exact ⟨hx.1, hp7⟩
  · -- the link in the cube
    rw [Link.carrier_mapDiffeo]
    ext p
    rw [mem_inter_iff, mem_image_scaleFamily_one_iff hs]
    constructor
    · rintro ⟨hpL, hp7⟩
      have hx : s • (p - !₂[(0 : ℝ), 1, 0]) ∈ L.carrier ∩ {x | ∀ k, |x k| ≤ 9 * s} :=
        ⟨hpL, key7 p hp7⟩
      rw [hcar] at hx
      obtain ⟨⟨h2, h1⟩, -⟩ := hx
      rw [c2] at h2
      rw [c1] at h1
      refine ⟨(mul_eq_zero.1 h2).resolve_left hs.ne', ?_, hp7⟩
      rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
      rcases h1 with h1 | h1
      · left
        nlinarith [(mul_eq_zero.1 h1).resolve_left hs.ne']
      · right
        have h : s * (p 1 + 1) = 0 := by linarith
        linarith [(mul_eq_zero.1 h).resolve_left hs.ne']
    · rintro ⟨h2, h1, hp7⟩
      have hx : s • (p - !₂[(0 : ℝ), 1, 0]) ∈ L.carrier ∩ {x | ∀ k, |x k| ≤ 9 * s} := by
        rw [hcar]
        refine ⟨⟨?_, ?_⟩, key7 p hp7⟩
        · rw [c2, h2, mul_zero]
        · rw [c1]
          rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 h1 with h | h
          · left
            rw [h, sub_self, mul_zero]
          · right
            rw [h]
            ring
      exact ⟨hx.1, hp7⟩
  · -- the link in the larger open cube
    rw [Link.carrier_mapDiffeo]
    rintro p ⟨hpL, hp⟩
    rw [mem_image_scaleFamily_one_iff hs] at hpL
    have hx : s • (p - !₂[(0 : ℝ), 1, 0]) ∈ L.carrier ∩ {x | ∀ k, |x k| ≤ 9 * s} :=
      ⟨hpL, key p hp⟩
    rw [hcar] at hx
    obtain ⟨⟨h2, h1⟩, -⟩ := hx
    rw [c2] at h2
    rw [c1] at h1
    refine ⟨(mul_eq_zero.1 h2).resolve_left hs.ne', ?_⟩
    rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
    rcases h1 with h1 | h1
    · left
      linarith [(mul_eq_zero.1 h1).resolve_left hs.ne']
    · right
      have h : s * (p 1 + 1) = 0 := by linarith
      linarith [(mul_eq_zero.1 h).resolve_left hs.ne']
  · -- the component `i` through `(0, 1, 0)`
    obtain ⟨t₁, κ₁, hκ, hL, hd⟩ := hi
    refine ⟨t₁, s⁻¹ * κ₁, mul_pos (inv_pos.2 hs) hκ, ?_, ?_⟩
    · rw [Link.mapDiffeo_apply, scaleFamily_one_apply hs, hL, smul_zero, zero_add]
    · rw [hderiv, hd, smul_smul]
  · -- the component `j` through `(0, -1, 0)`
    obtain ⟨t₂, κ₂, hκ, hL, hd⟩ := hj
    refine ⟨t₂, s⁻¹ * κ₂, mul_pos (inv_pos.2 hs) hκ, ?_, ?_⟩
    · rw [Link.mapDiffeo_apply, scaleFamily_one_apply hs, hL, smul_smul,
        show s⁻¹ * -(2 * s) = -2 by field_simp]
      ext k
      fin_cases k
      · simp
      · simp
        norm_num
      · simp
    · rw [hderiv, hd, smul_smul]

end Knot
