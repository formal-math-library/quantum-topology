import Canon.Lemmas.LieSuper.Ladder.SpecialLinearTransfer

/-!
# The Killing form of a quotient of the matrices of supertrace zero

Let `S` be the Lie superalgebra of the matrices of supertrace zero on a super vector space with
degrees `p`, and let `φ : S → g` be a surjective linear map onto a Lie superalgebra `g` metrized
by a form `B`, which preserves the degree and the bracket and pulls `s B` back to the supertrace
form `str (x y)`. Let `θ` be an even matrix of supertrace one such that `φ` kills `1 - δ θ`,
where `δ` is the superdimension. Then the Killing form of `g` is `2 δ s B`: the supertrace of
`ad X ∘ ad Y` is a sum over the family of vectors of `g` that is dual to itself, the images of
the matrices `E_ab - str (E_ab) θ`, and this sum is the Killing sum of the general linear Lie
superalgebra, `2 δ str (x y) - 2 str x str y`, up to a term that `φ` kills.

## Main results

* `LieSuperalgebraB.supertrace_bracket_comp_bracket_of_kerStr`: the Killing form of `g` is
  `2 δ s` times the form `B`.
-/

open LieSuper Matrix TensorProduct LieSuper.GlTensor

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}
  {I : Type*} [Fintype I] [DecidableEq I] {p : I → ZMod 2}
  {φ : kerStr K p →ₗ[K] L} {θ : Matrix I I K} {hθ : Matrix.supertrace p θ = 1} {s : K}

/-- **The Killing form of a quotient of the matrices of supertrace zero.** If `φ` maps the
matrices of supertrace zero onto a metrized Lie superalgebra `g`, preserving the degree and the
bracket, with `str (x y) = s B (φ x, φ y)`, and kills `1 - δ θ` for an even matrix `θ` of
supertrace one, then the Killing form `str (ad X ∘ ad Y)` of `g` is `2 δ s B (X, Y)`, where `δ`
is the supertrace of the identity matrix. -/
theorem supertrace_bracket_comp_bracket_of_kerStr (h : g.IsMetrized B)
    (hφ : Function.Surjective φ)
    (hpart : ∀ (i : ZMod 2) (x : kerStr K p), (x : Matrix I I K) ∈ parityPart p i → φ x ∈ g.part i)
    (hbr : ∀ x y z : kerStr K p, (z : Matrix I I K) =
      superCommutator (parityPart p) (x : Matrix I I K) (y : Matrix I I K) →
      φ z = g.bracket (φ x) (φ y))
    (hθ0 : θ ∈ parityPart p 0) (hζ : φ (toKer p θ hθ 1) = 0)
    (hB : ∀ x y : kerStr K p,
      Matrix.supertrace p ((x : Matrix I I K) * (y : Matrix I I K)) = s * B (φ x) (φ y))
    (X Y : L) :
    g.supertrace (g.bracket X ∘ₗ g.bracket Y) =
      2 * (Matrix.supertrace p (1 : Matrix I I K) * s) * B X Y := by
  obtain ⟨x, rfl⟩ := hφ X
  obtain ⟨y, rfl⟩ := hφ Y
  have : FiniteDimensional K L := Module.Finite.of_surjective φ hφ
  obtain ⟨n, ⟨b⟩⟩ := nonempty_homogeneousBasis g
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  -- the supertrace as a sum over the family dual to itself
  rw [supertrace_eq_sum_of_forall h b _ _ _ (toKer_single_mem_part hpart hθ0)
    (sum_form_smul_toKer hφ hζ hB), Fintype.sum_prod_type]
  -- every term is a supertrace of matrices
  have hterm : ∀ a c : I,
      (-1 : K) ^ (p a + p c).val *
          B ((g.bracket (φ x) ∘ₗ g.bracket (φ y)) (φ (toKer p θ hθ (single c a 1))))
            ((s * sign K (p c)) • φ (toKer p θ hθ (single a c 1))) =
        sign K (p a) * Matrix.supertrace p
          (superCommutator (parityPart p) (x : Matrix I I K)
              (superCommutator (parityPart p) (y : Matrix I I K)
                ((toKer p θ hθ (single c a 1) : kerStr K p) : Matrix I I K)) *
            ((toKer p θ hθ (single a c 1) : kerStr K p) : Matrix I I K)) := by
    intro a c
    have hs : (-1 : K) ^ (p a + p c).val * sign K (p c) = sign K (p a) := by
      rcases zmod_two_cases (p a) with ha | ha <;> rcases zmod_two_cases (p c) with hc | hc <;>
        simp [ha, hc, h11, ZMod.val_one]
    rw [LinearMap.comp_apply, ← map_adS hbr, ← map_adS hbr, map_smul, smul_eq_mul, ← hs,
      ← coe_adS, ← coe_adS, hB]
    ring
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => hterm a c,
    sum_supertrace_superCommutator_toKer]
  -- the three terms of the Killing sum
  have hx : Matrix.supertrace p (x : Matrix I I K) = 0 := LinearMap.mem_ker.1 x.2
  have hθζ : Matrix.supertrace p
      (superCommutator (parityPart p) (x : Matrix I I K)
          (superCommutator (parityPart p) (y : Matrix I I K) θ) *
        ((toKer p θ hθ 1 : kerStr K p) : Matrix I I K)) = 0 := by
    have h1 := hB ⟨superCommutator (parityPart p) (x : Matrix I I K)
        (superCommutator (parityPart p) (y : Matrix I I K) θ),
      LinearMap.mem_ker.2 (supertrace_superCommutator p _ _)⟩ (toKer p θ hθ 1)
    rw [hζ, map_zero, mul_zero] at h1
    exact h1
  rw [hx, hθζ, hB]
  ring

end LieSuperalgebraB
