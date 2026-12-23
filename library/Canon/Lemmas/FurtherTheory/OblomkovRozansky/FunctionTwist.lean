/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.PointwiseRetract
import Canon.OblomkovRozansky.KoszulMatrices.Twist

/-!
# Twists by the character of an invertible function

The multiplication with an invertible function is an isomorphism from an equivariant factorization
to its twist by the character of the function.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky

namespace FurtherTheory

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ}

/-- The multiplication with a function `c` from `X` to a factorization `Y` with the same
differentials on which the group acts with another character. -/
def functionHom {X Y : MixedFactorization S F} {c : S.Point → ℂ} (hc : c ∈ S.ring)
    (e : X.carrier ≃ₗ[ℂ] Y.carrier) (hs : ∀ v, Y.sign (e v) = e (X.sign v))
    (hT : ∀ s z v, c (strongIncl G n ℓ s • z) • e (X.rep (strongIncl G n ℓ s) v) =
      c z • Y.rep (strongIncl G n ℓ s) (e v))
    (hr : ∀ (r : Root n ℓ) t z v, c (rootSubgroup (G := G) r t • z) •
      e (X.rep (rootSubgroup r t) v) = c z • Y.rep (rootSubgroup r t) (e v))
    (hd : ∀ T z v, e (X.diff T z v) = Y.diff T z (e v)) : X ⟶ Y :=
  EquivariantFactorization.pointwiseHom (fun z => c z • e.toLinearMap)
    (fun v => smul_vec_mem_regularMaps hc _) (fun z v => by simp [hs])
    (fun s z v => by simpa using hT s z v) (fun r t z v => by simpa using hr r t z v)
    fun T z v => by simp [hd]

/-- An invertible function with the character `χ` makes the twist by `χ` isomorphic. -/
theorem nonempty_iso_twist_of_function {c c' : S.Point → ℂ} (hc : c ∈ S.ring) (hc' : c' ∈ S.ring)
    (hmul : ∀ z, c z * c' z = 1) {χ : EquivGroup G n ℓ →* ℂˣ}
    (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ)
    (hs : ∀ s z, c (strongIncl G n ℓ s • z) = χ (strongIncl G n ℓ s) * c z)
    (hr : ∀ (r : Root n ℓ) t z, c (rootSubgroup (G := G) r t • z) = c z)
    (X : MixedFactorization S F) : Nonempty (X ≅ (characterTwist χ hχ).obj X) := by
  have hr' : ∀ (r : Root n ℓ) t z, c (rootSubgroup (G := G) r t • z) =
      χ (rootSubgroup r t) * c z := fun r t z => by
    rw [hr, character_rootSubgroup hχ, Units.val_one, one_mul]
  have h' : ∀ g z, c (g • z) = χ g * c z → χ g * c' (g • z) = c' z := fun g z h => by
    have h1 := hmul (g • z)
    rw [h] at h1
    linear_combination c' z * h1 - χ g * c' (g • z) * hmul z
  have hp : ∀ g z (v : X.carrier), c (g • z) = χ g * c z →
      c (g • z) • X.rep g v = c z • (χ g : ℂ) • X.rep g v := fun g z v h => by
    rw [h, smul_smul, mul_comm]
  have hi : ∀ g z (v : X.carrier), c (g • z) = χ g * c z →
      c' (g • z) • (χ g : ℂ) • X.rep g v = c' z • X.rep g v := fun g z v h => by
    rw [smul_smul, mul_comm, h' g z h]
  let p : X ⟶ (characterTwist χ hχ).obj X := functionHom hc (LinearEquiv.refl ℂ X.carrier)
    (fun _ => rfl) (fun s z v => hp _ z v (hs s z)) (fun r t z v => hp _ z v (hr' r t z))
    fun _ _ _ => rfl
  let i : (characterTwist χ hχ).obj X ⟶ X := functionHom hc' (LinearEquiv.refl ℂ X.carrier)
    (fun _ => rfl) (fun s z v => hi _ z v (hs s z)) (fun r t z v => hi _ z v (hr' r t z))
    fun _ _ _ => rfl
  have h1 : ∀ z (v : X.carrier), c' z • c z • v = v := fun z v => by
    rw [smul_smul, mul_comm, hmul, one_smul]
  have h2 : ∀ z (v : X.carrier), c z • c' z • v = v := fun z v => by rw [smul_smul, hmul, one_smul]
  exact ⟨⟨p, i, EquivariantFactorization.comp_eq_id_of_pointwise rfl rfl fun z v => h1 z v,
    EquivariantFactorization.comp_eq_id_of_pointwise rfl rfl fun z v => h2 z v⟩⟩

end FurtherTheory
