import Mathlib.RingTheory.Derivation.Basic

/-!
# Gluing lifts of connections along an infinitesimal thickening

Cover a curve by two affine opens `U`, `W`. Over a square-zero thickening of the test algebra a
bundle with a connection having a pole of order one lifts on each open, and on the overlap, where
`V` is the lifted bundle, the two connections `L₁`, `L₂` differ by a linear map with values in the
kernel `K` of the reduction. Such maps form the last term of the Čech–de Rham complex of the
adjoint bundle tensored with the kernel; so if `(a, b, φ) ↦ b - a + [L₂, φ]` hits every one of
them, as it does where the top cohomology vanishes, the lifts can be corrected to glue: the stack
of connections with a pole of order one is smooth there.

* `Derivation.conj_connection_apply`: conjugation by `1 + φ` changes a connection by `[L, φ]`.
* `Derivation.exists_gluing_of_connection_lifts`: lifts glue where the obstructions vanish.
-/

namespace Derivation

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] (δ : Derivation k R R)
  {V : Type*} [AddCommGroup V] [Module R V] {K : Submodule R V}

/-- A map with values in `K` that kills `K` squares to zero, so one plus it is invertible. -/
def oneAddOfMemKer (φ : V →ₗ[R] V) (hφ : ∀ v, φ v ∈ K) (hφ₀ : ∀ v ∈ K, φ v = 0) : V ≃ₗ[R] V :=
  LinearEquiv.ofLinearMap (LinearMap.id + φ) (LinearMap.id - φ)
    (LinearMap.ext fun v => by simp [hφ₀ _ (hφ v)])
    (LinearMap.ext fun v => by simp [hφ₀ _ (hφ v)])

/-- Conjugating a connection preserving `K`, corrected by a map `b` into `K`, by `1 + φ` adds
`[L, φ]`. -/
theorem conj_connection_apply {L : V →+ V} (hLK : ∀ v ∈ K, L v ∈ K) {b φ : V →ₗ[R] V}
    (hb : ∀ v, b v ∈ K) (hb₀ : ∀ v ∈ K, b v = 0) (hφ : ∀ v, φ v ∈ K) (hφ₀ : ∀ v ∈ K, φ v = 0)
    (v : V) :
    (oneAddOfMemKer φ hφ hφ₀).symm (L (oneAddOfMemKer φ hφ hφ₀ v) +
      b (oneAddOfMemKer φ hφ hφ₀ v)) = L v + b v + (L (φ v) - φ (L v)) := by
  change (L (v + φ v) + b (v + φ v)) - φ (L (v + φ v) + b (v + φ v)) = _
  rw [map_add L, map_add b, hb₀ _ (hφ v), add_zero, map_add φ, map_add φ,
    hφ₀ _ (hLK _ (hφ v)), hφ₀ _ (hb v), add_zero, add_zero]
  abel

/-- Two connections on the overlap that agree modulo `K` glue after corrections by maps coming
from the two opens, `A` and `B`, and an automorphism that is one modulo `K`, if every linear map
in `W` with values in `K` killing `K` is a sum of these corrections. For a torsor under a group
`W` consists of the sections of the adjoint bundle, to which the difference of two connections
belongs. -/
theorem exists_gluing_of_connection_lifts {L₁ L₂ : V →+ V}
    (h₁ : ∀ (r : R) (v : V), L₁ (r • v) = δ r • v + r • L₁ v)
    (h₂ : ∀ (r : R) (v : V), L₂ (r • v) = δ r • v + r • L₂ v)
    (hK : ∀ v, L₁ v - L₂ v ∈ K) (hK₀ : ∀ v ∈ K, L₁ v = L₂ v) (hLK : ∀ v ∈ K, L₂ v ∈ K)
    (A B W : Set (V →ₗ[R] V)) (hW : ∀ ω : V →ₗ[R] V, (∀ v, ω v = L₁ v - L₂ v) → ω ∈ W) (hB : ∀ b ∈ B, (∀ v, b v ∈ K) ∧ ∀ v ∈ K, b v = 0)
    (hsurj : ∀ ω ∈ W, (∀ v, ω v ∈ K) → (∀ v ∈ K, ω v = 0) →
      ∃ a ∈ A, ∃ b ∈ B, ∃ φ ∈ W, (∀ v, φ v ∈ K) ∧ (∀ v ∈ K, φ v = 0) ∧
        ∀ v, ω v = b v - a v + (L₂ (φ v) - φ (L₂ v))) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ e : V ≃ₗ[R] V, (∀ v, e v - v ∈ K) ∧ (e.toLinearMap - LinearMap.id) ∈ W ∧
      ∀ v, e.symm (L₂ (e v) + b (e v)) = L₁ v + a v := by
  let ω : V →ₗ[R] V :=
    { toFun := fun v => L₁ v - L₂ v
      map_add' := fun v w => by simp only [map_add]; abel
      map_smul' := fun r v => by rw [h₁, h₂, RingHom.id_apply, smul_sub]; abel }
  obtain ⟨a, ha, b, hb, φ, hφW, hφ, hφ₀, hω⟩ :=
    hsurj ω (hW ω fun _ => rfl) hK fun v hv => sub_eq_zero.2 (hK₀ v hv)
  refine ⟨a, ha, b, hb, oneAddOfMemKer φ hφ hφ₀, fun v => ?_, ?_, fun v => ?_⟩
  · change v + φ v - v ∈ K
    simpa using hφ v
  · rwa [show (oneAddOfMemKer φ hφ hφ₀).toLinearMap - LinearMap.id = φ from
      LinearMap.ext fun v => by change v + φ v - v = φ v; abel]
  · rw [conj_connection_apply hLK (hB b hb).1 (hB b hb).2 hφ hφ₀ v]
    have h : L₁ v - L₂ v = b v - a v + (L₂ (φ v) - φ (L₂ v)) := hω v
    rw [sub_eq_iff_eq_add.1 h]
    abel

end Derivation
