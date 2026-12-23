/-
Signed fields on tori with half translations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.FlatTori
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.BlockNumber

/-!
# Signed fields on tori with half translations

The flat connections on tori with half translations are transforms of the trivial connection by
signed fields.  A signed field on a half whose neck consists of such tori is there the product of
the signed field of a flat connection and a gauge transformation, if both have the same signs.

## Main results

* `FurtherProofs.PropertyP.IsHalfTorusUnion.exists_isSignedField`: the signed fields.
* `FurtherProofs.PropertyP.IsHalfTorusUnion.hasNeckTurn`: signed fields on the neck.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- Signed turns are invariant up to sign under the integral translations. -/
theorem IsSignedTurn.add_int {σ : ℤˣ} {u : (Fin 3 → ℝ) → ℍ[ℝ]} (hu : IsSignedTurn σ u)
    (x : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    u (fun i => x i + n i) = u x ∨ u (fun i => x i + n i) = -u x := by
  have h1 := apply_add_int (F := fun x => ({u x, -u x} : Set ℍ[ℝ])) (fun i x => by
    obtain ⟨τ, -, hτ⟩ := hu.exists_add_single_eq i
    rcases Int.units_eq_one_or τ with h | h <;> simp [hτ, h, pair_comm]) x n
  exact h1.subset (mem_insert _ _)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] {κ : Type*} {p : κ → (Fin 3 → ℝ) → N}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} (h : IsHalfTorusUnion p f) {σ : κ → ℤˣ}
  {u : κ → (Fin 3 → ℝ) → ℍ[ℝ]} (hu : ∀ k, IsSignedTurn (σ k) (u k))

include h hu

/-- **The signed fields** which are signed turns in the coordinates, up to sign. -/
theorem IsHalfTorusUnion.exists_isSignedField :
    ∃ θ : N → ℍ[ℝ], IsSignedField (𝓡 3) pairTwist univ θ ∧
      (∀ k x, θ (p k x) = u k x ∨ θ (p k x) = -u k x) ∧
      ∀ A, IsTurned p u A → signedTransform f θ 0 = A := by
  choose k' q hq using h.exists_eq
  have key : ∀ k x, u (k' (p k x)) (q (p k x)) = u k x ∨ u (k' (p k x)) (q (p k x)) = -u k x :=
    fun k x => by
      obtain ⟨h1, n, hn⟩ := (h.eq_iff _ _ _ _).1 (hq (p k x))
      rw [h1, show q (p k x) = fun i => x i + n i from funext hn]
      exact (hu k).add_int x n
  have hloc (k : κ) (x : Fin 3 → ℝ) : ∃ v : N → ℍ[ℝ], ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v (p k x) ∧
      (v ∘ p k =ᶠ[𝓝 x] u k) ∧ ∀ᶠ y in 𝓝 (p k x),
        u (k' y) (q y) = v y ∨ u (k' y) (q y) = -v y := by
    have h1 := h.isLocalDiffeomorph k x
    refine ⟨u k ∘ h1.localInverse, (hu k).contDiff.contMDiff.contMDiffAt.comp _
      h1.localInverse_contMDiffAt, h1.localInverse_eventuallyEq_left.fun_comp (u k), ?_⟩
    filter_upwards [h1.localInverse_eventuallyEq_right] with y hy
    simpa only [comp_apply, id, show p k (h1.localInverse y) = y from hy] using
      key k (h1.localInverse y)
  refine ⟨fun y => u (k' y) (q y), ⟨fun y => (hu _).norm_eq_one _, fun g y => ?_, fun y _ => ?_⟩,
    key, fun A hA => funext₂ fun i y => ?_⟩
  · obtain ⟨k, x, rfl⟩ := h.exists_eq y
    rw [h.smul_eq]
    have h1 := (hu k).add_halfShift_eq g x
    rcases key k x with h2 | h2 <;> rcases key k fun i => x i + halfShift g i with h3 | h3 <;>
      simp [h2, h3, h1]
  · obtain ⟨k, x, rfl⟩ := h.exists_eq y
    obtain ⟨v, hv, -, h1⟩ := hloc k x
    exact ⟨v, hv, h1⟩
  · obtain ⟨k, x, rfl⟩ := h.exists_eq y
    obtain ⟨v, hv, hvu, h1⟩ := hloc k x
    have h2 : v (p k x) = u k x := hvu.self_of_nhds
    have h3 : frameDeriv f i v (p k x) = fderiv ℝ (u k) x (Pi.single i 1) := by
      rw [← hvu.fderiv_eq, ← frameDeriv_stdFrame_apply]
      exact (frameDeriv_eq_of_mfderiv (e' := stdFrame)
        ((h.isLocalDiffeomorph k x).mdifferentiableAt (by simp)) (h.mfderiv_eq k x i)
          (hv.mdifferentiableAt (by simp))).symm
    rw [signedTransform_eq hv.continuousAt (h2 ▸ (hu k).ne_zero x) h1, hA, gaugeTransform, h2, h3]
    simp

/-- **Signed fields on the neck** with the same signs. -/
theorem IsHalfTorusUnion.hasNeckTurn {f' : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} {L : TwistedHalf f' A c}
    {w : L.toPiece → ℍ[ℝ]} {θ : N → ℍ[ℝ]} (hθ : ∀ k x, θ (p k x) = u k x ∨ θ (p k x) = -u k x)
    (hw : ∀ k, ∃ v, IsSignedTurn (σ k) v ∧ ∀ t x, 0 < t →
      w (L.neck (t, p k x)) = v x ∨ w (L.neck (t, p k x)) = -v x) : L.HasNeckTurn w θ := by
  choose v hv hwv using hw
  obtain ⟨g, hg, hgp⟩ := h.exists_mem_gaugeGroup (u := fun k x => (u k x)⁻¹ * v k x) fun k => by
    have h1 := (hu k).inv.mul (hv k)
    rwa [Int.units_mul_self] at h1
  refine ⟨g, hg, fun t y ht => ?_⟩
  obtain ⟨k, x, rfl⟩ := h.exists_eq y
  rw [hgp]
  have h1 := mul_inv_cancel_left₀ ((hu k).ne_zero x) (v k x)
  rcases hθ k x with h2 | h2 <;> rcases hwv k t x ht with h3 | h3 <;> simp [h2, h3, h1]

end FurtherProofs.PropertyP
