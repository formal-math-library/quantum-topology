/-
The order of the further unknowns and equations of linear equations on a punctured surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.Signs
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra

/-!
# The order of unknowns and equations

The further unknowns and equations of a linear equation on a punctured surface are given by two
families of functions, one after the other. The families may be exchanged if this is an even
permutation of the unknowns and equations.

## Main result

* `FarFloer.Taubes.AreSurfaceSigns.append_comm`
-/

universe u

open EmbeddedContact Function
open FloerAnalysis.Orientation (sign_finRotate_pow val_finRotate_pow)
open FurtherProofs.InstantonKnot (BorderFunction borderedBy borderedBy_apply isInvertible_id sign
  sign_comp_id_prodMap)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

section Reorder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {m n m' n' : ℕ} {T : E →L[ℝ] F} {ψ : Fin m → F} {w : Fin n → E →L[ℝ] ℝ}
  {ψ' : Fin m' → F} {w' : Fin n' → E →L[ℝ] ℝ}

private theorem norm_comp_perm (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) : ‖v ∘ σ‖ = ‖v‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm v (σ i))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
  simpa using norm_le_pi_norm (v ∘ σ) (σ.symm i)

/-- Unknowns and equations in another order. -/
private theorem borderedBy_reorder (hm : m' = m) (hn : n' = n) (σ : Equiv.Perm (Fin m))
    (π : Equiv.Perm (Fin n)) (hψ : ∀ i, ψ' i = ψ (σ (Fin.cast hm i)))
    (hw : ∀ i, w' i = w (π (Fin.cast hn i))) (hS : (borderedBy T ψ w 0).IsInvertible) :
    (borderedBy T ψ' w' 0).IsInvertible ∧ sign (borderedBy T ψ w 0) (borderedBy T ψ' w' 0) =
      Equiv.Perm.sign σ * Equiv.Perm.sign π ∧ ∀ κ : ℝ, (∀ x, κ * ‖x‖ ≤ ‖borderedBy T ψ w 0 x‖) →
        ∀ x, κ * ‖x‖ ≤ ‖borderedBy T ψ' w' 0 x‖ := by
  subst hm hn
  set S := borderedBy T ψ w 0
  set S' := borderedBy T ψ' w' 0
  let P {k : ℕ} (σ : Equiv.Perm (Fin k)) : (Fin k → ℝ) →L[ℝ] Fin k → ℝ :=
    (Matrix.toLin' (σ.permMatrix ℝ)).toContinuousLinearMap
  have h1 {k : ℕ} (σ : Equiv.Perm (Fin k)) (v : Fin k → ℝ) : P σ v = v ∘ σ :=
    PEquiv.toMatrix_toPEquiv_mulVec σ v
  have h2 (x) : S' x = ((S (x.1, x.2 ∘ σ.symm)).1, (S (x.1, x.2 ∘ σ.symm)).2 ∘ π) := by
    refine Prod.ext (congrArg (T x.1 + ·) ?_) (funext fun i => ?_)
    · exact Eq.trans (by simp [Fintype.linearCombination_apply, hψ])
        (Equiv.sum_comp σ fun i => x.2 (σ.symm i) • ψ i)
    · simp [S, S', borderedBy_apply, hw]
  have h3 {k : ℕ} (σ : Equiv.Perm (Fin k)) : (P σ).IsInvertible ∧
      (SignType.sign (LinearMap.det (P σ).toLinearMap) : ℤ) = Equiv.Perm.sign σ := by
    refine ⟨⟨.equivOfInverse (P σ) (P σ.symm) (fun v => ?_) fun v => ?_, rfl⟩, ?_⟩
    · rw [h1, h1, comp_assoc, Equiv.self_comp_symm, comp_id]
    · rw [h1, h1, comp_assoc, Equiv.symm_comp_self, comp_id]
    · refine (congrArg (fun x : ℝ => (SignType.sign x : ℤ)) ((LinearMap.det_toLin' _).trans
        (Matrix.det_permutation σ))).trans ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have h4 : S' = (ContinuousLinearMap.id ℝ F).prodMap (P π) ∘L S ∘L
      (ContinuousLinearMap.id ℝ E).prodMap (P σ.symm) := ContinuousLinearMap.ext fun x => by
    refine (h2 x).trans ?_
    rw [← h1, ← h1]
    rfl
  refine ⟨?_, ?_, fun κ hκ x => ?_⟩
  · rw [h4]
    exact ((isInvertible_id F).prodMap (h3 π).1).comp
      (hS.comp ((isInvertible_id E).prodMap (h3 σ.symm).1))
  · rw [h4, sign_comp_id_prodMap hS (h3 σ.symm).1 (h3 π).1, (h3 σ.symm).2, (h3 π).2,
      Equiv.Perm.sign_symm]
  · rw [h2]
    refine Eq.trans_le ?_ ((hκ (x.1, x.2 ∘ σ.symm)).trans_eq ?_)
    · rw [Prod.norm_def, Prod.norm_def]
      exact congrArg (fun r => κ * max ‖x.1‖ r) (norm_comp_perm _ _).symm
    · rw [Prod.norm_def, Prod.norm_def]
      exact congrArg (max _) (norm_comp_perm _ _).symm

/-- Two families of functions in the other order. -/
private theorem append_eq {D : Type*} (f : Fin m → D) (g : Fin n → D) (i : Fin (n + m)) :
    Fin.append g f i = Fin.append f g ((finRotate (m + n) ^ m) (Fin.cast (add_comm n m) i)) := by
  refine i.addCases (fun i => ?_) fun i => ?_
  · rw [Fin.append_left, ← Fin.append_right f g]
    refine congrArg _ (Fin.ext ?_)
    rw [val_finRotate_pow]
    exact (add_comm m i).trans (Nat.mod_eq_of_lt (by simp [add_comm m])).symm
  · rw [Fin.append_right, ← Fin.append_left f g]
    refine congrArg _ (Fin.ext ?_)
    rw [val_finRotate_pow]
    change (i : ℕ) = (n + i + m) % (m + n)
    rw [add_comm n, add_assoc, add_comm n, Nat.add_mod_right,
      Nat.mod_eq_of_lt (i.2.trans_le (Nat.le_add_right m n))]

end Reorder

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {Y : v.Domain → ℂ}
  {hY : IsSurfaceField v σ l Y}
  {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {d : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} {R : Type*} [LinearOrder R] {r : v.Domain → R}
  {ν : SurfaceSystem v → ℤ}

/-- **The order of two families of unknowns and equations** does not matter if the permutation is
even. -/
theorem AreSurfaceSigns.append_comm (h : AreSurfaceSigns σ₀ d hY r ν)
    {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {b c : ValueBorder v.Domain}
    {κ : ℝ} (hS : SurfaceSystem.IsRegular ⟨B, A, b.append c⟩ hY κ)
    (hbc : Even (b.m * c.m + b.n * c.n)) :
    SurfaceSystem.IsRegular ⟨B, A, c.append b⟩ hY κ ∧
      ν ⟨B, A, c.append b⟩ = ν ⟨B, A, b.append c⟩ := by
  obtain ⟨h1, h2, h3⟩ := borderedBy_reorder (add_comm c.m b.m) (add_comm c.n b.n)
    (finRotate (b.m + c.m) ^ b.m) (finRotate (b.n + c.n) ^ b.n)
    (fun i => congrArg (squareVector hY) (append_eq b.unknown c.unknown i))
    (fun i => congrArg (squareForm hY) (append_eq b.equation c.equation i)) hS.isInvertible
  have h4 : SurfaceSystem.IsRegular ⟨B, A, c.append b⟩ hY κ := ⟨hS.isBoundedTerm, hS.norm_le,
    hS.isSymmetricLoop, hS.isNondegeneratePotential, hS.hasEndLoops, by
      have h4 : Even (b.m + c.m) := hS.even
      rwa [add_comm] at h4, h1, hS.pos, h3 κ hS.le_norm⟩
  refine ⟨h4, ?_⟩
  have h5 := (h.mul_eq_sign hS h4 (fun _ _ => rfl) fun _ _ _ => rfl).trans h2
  have h6 (m n : ℕ) : (Equiv.Perm.sign (finRotate (m + n) ^ m) : ℤ) = (-1) ^ (m * n) := by
    rw [mul_comm, add_comm]
    exact sign_finRotate_pow n m
  rw [h6, h6, ← pow_add, hbc.neg_one_pow] at h5
  obtain ⟨h7, h8⟩ | ⟨h7, h8⟩ := Int.mul_eq_one_iff_eq_one_or_neg_one.1 h5
  · rw [h7, h8]
  · rw [h7, h8]

end FarFloer.Taubes
