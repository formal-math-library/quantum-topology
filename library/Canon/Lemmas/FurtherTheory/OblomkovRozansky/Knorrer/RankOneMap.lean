import Canon.Lemmas.FurtherTheory.OblomkovRozansky.FunctionMap
import Canon.MatrixFactorization.Equivariant.Sections

/-!
# A map of factorizations for `GL₁` that is not homotopic to zero

For `GL₁` the reduced potential is zero, and so is the differential of the trivial factorization.
Homotopic maps between trivial factorizations are therefore equal, and multiplication by `X` is not
homotopic to zero.

## Main results

* `FurtherTheory.not_homotopic_rankOneEntry`: multiplication by `X` is not homotopic to zero.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open EquivariantFactorization (homotopic)

namespace FurtherTheory

/-- Where the differentials vanish, homotopic maps agree. -/
theorem field_empty_eq_of_homotopic {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} {X Y : MixedFactorization S F} {f g : X ⟶ Y}
    (h : homotopic f g) {z : S.Point} (hX : X.diff ∅ z = 0) (hY : Y.diff ∅ z = 0)
    (v : X.carrier) : f.field ∅ z v = g.field ∅ z v := by
  obtain ⟨k, -, e⟩ := h
  have h := congrFun (congrFun (e _ (single_mem_cochains ∅ (const_mem_regularMaps v))) ∅) z
  rw [Pi.add_apply, Pi.add_apply, act_apply_empty, total_apply_empty, act_apply_empty,
    act_apply_empty, total_apply_empty, Forms.single_apply_self, hX, hY, LinearMap.zero_apply,
    LinearMap.zero_apply, map_zero, add_zero] at h
  exact sub_eq_zero.1 h

/-- The trivial factorization for `GL₁`. -/
def rankOneTrivial : MixedFactorization (reducedSpace 1) fun r => -reducedPotential 1 r :=
  EquivariantFactorization.ofStrict (reducedSpace 1) _ (W := ℂ) 1 (fun _ => const_mem_regularMaps _)
    LinearMap.id (fun _ => rfl) (fun _ _ => rfl) (fun _ => 0) (fun _ => Submodule.zero_mem _)
    (fun _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) fun r w => by
      have hY : r.Y = 0 := Matrix.ext fun i j => r.strictlyUpper i j (Subsingleton.elim j i).le
      simp [reducedPotential, hY]

/-- Multiplication by `X`, from the twist. -/
def rankOneEntry : rankOneTrivial.twist (squareCharacter 1 2) ⟶ rankOneTrivial :=
  eigenvalueHom 0 rankOneTrivial

/-- The zero map, from the twist. -/
def rankOneZero : rankOneTrivial.twist (squareCharacter 1 2) ⟶ rankOneTrivial :=
  rankOneTrivial.functionHom _ (f := fun _ => 0) (zero_mem _) fun _ _ => mul_zero _

/-- Where `X` vanishes, the two maps agree. -/
theorem rankOneEntry_field {r : (reducedSpace 1).Point} (h : r.X 0 0 = 0) (T : Finset (Root 1 2)) :
    rankOneEntry.field T r = rankOneZero.field T r := by
  show Forms.single (∅ : Finset (Root 1 2))
      (fun z : (reducedSpace 1).Point => z.X 0 0 • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) T r =
    Forms.single ∅ (fun _ => (0 : ℂ) • LinearMap.id) T r
  rcases eq_or_ne T ∅ with rfl | hT
  · rw [Forms.single_apply_self, Forms.single_apply_self, h]
  · rw [Forms.single_apply_ne hT, Forms.single_apply_ne hT]

/-- Multiplication by `X` is not homotopic to zero. -/
theorem not_homotopic_rankOneEntry : ¬homotopic rankOneEntry rankOneZero := fun h => by
  let z : (reducedSpace 1).Point := .mk 1 1 0 Matrix.blockTriangular_one fun _ _ _ => rfl
  have h₀ {f : (reducedSpace 1).Point → ℂ →ₗ[ℂ] ℂ} :
      Forms.single (∅ : Finset (Root 1 2)) f ∅ z = f z :=
    congrFun (Forms.single_apply_self ∅ f) z
  have h₁ := field_empty_eq_of_homotopic h (z := z) h₀ h₀ (1 : ℂ)
  have h₂ : (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 • (1 : ℂ) = (0 : ℂ) • 1 :=
    (LinearMap.congr_fun h₀ _).symm.trans (h₁.trans (LinearMap.congr_fun h₀ _))
  simp at h₂

end FurtherTheory

end
