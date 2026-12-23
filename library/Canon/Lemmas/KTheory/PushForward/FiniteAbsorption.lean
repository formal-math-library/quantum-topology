/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The regular representation of a finite group absorbs every other one

The functions on a finite group with values in a large Hilbert space absorb the tensor product with
a given representation.

## Main definitions

* `KTheory.translation`: the translations of functions on a finite group.

## Main results

* `KTheory.exists_tensor_translation`: they absorb a representation.
-/

open Set

noncomputable section

namespace KTheory

variable {G : Type*} [Group G] [Fintype G]

/-- The translations of the functions on a finite group with values in a Hilbert space. -/
def translation (G K : Type*) [Group G] [Fintype G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] : G →* unitary (PiLp 2 (fun _ : G => K) →L[ℂ] PiLp 2 fun _ : G => K) :=
  (Unitary.linearIsometryEquiv (𝕜 := ℂ) (H := PiLp 2 fun _ : G => K)).symm.toMonoidHom.comp
    { toFun := fun g => LinearIsometryEquiv.piLpCongrLeft 2 ℂ K (Equiv.mulLeft g)
      map_one' := LinearIsometryEquiv.ext fun f => PiLp.ext fun k => by
        change f ((1 : G)⁻¹ * k) = f k
        rw [inv_one, one_mul]
      map_mul' := fun g h => LinearIsometryEquiv.ext fun f => PiLp.ext fun k => by
        change f ((g * h)⁻¹ * k) = f (h⁻¹ * (g⁻¹ * k))
        rw [mul_inv_rev, mul_assoc] }

/-- The value of a translated function. -/
theorem translation_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (g : G) (f : PiLp 2 fun _ : G => K) (k : G) :
    (translation G K g : (PiLp 2 fun _ : G => K) →L[ℂ] PiLp 2 fun _ : G => K) f k = f (g⁻¹ * k) :=
  rfl

/-- An element other than one does not act by a scalar. -/
theorem translation_ne_smul_one {g : G} (hg : g ≠ 1) (z : ℂ) :
    (translation G ℂ g : (PiLp 2 fun _ : G => ℂ) →L[ℂ] PiLp 2 fun _ : G => ℂ) ≠
      z • (1 : (PiLp 2 fun _ : G => ℂ) →L[ℂ] PiLp 2 fun _ : G => ℂ) := fun h => by
  classical
  have h := congrArg (fun A => A (WithLp.toLp 2 (Pi.single 1 1)) g) h
  rw [translation_apply, inv_mul_cancel] at h
  simp [hg] at h

/-- **The functions on a finite group absorb a representation** on a Hilbert space that the space of
their values absorbs. -/
theorem exists_tensor_translation {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : G →* unitary (H →L[ℂ] H)) {T : H →ₗ[ℂ] K →ₗ[ℂ] K}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (range fun q : H × K => T q.1 q.2)).topologicalClosure = ⊤) :
    ∃ S : H →ₗ[ℂ] (PiLp 2 fun _ : G => K) →ₗ[ℂ] PiLp 2 fun _ : G => K,
      (∀ v v' w w', inner ℂ (S v w) (S v' w') = inner ℂ v v' * inner ℂ w w') ∧
      (Submodule.span ℂ
        (range fun q : H × PiLp 2 fun _ : G => K => S q.1 q.2)).topologicalClosure = ⊤ ∧
      ∀ g v w, S ((π g : H →L[ℂ] H) v) ((translation G K g : _ →L[ℂ] _) w) =
        (translation G K g : _ →L[ℂ] _) (S v w) := by
  classical
  let S : H →ₗ[ℂ] (PiLp 2 fun _ : G => K) →ₗ[ℂ] PiLp 2 fun _ : G => K := LinearMap.mk₂ ℂ
    (fun v f => WithLp.toLp 2 fun g => T ((π g⁻¹ : H →L[ℂ] H) v) (f g))
    (fun v v' f => PiLp.ext fun g => by simp) (fun c v f => PiLp.ext fun g => by simp)
    (fun v f f' => PiLp.ext fun g => by simp) fun c v f => PiLp.ext fun g => by simp
  have hS : ∀ v f g, S v f g = T ((π g⁻¹ : H →L[ℂ] H) v) (f g) := fun _ _ _ => rfl
  refine ⟨S, fun v v' f f' => ?_, ?_, fun g v f => PiLp.ext fun k => ?_⟩
  · rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hS, hS, hT, Unitary.inner_map_map]
  · let ι : G → K →L[ℂ] PiLp 2 fun _ : G => K := fun g =>
      (PiLp.continuousLinearEquiv 2 ℂ fun _ : G => K).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.single ℂ (fun _ : G => K) g)
    let M := (Submodule.span ℂ
      (range fun q : H × PiLp 2 fun _ : G => K => S q.1 q.2)).topologicalClosure
    have hι : ∀ g x k, ι g x k = Pi.single (M := fun _ : G => K) g x k := fun _ _ _ => rfl
    have hM : ∀ g x, ι g x ∈ M := fun g x => by
      have hle : Submodule.span ℂ (range fun q : H × K => T q.1 q.2) ≤
          M.comap (ι g).toLinearMap := Submodule.span_le.2 (by
        rintro _ ⟨⟨v, w⟩, rfl⟩
        refine Submodule.le_topologicalClosure _ (Submodule.subset_span
          ⟨((π g : H →L[ℂ] H) v, ι g w), PiLp.ext fun k => ?_⟩)
        change T ((π k⁻¹ : H →L[ℂ] H) ((π g : H →L[ℂ] H) v)) (ι g w k) = ι g (T v w) k
        rw [hι, hι]
        by_cases h : k = g
        · subst h
          rw [Pi.single_eq_same, Pi.single_eq_same, ← mul_apply_eq_comp, ← Submonoid.coe_mul,
            ← map_mul, inv_mul_cancel, map_one, OneMemClass.coe_one, one_apply_eq_self]
        · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero])
      exact Submodule.topologicalClosure_minimal _ hle
        ((Submodule.isClosed_topologicalClosure _).preimage (ι g).continuous)
          (hd ▸ Submodule.mem_top)
    refine top_unique fun f _ => ?_
    have hf : f = ∑ g, ι g (f g) := PiLp.ext fun k => by
      simp [hι]
    exact hf ▸ M.sum_mem fun g _ => hM g _
  · rw [translation_apply, hS, hS, translation_apply, ← mul_apply_eq_comp, ← Submonoid.coe_mul,
      ← map_mul, mul_inv_rev, inv_inv]

end KTheory
