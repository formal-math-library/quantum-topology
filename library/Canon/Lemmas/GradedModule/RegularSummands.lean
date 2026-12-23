import Canon.Lemmas.GradedModule.Basic
import Canon.Lemmas.GradedModule.Examples
import Canon.Lemmas.KTheory.GradedSum
import Canon.Lemmas.KTheory.IdemK0

/-!
# The regular module and the modules of idempotents with sum one

Let `A` be a `ℤ`-graded ring and `e 1, …, e n` idempotents of degree `0` with sum `1`. The maps
`r ↦ r (e a)` from the regular module to the modules `A (e a)`, followed by the inclusions
`A (e a) → A`, add up to the identity of the regular module
(`GradedModuleCatB.exists_retract_regular_gradedModule`). Hence an additive functor takes the
regular module to a retract of the direct sum of the images of the modules `A (e a)`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

universe u w

open CategoryTheory IdemModule

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- For idempotents `e a` of degree `0` with sum `1` in a graded ring `A`, the maps
`r ↦ r (e a)` from the regular module to the modules `A (e a)`, cut out by the matrices of size
one with entry `e a`, followed by the inclusions `A (e a) → A`, add up to the identity. -/
theorem exists_retract_regular_gradedModule {n : ℕ} (e : Fin n → A)
    (hd : ∀ a, IsHomog 𝒜 (fun _ : Unit => (0 : ℤ)) (fun _ : Unit => (0 : ℤ))
      (Matrix.of fun _ _ : Unit => e a))
    (hidem : ∀ a, e a * e a = e a) (hsum : ∑ a, e a = 1) :
    ∃ (p : ∀ a, regular 𝒜 ⟶ gradedModule 𝒜 (fun _ : Unit => 0)
          (Matrix.of fun _ _ : Unit => e a) (hd a))
      (i : ∀ a, gradedModule 𝒜 (fun _ : Unit => 0)
          (Matrix.of fun _ _ : Unit => e a) (hd a) ⟶ regular 𝒜),
      ∑ a, p a ≫ i a = 𝟙 (regular 𝒜) := by
  have he : ∀ a, e a ∈ 𝒜 0 := fun a => by simpa using hd a () ()
  let f : ∀ a, A →ₗ[A] IdemModule.carrier (Matrix.of fun _ _ : Unit => e a) := fun a =>
    { toFun := fun r => ⟨fun _ => r * e a, by
        rw [mem_carrier]
        funext _
        simp [Matrix.vecMul, dotProduct, mul_assoc, hidem a]⟩
      map_add' := fun r r' => Subtype.ext (funext fun _ => add_mul r r' (e a))
      map_smul' := fun r r' => Subtype.ext (funext fun _ => mul_assoc r r' (e a)) }
  let g : ∀ a, IdemModule.carrier (Matrix.of fun _ _ : Unit => e a) →ₗ[A] A := fun a =>
    { toFun := fun v => v.1 ()
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let p : ∀ a, regular 𝒜 ⟶ gradedModule 𝒜 (fun _ : Unit => 0)
      (Matrix.of fun _ _ : Unit => e a) (hd a) := fun a =>
    ⟨f a, fun m r hr _ => by
      have hr' : (show A from r) ∈ 𝒜 m := mem_regular_deg.1 hr
      have h := SetLike.mul_mem_graded hr' (he a)
      change (show A from r) * e a ∈ 𝒜 (m - 0)
      rwa [sub_zero, ← add_zero m]⟩
  let i : ∀ a, gradedModule 𝒜 (fun _ : Unit => 0)
      (Matrix.of fun _ _ : Unit => e a) (hd a) ⟶ regular 𝒜 := fun a =>
    ⟨g a, fun m v hv => by
      have h : (show IdemModule.carrier (Matrix.of fun _ _ : Unit => e a) from v).1 () ∈
          𝒜 (m - 0) := hv ()
      rw [sub_zero] at h
      exact h⟩
  refine ⟨p, i, hom_ext_apply fun r => ?_⟩
  rw [sum_val_apply]
  change ∑ a, (show A from r) * e a = r
  rw [← Finset.mul_sum, hsum, mul_one]

end GradedModuleCatB
