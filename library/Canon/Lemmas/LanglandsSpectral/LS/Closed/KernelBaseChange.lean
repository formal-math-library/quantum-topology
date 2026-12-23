import Mathlib.RingTheory.Kaehler.TensorProduct

/-!
# Differentials in a square zero extension after base change

Let `C` be an algebra over `A` with a retraction whose kernel squares to zero and is the module of
differentials of `A` over `k`, the differential of `a` being `q₁ a - a`.  If `B` is the base change
of `A` to `T` and `P` that of `C` to `B`, the kernel of the retraction of `P` onto `B` is the
module of differentials of `B` over `T`.

## Main results

* `LanglandsSpectral.exists_kernelHom_baseChange`.
-/

universe u

open TensorProduct KaehlerDifferential

namespace LanglandsSpectral

variable {k T A B C P : Type u} [CommRing k] [CommRing T] [CommRing A] [CommRing B] [CommRing C]
  [CommRing P] [Algebra k T] [Algebra k A] [Algebra k B] [Algebra T B] [Algebra A B]
  [IsScalarTower k T B] [IsScalarTower k A B] [Algebra.IsPushout k T A B] [Algebra A C]
  [Algebra A P] [Algebra B P] [Algebra C P] [IsScalarTower A B P] [IsScalarTower A C P]
  [Algebra.IsPushout A B C P]

/-- **The differentials of a base change are the kernel of the base change of a retraction whose
kernel is the differentials.** -/
theorem exists_kernelHom_baseChange (θ₁ : Ω[A⁄k] →ₗ[A] C) (hi : Function.Injective θ₁)
    (δ₁ : C →ₐ[A] A) (h0 : ∀ η, δ₁ (θ₁ η) = 0) (hs : ∀ x, δ₁ x = 0 → ∃ η, θ₁ η = x)
    (hsq : ∀ η η', θ₁ η * θ₁ η' = 0) (q₁ : A → C)
    (hD : ∀ a, θ₁ (D k A a) = q₁ a - algebraMap A C a) (δ : P →+* B)
    (hδB : ∀ b, δ (algebraMap B P b) = b)
    (hδC : ∀ c, δ (algebraMap C P c) = algebraMap A B (δ₁ c))
    (q : B →+* P) (hqA : ∀ a, q (algebraMap A B a) = algebraMap C P (q₁ a))
    (hqT : ∀ t, q (algebraMap T B t) = algebraMap B P (algebraMap T B t)) :
    ∃ θ : Ω[B⁄T] →+ P, Function.Injective θ ∧ (∀ ω, δ (θ ω) = 0) ∧
      (∀ x, δ x = 0 → ∃ ω, θ ω = x) ∧ (∀ ω ω', θ ω * θ ω' = 0) ∧
      (∀ b ω, θ (b • ω) = algebraMap B P b * θ ω) ∧
      ∀ b, θ (D T B b) = q b - algebraMap B P b := by
  let L : A × Ω[A⁄k] →ₗ[A] C := (Algebra.linearMap A C).coprod θ₁
  have hL : ∀ z, L z = algebraMap A C z.1 + θ₁ z.2 := fun z => rfl
  have hsplit : ∀ x, ∃ η, x = algebraMap A C (δ₁ x) + θ₁ η := fun x => by
    obtain ⟨η, hη⟩ := hs (x - algebraMap A C (δ₁ x)) (by simp)
    exact ⟨η, by rw [hη, add_sub_cancel]⟩
  have hLb : Function.Bijective L := by
    refine ⟨(injective_iff_map_eq_zero L).2 fun z hz => ?_, fun x => ?_⟩
    · rw [hL] at hz
      have h₁ : z.1 = 0 := by simpa [h0] using congrArg δ₁ hz
      rw [h₁, map_zero, zero_add] at hz
      exact Prod.ext h₁ ((injective_iff_map_eq_zero θ₁).1 hi _ hz)
    · obtain ⟨η, hη⟩ := hsplit x
      exact ⟨(δ₁ x, η), hη.symm⟩
  let r : C →ₗ[A] Ω[A⁄k] :=
    LinearMap.snd A A _ ∘ₗ (LinearEquiv.ofBijective L hLb).symm.toLinearMap
  have hr : r ∘ₗ θ₁ = LinearMap.id := LinearMap.ext fun η => by
    have h : (LinearEquiv.ofBijective L hLb).symm (θ₁ η) = (0, η) :=
      (LinearEquiv.symm_apply_eq _).2 (by simp [hL])
    simp [r, h]
  let e := Algebra.IsPushout.equiv A B C P
  let Ψ : Ω[B⁄T] →ₗ[B] P := e.toLinearEquiv.toLinearMap ∘ₗ θ₁.baseChange B ∘ₗ
    (tensorKaehlerEquiv k T A B).symm.toLinearMap
  have hinj : Function.Injective (θ₁.baseChange B) :=
    Function.LeftInverse.injective (g := r.baseChange B) fun x => by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hr, LinearMap.baseChange_id]
      rfl
  have htmul : ∀ b η, Ψ (tensorKaehlerEquiv k T A B (b ⊗ₜ η)) =
      algebraMap B P b * algebraMap C P (θ₁ η) := fun b η => by
    simp [Ψ, e, Algebra.IsPushout.equiv_tmul]
  have hzero : ∀ ω, δ (Ψ ω) = 0 := fun ω => by
    obtain ⟨y, rfl⟩ := (tensorKaehlerEquiv k T A B).surjective ω
    induction y with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul b η => rw [htmul, map_mul, hδC, h0, map_zero, mul_zero]
  refine ⟨Ψ.toAddMonoidHom, ?_, hzero, fun x hx => ?_, fun ω ω' => ?_,
    fun b ω => (Ψ.map_smul b ω).trans (Algebra.smul_def _ _), fun b => ?_⟩
  · exact (e.injective.comp hinj).comp (tensorKaehlerEquiv k T A B).symm.injective
  · have key : ∀ x, ∃ ω, x = algebraMap B P (δ x) + Ψ ω := fun x => by
      obtain ⟨y, rfl⟩ := e.surjective x
      induction y with
      | zero => exact ⟨0, by simp⟩
      | add x y hx hy =>
        obtain ⟨ω, hω⟩ := hx
        obtain ⟨ω', hω'⟩ := hy
        refine ⟨ω + ω', ?_⟩
        simp only [map_add]
        conv_lhs => rw [hω, hω']
        abel
      | tmul b c =>
        obtain ⟨η, hη⟩ := hsplit c
        refine ⟨tensorKaehlerEquiv k T A B (b ⊗ₜ η), ?_⟩
        rw [htmul, show e (b ⊗ₜ c) = algebraMap B P b * algebraMap C P c from
            Algebra.IsPushout.equiv_tmul ..,
          map_mul δ, hδB, hδC, map_mul,
          ← IsScalarTower.algebraMap_apply A B P, IsScalarTower.algebraMap_apply A C P, ← mul_add,
          ← map_add, ← hη]
    obtain ⟨ω, hω⟩ := key x
    rw [hx, map_zero, zero_add] at hω
    exact ⟨ω, hω.symm⟩
  · obtain ⟨y, rfl⟩ := (tensorKaehlerEquiv k T A B).surjective ω
    obtain ⟨y', rfl⟩ := (tensorKaehlerEquiv k T A B).surjective ω'
    change Ψ _ * Ψ _ = 0
    induction y with
    | zero => simp
    | add x y hx hy => simp [map_add, add_mul, hx, hy]
    | tmul b η =>
      induction y' with
      | zero => simp
      | add x y hx hy => simp [map_add, mul_add, hx, hy]
      | tmul b' η' => rw [htmul, htmul, mul_mul_mul_comm, ← map_mul (algebraMap C P), hsq, map_zero,
          mul_zero]
  · change Ψ _ = _
    induction b using (Algebra.IsPushout.out (R := k) (S := T) (R' := A) (S' := B)).inductionOn with
    | zero => simp
    | tmul a =>
      rw [AlgHom.toLinearMap_apply, IsScalarTower.toAlgHom_apply,
        ← one_smul B (D T B (algebraMap A B a)),
        ← tensorKaehlerEquiv_tmul_D k T A B 1 a, htmul, hD, map_sub, map_one, one_mul, hqA,
        ← IsScalarTower.algebraMap_apply A B P, IsScalarTower.algebraMap_apply A C P]
    | smul t b hb =>
      rw [Derivation.map_smul, ← algebraMap_smul B t, map_smul, hb, Algebra.smul_def,
        Algebra.smul_def, map_mul, map_mul, hqT, mul_sub]
    | add x y hx hy => simp only [map_add, hx, hy]; abel

end LanglandsSpectral
