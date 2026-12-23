/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.SplitFaces
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# The algebra spanned by three commuting maps with face maps

Three maps with commuting images and three face maps, each scalar on one image and fixed on the
others: an element on which all three face maps are scalar is a scalar plus a combination of
products of three elements without scalar part.

## Main results

* `KTheory.sub_algebraMap_mem_of_mem_faceKernel`: the common scalar values.
-/

namespace KTheory

variable {G W A B C : Type*} [Group G] [Ring W] [Algebra ℂ W] [Ring A] [Algebra ℂ A] [Ring B]
  [Algebra ℂ B] [Ring C] [Algebra ℂ C] {σ : G →* (W →ₐ[ℂ] W)} {ε : W →ₐ[ℂ] ℂ}

/-- The products of three commuting images span the algebra that they generate. -/
theorem mem_span_of_mem_sup_range (u : A →ₐ[ℂ] W) (v : B →ₐ[ℂ] W) (w : C →ₐ[ℂ] W)
    (huv : ∀ a b, Commute (u a) (v b)) (huw : ∀ a c, Commute (u a) (w c))
    (hvw : ∀ b c, Commute (v b) (w c)) {x : W} (hx : x ∈ u.range ⊔ v.range ⊔ w.range) :
    x ∈ Submodule.span ℂ {y | ∃ a b c, y = u a * v b * w c} := by
  set M := Submodule.span ℂ {y | ∃ a b c, y = u a * v b * w c}
  let N : Subalgebra ℂ W :=
    { carrier := {z | ∀ m ∈ M, z * m ∈ M}
      mul_mem' := fun ha hb m hm => by rw [mul_assoc]; exact ha _ (hb m hm)
      add_mem' := fun ha hb m hm => by rw [add_mul]; exact M.add_mem (ha m hm) (hb m hm)
      algebraMap_mem' := fun r m hm => by rw [← Algebra.smul_def]; exact M.smul_mem r hm }
  have mk : ∀ z : W, (∀ a b c, z * (u a * v b * w c) ∈ M) → z ∈ N := fun z hz m hm => by
    induction hm using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, b, c, rfl⟩ := hy
      exact hz a b c
    | zero => rw [mul_zero]; exact M.zero_mem
    | add y y' _ _ h h' => rw [mul_add]; exact M.add_mem h h'
    | smul r y _ h => rw [mul_smul_comm]; exact M.smul_mem r h
  have hle : u.range ⊔ v.range ⊔ w.range ≤ N := by
    refine sup_le (sup_le ?_ ?_) ?_
    · rintro _ ⟨a', rfl⟩
      refine mk _ fun a b c => Submodule.subset_span ⟨a' * a, b, c, ?_⟩
      simp only [RingHom.coe_coe, map_mul, mul_assoc, AlgHom.toRingHom_eq_coe]
    · rintro _ ⟨b', rfl⟩
      refine mk _ fun a b c => Submodule.subset_span ⟨a, b' * b, c, ?_⟩
      change v b' * (u a * v b * w c) = _
      rw [map_mul, ← mul_assoc, ← mul_assoc, ← (huv a b').eq, mul_assoc (u a)]
    · rintro _ ⟨c', rfl⟩
      refine mk _ fun a b c => Submodule.subset_span ⟨a, b, c' * c, ?_⟩
      change w c' * (u a * v b * w c) = _
      rw [map_mul, ← mul_assoc, ((huw a c').mul_left (hvw b c')).eq.symm, mul_assoc]
  have h1 : (1 : W) ∈ M := Submodule.subset_span ⟨1, 1, 1, by simp⟩
  simpa using hle hx 1 h1

/-- **The common scalar values of three face maps** on the algebra that three commuting maps
generate: scalars plus what the products without scalar part span. -/
theorem sub_algebraMap_mem_of_mem_faceKernel (u : A →ₐ[ℂ] W) (v : B →ₐ[ℂ] W) (w : C →ₐ[ℂ] W)
    (ηA : A →ₐ[ℂ] ℂ) (ηB : B →ₐ[ℂ] ℂ) (ηC : C →ₐ[ℂ] ℂ)
    (huv : ∀ a b, Commute (u a) (v b)) (huw : ∀ a c, Commute (u a) (w c))
    (hvw : ∀ b c, Commute (v b) (w c)) {e₁ e₂ e₃ : W →ₐ[ℂ] W} (h₁ : IsFaceMap σ ε e₁)
    (h₂ : IsFaceMap σ ε e₂) (h₃ : IsFaceMap σ ε e₃)
    (h₁u : ∀ a, e₁ (u a) = algebraMap ℂ W (ηA a)) (h₁v : ∀ b, e₁ (v b) = v b)
    (h₁w : ∀ c, e₁ (w c) = w c) (h₂v : ∀ b, e₂ (v b) = algebraMap ℂ W (ηB b))
    (h₂w : ∀ c, e₂ (w c) = w c) (h₃w : ∀ c, e₃ (w c) = algebraMap ℂ W (ηC c))
    (h₂u : ∀ a, e₂ (u a) = u a) (h₃u : ∀ a, e₃ (u a) = u a) (h₃v : ∀ b, e₃ (v b) = v b)
    (T : Submodule ℂ W) (hT : ∀ a b c, (u a - algebraMap ℂ W (ηA a)) *
      (v b - algebraMap ℂ W (ηB b)) * (w c - algebraMap ℂ W (ηC c)) ∈ T)
    {x : W} (hx : x ∈ (u.range ⊔ v.range ⊔ w.range) ⊓ faceKernel [e₁, e₂, e₃]) :
    x - algebraMap ℂ W (ε x) ∈ T := by
  obtain ⟨hxR, hxK⟩ := hx
  let d : (W →ₐ[ℂ] W) → W →ₗ[ℂ] W := fun e => LinearMap.id - e.toLinearMap
  let Δ : W →ₗ[ℂ] W := d e₁ ∘ₗ d e₂ ∘ₗ d e₃
  have hd : ∀ (e : W →ₐ[ℂ] W) (y : W), d e y = y - e y := fun _ _ => rfl
  have hΔ : ∀ y, Δ y = d e₁ (d e₂ (d e₃ y)) := fun _ => rfl
  have hmem : Δ x ∈ T := by
    refine (Submodule.span_le (p := T.comap Δ)).2 ?_
      (mem_span_of_mem_sup_range u v w huv huw hvw hxR)
    rintro _ ⟨a, b, c, rfl⟩
    have e : Δ (u a * v b * w c) = (u a - algebraMap ℂ W (ηA a)) *
        (v b - algebraMap ℂ W (ηB b)) * (w c - algebraMap ℂ W (ηC c)) := by
      simp only [hΔ, hd, map_mul, map_sub, AlgHom.commutes, h₁u, h₁v, h₁w, h₂u, h₂v, h₂w, h₃u,
        h₃v, h₃w]
      noncomm_ring
    rw [SetLike.mem_coe, Submodule.mem_comap, e]
    exact hT a b c
  have hs : ∀ e ∈ [e₁, e₂, e₃], IsFaceMap σ ε e → e x = algebraMap ℂ W (ε x) := fun e he hf =>
    hf.eq_algebraMap_aug (mem_faceKernel.1 hxK e he)
  have hfix : Δ x = x - algebraMap ℂ W (ε x) := by
    simp only [hΔ, hd, map_sub, AlgHom.commutes, hs e₁ (by simp) h₁, hs e₂ (by simp) h₂,
      hs e₃ (by simp) h₃]
    abel
  rwa [hfix] at hmem

end KTheory
