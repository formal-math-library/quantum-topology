/-
The product of the factors of the walls, sorted by positive roots.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Wall.Coprime

/-!
# Denominators

The product of the factors of the walls over finitely many linear forms is, up to a unit, the
product over the positive roots of the reversed vectors, each to the number of the given forms that
are proportional to the root.

## Main results

* `FurtherTheory.GinzburgKazhdan.associated_prod_wallFactor`: the product over the positive roots.
-/

noncomputable section

namespace FurtherTheory.GinzburgKazhdan

variable {K Q H W ι κ : Type*} [Field K] [CharZero K] [AddCommGroup Q] [Module K Q] [CommRing H]
  [Algebra K H] [Group W] [Finite W] {ρ : Representation K W Q} {s : ι → W}
  {root : ι → Module.Dual K Q} {c : ι → Q} {pos : Finset ι}

open scoped Classical in
/-- The factor of the wall of one linear form. -/
theorem associated_wallFactor (hs : IsReflectionFamily ρ s root c) (j : Q →ₗ[K] H)
    (hpos : ∀ a ∈ pos, ∀ b ∈ pos, root b ∈ K ∙ root a → a = b)
    (hroot : ∀ i, ∃ a ∈ pos, root i ∈ K ∙ root a) {δ : Module.Dual K Q} (hδ : δ ≠ 0) :
    Associated (∏ a ∈ pos with δ ∈ K ∙ root a, j (c a)) (wallFactor root c j δ) := by
  unfold wallFactor
  split
  next hi =>
    obtain ⟨a, ha, hai⟩ := hroot hi.choose
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hai
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 hi.choose_spec
    have hδa : δ = (u * t) • root a := by rw [mul_smul, ht, hu]
    have hut : u * t ≠ 0 := fun h0 ↦ hδ (by rw [hδa, h0, zero_smul])
    have hset : ({b ∈ pos | δ ∈ K ∙ root b} : Finset ι) = {a} := by
      refine Finset.eq_singleton_iff_unique_mem.2
        ⟨Finset.mem_filter.2 ⟨ha, Submodule.mem_span_singleton.2 ⟨u * t, hδa.symm⟩⟩, fun b hb ↦ ?_⟩
      obtain ⟨hb, hδb⟩ := Finset.mem_filter.1 hb
      obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.1 hδb
      refine hpos b hb a ha (Submodule.mem_span_singleton.2 ⟨(u * t)⁻¹ * v, ?_⟩)
      rw [mul_smul, hv, hδa, inv_smul_smul₀ hut]
    rw [hset, Finset.prod_singleton, hs.smul_eq_of_root_eq_smul ht.symm, map_smul, Algebra.smul_def]
    exact associated_unit_mul_left _ _ ((isUnit_iff_ne_zero.2 (right_ne_zero_of_mul hut)).map
      (algebraMap K H))
  next hi =>
    rw [Finset.filter_eq_empty_iff.2 fun a _ ha ↦ hi ⟨a, ha⟩, Finset.prod_empty]

open scoped Classical in
/-- **The product of the factors of the walls is a product over the positive roots.** -/
theorem associated_prod_wallFactor (hs : IsReflectionFamily ρ s root c) (j : Q →ₗ[K] H)
    (hpos : ∀ a ∈ pos, ∀ b ∈ pos, root b ∈ K ∙ root a → a = b)
    (hroot : ∀ i, ∃ a ∈ pos, root i ∈ K ∙ root a) {F : Finset κ} {δ : κ → Module.Dual K Q}
    (hδ : ∀ x ∈ F, δ x ≠ 0) :
    Associated (∏ a ∈ pos, j (c a) ^ (F.filter fun x ↦ δ x ∈ K ∙ root a).card)
      (∏ x ∈ F, wallFactor root c j (δ x)) := by
  have h : ∏ a ∈ pos, j (c a) ^ (F.filter fun x ↦ δ x ∈ K ∙ root a).card =
      ∏ x ∈ F, ∏ a ∈ pos with δ x ∈ K ∙ root a, j (c a) := by
    simp_rw [Finset.prod_filter]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [← Finset.prod_filter, Finset.prod_const]
  rw [h]
  exact Associated.prod _ _ _ fun x hx ↦ associated_wallFactor hs j hpos hroot (hδ x hx)

end FurtherTheory.GinzburgKazhdan
