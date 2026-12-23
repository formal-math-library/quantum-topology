/-
The Haagerup fusion rules in the Grothendieck ring and for objects.
-/
import Canon.Lemmas.Grothendieck.SimpleFamily
import Canon.Lemmas.TensorCat.HaagerupMorita
import Canon.Published2.Haagerup.FusionCategory

/-!
# The Haagerup fusion rules

The proofs state the fusion rules of the even part of the Haagerup subfactor as equations in the
Grothendieck ring; the official notion states them by isomorphisms of objects.  For fusion
categories over an algebraically closed field the two agree.

## Main statement

* `Published2.Links.TensorCat.hasHaagerupFusionRules_iff`.
-/

open CategoryTheory MonoidalCategory Limits TensorCat TensorCat.GrothendieckRing

namespace Published2.Links.TensorCat

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] [HasBinaryBiproducts C]

include k in
/-- **The Haagerup fusion rules agree**: a fusion category over an algebraically closed field has
the Haagerup fusion rules in its Grothendieck ring exactly when two of its objects satisfy the
official fusion rules. -/
theorem hasHaagerupFusionRules_iff :
    HasHaagerupFusionRules C ↔ ∃ S Y : C, Published2.Haagerup.HasFusionRules S Y := by
  have hiso : ∀ {A B : C}, (mk A : GrothendieckRing C) = mk B ↔ Nonempty (A ≅ B) := fun {A B} =>
    ⟨nonempty_iso_of_mk_eq_of_isFusion k, fun ⟨e⟩ => mk_eq_of_iso e⟩
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have hsum : ∀ A B : C, (mk (A ⊞ B) : GrothendieckRing C) = mk A + mk B :=
    fun A B => AdditiveOnShortExact.map_biprod mk (fun _ hS => mk_shortExact hS) A B
  have hmk : ∀ S Y : C, (Published2.Haagerup.simples S Y).map (mk : C → GrothendieckRing C) =
      List.ofFn ![1, mk S, mk S ^ 2, mk Y, mk S * mk Y, mk S ^ 2 * mk Y] := fun S Y => by
    simp [Published2.Haagerup.simples, mk_tensor, mk_unit, pow_two]
  constructor
  · intro h
    obtain ⟨b, α, ρ, e, hb, hr, -, h3, hra, hrr, he⟩ := h.exists_basis k
    have hmem : ∀ A ∈ Published2.Haagerup.simples α ρ, ∃ j, b (e j) = mk A := fun A hA => by
      have := List.mem_map_of_mem (f := (mk : C → GrothendieckRing C)) hA
      rw [hmk, List.mem_ofFn] at this
      obtain ⟨j, hj⟩ := this
      exact ⟨j, (he j).trans hj⟩
    refine ⟨α, ρ, fun A hA => ?_, ?_, fun A hA => ?_, ?_, ?_, ?_⟩
    · obtain ⟨j, hj⟩ := hmem A hA
      obtain ⟨i⟩ := hiso.1 (hj.symm.trans (hb (e j)))
      exact Simple.of_iso i
    · have : ((Published2.Haagerup.simples α ρ).map (mk : C → GrothendieckRing C)).Nodup := by
        rw [hmk]
        refine List.nodup_ofFn.2 fun i j hij => e.injective (b.injective ?_)
        rw [he, he]
        exact hij
      refine (List.pairwise_map.1 this).imp fun hne => ⟨fun i => hne (mk_eq_of_iso i)⟩
    · have hA' : (mk A : GrothendieckRing C) ∈ Set.range b := hr ▸ ⟨A, hA, rfl⟩
      obtain ⟨c, hc⟩ := hA'
      obtain ⟨j, rfl⟩ := e.surjective c
      have : mk A ∈ (Published2.Haagerup.simples α ρ).map (mk : C → GrothendieckRing C) := by
        rw [hmk, List.mem_ofFn]
        exact ⟨j, (he j).symm.trans hc⟩
      obtain ⟨B, hB, hAB⟩ := List.mem_map.1 this
      exact ⟨B, hB, hiso.1 hAB.symm⟩
    · rw [← hiso, mk_tensor, mk_tensor, mk_unit, ← h3, pow_three]
    · rw [← hiso, mk_tensor, mk_tensor, mk_tensor]
      calc mk α * mk ρ = mk α ^ 3 * (mk α * mk ρ) := by rw [h3, one_mul]
        _ = mk α ^ 2 * (mk α ^ 2 * mk ρ) := by noncomm_ring
        _ = mk ρ * (mk α * mk α) := by rw [← hra, ← mul_assoc, ← hra, mul_assoc]
    · rw [← hiso, mk_tensor, ← pow_two, hrr, hsum, hsum, hsum, mk_unit, mk_tensor, mk_tensor,
        mk_tensor]
      noncomm_ring
  · rintro ⟨S, Y, h1, h2, h3, h4, h5, h6⟩
    simp only [Published2.Haagerup.simples, List.mem_cons, List.pairwise_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq] at h1 h2 h3
    rw [← hiso] at h4 h5 h6
    rw [hsum, hsum, hsum] at h6
    simp only [mk_tensor, mk_unit] at h4 h5 h6
    refine ⟨S, Y, h1.2.1, h1.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pow_three, h4]
    · rw [← mk_unit (C := C), ne_comm, Ne, hiso, not_nonempty_iff]
      exact h2.1.1
    · calc mk Y * mk S = mk Y * (mk S * (mk S * (mk S * mk S))) := by rw [h4, mul_one]
        _ = mk Y * (mk S * mk S) * (mk S * mk S) := by noncomm_ring
        _ = mk S ^ 2 * mk Y := by rw [← h5, mul_assoc, ← h5, pow_two, mul_assoc]
    · rw [pow_two, h6]
      noncomm_ring
    · rw [← mk_tensor, ne_comm, Ne, hiso, not_nonempty_iff]
      exact h2.2.2.2.1.1
    · intro X hX
      obtain ⟨B, hB, e⟩ := h3 X hX
      rw [hiso.2 e]
      rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mk_tensor, mk_unit, pow_two]

end Published2.Links.TensorCat
