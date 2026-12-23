/-
The permutations of a framed cover.
-/
import Canon.Lemmas.Covering.FibreMonodromy
import Canon.Lemmas.GromovWitten.Hurwitz.Cover.CriticalEnds
import Canon.Lemmas.GromovWitten.Hurwitz.Cover.Cycles

/-!
# The factorisation of a framed cover

The loops round the critical values of a framed cover permute its labels by transpositions, which
generate a transitive group and whose product rotates the labels of each pole.

## Main definitions

* `GromovWitten.FramedCover.monodromyHom`: the permutations of the labels.

## Main results

* `GromovWitten.FramedCover.prod_factorisation`.
-/

open Set Function Metric Topology Filter
open StableMappingClass.Moduli
open scoped Real

noncomputable section

namespace GromovWitten

variable {r n : ℕ} {b : Fin r → ℂ} {w : Fin n → ℕ}

namespace FramedCover

variable (C : FramedCover b w) (B : Anchor b w)

/-- The permutations of the labels along the loops. -/
def monodromyHom : FundamentalGroup ↥(range b)ᶜ B.base →* Equiv.Perm (Σ i, Fin (w i)) :=
  (C.label B).symm.permCongrHom.toMonoidHom.comp (C.isCoveringMap_proj.monodromyPerm B.base)

/-- The permutations, on the surface. -/
theorem label_monodromyHom (γ : FundamentalGroup ↥(range b)ᶜ B.base) (s : Σ i, Fin (w i)) :
    C.label B (C.monodromyHom B γ s) = C.isCoveringMap_proj.monodromy γ (C.label B s) := by
  simp [monodromyHom, Equiv.permCongrHom]

/-- The permutations along the chosen loops, in their order. -/
def factorisation (k : Fin r) : Equiv.Perm (Σ i, Fin (w i)) :=
  C.monodromyHom B (B.loop (B.order k))

/-- The loop round a critical value exchanges two labels. -/
theorem isSwap_monodromyHom (hb : Injective b) (j : Fin r) :
    (C.monodromyHom B (B.loop j)).IsSwap := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1
    ((finite_range b).subset (t := range b \ {b j}) sdiff_subset).isClosed.isOpen_compl (b j)
    fun h => h.2 rfl
  have hρb : ∀ l, b l ∈ ball (b j) ρ → l = j := fun l hl =>
    hb (by_contra fun h => hball hl ⟨⟨l, rfl⟩, h⟩)
  obtain ⟨m, k, A, P, hk⟩ := C.exists_isPowerEnds hb j hρ hρb
  rw [← Equiv.Perm.card_support_eq_two, ← hk]
  exact P.card_support_loop C.isCoveringMap_proj hρ hρb (C.label B)
    fun s => (C.label_monodromyHom B _ s).symm

/-- The product rotates the labels of each pole. -/
theorem prod_factorisation : (List.ofFn (C.factorisation B)).prod = rotation w := by
  obtain ⟨c, hc⟩ := B.exists_path
  have h : List.ofFn (C.factorisation B) =
      (List.ofFn fun k => B.loop (B.order k)).map (C.monodromyHom B) := by
    rw [List.map_ofFn]
    rfl
  rw [h, ← map_list_prod, B.prod_loop c hc]
  refine Equiv.ext fun s => (C.label B).injective ?_
  rw [label_monodromyHom, ← C.monodromy_label B hc]

/-- The permutations of the loops generate all others. -/
theorem monodromyHom_mem_closure (γ : FundamentalGroup ↥(range b)ᶜ B.base) :
    C.monodromyHom B γ ∈ Subgroup.closure (range (C.factorisation B)) := by
  have h : range (C.factorisation B) = C.monodromyHom B '' range B.loop := by
    rw [← range_comp]
    exact B.order.surjective.range_comp (C.monodromyHom B ∘ B.loop)
  rw [h, ← MonoidHom.map_closure,
    FreeGroup.lift_surjective_iff_closure_range_eq_top.1 B.bijective_lift.surjective]
  exact ⟨γ, trivial, rfl⟩

/-- **The factorisation of a framed cover.** -/
theorem factorisation_mem (hb : Injective b) : C.factorisation B ∈ factorisations w r := by
  refine ⟨fun k => C.isSwap_monodromyHom B hb _, C.prod_factorisation B, ⟨fun s t => ?_⟩⟩
  obtain ⟨γ, hγ⟩ := C.isCoveringMap_proj.exists_monodromy_apply_eq (C.label B s) (C.label B t)
  rw [← label_monodromyHom, (C.label B).injective.eq_iff] at hγ
  exact ⟨⟨_, C.monodromyHom_mem_closure B γ⟩, hγ⟩

end FramedCover

end GromovWitten
