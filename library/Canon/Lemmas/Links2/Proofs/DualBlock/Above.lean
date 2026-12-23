/-
Chains of flags above a face and the official boundaries of dual blocks.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagBlocks
import Canon.Published2.DualBlock.Chain

/-!
# Chains of flags above a face

The proofs on torsion work with sequences of faces, and say when all sequences of a chain are flags
that ascend from a given face.  The order of the faces is any relation there.  If it is the strict
inclusion of faces of a simplicial complex, these chains are exactly those of the boundary of the
official dual block of the given face.

## Main results

* `isAbove_iff`: faces of a complex, all or only some, with any names.
* `isAbove_lt_iff`: all faces of a complex.
-/

open AbstractSimplicialComplex Published2.OrderComplex

namespace Published2.Links.DualBlock

variable {V : Type*} {K : AbstractSimplicialComplex V} {k : ℕ}

/-- **The chains above a face are those of the boundary of its dual block.**  Let the elements of
`σ` be names of faces of a complex, different ones for different faces, and let the relation `lt` be
the strict inclusion of these faces.  Then all sequences of a chain ascend from `s` exactly when
they are the flags of an official chain of the boundary of the block dual to this face. -/
theorem isAbove_iff {σ : Type*} {lt : σ → σ → Prop} {e : σ → K.faces} (he : Function.Injective e)
    (hlt : ∀ r s, lt r s ↔ e r < e s) (s : σ) (x : (Fin (k + 1) → σ) →₀ ℤ) :
    Canon.IsAbove lt s x ↔ ∃ y ∈ Published2.DualBlock.boundaryChains K ℤ (e s) k,
      Finsupp.mapDomain (fun t : (orderedComplex K.faces).OrderedSimplex k => t.1) y =
        x.mapDomain (e ∘ ·) := by
  have hinj : Function.Injective
      fun t : (orderedComplex K.faces).OrderedSimplex k => t.1 := Subtype.val_injective
  have hcomp : Function.Injective fun f : Fin (k + 1) → σ => e ∘ f := he.comp_left
  constructor
  · intro h
    have hflag : ∀ f, x f ≠ 0 → StrictMono (e ∘ f) ∧ ∀ i, e s < e (f i) := fun f hf => by
      obtain ⟨h0, h1⟩ := h f hf
      have hm : StrictMono (e ∘ f) := Fin.strictMono_iff_lt_succ.2 fun j => (hlt _ _).1 (h1 j)
      exact ⟨hm, fun i => ((hlt _ _).1 h0).trans_le (hm.monotone (Fin.zero_le i))⟩
    have hsupp : ∀ g, x.mapDomain (e ∘ ·) g ≠ 0 → ∃ f, x f ≠ 0 ∧ e ∘ f = g := fun g hg => by
      classical
      obtain ⟨f, hf, hfg⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support
        (Finsupp.mem_support_iff.2 hg))
      exact ⟨f, Finsupp.mem_support_iff.1 hf, hfg⟩
    refine ⟨Finsupp.comapDomain _ (x.mapDomain (e ∘ ·)) hinj.injOn, ?_,
      Finsupp.mapDomain_comapDomain _ hinj _ fun g hg => ?_⟩
    · refine (Finsupp.mem_supported _ _).2 fun t ht => ?_
      have h0 := Finsupp.mem_support_iff.1 ht
      obtain ⟨f, hf, hft⟩ := hsupp t.1 h0
      exact fun i => hft ▸ (hflag f hf).2 i
    · classical
      obtain ⟨f, hf, rfl⟩ := hsupp g (Finsupp.mem_support_iff.1 hg)
      have hm := (hflag f hf).1
      refine ⟨⟨e ∘ f, fun i j h => hm h, Finset.univ.image (e ∘ f), ?_, fun i => by simp⟩, rfl⟩
      refine ⟨Finset.univ_nonempty.image _, ?_⟩
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact hm.monotone.isChain_range
  · rintro ⟨y, hy, hyx⟩ f hf
    have h1 : Finsupp.mapDomain (fun t : (orderedComplex K.faces).OrderedSimplex k => t.1) y
        (e ∘ f) ≠ 0 := by
      rw [hyx, Finsupp.mapDomain_apply hcomp]
      exact hf
    classical
    obtain ⟨t, ht, htf⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support
      (Finsupp.mem_support_iff.2 h1))
    have hval : ∀ i, t.1 i = e (f i) := congrFun htf
    refine ⟨(hlt _ _).2 (hval 0 ▸ (Finsupp.mem_supported _ _).1 hy ht 0), fun j => (hlt _ _).2 ?_⟩
    rw [← hval, ← hval]
    exact t.2.1 _ _ j.castSucc_lt_succ

/-- The same for all faces of a complex, ordered by inclusion. -/
theorem isAbove_lt_iff (s : K.faces) (x : (Fin (k + 1) → K.faces) →₀ ℤ) :
    Canon.IsAbove (· < ·) s x ↔ ∃ y ∈ Published2.DualBlock.boundaryChains K ℤ s k,
      Finsupp.mapDomain (fun t : (orderedComplex K.faces).OrderedSimplex k => t.1) y = x := by
  refine (isAbove_iff (e := id) Function.injective_id (fun _ _ => Iff.rfl) s x).trans ?_
  have h : x.mapDomain (fun f : Fin (k + 1) → K.faces => id ∘ f) = x := Finsupp.mapDomain_id
  rw [h]
  rfl

end Published2.Links.DualBlock
