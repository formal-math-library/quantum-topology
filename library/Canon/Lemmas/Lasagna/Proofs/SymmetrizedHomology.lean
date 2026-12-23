/-
The symmetrised homology of a cable as invariants and as coinvariants.
-/
import Canon.Lemmas.RepresentationTheory.InvariantsCoinvariants
import Canon.Lemmas.StatementNotions.Lasagna.Proofs.StrandAction

/-!
# Symmetrised homology of cables

The permutations of the parallels of a cable act on its `gl₂` Khovanov–Rozansky homology.  The
homology symmetrised with respect to a group of permutations is the space of invariants of this
group, and it is isomorphic to the coinvariants.

## Main results

* `Lasagna.exists_symmetrizedKhR_equiv_coinvariants`: both isomorphisms.
-/

open scoped Manifold
open Metric Representation StatementNotions

noncomputable section

namespace Lasagna

variable {k : Type} [Field k] [CharZero k] {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- **The symmetrised homology of a cable is the space of invariants of the permutations, and is
isomorphic to their coinvariants.**  Let the permutations of the parallels act on the homology of
the cables as the braid groups do: a braid that keeps the directions by its cobordism, the exchange
of the last two parallels of opposite directions by `id - ⌣ ∘ ⌢`.  Then for every group of
permutations the classes in `symmetrizedKhR` are those that it fixes, and each coinvariant is the
image of exactly one of them. -/
theorem exists_symmetrizedKhR_equiv_coinvariants
    (K : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A}) (T : Knot.Tube L) :
    ∃ ρ : ∀ c : (Fin m → ℕ) × (Fin m → ℕ), (∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) →*
        ∀ d : ℤ × ℤ, Module.End k (K.1.space (cable T c) d),
      (∀ c (b : CableBraid c) (E : Diagram (fun _ : Unit => cable T c) (cable T c)) f,
        E.IsBraid T b → ActsBy K.1 E f →
          ρ c (fun i => (b.perm i).1.sumCongr (b.perm i).2) = f) ∧
      (∀ c i (E : Diagram (fun _ : Unit => cable T (addPair c i)) (cable T (addPair c i))) f,
        IsCapCup T i E → ActsBy K.1 E f → ρ (addPair c i) (lastExchange c i) = 1 - f) ∧
      ∀ c (G : Subgroup (∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i)))) (p : ℤ × ℤ)
        (τ : Representation k G (K.1.space (cable T c) p)), (∀ σ, τ σ = ρ c σ.1 p) →
          ∃ (e : symmetrizedKhR K T c G p ≃ₗ[k] τ.invariants)
            (e' : symmetrizedKhR K T c G p ≃ₗ[k] τ.Coinvariants),
            ∀ v, (e v).1 = v.1 ∧ e' v = Coinvariants.mk τ v.1 := by
  obtain ⟨ρ, hb, he⟩ := exists_strandAction K T
  refine ⟨ρ, hb, he, fun c G p τ hτ => ?_⟩
  have h : symmetrizedKhR.InTheory K.1 T c G p = τ.invariants := by
    ext v
    simp only [mem_invariants, hτ, Subtype.forall]
    refine forall₂_congr fun σ _ => ⟨fun h => h _ ((isStrandPermutation_iff hb he).2 rfl), ?_⟩
    rintro h f hf
    rw [← (isStrandPermutation_iff hb he).1 hf, h]
  let e := LinearEquiv.ofEq _ _ h
  exact ⟨e, e ≪≫ₗ .ofBijective (Coinvariants.mk τ ∘ₗ τ.invariants.subtype)
    τ.bijective_mk_invariants, fun _ => ⟨rfl, rfl⟩⟩

end Lasagna
