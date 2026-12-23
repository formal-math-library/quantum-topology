/-
The Euler–Poincaré principle for a complex with a bigraded basis over a Noetherian domain.
-/
import Canon.Lemmas.Homology.EulerPoincare
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Complexes with a bigraded basis over a domain

`EulerPoincare` treats functions on graded generators over a field.  Here the coefficients form a
Noetherian domain, such as `ℤ`, and the chains any module with a finite bigraded basis: the rank
of a piece is the number of basis vectors in it, and the alternating sum of the ranks of the
homology is the signed count of all basis vectors.
-/

namespace KhovanovOdd

open Module EulerPoincare

universe u v

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {X : Type*}

/-- A submodule of the elements whose coordinates live on the basis vectors satisfying `p` is
the span of these basis vectors. -/
theorem eq_span_of_mem_iff_repr (b : Basis X R M) (S : Submodule R M) (p : X → Prop)
    (hS : ∀ f : M, f ∈ S ↔ ∀ x, b.repr f x ≠ 0 → p x) :
    S = Submodule.span R (b '' {x | p x}) := by
  ext f
  rw [hS, b.mem_span_image]
  exact ⟨fun h x hx => h x (Finsupp.mem_support_iff.1 hx),
    fun h x hx => h (Finsupp.mem_support_iff.2 hx)⟩

/-- The rank of the span of some vectors of a basis is their number. -/
theorem finrank_of_mem_iff_repr [Nontrivial R] [Finite X] (b : Basis X R M) (S : Submodule R M)
    (p : X → Prop) (hS : ∀ f : M, f ∈ S ↔ ∀ x, b.repr f x ≠ 0 → p x) :
    finrank R S = Nat.card {x // p x} := by
  classical
  have := Fintype.ofFinite X
  rw [eq_span_of_mem_iff_repr b S p hS, Set.image_eq_range]
  have h : LinearIndependent R fun x : {x // p x} => b x :=
    b.linearIndependent.comp Subtype.val Subtype.val_injective
  exact (finrank_span_eq_card h).trans Nat.card_eq_fintype_card.symm

variable [IsDomain R] [IsNoetherianRing R]

/-- **Euler–Poincaré for a complex with a bigraded basis, over a Noetherian domain.**  Let
`d` square to zero on a module with a finite basis bigraded by `deg`, let `P i j` be the span of
the basis vectors of bidegree `(i, j)`, and let `d` map `P i j` into `P (i + 1) j`.  With the
homology renumbered by shifts `a` and `b`, the alternating sum of the ranks of the homology
groups, weighted by `c`, is the signed weighted count of the basis vectors. -/
theorem finsum_negOnePow_finrank_subquotient_of_basis {A : Type*} [AddCommGroup A] [Fintype X]
    (b : Basis X R M) (d : M →ₗ[R] M) (deg : X → ℤ × ℤ) (P : ℤ → ℤ → Submodule R M)
    (hmem : ∀ i j, ∀ f : M, f ∈ P i j ↔ ∀ x, b.repr f x ≠ 0 → deg x = (i, j))
    (hdd : ∀ i j, ∀ f ∈ P i j, d (d f) = 0) (hP : ∀ i j, ∀ f ∈ P i j, d f ∈ P (i + 1) j)
    (a e : ℤ) (c : ℤ → A) :
    ∑ᶠ p : ℤ × ℤ, ((p.1.negOnePow : ℤ) *
        (finrank R (cycles d (P (p.1 + a) (p.2 + e)) ⧸
          boundaries d (P (p.1 + a) (p.2 + e)) (P (p.1 + a - 1) (p.2 + e))) : ℤ)) • c p.2 =
      ∑ x : X, (((deg x).1 - a).negOnePow : ℤ) • c ((deg x).2 - e) := by
  classical
  let deg' : X → ℤ × ℤ := fun x => ((deg x).1 - a, (deg x).2 - e)
  let Q : ℤ → ℤ → Submodule R M := fun i j => P (i + a) (j + e)
  have hQ : ∀ i j, ∀ f : M, f ∈ Q i j ↔ ∀ x, b.repr f x ≠ 0 → deg' x = (i, j) := by
    intro i j f
    rw [hmem]
    refine forall₂_congr fun x _ => ?_
    simp only [deg', Prod.ext_iff]
    omega
  have hfin' : Module.Finite R M := Module.Finite.of_basis b
  have hfd : ∀ i j, Module.Finite R (Q i j) := fun i j => inferInstance
  have hrank : ∀ p : ℤ × ℤ, finrank R (Q p.1 p.2) = Nat.card {x // deg' x = p} := fun p =>
    finrank_of_mem_iff_repr b (Q p.1 p.2) (fun x => deg' x = p) (hQ p.1 p.2)
  have hfin : (Function.support fun p : ℤ × ℤ => finrank R (Q p.1 p.2)).Finite := by
    refine (Finset.univ.image deg').finite_toSet.subset fun p hp => ?_
    simp only [Function.mem_support, ne_eq, hrank] at hp
    by_contra hne
    apply hp
    have hempty : IsEmpty {x // deg' x = p} :=
      ⟨fun x => hne (by simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_range]; exact ⟨x.1, x.2⟩)⟩
    simp
  have hQP : ∀ i j, ∀ f ∈ Q i j, d f ∈ Q (i + 1) j := by
    intro i j f hf
    have h := hP (i + a) (j + e) f hf
    rwa [show i + a + 1 = i + 1 + a by ring] at h
  have key := finsum_negOnePow_finrank_subquotient d Q (fun i j f hf => hdd _ _ f hf) hQP hfin c
  refine (finsum_congr fun p => ?_).trans (key.trans ?_)
  · have h : P (p.1 + a - 1) (p.2 + e) = Q (p.1 - 1) p.2 := by
      show _ = P _ _
      rw [show p.1 - 1 + a = p.1 + a - 1 by ring]
    exact congrArg (fun S : Submodule R M => ((p.1.negOnePow : ℤ) *
      (finrank R (cycles d (Q p.1 p.2) ⧸ boundaries d (Q p.1 p.2) S) : ℤ)) • c p.2) h
  · rw [← finsum_card_fiber_smul deg' fun p : ℤ × ℤ => (p.1.negOnePow : ℤ) • c p.2]
    refine finsum_congr fun p => ?_
    rw [hrank, mul_smul, Nat.cast_smul_eq_nsmul, smul_comm]

end KhovanovOdd
