/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CharacterVariety.FreeGroupReduced
import Canon.Lemmas.FurtherNotions.SurfaceCharacters.Dyck
import Canon.Lemmas.FurtherNotions.SurfaceCharacters.Prime

/-!
# The skein algebras of surface groups are integral domains

The skein algebra over `ℂ` of a group is its universal `SL₂`-character ring, which lies in the
universal representation ring.  For the group of a quadratic word on at least four generators the
latter has no zero divisors (`FurtherNotions.SurfaceCharacters.isPrime_span_quadraticEquations`).  This
covers the closed orientable surfaces of genus at least two; the groups of the sphere and of the
torus are abelian, and free groups of finite rank are retracts of groups of closed surfaces.

## Main results

* `FurtherNotions.SurfaceCharacters.isDomain_groupSkeinAlgebra_quadraticWord`: quadratic words.
* `FurtherNotions.SurfaceCharacters.isDomain_groupSkeinAlgebra_surfaceRelator`: closed orientable
  surfaces.
* `FurtherNotions.SurfaceCharacters.isDomain_groupSkeinAlgebra_freeGroup`: free groups.
-/

open CharacterVariety
open Surface (surfaceRelator)

namespace FurtherNotions.SurfaceCharacters

/-- A retract of a group whose skein algebra is a domain has a skein algebra which is a domain. -/
theorem isDomain_of_retract {R : Type*} [CommRing R] {Γ Γ' : Type*} [Group Γ] [Group Γ']
    (i : Γ →* Γ') (r : Γ' →* Γ) (h : ∀ a, r (i a) = a)
    (hΓ' : IsDomain (GroupSkeinAlgebra R Γ')) : IsDomain (GroupSkeinAlgebra R Γ) :=
  (GroupSkeinAlgebra.map_injective_of_retract i r h).isDomain
    (GroupSkeinAlgebra.map (R := R) i).toRingHom

/-- Isomorphic groups have skein algebras which are domains at the same time. -/
theorem isDomain_of_mulEquiv {R : Type*} [CommRing R] {Γ Γ' : Type*} [Group Γ] [Group Γ']
    (e : Γ ≃* Γ') (hΓ' : IsDomain (GroupSkeinAlgebra R Γ')) : IsDomain (GroupSkeinAlgebra R Γ) :=
  isDomain_of_retract e.toMonoidHom e.symm.toMonoidHom (fun a => e.symm_apply_apply a) hΓ'

/-- The skein algebra over a field of characteristic zero of a presented group is a domain if the
equations of the presentation generate a prime ideal: the skein algebra is the universal character
ring, which lies in the universal representation ring, the quotient of the polynomial ring by that
ideal. -/
theorem isDomain_groupSkeinAlgebra_of_isPrime (k : Type*) [Field k] [CharZero k] {α : Type*}
    [DecidableEq α] (rels : Set (FreeGroup α))
    (h : (Ideal.span (presentedRelations k rels)).IsPrime) :
    IsDomain (GroupSkeinAlgebra k (PresentedGroup rels)) := by
  obtain ⟨e⟩ := RepRing.nonempty_algEquiv_quotient_presentedRelations k rels
  have hQ : IsDomain (MvPolynomial (α × Fin 2 × Fin 2) k ⧸
      Ideal.span (presentedRelations k rels)) := Ideal.Quotient.isDomain _
  have hR : IsDomain (RepRing k (PresentedGroup rels)) := e.injective.isDomain e.toRingHom
  have hC : IsDomain (CharRing k (PresentedGroup rels)) :=
    Subtype.val_injective.isDomain (CharRing k (PresentedGroup rels)).val.toRingHom
  exact (GroupSkeinAlgebra.equivCharRing k (PresentedGroup rels)).injective.isDomain
    (GroupSkeinAlgebra.equivCharRing k (PresentedGroup rels)).toRingHom

/-- **The skein algebra over `ℂ` of the group of a quadratic word on at least four generators is a
domain.** -/
theorem isDomain_groupSkeinAlgebra_quadraticWord {α : Type*} [Fintype α]
    {fs : List (QuadraticFactor α)} (hfs : IsQuadraticSystem fs) (h4 : 4 ≤ Fintype.card α) :
    IsDomain (GroupSkeinAlgebra ℂ (PresentedGroup {quadraticWord fs})) := by
  classical
  obtain ⟨gs, hgs, ⟨a, b, hab⟩, ⟨e⟩⟩ := exists_comm_of_isQuadraticSystem hfs (by omega)
  refine isDomain_of_mulEquiv e (isDomain_groupSkeinAlgebra_of_isPrime ℂ _ ?_)
  rw [span_presentedRelations_quadraticWord]
  exact isPrime_span_quadraticEquations hgs h4 hab

/-- The skein algebra of a commutative group with unique products, over a field in which `2` is
invertible, is a domain: it embeds in the group algebra. -/
theorem isDomain_of_uniqueProds (k : Type*) [Field k] [Invertible (2 : k)] (Γ : Type*)
    [CommGroup Γ] [UniqueProds Γ] : IsDomain (GroupSkeinAlgebra k Γ) := by
  have : IsDomain (MonoidAlgebra k Γ) := NoZeroDivisors.to_isDomain _
  exact GroupSkeinAlgebra.traceHom_diagRep_injective.isDomain
    (GroupSkeinAlgebra.traceHom (R := k) (GroupSkeinAlgebra.diagRep k Γ)).toRingHom

/-- The factors of the relator of the closed orientable surface of genus `g`. -/
def surfaceFactors (g : ℕ) : List (QuadraticFactor (Fin g ⊕ Fin g)) :=
  List.ofFn fun i => .comm (Sum.inl i) (Sum.inr i)

/-- Their product is the relator. -/
theorem quadraticWord_surfaceFactors (g : ℕ) :
    quadraticWord (surfaceFactors g) = surfaceRelator g := by
  rw [quadraticWord, surfaceFactors, List.map_ofFn, surfaceRelator]
  rfl

/-- They use every generator exactly once. -/
theorem isQuadraticSystem_surfaceFactors (g : ℕ) : IsQuadraticSystem (surfaceFactors g) := by
  constructor
  · rw [List.nodup_flatMap]
    constructor
    · intro f hf
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hf
      simp [QuadraticFactor.support]
    · rw [surfaceFactors, List.pairwise_ofFn]
      intro i j hij
      have := hij.ne
      simp [Function.onFun, QuadraticFactor.support, this.symm]
  · intro a
    refine List.mem_flatMap.2 ?_
    rcases a with i | i
    · exact ⟨_, (List.mem_ofFn' _ _).2 ⟨i, rfl⟩, by simp [QuadraticFactor.support]⟩
    · exact ⟨_, (List.mem_ofFn' _ _).2 ⟨i, rfl⟩, by simp [QuadraticFactor.support]⟩

/-- **The skein algebra over `ℂ` of the group of a closed orientable surface is a domain.** -/
theorem isDomain_groupSkeinAlgebra_surfaceRelator (g : ℕ) :
    IsDomain (GroupSkeinAlgebra ℂ (PresentedGroup {surfaceRelator g})) := by
  have : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  have h := isDomain_of_uniqueProds ℂ (Multiplicative (ℤ × ℤ))
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g
    · exact isDomain_of_retract (1 : PresentedGroup {surfaceRelator 0} →* Multiplicative (ℤ × ℤ))
        (1 : Multiplicative (ℤ × ℤ) →* PresentedGroup {surfaceRelator 0})
        (fun a => (eq_one_of_surfaceRelator_zero a).symm) h
    · exact isDomain_of_retract surfaceGroupOneToProd prodToSurfaceGroupOne
        prodToSurfaceGroupOne_surfaceGroupOneToProd h
  · rw [← quadraticWord_surfaceFactors]
    refine isDomain_groupSkeinAlgebra_quadraticWord (isQuadraticSystem_surfaceFactors g) ?_
    rw [Fintype.card_sum, Fintype.card_fin]
    omega

/-- **The skein algebra over `ℂ` of a free group of finite rank is a domain.** -/
theorem isDomain_groupSkeinAlgebra_freeGroup (β : Type*) [Finite β] :
    IsDomain (GroupSkeinAlgebra ℂ (FreeGroup β)) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin β
  exact isDomain_of_mulEquiv (FreeGroup.freeGroupCongr e)
    (isDomain_of_retract (freeGroupToSurfaceGroup n) (surfaceGroupToFreeGroup n)
      (surfaceGroupToFreeGroup_freeGroupToSurfaceGroup n)
      (isDomain_groupSkeinAlgebra_surfaceRelator n))

end FurtherNotions.SurfaceCharacters
