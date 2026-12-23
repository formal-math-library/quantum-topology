import Canon.GroupTheory.LowerCentralQuotient
import Canon.Lemmas.GroupTheory.LowerCentralFreeLie

/-!
# The canonical isomorphism of the graded pieces of a free group with the free Lie ring

For a free group with a basis, the piece of degree `k + 1` of its lower central series is
isomorphic to the part of degree `k + 1` of the free Lie ring on the basis, iterated commutators
of basis elements going to iterated brackets. It sends a class to the Lie element with which
the Magnus expansion of an element of that class leads.

## Main results

* `FreeGroupBasis.exists_isLieClassEquiv`: the isomorphism exists.
-/

noncomputable section

open scoped commutatorElement

namespace FreeGroupBasis

variable {X G : Type*} [Group G] (b : FreeGroupBasis X G)

/-- The image of an element of a term of the lower central series under the identification of
the group with the free group on its basis, as an element of the same term. -/
def termRepr (k : ℕ) :
    (⊤ : Subgroup G).lowerCentralSeries k →* (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k :=
  MonoidHom.mk'
    (fun g => ⟨b.repr g.1,
      Subgroup.map_mem_lowerCentralSeries b.repr.toMonoidHom le_top g.2⟩)
    (fun g h => Subtype.ext (_root_.map_mul b.repr g.1 h.1))

/-- The leading Lie element of an element of a term of the lower central series of a free group
with a basis. -/
def termLie (k : ℕ) :
    (⊤ : Subgroup G).lowerCentralSeries k →*
      Multiplicative (FreeLieAlgebra.gradedPart ℤ X (k + 1)) :=
  (FreeGroup.leadingLie X k).comp (b.termRepr k)

/-- The leading Lie element is onto. -/
theorem termLie_surjective (k : ℕ) : Function.Surjective (b.termLie k) := by
  intro a
  obtain ⟨g, rfl⟩ := FreeGroup.leadingLie_surjective k a
  refine ⟨⟨b.repr.symm g.1,
    Subgroup.map_mem_lowerCentralSeries b.repr.symm.toMonoidHom le_top g.2⟩, ?_⟩
  exact congrArg (FreeGroup.leadingLie X k) (Subtype.ext (b.repr.apply_symm_apply g.1))

/-- The class of an element of the term `k` in the piece of degree `k + 1`. -/
def toPiece (k : ℕ) :
    (⊤ : Subgroup G).lowerCentralSeries k →* Group.lowerCentralPiece G k :=
  (QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (k + 1))).subgroupMap _

/-- An element of the term `k` has leading Lie element zero exactly when its class in the piece
is trivial. -/
theorem termLie_ker (k : ℕ) : (b.termLie k).ker = (toPiece (G := G) k).ker := by
  ext g
  rw [termLie, MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker,
    FreeGroup.leadingLie_ker, Subgroup.mem_subgroupOf, MonoidHom.mem_ker, ← Subtype.coe_inj]
  change b.repr g.1 ∈ _ ↔
    (QuotientGroup.mk g.1 : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) = 1
  rw [QuotientGroup.eq_one_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa using Subgroup.map_mem_lowerCentralSeries b.repr.symm.toMonoidHom
      (T := (⊤ : Subgroup G)) le_top h
  · exact Subgroup.map_mem_lowerCentralSeries b.repr.toMonoidHom le_top h

/-- An iterated commutator of basis elements lies in the term of its length, and leads with the
iterated bracket. -/
theorem leadsIn_commutatorMonomial (m : FreeMagma X) :
    b.commutatorMonomial m ∈ (⊤ : Subgroup G).lowerCentralSeries (m.length - 1) ∧
      FreeGroup.LeadsIn ℤ X m.length (b.repr (b.commutatorMonomial m))
        (FreeLieAlgebra.monomial ℤ X m) := by
  induction m with
  | ih1 x =>
    refine ⟨Subgroup.mem_top _, ?_⟩
    change FreeGroup.LeadsIn ℤ X 1 (b.repr (b x)) (FreeLieAlgebra.of ℤ x)
    rw [b.repr_apply_coe]
    exact FreeGroup.leadsIn_of x
  | ih2 m n hm hn =>
    have hl := FreeMagma.length_pos m
    have hl' := FreeMagma.length_pos n
    refine ⟨?_, ?_⟩
    · have h := Subgroup.top_commutator_lowerCentralSeries_le G _ _
        (Subgroup.commutator_mem_commutator hm.1 hn.1)
      rwa [show m.length - 1 + (n.length - 1) + 1 = (m * n).length - 1 by
        change _ = m.length + n.length - 1; omega] at h
    · have h := hm.2.commutator hn.2
      change FreeGroup.LeadsIn ℤ X (m.length + n.length)
        (b.repr ⁅b.commutatorMonomial m, b.commutatorMonomial n⁆) _
      rw [map_commutatorElement]
      exact h

/-- For every `k` there is a canonical isomorphism of the piece of degree `k + 1` with the part
of degree `k + 1` of the free Lie ring. -/
theorem exists_isLieClassEquiv (k : ℕ) :
    ∃ Φ : Additive (Group.lowerCentralPiece G k) ≃+ FreeLieAlgebra.gradedPart ℤ X (k + 1),
      b.IsLieClassEquiv k Φ ∧
        ∀ g, Φ (Additive.ofMul (toPiece k g)) = (b.termLie k g).toAdd := by
  have hs : Function.Surjective (toPiece (G := G) k) := MonoidHom.subgroupMap_surjective _ _
  let e : Group.lowerCentralPiece G k ≃* Multiplicative (FreeLieAlgebra.gradedPart ℤ X (k + 1)) :=
    (QuotientGroup.quotientKerEquivOfSurjective (toPiece (G := G) k) hs).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq (b.termLie_ker k).symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective _ (b.termLie_surjective k)))
  have he : ∀ g, e (toPiece k g) = b.termLie k g := fun g => by
    have h : (QuotientGroup.quotientKerEquivOfSurjective (toPiece (G := G) k) hs).symm
        (toPiece k g) = QuotientGroup.mk g :=
      (MulEquiv.symm_apply_eq _).mpr rfl
    simp only [e, MulEquiv.trans_apply, h]
    rfl
  refine ⟨MulEquiv.toAdditiveLeft e, fun m y hm hy => ?_, fun g => ?_⟩
  · obtain ⟨h1, h2⟩ := b.leadsIn_commutatorMonomial m
    rw [hm] at h1 h2
    have hy' : y = toPiece k ⟨b.commutatorMonomial m, h1⟩ := Subtype.ext hy
    change ((e y).toAdd : FreeLieAlgebra ℤ X) = _
    rw [hy', he]
    exact FreeGroup.leadingLie_eq (g := b.termRepr k ⟨b.commutatorMonomial m, h1⟩) h2
  · exact congrArg Multiplicative.toAdd (he g)

end FreeGroupBasis

end
