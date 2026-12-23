import Canon.Lemmas.CharacterVariety.GroupSkein
import Canon.Other.Proofs.Skein.GroupSkeinAlgebra
import Canon.Published2.GroupSkein

/-!
# The skein algebra of a group

The proofs present the skein algebra of a group as a quotient of the polynomial ring on the elements
of the group.  The official algebra is a quotient of the tensor algebra of the free module on the
group, whose relations also say that the generators commute.

## Main results

* `Published2.Links.GroupSkein.mem_relationIdeal_iff`: an element of the tensor algebra lies in the
  official ideal of relations exactly when its image in the polynomial ring lies in the ideal of the
  proofs' relations.
* `Published2.Links.GroupSkein.algEquiv`, `algEquiv_of`: the isomorphism between the two algebras,
  which carries the class of a group element to its class.
-/

open CharacterVariety TensorAlgebra

namespace Published2.Links.GroupSkein

variable (R : Type*) {G : Type*} [CommRing R] [Group G]

/-- **Skein algebra of a group.**  The official skein algebra is isomorphic to that of the
proofs. -/
noncomputable def algEquiv : GroupSkeinAlgebra R G ≃ₐ[R] Canon.GroupSkeinAlgebra R G :=
  GroupSkeinAlgebra.equivPolyQuotient R G

/-- The isomorphism carries the class of a group element to its class. -/
theorem algEquiv_of (g : G) :
    algEquiv R (GroupSkeinAlgebra.of R g) = Canon.GroupSkeinAlgebra.gen R g :=
  GroupSkeinAlgebra.equivPolyQuotient_of R G g

variable {R}

/-- The official ideal of relations is the kernel of the map onto the official skein algebra. -/
theorem mem_relationIdeal_iff_mkAlgHom {x : TensorAlgebra R (G →₀ R)} :
    x ∈ GroupSkein.relationIdeal R G ↔ GroupSkeinAlgebra.mkAlgHom R G x = 0 := by
  refine ⟨fun hx => (TwoSidedIdeal.mem_ker _).1 (TwoSidedIdeal.span_le.2 ?_ hx), fun hx => ?_⟩
  · rintro _ (rfl | ⟨g, h, rfl⟩ | ⟨g, h, rfl⟩) <;>
      refine (TwoSidedIdeal.mem_ker (GroupSkeinAlgebra.mkAlgHom R G)).2 ?_ <;>
      simp only [map_sub, map_mul, map_add, map_ofNat, sub_sub, sub_eq_zero]
    exacts [GroupSkeinAlgebra.of_one, mul_comm _ _, GroupSkeinAlgebra.of_mul_of (R := R) g h]
  · let q := (GroupSkein.relationIdeal R G).ringCon.mkₐ (α := R)
    have hq : ∀ {a b}, a - b ∈ GroupSkein.relationIdeal R G → q a = q b := fun h =>
      (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2 h)
    let ψ := GroupSkeinAlgebra.lift (R := R) (fun g : G => q (ι R (Finsupp.single g 1)))
      ((hq (TwoSidedIdeal.subset_span (.inl rfl))).trans (map_ofNat q 2))
      (fun g h => by
        simpa using hq (TwoSidedIdeal.subset_span (.inr (.inl ⟨g, h, rfl⟩))))
      (fun g h => by
        rw [← map_mul, ← map_add]
        refine hq ?_
        rw [← sub_sub]
        exact TwoSidedIdeal.subset_span (.inr (.inr ⟨g, h, rfl⟩)))
    have hψ : ψ.comp (GroupSkeinAlgebra.mkAlgHom R G) = q :=
      TensorAlgebra.hom_ext (Finsupp.lhom_ext' fun g => LinearMap.ext_ring
        (GroupSkeinAlgebra.lift_of _ _ _ _ g))
    have h0 : q x = q 0 := by rw [← hψ, AlgHom.comp_apply, hx, map_zero, map_zero]
    simpa using (TwoSidedIdeal.rel_iff _ _ _).1 ((RingCon.eq _).1 h0)

/-- **Relations.**  An element of the tensor algebra lies in the official ideal of relations exactly
when its image in the polynomial ring on the elements of the group lies in the ideal that the
proofs' relations generate. -/
theorem mem_relationIdeal_iff {x : TensorAlgebra R (G →₀ R)} :
    x ∈ GroupSkein.relationIdeal R G ↔
      TensorAlgebra.lift R (Finsupp.linearCombination R MvPolynomial.X) x ∈
        Ideal.span (Canon.groupSkeinRelations R G) := by
  have h : (algEquiv R).toAlgHom.comp (GroupSkeinAlgebra.mkAlgHom R G) =
      (Ideal.Quotient.mkₐ R (Ideal.span (Canon.groupSkeinRelations R G))).comp
        (TensorAlgebra.lift R (Finsupp.linearCombination R MvPolynomial.X)) :=
    TensorAlgebra.hom_ext (Finsupp.lhom_ext' fun g => LinearMap.ext_ring
      ((algEquiv_of R g).trans (congrArg (Ideal.Quotient.mk _) (by simp))))
  rw [mem_relationIdeal_iff_mkAlgHom, ← Ideal.Quotient.eq_zero_iff_mem,
    ← EmbeddingLike.map_eq_zero_iff (f := algEquiv R)]
  exact Eq.congr_left (DFunLike.congr_fun h x)

end Published2.Links.GroupSkein
