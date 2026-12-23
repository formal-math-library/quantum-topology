import Canon.Lemmas.Links3.CharacterVariety.AbelianBrumfielHilden
import Canon.Lemmas.Links3.Proofs.CharacterVariety.GroupSkein
import Canon.Lemmas.Links3.Proofs.CharacterVariety.RepresentationRing
import Canon.Other.Proofs.Lemmas.CharacterVariety.AbelianReduced
import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupEquiv
import Canon.Published3.CharacterVariety.SkeinTraceAlgebra
import Canon.Published3.CharacterVariety.UniversalProperty

/-!
# The universal property of the representation algebra

Some proofs use a second version `Canon.CharacterVariety.representationRing G` of the universal
`SL₂` representation ring `CharacterVariety.RepRing ℂ G`, and a second version
`Canon.GroupSkeinAlgebra ℂ G` of the skein algebra of a group. Under the isomorphisms that match the
universal matrices, and the classes of the elements of the group, their maps are the official ones.

## Main results

* `representationEquiv_comp_repRingEquiv`: the universal property of the representation algebra.
* `representationRingCongr_repRingEquiv`: the isomorphism for isomorphic groups.
* `toGroupAlgebra_agreement`: the map from the skein algebra of an abelian group to its group
  algebra, which for such a group is the algebra of Brumfiel and Hilden.
-/

open Matrix CharacterVariety
open scoped MatrixGroups

namespace Published3.Links.UniversalProperty

section RepresentationRing

variable {G H : Type*} [Group G] [Group H]

/-- **Universal property.** A homomorphism out of the representation algebra of the proofs and the
corresponding homomorphism out of the official one belong to the same representation of the
group, over every commutative `ℂ`-algebra. -/
theorem representationEquiv_comp_repRingEquiv {R : Type*} [CommRing R] [Algebra ℂ R]
    (f : Canon.CharacterVariety.representationRing G →ₐ[ℂ] R) :
    CharacterVariety.representationEquiv ℂ G R (f.comp (repRingEquiv G).toAlgHom) =
      Canon.CharacterVariety.representationEquiv f := by
  ext g i j
  exact congrArg f (congrFun (congrFun (map_repRingEquiv_univMatrix G g) i) j)

/-- **Isomorphic groups.** The isomorphism of the representation algebras of two isomorphic groups
that the proofs use is the official one. -/
theorem representationRingCongr_repRingEquiv (e : G ≃* H) (x : RepRing ℂ G) :
    Canon.CharacterVariety.representationRingCongr e (repRingEquiv G x) =
      repRingEquiv H (CharacterVariety.representationRingCongr ℂ e x) := by
  refine (RepresentationRing.evalRepresentation_repRingEquiv _ x).trans (DFunLike.congr_fun
    (g := (repRingEquiv H).toAlgHom.comp (RepRing.map ℂ e.toMonoidHom))
    (RepRing.algHom_ext_univMatrix ℂ G fun g => ?_) x)
  rw [RepRing.map_liftHom_univMatrix]
  change (Canon.CharacterVariety.universalMatrix H (e g)) = ((RepRing.univMatrix ℂ G g).map
    (RepRing.map ℂ e.toMonoidHom)).map (repRingEquiv H)
  rw [RepRing.map_map_univMatrix]
  exact (map_repRingEquiv_univMatrix H (e g)).symm

end RepresentationRing

/-- **The skein algebra of an abelian group.** For an abelian group `A` the algebra of Brumfiel and
Hilden is the group algebra, by an isomorphism `f` that fixes the elements of `A`. Under `f`, and
under the isomorphism `e` of the two skein algebras that matches the classes of the elements of
`A`, the homomorphism to the group algebra that the proofs use is the official homomorphism from
the skein algebra to the trace algebra, over the complex numbers. -/
theorem toGroupAlgebra_agreement (A : Type*) [CommGroup A] :
    ∃ (e : GroupSkeinAlgebra ℂ A ≃ₐ[ℂ] Canon.GroupSkeinAlgebra ℂ A)
      (f : Skein.BrumfielHilden ℂ A ≃ₐ[ℂ] MonoidAlgebra ℂ A),
      (∀ a, e (.of ℂ a) = .gen ℂ a) ∧
        (∀ a, f (Skein.BrumfielHilden.of ℂ A a) = MonoidAlgebra.of ℂ A a) ∧
          ∀ x, Canon.CharacterVariety.GroupSkein.toGroupAlgebra (e x) =
            f (CharacterVariety.skeinToTraceAlgebra ℂ A x) := by
  obtain ⟨e, he, -⟩ := existsUnique_groupSkeinAlgebra_equiv ℂ A
  refine ⟨e, BrumfielHilden.groupAlgebraEquiv ℂ A, he, BrumfielHilden.groupAlgebraEquiv_of ℂ A,
    DFunLike.congr_fun
      (f := Canon.CharacterVariety.GroupSkein.toGroupAlgebra.comp e.toAlgHom)
      (g := (BrumfielHilden.groupAlgebraEquiv ℂ A).toAlgHom.comp
        ((Skein.BrumfielHilden.traceSubalgebra ℂ A).val.comp
          (CharacterVariety.skeinToTraceAlgebra ℂ A)))
      (GroupSkeinAlgebra.algHom_ext fun a => ?_)⟩
  refine (congrArg _ (he a)).trans
    ((Canon.CharacterVariety.GroupSkein.toGroupAlgebra_gen a).trans ?_)
  refine Eq.trans ?_ (congrArg (BrumfielHilden.groupAlgebraEquiv ℂ A)
    (congrArg Subtype.val (GroupSkeinAlgebra.lift_of (R := ℂ) _ _ _ _ a))).symm
  rw [map_add, BrumfielHilden.groupAlgebraEquiv_of, BrumfielHilden.groupAlgebraEquiv_of]

end Published3.Links.UniversalProperty
