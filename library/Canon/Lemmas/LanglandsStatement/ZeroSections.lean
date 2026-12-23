import Canon.LanglandsStatement.SatakeFunctor.ChainSections

/-!
# Adjoint sections for groups with no Lie algebra

For a group with no Lie algebra, as the trivial or a discrete one, the adjoint bundles have only the
zero section.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands

/-- The trivial group has no point derivations. -/
instance HopfAlgebra.subsingleton_pointDerivation_self {k : Type u} [Field k] :
    Subsingleton (HopfAlgebra.PointDerivation k k) :=
  ⟨fun ξ η => HopfAlgebra.PointDerivation.ext fun a => by
    rw [← mul_one a, ← smul_eq_mul, map_smul, map_smul, HopfAlgebra.PointDerivation.toForm_one,
      HopfAlgebra.PointDerivation.toForm_one]⟩

namespace LanglandsStatement

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Subsingleton (HopfAlgebra.PointDerivation k H)] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom]

/-- On a disc there is only the zero section. -/
instance subsingleton_discSections (D : PuncturedDiscData X)
    (P : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))) :
    Subsingleton (DiscSections D P) :=
  have : Subsingleton (HopfAlgebra.adjointComodule k H) :=
    inferInstanceAs (Subsingleton (HopfAlgebra.PointDerivation k H))
  ⟨fun _ _ => DiscSections.ext (Subsingleton.elim _ _)⟩

/-- Around some labels of a chain there is only the zero section. -/
instance subsingleton_sectionsOn (B : ChainPoint.{u, w} X (hopfGroup k H))
    (L : Set (FactorisationOperation.Label B.operation)) (n : ChainNode B.operation) :
    Subsingleton (B.SectionsOn L n) :=
  subsingleton_discSections (B.discOn L) (B.torsor (n.around L))

end LanglandsStatement

end
