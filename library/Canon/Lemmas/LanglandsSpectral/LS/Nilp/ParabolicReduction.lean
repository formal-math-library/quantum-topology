import Canon.Lemmas.LanglandsSpectral.LS.GroupResidueDuality
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionTransport
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.SectionPullback
import Canon.Lemmas.LanglandsSpectral.LS.NilpotentReduction
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.LocalSystemLifts

/-!
# Parabolic reductions after an extension of fields

A nilpotent horizontal coadjoint section of a bundle with connection over a field has, after base
change to an algebraic closure, a reduction to a parabolic subgroup compatible with the connection
on which it kills the Lie algebra of the parabolic.

## Main results

* `LanglandsSpectral.exists_baseChange_hom`: base change of bundles with connection.
* `LanglandsSpectral.exists_parabolic_reduction_extension`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor HopfAlgebra
open ClassicalLanglands hiding associatedBundle
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag)
open scoped TensorProduct

namespace LanglandsSpectral

/-- **Base change of a bundle with connection** along a map of algebras. -/
theorem exists_baseChange_hom {k : CommRingCat.{u}} {X G : Over (Spec k)} [GrpObj G]
    [IsSeparated X.hom]
    [SmoothOfRelativeDimension 1 X.hom] (A : LocalSystemPoint X G) {L : CommAlgCat.{u} k}
    (γ : A.toBunPoint.algebra ⟶ L) :
    ∃ (c : (A.toBunPoint.torsor.pullback (X ◁ (algSpec k).map γ.op)).ConnectionAlongFst)
      (m : A ⟶ ⟨⟨L, A.toBunPoint.torsor.pullback (X ◁ (algSpec k).map γ.op)⟩, c⟩),
      m.toBunHom.map = γ := by
  let q := (algSpec k).map γ.op
  let t := MapOver.ofPullback A.toBunPoint.torsor (X ◁ q)
  obtain ⟨e, he⟩ := t.exists_commutes (firstOver X ◁ q) (whisker_exchange (firstSnd X) _)
    (whisker_exchange (firstFst X) _) A.connection.iso
  exact ⟨⟨e, he.isIdOnSection (d := firstDiag X ▷ _) (whisker_exchange (firstDiag X) _).symm
    _ _ _ _ A.connection.iso_diag⟩, ⟨⟨γ, t⟩, he⟩, rfl⟩

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

variable [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  {A B : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

/-- **The inverse image of a nilpotent section is nilpotent.** -/
theorem isNilpotentSection_pullbackSection (m : A ⟶ B)
    (s : A.horizontalSections (coadjointComodule k H))
    (s' : B.horizontalSections (coadjointComodule k H))
    (hs' : LocalSystemPoint.pullbackSection m _ s.1 = s'.1) (hs : A.IsNilpotentSection s) :
    B.IsNilpotentSection s' := by
  let ψ := totalPullback (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)).hom
    (X ⊗ (algSpec (CommRingCat.of k)).obj (op B.toBunPoint.algebra)).hom
    A.toBunPoint.torsor.proj.left B.toBunPoint.torsor.proj.left
    (X ◁ (algSpec (CommRingCat.of k)).map m.toBunHom.map.op).left (Over.w _)
    m.toBunHom.torsor.hom.left (congrArg CommaMorphism.left m.toBunHom.torsor.isPullback.w) ⊤
  refine (congrArg (fun t => IsNilpotentCoadjoint
    (show ClassicalLanglands.equivariantSections _ B.toBunPoint.torsor.proj.left
      B.toBunPoint.torsor.schemeAct B.toBunPoint.torsor.schemeAct_proj
      (coadjointComodule k H) _ from t).1) hs').mp fun n hn p hp hinv => ?_
  exact (lift_coadjointValue_rTensor ψ _ p).trans
    ((congrArg ψ (hs n hn p hp hinv)).trans (map_zero _))

/-- A nilpotent section over a field stays nilpotent over an algebraic closure of the field. -/
theorem exists_isAlgClosed_hom (hA : IsField A.toBunPoint.algebra)
    (s : A.horizontalSections (coadjointComodule k H)) (hs : A.IsNilpotentSection s) :
    ∃ (B : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
      (m : A ⟶ B), IsField B.toBunPoint.algebra ∧
        (∀ p : Polynomial B.toBunPoint.algebra, p.Monic → Irreducible p → ∃ x, p.eval x = 0) ∧
        B.IsNilpotentSection ⟨LocalSystemPoint.pullbackSection m _ s.1,
          pullbackSection_mem_horizontalSections m _ s⟩ :=
  let _ := hA.toField
  have ⟨_, m, _⟩ := exists_baseChange_hom A (L := .of k (AlgebraicClosure A.toBunPoint.algebra))
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A.toBunPoint.algebra _))
  ⟨_, m, Field.toIsField (AlgebraicClosure A.toBunPoint.algebra),
    fun _ _ hp => IsAlgClosed.exists_root _ (Polynomial.degree_pos_of_irreducible hp).ne',
    isNilpotentSection_pullbackSection m s _ rfl hs⟩

variable [IsAlgClosed k] [CharZero k]

/-- **A nilpotent section has, over an algebraic closure, a compatible reduction to a parabolic
subgroup on which it kills its Lie algebra.** -/
theorem exists_parabolic_reduction_extension [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (hA : IsField A.toBunPoint.algebra) (s : A.horizontalSections (coadjointComodule k H))
    (hs : A.IsNilpotentSection s) :
    ∃ (B : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
      (_ : IsField B.toBunPoint.algebra) (m : A ⟶ B) (H' : Type u) (_ : CommRing H')
      (_ : HopfAlgebra k H') (π : H →ₐc[k] H'), IsParabolic π ∧
      ∃ (Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
          (X ⊗ (algSpec (CommRingCat.of k)).obj (op B.toBunPoint.algebra)))
        (c' : Q.ConnectionAlongFst) (w : TorsorMapAlong π Q B.toBunPoint.torsor),
        w.IsCompatible c' B.connection ∧
        ∀ η, totalPullback
          (X ⊗ (algSpec (CommRingCat.of k)).obj (op B.toBunPoint.algebra)).hom _
          B.toBunPoint.torsor.proj.left Q.proj.left (𝟙 _) (Category.id_comp _) w.hom.left
          w.left_proj ⊤
          (coadjointValue (show ClassicalLanglands.equivariantSections _
            B.toBunPoint.torsor.proj.left
            B.toBunPoint.torsor.schemeAct B.toBunPoint.torsor.schemeAct_proj
            (coadjointComodule k H) _ from
              LocalSystemPoint.pullbackSection m (coadjointComodule k H) s.1).1
            (PointDerivation.map π η)) = 0 := by
  obtain ⟨B, m, hB, hcl, hs'⟩ := exists_isAlgClosed_hom hA s hs
  obtain ⟨H', i₁, i₂, π, hπ, Q, C, j, hj, hact, hC, hzero⟩ :=
    exists_parabolic_reduction B hB hcl _ hs' hH
  exact ⟨B, hB, m, H', i₁, i₂, π, hπ, Q, C, ⟨j, hj, hact⟩,
    TorsorMapAlong.isCompatible_of_affinePointAlong _ fun _ _ _ a p hp => hC a p hp, hzero⟩

end LanglandsSpectral
