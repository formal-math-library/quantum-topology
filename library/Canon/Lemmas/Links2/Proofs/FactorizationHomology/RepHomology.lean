import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.Existence
import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.Postcomp
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.ReadingProduct
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.ReadKan
import Canon.Bridge.Proofs.FactorizationHomology.Value.QCohUniversal
import Canon.Bridge.Proofs.FactorizationHomology.Value.UniversalValues
import Canon.Lemmas.PrOperad.Object

/-!
# Factorization homology with coefficients in representations

The proofs define the factorization homology of a manifold with coefficients in the representations
of an affine group as the bicolimit of the representations of powers of the group over the unions of
disks in the manifold.  For an oriented surface without boundary this is official factorization
homology, with coefficients in the disk algebra of the symmetric monoidal category of
representations.

## Main results

* `Published2.Links.FactorizationHomology.exists_isSurfaceFactorizationHomology`: factorization
  homology with values in presentable linear categories exists.
* `Published2.Links.FactorizationHomology.exists_isUniversal_value`: its values have the universal
  property that the proofs use.
* `Published2.Links.FactorizationHomology.isRepFactorizationHomology_iff`: the comparison.
-/

universe w

open CategoryTheory Limits Simplicial Opposite InfinityCat PrTensor
open FactorizationHomology FactorizationHomology.Bridge
open DiskFunctor DiskFunctor.LinearStructure

noncomputable section

namespace Published2.Links.FactorizationHomology

section Values

variable {k : Type w} [CommRing k] {A : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}

/-- Every disk algebra with values in presentable linear categories has a factorization homology on
oriented surfaces. -/
theorem exists_isSurfaceFactorizationHomology (hA : IsDiskAlgebra false false (PrOp.proj k) A) :
    ∃ F : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
        (underlying (PrOp.proj.{w} k) : SSet.{w + 2}),
      IsSurfaceFactorizationHomology.{w + 1, w} false false (PrOp.proj k) A F := by
  obtain ⟨pick, hpick⟩ := exists_pick (diskReadingLinear hA)
  exact ⟨_, hA, restrict_toUnderlying_eq (isStrictId_diskReading hA) pick hpick A
    (imageTri_eq_sideTriangle_diskReading hA), fun M hM =>
      isColimitCocone_toUnderlying_surface (isStrictId_diskReading hA) pick hpick M hM⟩

/-- The value of factorization homology at a small surface is the vertex of a universal cocone on
the values of the coefficients at the unions of disks in the surface. -/
theorem exists_isUniversal_value {F : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
      (underlying (PrOp.proj.{w} k) : SSet.{w + 2})}
    (hF : IsSurfaceFactorizationHomology.{w + 1, w} false false (PrOp.proj k) A F)
    (M : Surface.{w + 1} false) [hM : Small.{w} M] :
    ∃ (C : Pr.{w, w, w + 1} k) (K : (diskReading hF.1).PathCocone M C.carrier),
      (F.app _ (Mfld2Op.vertex M)).1 = PrOp.pt C ∧
        (diskReadingLinear hF.1).IsUniversal (D := asPresentable C) K := by
  obtain ⟨C, hU, h₁, hC, hK⟩ := exists_isUniversal_readCocone hF.1 (Φ := F ≫ (underlying _).ι)
    hF.2.1 hM _ (Category.assoc _ _ _) rfl (hF.2.2 M hM)
  have h : (CellMap.ofHom (underlying (PrOp.proj.{w} k)).ι).obj (F.app _ (Mfld2Op.vertex M)) =
      PrOp.family (F.app _ (Mfld2Op.vertex M)).1 :=
    (CellMap.obj_eq_family _ _).trans (congrArg (fun f : _ ⟶ PrOp.{w} k =>
      PrOp.family (f.app (op ⦋0⦌) (F.app _ (Mfld2Op.vertex M)))) (CellMap.toHom_ofHom _))
  exact ⟨C, _, (PrOp.vertex_family _).symm.trans (congrArg PrOp.vertex (h.symm.trans hC)), hK⟩

end Values

variable {k : Type w} [Field k] {H : Type w} [CommRing H] [HopfAlgebra k H]

/-- **Factorization homology with coefficients in representations.**  Let `H` be the coordinate ring
of an affine group over a field and `A` a disk algebra of the category of its comodules, with their
symmetry and the trivial twist.  Let `M₀` be a copy in the universe of the field of an oriented
surface `M` without boundary.  A presentable linear category `D` is the factorization homology of
`M₀` in the sense of `Canon.IsRepFactorizationHomology` exactly when it is linearly equivalent to
the value at `M` of an official factorization homology with coefficients in `A`. -/
theorem isRepFactorizationHomology_iff [IsLocallyPresentable.{w} (Comod.{w, w, w} k H)]
    {A : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}
    (hA : IsDiskAlgebraOf A ⟨Comod.{w, w, w} k H⟩ (Iso.refl _)) {M : Surface.{w + 1} false}
    [BoundarylessManifold M.corners M] {M₀ : Type w} [TopologicalSpace M₀] (q : M ≃ₜ M₀)
    (D : Canon.PresentableLinearCategory.{w, w, w + 1} k) :
    Canon.IsRepFactorizationHomology k H 2 M₀ D ↔
      ∃ (F : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
          (underlying (PrOp.proj.{w} k) : SSet.{w + 2})) (C : Pr.{w, w, w + 1} k)
        (Φ : asPresentable C ⟶ D),
        IsSurfaceFactorizationHomology.{w + 1, w} false false (PrOp.proj k) A F ∧
          (F.app _ (Mfld2Op.vertex M)).1 = PrOp.pt C ∧ Φ.functor.IsEquivalence := by
  have : Small.{w} M := small_map q.toEquiv
  have key {D : Canon.PresentableLinearCategory.{w, w, w + 1} k}
      (hD : Canon.IsRepFactorizationHomology k H 2 M₀ D) :
      ∃ K : (diskReading hA.1).PathCocone M D.carrier, (diskReadingLinear hA.1).IsUniversal K := by
    obtain ⟨hobj, hmap, σ, hσ⟩ := hD
    have e := planesReadObj_one hA
    let u : (readFunctor (diskData A)).obj (planesObj isDiskFamily_planes.{w} 1) ⥤
      Comod.{w, w, w} k H := singleCoords e
    have : u.IsEquivalence := isEquivalence_singleCoords e
    exact exists_universal_of_planesCells hA e u ⟨eqToIso (singleCoords_eq_oneEval e)⟩
      (nonempty_planesCells_readFunctor hA e) q hσ
  constructor
  · intro hD
    obtain ⟨K, hK⟩ := key hD
    obtain ⟨F, hF⟩ := exists_isSurfaceFactorizationHomology hA.1
    obtain ⟨C, K', hC, hK'⟩ := exists_isUniversal_value hF M
    obtain ⟨Φ, hΦ, -⟩ := hK'.exists_equivalence_iso hK
    exact ⟨F, C, Φ, hF, hC, hΦ⟩
  · rintro ⟨F, C, Φ, hF, hC, hΦ⟩
    obtain ⟨D', σ, hσ⟩ := exists_isBicolimit (Canon.repDiscPseudofunctor
      (Canon.affineGroupPoints k H) 2 M₀
      (fun U => Canon.AlgebraicRep.isLocallyPresentable_groupFunctorPi k H U.components)
      fun _ _ h => Canon.AlgebraicRep.preservesColimits_restrict _
        (Canon.groupFunctorPiMap _ (Canon.DiscOpens.componentsMap h)))
    obtain ⟨K, hK⟩ := key ⟨_, _, σ, hσ⟩
    obtain ⟨C', K', hC', hK'⟩ := exists_isUniversal_value hF M
    obtain rfl : C = C' := PrOp.pt_injective (hC.symm.trans hC')
    obtain ⟨Ψ, hΨ, -⟩ := hK.exists_equivalence_iso hK'
    have : (Ψ ≫ Φ).functor.IsEquivalence := Functor.isEquivalence_trans Ψ.functor Φ.functor
    exact ⟨_, _, _, isBicolimit_postcomp hσ (Ψ ≫ Φ)⟩

end Published2.Links.FactorizationHomology
