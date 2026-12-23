/-
The extension of disk algebras to surfaces and official factorization homology.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.ExtensionSymMon
import Canon.Bridge.Proofs.FactorizationHomology.Families.KanExtension
import Canon.Bridge.Proofs.FactorizationHomology.Products.Segal
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.FactorizationHomology.SurfaceHomologyFunctor

/-!
# The extension of disk algebras to surfaces

The proofs give disk algebras with values in presentable linear categories by coherent data on the
finite families of unions of planes, and extend these data to all finite families of oriented
surfaces (`FactorizationHomology.Bridge.FamPseudo.extension`).  The map of the extension is official
factorization homology with coefficients in the map of the data.

## Main results

* `Published2.Links.FactorizationHomology.isSurfaceFactorizationHomologyFunctor_extension`.
-/

universe w

open CategoryTheory Simplicial InfinityCat FactorizationHomology FactorizationHomology.Bridge
open PrTensor

namespace Published2.Links.FactorizationHomology

variable {k : Type w} [CommRing k] {V : DiskPseudo.{w} k}

/-- The members of the families in the official ∞-category of disks are unions of planes. -/
theorem isDiskUnion_disks (v : (Disk2Op.{w + 1} false false : SSet.{w + 2}) _⦋0⦌)
    (l : Fin (OperadicNerve.family ((Disk2Op.{w + 1} false false).ι.app _ v)).1) :
    ((OperadicNerve.family ((Disk2Op.{w + 1} false false).ι.app _ v)).2 l).IsDiskUnion false :=
  (vertex_mem_fullSubcomplex_iff _).1 v.2 l

/-- **Factorization homology of oriented surfaces.**  Let `V` be coherent data on the families of
unions of planes with values in presentable `k`-linear categories, which are a disk algebra: they
are compatible with the projections to the members of a family and with disjoint unions.  Then the
map of the extension of `V` to all surfaces is the official factorization homology functor with
coefficients in the map of `V`. -/
theorem isSurfaceFactorizationHomologyFunctor_extension (hV : V.HasProjections) (hF : V.IsFusing) :
    have := isSymmetricMonoidal_proj k
    IsSurfaceFactorizationHomologyFunctor.{w + 1, w} false false (PrOp.proj.{w} k)
      (V.toMap (Disk2Op.{w + 1} false false).ι isDiskUnion_disks)
      ((FamPseudo.extension hV).toMap (𝟙 (Mfld2Op.{w + 1} false).1) (fun _ _ => trivial)
        fun _ => trivial) := by
  have := isSymmetricMonoidal_proj k
  refine ⟨FamPseudoOn.isSymMonFunctor_toMap _ fun X Y F hc =>
    FamPseudo.isUniversalHom_extension hV hF F hc,
    FamPseudo.isLeftKanExtendedFromDisk2_extension hV, ?_⟩
  have h : (Disk2Op.{w + 1} false false).ι ≫ (FamPseudo.extension hV).toMap
      (𝟙 (Mfld2Op.{w + 1} false).1) (fun _ _ => trivial) (fun _ => trivial) =
      (FamPseudo.extension hV).toMap (Disk2Op.{w + 1} false false).ι (fun _ _ => trivial)
        fun _ => trivial := rfl
  rw [h, FamPseudo.extension_toMap hV _ isDiskUnion_disks]
  exact AreNaturallyEquivalentOver.refl_of_quasicategory _ _

end Published2.Links.FactorizationHomology
