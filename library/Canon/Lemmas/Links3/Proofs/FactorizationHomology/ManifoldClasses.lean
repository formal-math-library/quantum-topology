import Canon.HomologyTheories.Proofs.Model.Iso
import Canon.HomologyTheories.Proofs.Monoidal.DiscsCofinal
import Canon.Lemmas.FurtherTheory.GluedHomology.GoodCover
import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.Class

/-!
# Models of the ∞-categories of manifolds and of disks

The proofs about factorization homology use the symmetric monoidal ∞-category of an arbitrary class
of manifolds, and for the manifolds with a finite good cover a model by an operadic nerve. This file
compares them with `FactorizationHomology.Emb`, `FactorizationHomology.DiskOp` and
`FurtherTheory.GluedMfldOp`.

* `Published3.Links.ManifoldClass.hom_eq_emb`: the space of embeddings of two members of a class.
* `Published3.Links.ManifoldClass.mfldOp_gluedClass`: the class of the manifolds glued from disks.
* `Published3.Links.ManifoldClass.exists_diskOp_iso`: the disks of every class are the disks.
* `Published3.Links.ManifoldClass.preimage_isDiskFamilyVertex`: the families of disks in the
  operadic nerve.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat FurtherTheory FurtherTheory.GluedHomology

namespace Published3.Links.ManifoldClass

variable {n : ℕ}

/-- The space of morphisms between two members of a class of manifolds is the space of embeddings
of one in the other. -/
theorem hom_eq_emb {P : ManifoldClass.{u} n} (M N : Mfld P) :
    @TopCat.of (Mfld.Hom M N) (Mfld.instTopologicalSpaceHom M N) = FactorizationHomology.Emb M N :=
  rfl

/-- The symmetric monoidal ∞-category of the class of the manifolds glued from disks is that of
finitary manifolds, with the same map to the nerve of pointed finite sets. -/
theorem mfldOp_gluedClass (n : ℕ) :
    (⟨MfldOp (gluedClass.{u} n), MfldOp.proj (gluedClass n)⟩ :
      Σ X : SSet.{u + 1}, (X ⟶ NFin.{u + 1})) = GluedMfldOp n :=
  rfl

/-- The disks among the manifolds of a class are the disks among the manifolds with a finite good
cover. The isomorphism is over the nerve of pointed finite sets, and it is the identity when both
sides are viewed in the ∞-category of all topological manifolds. -/
theorem exists_diskOp_iso (P : ManifoldClass.{u} n) :
    ∃ e : (DiskOp P : SSet.{u + 1}) ≅ (FactorizationHomology.DiskOp.{u} n : SSet.{u + 1}),
      e.hom ≫ (FactorizationHomology.DiskOp n).ι ≫ FactorizationHomology.MfldOp.proj n =
          (DiskOp P).ι ≫ MfldOp.proj P ∧
        e.hom ≫ (FactorizationHomology.DiskOp n).ι ≫
            goodCoverIncl allManifolds_of_isFinitaryManifold =
          (DiskOp P).ι ≫ MfldOp.incl allManifolds_of_mem :=
  ⟨(goodCoverDiskIso P).symm,
    (Iso.inv_comp_eq _).2 (goodCoverDiskIso_hom_comp_proj P).symm,
    (Iso.inv_comp_eq _).2 goodCoverDiskIso_hom_comp_incl.symm⟩

open HomologyTheories

/-- Under the isomorphism of the ∞-category of manifolds with the operadic nerve, the ∞-category of
disks is the full part on the families of disks. -/
theorem preimage_isDiskFamilyVertex (n : ℕ) :
    (fullSubcomplex _ {v | IsDiskFamilyVertex.{u} n v}).preimage (operadicIso n).hom =
      FactorizationHomology.DiskOp n :=
  rfl

end Published3.Links.ManifoldClass
