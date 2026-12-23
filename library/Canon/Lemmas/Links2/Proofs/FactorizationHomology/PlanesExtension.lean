/-
Coherent data on families of planes extend to official disk algebras.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.PlanesProjections
import Canon.Bridge.Proofs.FactorizationHomology.Families.PlanesFusing
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.ExtendedData

/-!
# Coherent data on families of planes and disk algebras

The proofs describe an algebra over oriented disks with values in presentable linear categories by
coherent data on the families of planes (`FactorizationHomology.Bridge.PlanesPseudo`), and extend
these data to the families of all disjoint unions of planes (`PlanesPseudo.toDiskPseudo`).  The
extension is an official disk algebra, and on the families of planes it is given by the data.

## Main results

* `Published2.Links.FactorizationHomology.isDiskAlgebra_toDiskPseudo`.
-/

universe w

open CategoryTheory FactorizationHomology FactorizationHomology.Bridge

namespace Published2.Links.FactorizationHomology

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w + 1} k} {V : PlanesPseudo A}

/-- **The extension to disjoint unions of planes is a disk algebra.**  Let `V` be coherent data on
the families of planes, with the presentable `k`-linear category `A` as value at the plane, for
which the morphisms that forget some of the planes and renumber the others forget and renumber the
variables.  Then the extension of `V` to the families of disjoint unions of planes is, officially, a
disk algebra in the presentable `k`-linear categories.  Its value at the plane is `A`, and at the
morphisms of families of planes and their isotopies it agrees with `V`, compatibly with
composition. -/
theorem isDiskAlgebra_toDiskPseudo (hV : V.HasSelections) :
    IsDiskAlgebra.{w + 1} false false (PrTensor.PrOp.proj.{w} k)
        (V.toDiskPseudo.toMap (Disk2Op.{w + 1} false false).ι isDiskUnion_disks) ∧
      Nonempty (V.toDiskPseudo.PlanesAgreement V V.hasValue_plane) := by
  have := isSymmetricMonoidal_proj k
  have hP := V.hasProjections_toDiskPseudo hV
  refine ⟨?_, ⟨V.toDiskAgreement hV⟩⟩
  rw [← ι_extendedMap hP]
  exact isDiskAlgebra_restrict
    (isSurfaceFactorizationHomologyFunctor_extendedData hP V.toDiskPseudo_isFusing).1

end Published2.Links.FactorizationHomology
