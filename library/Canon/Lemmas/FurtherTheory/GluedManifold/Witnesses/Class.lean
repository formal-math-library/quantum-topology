import Canon.FactorizationHomology.GluedManifold
import Canon.Lemmas.FurtherTheory.GluedHomology.Basic
import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.Basic

/-!
# The class of manifolds glued from disks

The finitary manifolds are the least class of manifolds that contains the disks and is closed
under collar-gluings.  They are closed under homeomorphism and finite disjoint union, so that they
are a class of manifolds in the sense of `FurtherTheory.GluedHomology.ManifoldClass`.

* `FurtherTheory.isGluedClass_isGluedManifold`
* `FurtherTheory.gluedClass n`
-/

universe u

open FactorizationHomology Set Topology TopologicalSpace

namespace FurtherTheory

/-- The finitary manifolds of dimension `n` are the spaces glued from disks. -/
theorem isGluedClass_isGluedManifold (n : ℕ) :
    GluedManifold.IsGluedClass.{u} n fun M _ => IsGluedManifold n M where
  disks _ _ k e := .disks k e
  glue _ _ f hf h₁ h₂ h₀ := .glue f hf h₁ h₂ h₀
  least Q hd hg M _ h := by
    induction h with
    | disks k e => exact hd _ k e
    | glue f hf _ _ _ h₁ h₂ h₀ => exact hg _ f hf h₁ h₂ h₀

/-- The finitary manifolds of dimension `n`, as a class of manifolds. -/
def gluedClass (n : ℕ) : GluedHomology.ManifoldClass.{u} n where
  Mem M _ := IsGluedManifold n M
  t2Space h := ((isGluedClass_isGluedManifold n).isManifold h).1
  exists_chart h x := by
    obtain ⟨χ, hχ, hx⟩ := GluedManifold.exists_isOpenEmbedding_euclidean
      ((isGluedClass_isGluedManifold n).isManifold h) x
    exact ⟨χ, hχ, 0, hx⟩
  of_homeomorph h e := (isGluedClass_isGluedManifold n).of_homeomorph h e
  of_disjoint_cover W ho hd hc h := (isGluedClass_isGluedManifold n).of_disjoint_cover W ho hd hc h
  disk := .disks 1 (Homeomorph.ulift.trans (Homeomorph.uniqueProd (Fin 1) _).symm)

end FurtherTheory
