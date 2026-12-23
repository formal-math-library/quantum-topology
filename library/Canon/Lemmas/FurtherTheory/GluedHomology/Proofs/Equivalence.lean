/-
Homology theories for manifolds glued from disks are left Kan extensions from disks.
-/
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Descent.DiskDescent
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Descent.ExcisionColimit
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Detection
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Formal.Determination
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Monoidal.Monoidal
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Sifted.DiskSifted
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Small.SmallSifted

/-!
# Homology theories are left Kan extensions from disks

Algebras on disks have symmetric monoidal left Kan extensions to the manifolds of a class.  If the
class consists of manifolds glued from disks, the symmetric monoidal functors on it that satisfy
⊗-excision are exactly these extensions.

## Main results

* `FurtherTheory.GluedHomology.hasMonoidalExtensions`
* `FurtherTheory.GluedHomology.isExcisive_iff_isExtendedFrom`

See more: Ayala, Francis, *Factorization homology of topological manifolds*, Theorem 3.24.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace FurtherTheory.GluedHomology

variable {n : ℕ} {P : ManifoldClass.{u} n} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
  [hq : IsSymmetricMonoidal q]
  (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → InfinityCat.IsSifted K →
    IsCompatibleWithColimitsOfShape K (𝟙 _) q)

include hV

variable (P) in
/-- Symmetric monoidal functors on disks have symmetric monoidal left Kan extensions to the
manifolds of a class. -/
theorem hasMonoidalExtensions : HasMonoidalExtensions (MfldOp.proj P) q (IsDiskVertex P) where
  isCoCartesianFibration := (isSymmetricMonoidal_proj P).isCoCartesianFibration
  exists_lift := exists_disk_lift P
  exists_small x _ := exists_small_sifted_diskSlice isSifted_memberSlice x
  isCompatible := hV
  isSymMonFunctor b hb hcol hs := by
    refine isSymMonFunctor_of_hasSectionColimit hq hV (fun x _ => ?_) b hb (fun x _ => hcol x) ?_
    · obtain ⟨K, i, hK, -, hK', hi⟩ := exists_small_sifted_diskSlice isSifted_memberSlice x
      exact ⟨K, i, hK, hK', hi⟩
    · rwa [fullSubcomplex_isDiskVertex] at hs

/-- **Homology theories are left Kan extensions from disks**: on the manifolds of a class glued
from disks, a symmetric monoidal functor satisfies ⊗-excision exactly if it is a left Kan extension
of its restriction to disks. -/
theorem isExcisive_iff_isExtendedFrom (hP : GluedManifold.IsGluedClass n P.Mem)
    {F : MfldOp P ⟶ V} (hF : IsSymMonFunctor (MfldOp.proj P) q F) :
    IsExcisive P q F ↔ IsExtendedFrom (MfldOp.proj P) q (IsDiskVertex P) F := by
  have key : ∀ {F : MfldOp P ⟶ V}, IsSymMonFunctor (MfldOp.proj P) q F →
      IsExtendedFrom (MfldOp.proj P) q (IsDiskVertex P) F → IsExcisive P q F := fun hF h =>
    isExcisive_of_hasDiskDescent hF (hasDiskDescent_of_isExtendedFrom h)
  refine ⟨(hasMonoidalExtensions P hV).isExtendedFrom_of_detection (E := IsExcisive P q) key
    (fun _ _ hF hG h₀ h₁ ht hd x₀ => ?_) hF, key hF⟩
  obtain ⟨M, rfl⟩ := exists_eq_mfldVertex x₀
  exact isEquivalenceEdge_track_pt_of_isGluedClass hP hF hG h₀ h₁ ht hd M

end FurtherTheory.GluedHomology
