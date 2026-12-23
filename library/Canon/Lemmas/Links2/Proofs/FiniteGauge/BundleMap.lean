/-
Maps of principal bundles over different bases: those of the proofs and the official ones.
-/
import Canon.FiniteGauge.BundleMap
import Canon.Lemmas.Links2.Proofs.FiniteGauge.PrincipalBundle
import Canon.Other.Proofs.TQFT.FiniteGauge.BoundaryField

/-!
# Maps of principal bundles

In the proofs a map of bundles covers a given map `j` of the bases.  An official continuous map of
bundles is a map of the total spaces alone.  It covers exactly one map of the bases, so the maps of
the proofs over all `j` together are the official ones.

## Main results

* `Published2.Links.FiniteGauge.exists_equiv_map`: the maps of the proofs over `j` are the official
  ones that cover `j`.
* `Published2.Links.FiniteGauge.existsUnique_covers`: every official one covers one `j`.
-/

open FiniteGauge

namespace Published2.Links.FiniteGauge

variable {G : Type} [Group G] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (Q : Canon.FiniteGauge.PrincipalBundle G Y) (P : Canon.FiniteGauge.PrincipalBundle G X)

variable {Q P} in
/-- An official continuous map of bundles covers exactly one map of the bases. -/
theorem existsUnique_covers
    (φ : PrincipalBundleB.ContinuousBundleMap (principalBundle Q) (principalBundle P)) :
    ∃! j : Y → X, ∀ q, P.proj (φ.toFun q) = j (Q.proj q) := by
  have hs := Q.isQuotientCoveringMap.surjective
  have key : ∀ q q', Q.proj q = Q.proj q' → P.proj (φ.toFun q) = P.proj (φ.toFun q') := by
    intro q q' h
    obtain ⟨g, rfl⟩ := Q.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 h
    exact (congrArg P.proj (φ.map_smul' g q')).trans (P.isQuotientCoveringMap.map_smul g)
  choose s hs' using hs
  refine ⟨fun y => P.proj (φ.toFun (s y)), fun q => key _ _ (hs' _).symm, fun j hj => ?_⟩
  exact funext fun y => (congrArg j (hs' y)).symm.trans (hj (s y)).symm

/-- **The bundle maps `Canon.FiniteGauge.PrincipalBundle.Map` over a map `j` of the bases are the
official continuous bundle maps `FiniteGauge.PrincipalBundleB.ContinuousBundleMap` that cover `j`**,
with the same maps of total spaces. By `existsUnique_covers` every official one covers one `j`. -/
theorem exists_equiv_map (j : Y → X) :
    ∃ e : Q.Map P j ≃ {φ : PrincipalBundleB.ContinuousBundleMap (principalBundle Q)
        (principalBundle P) // ∀ q, P.proj (φ.toFun q) = j (Q.proj q)},
      ∀ φ q, (e φ).1.toFun q = φ q :=
  ⟨{ toFun := fun φ => ⟨⟨φ.toFun, φ.continuous', φ.map_smul'⟩, φ.proj_apply'⟩
     invFun := fun φ => ⟨φ.1.toFun, φ.1.continuous_toFun, φ.1.map_smul', φ.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ _ => rfl⟩

end Published2.Links.FiniteGauge
