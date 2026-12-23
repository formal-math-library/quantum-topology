/-
The fibre classes of a union of three-manifolds at the tori of the common boundary.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.UnionTori

/-!
# Fibre classes at the tori of the common boundary

In a union of two three-manifolds along an incompressible surface, the fibre classes with members in
the group of a torus of the surface are the classes of the two parts there.

## Main results

* `UniversalPairing.isFibreClass_seam_iff`: the statement above.
-/

open Set Function BordismB FieldTheoryResults.UniversalPairing
open FundamentalGroup (fundamentalGroupMulEquivOfPath)

namespace UniversalPairing

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}
  {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} (h : A.IsUnionAlong B a b X i j)
  [ConnectedSpace X.carrier] (hSA : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p))
  (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p))
include hSA hSB

/-- **The fibre classes of a union** with members in the group of a torus of the common boundary. -/
theorem isFibreClass_seam_iff (hT : ∀ x₀, IsSurfaceTree (FundamentalGroup X.carrier x₀)
      (seamGraph (range i) (range j) x₀)) {s : S.carrier}
    (hs : IsTorusGroup (⊤ : Subgroup (FundamentalGroup S.carrier s)))
    (l : FundamentalGroup S.carrier s) :
    IsFibreClass (.mk (FundamentalGroup.map ((unionRight h).comp (boundaryInclusion B)) s l)) ↔
      .mk l ∈ boundaryClasses A s ∪ boundaryClasses B s := by
  have e : (unionRight h).comp (boundaryInclusion B) = (unionLeft h).comp (boundaryInclusion A) :=
    ContinuousMap.ext fun s => ((h.2.2.2.2.2.2.2.1 _ _).2 ⟨s, rfl, rfl⟩).symm
  let γ := Path.refl (unionLeft h (boundaryInclusion A s))
  have h1 := range_seamMap h hSA hSB γ
  have h2 := seamMap_injective h hSA hSB γ
  rw [e, ← sideClasses_seamLeft h hSA hSB γ, ← sideClasses_seamRight h hSA hSB γ,
    ← (hT _).isFibreClass_map_iff (seamGraph_adj_seam h γ) (by
      rwa [← h1, MonoidHom.range_eq_map, isTorusGroup_map_iff h2]) h2 h1, PowerClass.map_mk,
    seamMap, peripheral_comp_map]
  exact (isFibreClass_map_equiv_iff (c := .mk _) (fundamentalGroupMulEquivOfPath _).symm).symm

end UniversalPairing
