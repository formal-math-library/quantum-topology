/-
The count of the curves on the toric brane of ℂ³ that have the class of the disc.
-/
import Canon.Lemmas.FurtherProofs.OoguriVafa.DiscOfDegreeOne
import Canon.Lemmas.FurtherProofs.OoguriVafa.ToricClass
import Canon.Lemmas.FurtherProofs.OoguriVafa.ToricCurves
import Canon.Lemmas.FurtherProofs.SkeinCount.CompletedSeries
import Canon.Lemmas.FurtherProofs.SkeinCount.UniqueTerm

/-!
# The disc on the toric brane

The disc is the only holomorphic curve of its class on the toric brane of `ℂ³`.  So the count of the
curves of this class is what the disc contributes.

## Main results

* `FurtherProofs.OoguriVafa.isIsomorphic_bareDisc`: the disc is the only curve.
* `FurtherProofs.OoguriVafa.eq_of_isCount_toricDisc`: the count.
-/

open AlgebraicTopology Canon.Models.CayleyDisc JHolomorphic Set SkeinCount SkeinCount.ToricDisc
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.OoguriVafa

/-- **The disc is the only holomorphic curve** of its class on the toric brane. -/
theorem isIsomorphic_bareDisc {u : BareMap (range torus)} (hu : u.IsHolomorphic fun _ => acs 0)
    {A} (hA : HasClass (range torus) u.toFun A) (h : planeClass A = discClass {0}ᶜ fun z => z) :
    u.IsIsomorphic bareDisc := by
  have h0 := snd_eq_zero_of_isHolomorphic hu
  have ha := comp_mem_holomorphicFunctions hu (.fst ℂ ℂ (ℂ × ℂ))
  have hb : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ‖(u.toFun p).1‖ = 1 := fun p hp => by
    obtain ⟨z, w, hz, h⟩ := exists_of_mem_range_torus (u.mapsTo_boundary hp)
    have hw : w = 0 := (congrArg (fun x => x.2.1) h).symm.trans (congrArg Prod.fst (h0 p))
    rw [h, hw]
    simpa using hz
  have hn (p) : ∃ q ∈ connectedComponent p, (u.toFun q).1 ≠ (u.toFun p).1 := by
    obtain ⟨q, hq, hne⟩ := u.isBare p
    exact ⟨q, hq, fun h => hne (Prod.ext h ((h0 q).trans (h0 p).symm))⟩
  obtain ⟨e, he, hv⟩ := exists_isBiholomorphism_disc ha.1 ha.2 hb hn
    (h ▸ hA.map ContinuousMap.fst mapsTo_fst_torus)
  exact ⟨e, he, funext fun p => Prod.ext (hv p) (h0 p).symm⟩

variable {p₀ : Manifold.OrientedFrameBundle (thickeningOrientation punctured)}
  {𝔰 : Manifold.SpinStructureB _ p₀} {B : Brane (acs 0) torus 𝔰} {S : Set (BareMap (range torus))}

/-- The count of the curves with the class of the disc is what the disc contributes. -/
theorem eq_of_isCount_toricDisc {y : CountSkein punctured} {x : CompletedSkein punctured}
    (hy : HasTerm B (.copies _ (isAlmostComplexStructure_acs 0) isTamed_acs_zero one_pos) bareDisc
      (isAlmostComplexStructure_acs 0) y) (h0 : bareDisc ∈ S)
    (h : IsCount B symplectic (isAlmostComplexStructure_acs 0) S x) : x = CompletedSkein.of y := by
  obtain ⟨-, A, hS, h⟩ := isCount_coe_iff.1 h
  set Λ : Perturbation symplectic (acs 0) (range torus) :=
    .copies _ (isAlmostComplexStructure_acs 0) isTamed_acs_zero one_pos
  have hsol {n} : ∀ u ∈ solutions Λ (ofClass A) n, u.IsIsomorphic bareDisc :=
    fun u ⟨hA, ⟨_, ⟨_, hk⟩, _⟩, _⟩ => isIsomorphic_bareDisc hk hA (planeClass_of_bareDisc (hS h0))
  refine completedSkein_ext 0 fun N => ?_
  have hdisc : (∃ A, bareDisc ∈ moduli Λ A) ∧
      1 - (0 + (N : ℤ)) ≤ eulerCharacteristic bareDisc.carrier :=
    ⟨⟨A, ⟨⟨0, one_pos⟩, isHolomorphic_bareDisc 0⟩, hS h0⟩,
      (by omega : 1 - (0 + (N : ℤ)) ≤ 1).trans_eq eulerCharacteristic_surface.symm⟩
  obtain ⟨m, u, z, hu, hz, h1⟩ := apply_copies_of_eventually (h (1 - (0 + N))).2
    (isAlmostComplexStructure_acs 0) isTamed_acs_zero one_pos
    ⟨⟨1, fun _ => bareDisc, fun _ => ⟨hS h0, hdisc⟩, fun v hv => ⟨0, hsol v hv, fun k _ =>
      Subsingleton.elim k 0⟩⟩, fun v hv => ⟨y, hy.of_isIsomorphic (hsol v hv)⟩⟩
  rw [hy.sum_eq hu hz ⟨h0, hdisc⟩ fun v hv => hsol v ⟨hS hv.1, hv.2⟩, sub_sub_cancel] at h1
  exact h1

end FurtherProofs.OoguriVafa
