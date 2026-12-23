/-
The curves of the class of the disc on the toric brane.
-/
import Canon.Lemmas.FurtherProofs.OoguriVafa.DiscOfDegreeOne
import Canon.Lemmas.FurtherProofs.OoguriVafa.PlaneDisc
import Canon.Lemmas.FurtherProofs.OoguriVafa.ToricCurves
import Canon.Lemmas.FurtherProofs.SkeinCount.CurveClass
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Curve

/-!
# Curves of the class of the disc on the toric brane

## Main result

* `SkeinCount.ToricDisc.isIsomorphic_bareDisc_of_hasClass`: the disc is the only holomorphic curve
  of its class.
-/

open Canon.Models.CayleyDisc Set
open scoped ContDiff Manifold

noncomputable section

namespace SkeinCount.ToricDisc

/-- On the toric brane the first coordinate is not small. -/
theorem one_le_norm_fst_of_mem_range_torus {x : ℂ × ℂ × ℂ} (hx : x ∈ range torus) : 1 ≤ ‖x.1‖ := by
  obtain ⟨z, w, hz, rfl⟩ := FurtherProofs.OoguriVafa.exists_of_mem_range_torus hx
  have h1 : 1 ≤ √(1 + ‖w‖ ^ 2) := Real.one_le_sqrt.2 (by nlinarith [norm_nonneg w])
  rw [norm_mul, hz, one_mul, Complex.norm_real]
  exact h1.trans (Real.le_norm_self _)

/-- **The disc is the only holomorphic curve** of its class on the toric brane. -/
theorem isIsomorphic_bareDisc_of_hasClass {u : BareMap (range torus)}
    (hu : u.IsHolomorphic fun _ => acs 0) {A} (hA : HasClass (range torus) u.toFun A)
    (hD : HasClass (range torus) disc A) : u.IsIsomorphic bareDisc := by
  have h0 := FurtherProofs.OoguriVafa.snd_eq_zero_of_isHolomorphic hu
  have ha := FurtherProofs.OoguriVafa.comp_mem_holomorphicFunctions hu (.fst ℂ ℂ (ℂ × ℂ))
  have hb : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ‖(u.toFun p).1‖ = 1 := fun p hp => by
    obtain ⟨z, w, hz, h⟩ := FurtherProofs.OoguriVafa.exists_of_mem_range_torus
      (u.mapsTo_boundary hp)
    have hw : w = 0 := (congrArg (fun x => x.2.1) h).symm.trans (congrArg Prod.fst (h0 p))
    rw [h, hw]
    simpa using hz
  have hn (p) : ∃ q ∈ connectedComponent p, (u.toFun q).1 ≠ (u.toFun p).1 := by
    obtain ⟨q, hq, hne⟩ := u.isBare p
    exact ⟨q, hq, fun h => hne (Prod.ext h ((h0 q).trans (h0 p).symm))⟩
  have h : MapsTo (ContinuousMap.fst : C(ℂ × ℂ × ℂ, ℂ)) (range torus) {0}ᶜ := fun x hx =>
    norm_pos_iff.1 (one_pos.trans_le (one_le_norm_fst_of_mem_range_torus hx))
  obtain ⟨e, he, hv⟩ := FurtherProofs.OoguriVafa.exists_isBiholomorphism_disc ha.1 ha.2 hb hn
    (FurtherProofs.OoguriVafa.hasClass_planeDisc_iff.1 (hD.map ContinuousMap.fst h) ▸
      hA.map ContinuousMap.fst h)
  exact ⟨e, he, funext fun p => Prod.ext (hv p) (h0 p).symm⟩

end SkeinCount.ToricDisc
