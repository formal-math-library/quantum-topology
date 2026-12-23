/-
The bifold of the empty web in four charts is in normal coordinates.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebFlat.Atlas
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.Conical

/-!
# The bifold of the empty web is in normal coordinates

A chart of the four is the square across the last two axes, followed by a diffeomorphism of a band
of space onto an open part of the 3-sphere.

## Main result

* `GaugeAnalysis.EmptyWebFlat.isConicalAt_flatAtlas`
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.SphereModel
open GaugeAnalysis.WebAtlas StatementNotions.ConicalBifold

noncomputable section

namespace GaugeAnalysis.EmptyWebFlat

attribute [local instance] fact_four

variable {r : ℝ}

/-- The map of a band before folding is a local diffeomorphism on the band. -/
theorem isLocalDiffeomorphAt_bandPoint (hr : 0 < r) {i : Bool × Bool} {z : E3}
    (hz : z ∈ band i) : IsLocalDiffeomorphAt 𝓘(ℝ, E3) (𝓡 3) ∞ (bandPoint r i) z := by
  have h1 : ContMDiff 𝓘(ℝ, E3) (𝓡 3) ∞ (bandPoint r i) :=
    (contMDiff_iff_contDiff.2 (contDiff_coe_bandPoint hr i)).codRestrict_sphere
      fun z => (bandPoint r i z).2
  exact ⟨{ bandMap hr i with
    contMDiffOn_toFun := h1.contMDiffOn
    contMDiffOn_invFun := (contMDiffOn_iff_contDiffOn.2 (contDiffOn_bandInv r i)).comp
      (contMDiff_coe_sphere (m := ∞)).contMDiffOn fun _ hp => hp }, hz, fun _ _ => rfl⟩

/-- **The bifold of the empty web in four charts is in normal coordinates** along the Hopf link. -/
theorem isConicalAt_flatAtlas (hr : 0 < r) {p : ThreeSphere} (hp : p ∈ sharpSet Web.empty r) :
    (flatAtlas hr).IsConicalAt p := by
  obtain ⟨i, x, hx, rfl⟩ := exists_coverPoint hr p
  have h0 : x 1 = 0 ∧ x 2 = 0 := not_not.1 ((TwistedLinkAtlas.isFree_axes_iff x).not.1
    ((coverPoint_mem_sharpSet_iff hr x).1 hp))
  have hs (v : E3) : WebAtlas.sq (x + v) = x + WebAtlas.sq v := by
    ext k; fin_cases k <;> simp [TwistedLinkAtlas.sq_eq_pt, h0.1, h0.2]
  have hb : IsLocalDiffeomorphAt 𝓘(ℝ, E3) (𝓡 3) ∞ (bandPoint r i) x :=
    isLocalDiffeomorphAt_bandPoint hr hx
  refine ⟨i, fun v => x + v, fun v => bandPoint r i (x + v), WebAtlas.sq,
    show x + 0 ∈ band i by rwa [add_zero], congrArg (coverPoint r i) (add_zero x),
    isLocalDiffeomorphAt_add x 0, (isLocalDiffeomorphAt_add x 0).comp _ _ (by simpa using hb), ?_,
    Eventually.of_forall fun v => (coverPoint_eq r i _).trans (congrArg (bandPoint r i) (hs v))⟩
  convert TwistedLinkAtlas.isSquareAcross_sq using 1
  ext k
  show k ∈ Finset.filter _ {1, 2} ↔ _
  fin_cases k <;> simp [h0.1, h0.2]

end GaugeAnalysis.EmptyWebFlat

end
