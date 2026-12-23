/-
Bridge data with smoothed crossings and the resolvents of a diagram.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.BentPicture
import Canon.Lemmas.Links2.Proofs.Diagram.PartialResolution

/-!
# Bridge data with smoothed crossings

In the proofs a diagram is laid out as bridge data, and some of its crossings are smoothed by a
change of the lower arcs near them.  Officially smoothing some crossings of a diagram leads to a
resolvent, a diagram with the other crossings.  The new bridge data is a bridge presentation of the
resolvent.

## Main statements

* `Published2.Links.FloerAnalysis.exists_fits_smoothedData`: the new arcs draw the resolvent.
* `Published2.Links.FloerAnalysis.coarseEquivalent_smoothedData`: the link of the new bridge data is
  that of the resolvent, also when some of the new arcs are bent.
-/

open Diagram BranchedCover BranchedCover.BridgeModel Set FloerAnalysis.BDC Metric
open scoped Manifold

namespace Published2.Links.FloerAnalysis

variable {D : PD} {path : D.Dart → List (ℝ × ℝ)}

/-- Bridge data that fits a picture with some smoothed crossings fits a picture of the resolvent. -/
theorem exists_fits_of_fits {loops : List (List (ℝ × ℝ))} (h : D.IsPicture path loops)
    {s : D.Crossing → Option (Bool × (ℝ × ℝ))} (hsc : ∀ c x, s c = some x → PD.IsScale x.2)
    {n : ℕ} {B : BridgeData n} (hF : BridgeLink.Fits D path loops s B) {R : PD}
    (hR : PartialResolution.IsResolvent D (fun c => (s c).map Prod.fst) R) :
    ∃ path' loops', R.IsPicture path' loops' ∧
      BridgeLink.Fits R path' loops' (fun _ => none) B := by
  obtain ⟨path', loops', r, h', -, hkeep, hf, hsh⟩ :=
    h.exists_of_isResolution (Diagram.isResolution_iff.2 hR) (fun _ => rfl) hsc
  have hc : ∀ x, R.centre path' x = D.centre path (r x) := fun x => by
    rw [← PD.frame_zero, ← PD.frame_zero, hf]
  refine ⟨path', loops', h', hF.union_eq.trans hsh.symm, fun p hp => ?_,
    fun x _ => hc x ▸ hF.centre_not_end _ ((hkeep _).2 ⟨x, rfl⟩), fun x _ => ?_⟩
  · rcases hF.inter_subset hp with hp | ⟨c, hs, rfl⟩
    · exact Or.inl hp
    · obtain ⟨x, rfl⟩ := (hkeep c).1 hs
      exact Or.inr ⟨x, rfl, (hc x).symm⟩
  · simp only [hf]
    exact hF.near _ ((hkeep _).2 ⟨x, rfl⟩)

variable {g : ℕ} {L : StripLayout g D.Crossing} {q : D.Crossing → ℝ × ℝ}
  (h : L.IsPictured path q) {y : ℝ} (hy : y ∈ Ioo (-(2 / 5)) 0) (v : D.Crossing → Option Bool)
  {R : PD} (hR : PartialResolution.IsResolvent D v R)

include h hR in
/-- **The diagram of a layout with smoothed crossings.**  Let the bridge data of a layout draw the
diagram `D`, and smooth some crossings of it as `v` prescribes, with straight new arcs.  Then the
new bridge data draws the official resolvent of `D` for `v`. -/
theorem exists_fits_smoothedData : ∃ path' loops', R.IsPicture path' loops' ∧
    BridgeLink.Fits R path' loops' (fun _ => none) (L.smoothedData hy v fun _ => false) := by
  have hv : (fun c => ((v c).map fun b => (b, q c)).map Prod.fst) = v := funext fun c => by
    cases v c <;> rfl
  refine exists_fits_of_fits h.picture (fun c x hx => ?_) (h.fits hy v) (hv.symm ▸ hR)
  obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 hx
  exact h.scale c

include h hR in
/-- **The link of a layout with smoothed crossings.**  Every link whose diagram is the official
resolvent of `D` for `v` is, up to a homeomorphism of the three-sphere, the link of the bridge data
with smoothed crossings, whichever of the new arcs are bent. -/
theorem coarseEquivalent_smoothedData (bent : D.Crossing → Bool) {k : ℕ} {o : R.Orientation}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (hK : R.IsDiagramOfSphere o K) :
    Knot.CoarseEquivalent K.carrier (L.smoothedData hy v bent).carrier := by
  classical
  obtain ⟨path', loops', h1, h2⟩ := exists_fits_smoothedData h hy v hR
  suffices key : ∀ T : Finset D.Crossing, Knot.CoarseEquivalent K.carrier
      (L.smoothedData hy v (T.piecewise bent fun _ => false)).carrier by
    simpa using key Finset.univ
  intro T
  induction T using Finset.induction with
  | empty => simpa using h2.coarseEquivalent_none h1 hK
  | @insert c T hc ih =>
    rw [Finset.piecewise_insert]
    cases hb : bent c
    · rwa [Function.update_eq_self_iff.2 (Finset.piecewise_eq_of_notMem _ _ _ hc).symm]
    · obtain ⟨φ, hφ⟩ := ih
      obtain ⟨ψ, hψ⟩ :=
        L.coarseEquivalent_smoothedData_update hy v (T.piecewise bent fun _ => false) c
      rw [Function.update_eq_self_iff.2 (Finset.piecewise_eq_of_notMem _ _ _ hc).symm] at hψ
      exact ⟨φ.trans ψ, by rw [← hψ, ← hφ, image_image]; rfl⟩

end Published2.Links.FloerAnalysis
