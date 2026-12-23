/-
Adding marked points to model curves.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.AddMarks
import Canon.Lemmas.StableMappingClass.Moduli.Charts.ModelLimit

/-!
# Adding marked points to model curves

Model curves `D(w)` tend to the stable curve `C` as `w` tends to `0`.  Points of the core that tend
to different points off all discs can be added as marked points: the marked curves converge.

## Main results

* `StableMappingClass.Moduli.CoverDiscs.tendsto_mk_addMarks`.
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n m : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)

/-- **Further marks on model curves.**  If `w` tends to `0` and points `y j` of the core tend to
different points `x j` off all discs, then the model curves `D(w)` with the further marks `y j`
converge to `C` with the further marks `x j`. -/
theorem tendsto_mk_addMarks (hN : ∃ f P r, F.Normalises f P r) {α : Type*} {l : Filter α}
    {w : α → Param F.crit C.nodes n} (hw : ∀ a, ‖w a‖ < 1 / 8) (hlim : Tendsto w l (𝓝 0))
    {x : Fin m → C.carrier} (hx : Injective x) (hs : ∀ j, x j ∉ C.branchSet ∪ range C.mark)
    (hxd : ∀ j s, x j ∉ (F.coord s).symm '' closedBall 0 (3 / 2)) {y : α → Fin m → F.core}
    (hy : ∀ j, Tendsto (fun a => (y a j : C.carrier)) l (𝓝 (x j)))
    {D' : α → StableNodalCurve g (n + m)}
    (hD' : ∀ᶠ a in l, ∃ hy hs, Isomorphic ((F.curve (w a) hN (hw a)).addMarks
      (fun j => F.ofCore (w a) (hw a) (y a j)) hy hs) (D' a)) :
    Tendsto (fun a => StableNodalCurve.Moduli.mk (D' a)) l
      (𝓝 (StableNodalCurve.Moduli.mk (C.addMarks x hx hs))) := by
  obtain ⟨H, hH, hH', -⟩ := F.exists_limitMap
  have hz := F.isModelCurve_base.isCoordinateSystem_modelCoord
  have key : ∀ r, 0 < r → r ≤ 1 / 2 → ∀ ε > (0 : ℝ), ∀ᶠ a in l, IsNearlyWithinBy
      F.isModelCurve_base.modelCoord r ε (F.curve (w a) hN (hw a)) (H (w a) (hw a)) :=
    fun r hr hr' ε hε => (hlim.eventually (hH r hr hr' ε hε)).mono fun a ha =>
      ha (hw a) _ _ _ (isModelCurve_curve hN (hw a))
  refine Moduli.tendsto_mk_addMarks hz (D := fun a => F.curve (w a) hN (hw a))
    (h := fun a => H (w a) (hw a)) (fun r hr ε hε => ?_) hx hs
    (F.isPoleFamily_ofCore hH' (wf := fun a => ⟨w a, hw a⟩) (tendsto_subtype_rng.2 hlim) hxd hy) hD'
  obtain h | h := le_or_gt r (1 / 2)
  · exact key r hr.1 h ε hε
  · exact (key (1 / 2) (by norm_num) le_rfl ε hε).mono fun a ha =>
      IsNearlyWithinBy.change_coordinates hz hz (by norm_num) (by norm_num) hr.1 hr.2
        (fun s => image_mono (closedBall_subset_ball h)) ha

end StableMappingClass.Moduli.CoverDiscs
