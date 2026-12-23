/-
The tracks of the marked points of a marked surface.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Sum

/-!
# Pushed points

## Main results

* `FurtherTheory.GraphHQFT.MarkedSurface.exists_pushed_point`: the tracks of a marked point are the
  homotopy classes of paths from a base point to a point pushed from it, and their elements are
  conjugate.
-/

open Set Topology

namespace FurtherTheory.GraphHQFT

/-- **The tracks of a marked point.**  Of the base points of a marked surface exactly one, `p`, is
joined to the marked point `a`.  The tracks of `a` are the homotopy classes of paths, off the marked
points, from `p` to a point `b` that is pushed from `a` in its tangent direction, as little as one
likes.  Each track `γ` has an element `μ γ` of the fundamental group at `p`, the class of a loop
that runs along `γ`, once around `a` and back, and `μ (β γ) = β (μ γ) β⁻¹`. -/
theorem MarkedSurface.exists_pushed_point {X : Type*} [TopologicalSpace X] {x : X}
    (M : MarkedSurface X x) (a : M.marks) {U : Set M.M}
    (hU : U ∈ approach (a : M.M) (M.direction a)) :
    ∃ (p : M.Point) (b : ↥M.marksᶜ) (E : Path.Homotopic.Quotient p.1 b ≃ M.Track p a)
      (μ : M.Track p a → M.Loop p), (∀ q, Nonempty (M.Track q a) ↔ q = p) ∧ (b : M.M) ∈ U ∧
      (∀ (β : M.Loop p) δ, E (β.trans δ) = (E δ).comp β) ∧
      (∀ γ : M.Arrival p a, γ.IsMeridian (μ γ.track)) ∧
      ∀ (β : M.Loop p) γ, μ (γ.comp β) = (β.trans (μ γ)).trans β.symm := by
  have := nhdsGT_neBot (0 : ℝ)
  obtain ⟨r, hr⟩ := exists_isSmall a
  obtain ⟨ε, hεU, hε⟩ :=
    (((tendsto_shift hr).eventually_mem hU).and (Ioo_mem_nhdsGT hr.1)).exists
  obtain ⟨p, ⟨γ⟩⟩ := M.exists_track a
  exact ⟨p, pushed hr hε, .ofBijective _ (Track.ofPath_bijective hr hε), Track.meridian,
    fun q => ⟨fun ⟨δ⟩ => δ.point_eq γ, fun h => h ▸ ⟨γ⟩⟩, hεU, Track.ofPath_trans hr hε,
    fun _ => Track.isMeridian_iff.2 rfl, Track.meridian_comp⟩

end FurtherTheory.GraphHQFT
