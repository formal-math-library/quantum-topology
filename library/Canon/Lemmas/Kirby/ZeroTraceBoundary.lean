/-
The boundary of the trace of a tube, when the trace is a copy of `S² × D²`.
-/
import Canon.Lemmas.Kirby.TraceBoundaryPoints
import Canon.Lemmas.Kirby.TraceManifold
import Canon.Lemmas.Kirby.ZeroTraceUnknot

/-!
# Tubes whose trace is a copy of `S² × D²`

If the trace of a tube of a knot is homeomorphic to `S² × D²`, then the surgered sphere is
homeomorphic to the boundary `S² × S¹`, whose first homology is infinite. So the parallels of
the tube have linking number `0`.

## Main results

* `Kirby.UnknotZeroTrace.sphereLinkingNumber_eq_zero`: a tube whose trace is homeomorphic to
  `S² × D²` has parallels of linking number `0`.
-/

open scoped Manifold Topology
open Metric Set Function Module Topology

noncomputable section

namespace Kirby.UnknotZeroTrace

variable {K : Knot.Link (𝓡 3) (sphere (0 : R4) 1) 1} (T : Knot.Tube K)

/-- The boundary of `S² × D²`. -/
theorem boundary_space :
    TopManifold.boundary 4 Space = {x | ‖x.2.val‖ = 1} := by
  have : Fact (finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  ext ⟨y, v⟩
  have h := TopManifold.mem_boundary_prod_iff' (k := 2) (m := 2) (x := y) (y := v)
    ⟨chartAt R2 y, mem_chart_source _ _⟩
    ⟨chartAt (EuclideanHalfSpace 2) v, mem_chart_source _ _⟩
  rw [TopManifold.boundary_eq_modelBoundary (X := Disc), ← Disc.norm_val_eq_one_iff] at h
  exact h

/-- The boundary `S² × ∂D²` of `S² × D²`. -/
abbrev Bdry : Type := {x : Space // ‖x.2.val‖ = 1}

/-- The boundary is `S² × S¹`. -/
def bdryHomeomorph : Bdry ≃ₜ
    sphere (0 : R3) 1 × sphere (0 : R2) 1 where
  toFun x := (x.1.1, ⟨x.1.2.val, mem_sphere_zero_iff_norm.2 x.2⟩)
  invFun x := ⟨(x.1, toDisc x.2), by
    rw [val_toDisc (mem_sphere_zero_iff_norm.1 x.2.2).le]
    exact mem_sphere_zero_iff_norm.1 x.2.2⟩
  left_inv x := Subtype.ext (Prod.ext rfl (Disc.ext (val_toDisc x.1.2.norm_val_le)))
  right_inv x := Prod.ext rfl (Subtype.ext (val_toDisc (mem_sphere_zero_iff_norm.1 x.2.2).le))
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    (Continuous.subtype_mk (Disc.continuous_val.comp
      (continuous_snd.comp continuous_subtype_val)) _)
  continuous_invFun := Continuous.subtype_mk (continuous_fst.prodMk
    (continuousOn_toDisc.comp_continuous (continuous_subtype_val.comp continuous_snd)
      fun x => sphere_subset_closedBall x.2.2)) fun x => by
    change ‖(toDisc x.2.1).val‖ = 1
    rw [val_toDisc (mem_sphere_zero_iff_norm.1 x.2.2).le]
    exact mem_sphere_zero_iff_norm.1 x.2.2

/-- The boundary model is connected. -/
theorem connectedSpace_bdry : ConnectedSpace Bdry := by
  have hc : ∀ n : ℕ, 2 ≤ n → ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    fun n hn => isConnected_iff_connectedSpace.1 (isConnected_sphere
      (one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; omega)) _ zero_le_one)
  have := hc 3 (by norm_num)
  have := hc 2 le_rfl
  exact bdryHomeomorph.symm.surjective.connectedSpace bdryHomeomorph.symm.continuous

/-- Every point of the boundary model has a chart in `ℝ³`. -/
theorem exists_chart_bdry (x : Bdry) :
    ∃ e : OpenPartialHomeomorph Bdry R3, x ∈ e.source := by
  have : Fact (finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : Fact (finrank ℝ R2 = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨Θ, hΘ⟩ := TopManifold.exists_chart_prod (k := 2) (m := 1)
    ⟨chartAt R2 (bdryHomeomorph x).1, mem_chart_source _ _⟩
    ⟨chartAt (EuclideanSpace ℝ (Fin 1)) (bdryHomeomorph x).2, mem_chart_source _ _⟩
  exact ⟨bdryHomeomorph.toOpenPartialHomeomorph.trans Θ, by simpa using hΘ⟩

/-- The surgered sphere of a tube whose trace is `S² × D²` is the boundary of `S² × D²`. -/
theorem nonempty_homeomorph_bdry (φ : Trace (attachingMap T) ≃ₜ Space) :
    Nonempty (Trace.surgeredSphere (attachingMap T) ≃ₜ Bdry) := by
  have := Trace.compactSpace_boundary_attachingMap T
  have hne := (Trace.connectedSpace_boundary_attachingMap T).toNonempty
  have hcl : IsClosed {x : Space | ‖x.2.val‖ = 1} :=
    isClosed_eq (Disc.continuous_val.comp continuous_snd).norm continuous_const
  have hsub : ∀ z : Trace.surgeredSphere (attachingMap T), ‖(φ z.1).2.val‖ = 1 := fun z => by
    have h := image_surgeredSphere_subset_closure_boundary T φ ⟨z.1, z.2, rfl⟩
    rw [boundary_space, hcl.closure_eq] at h
    exact h
  let ι : Trace.surgeredSphere (attachingMap T) → Bdry := fun z => ⟨φ z.1, hsub z⟩
  have hι : Continuous ι := (φ.continuous.comp continuous_subtype_val).subtype_mk _
  have hinj : Injective ι := fun a b h => Subtype.ext (φ.injective (congrArg Subtype.val h))
  have hopen : IsOpen (range ι) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, rfl⟩
    obtain ⟨e, he⟩ := Trace.exists_openPartialHomeomorph_boundary_attachingMap T z
    obtain ⟨e', he'⟩ := exists_chart_bdry (ι z)
    set U := e.target ∩ e.symm ⁻¹' (ι ⁻¹' e'.source)
    have hU : IsOpen U := e.isOpen_inter_preimage_symm (e'.open_source.preimage hι)
    have hzU : e z ∈ U := ⟨e.map_source he, by simpa [e.left_inv he] using he'⟩
    have hcont : ContinuousOn (e' ∘ ι ∘ e.symm) U :=
      e'.continuousOn.comp (hι.comp_continuousOn (e.continuousOn_symm.mono inter_subset_left))
        fun y hy => hy.2
    have hinjU : InjOn (e' ∘ ι ∘ e.symm) U := fun a ha b hb h =>
      e.symm.injOn ha.1 hb.1 (hinj (e'.injOn ha.2 hb.2 h))
    have hV := Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hU hcont hinjU
    have hsubV : (e' ∘ ι ∘ e.symm) '' U ⊆ e'.target := by
      rintro _ ⟨y, hy, rfl⟩
      exact e'.map_source hy.2
    refine Filter.mem_of_superset ((e'.isOpen_inter_preimage hV).mem_nhds
      ⟨he', e z, hzU, by simp [e.left_inv he]⟩) ?_
    rintro w ⟨hw, y, hy, hyw⟩
    exact ⟨e.symm y, e'.injOn hy.2 hw hyw⟩
  have hsurj : Surjective ι := by
    have := connectedSpace_bdry
    exact range_eq_univ.1 (IsClopen.eq_univ ⟨(isCompact_range hι).isClosed, hopen⟩
      (range_nonempty ι))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ι ⟨hinj, hsurj⟩) hι⟩

/-- A tube whose trace is homeomorphic to `S² × D²` has parallels of linking number `0`. -/
theorem sphereLinkingNumber_eq_zero (φ : Trace (attachingMap T) ≃ₜ Space) :
    (T.corePair 0).sphereLinkingNumber 0 1 = 0 := by
  let T₀ := Knot.SphereTube.tube 0
  have h₀ := Knot.SphereTube.sphereLinkingNumber_corePair_tube 0
  obtain ⟨e⟩ := nonempty_homeomorph_bdry T φ
  obtain ⟨e₀⟩ := nonempty_homeomorph_bdry T₀ traceHomeomorph
  obtain ⟨E⟩ := Trace.nonempty_homologyOne_addEquiv_zmod_of_homeomorph T (Homeomorph.refl _)
  obtain ⟨E'⟩ := Trace.nonempty_homologyOne_addEquiv_zmod_of_homeomorph T₀ (e.trans e₀.symm)
  have h := Nat.card_congr (E.symm.trans E').toEquiv
  rw [Nat.card_zmod, Nat.card_zmod, h₀, Int.natAbs_zero, Int.natAbs_eq_zero] at h
  exact h

end Kirby.UnknotZeroTrace
