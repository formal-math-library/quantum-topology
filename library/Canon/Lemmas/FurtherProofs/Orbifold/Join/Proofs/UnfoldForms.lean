/-
Two-forms on the join of a cylinder without the ring.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.AreaForm
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Unfold
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.PartForms

/-!
# Two-forms on the join without the ring

## Main result

* `FurtherProofs.Orbifold.Join.IsUnfolding.isPulledBackAt`
-/

open scoped Manifold Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (far)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {S Y Z : Type}
  [TopologicalSpace S] [CompactSpace S] [OrbifoldSpace J S] [TopologicalSpace Y] [T2Space Y]
  [OrbifoldSpace (𝓡 3) Y]
  [TopologicalSpace Z] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) Z] {T : MetricFrame (𝓡 3) Y 3}
  {TS : MetricFrame J S 2} {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) Z 4}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {i : OpenPartialHomeomorph (ℝ × Y) Z}
  {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z} {α : ℝ × Y → Matrix (Fin 4) (Fin 4) ℝ}
  {α₀ : Z → Matrix (Fin 4) (Fin 4) ℝ}

/-- **The two-form** on the join without the ring is that of the cylinder. -/
theorem IsUnfolding.isPulledBackAt {e : OpenPartialHomeomorph Z (ℝ × Y)}
    (he : IsUnfolding u i r e) (heT : T₀.IsPositive T.cylinder e) (hiT : T.cylinder.IsPositive T₀ i)
    (hu : IsPair u) (huT : ∀ o, TS.cylinder.cylinder.IsPositive T.cylinder (tube (u o)))
    (hS : ∀ s : S, lift s ∈ (regular : Set (Cover J S))) (hα : T.cylinder.IsOrientingForm α)
    (hαu : ∀ o p, IsPulledBackAt TS.cylinder.cylinder T.cylinder (tube (u o)) α p areaForm)
    (hα₀ : T₀.IsOrientingForm α₀)
    (hαi : ∀ p ∈ i.source, IsPulledBackAt T.cylinder T₀ i α₀ p (α p)) {z : Z} (hz : z ∈ e.source) :
    IsPulledBackAt T₀ T.cylinder e α z (α₀ z) := by
  obtain ⟨q, hq, rfl⟩ := i.image_source_eq_target.ge (he.source_eq.le hz)
  have h1 := (hαi q hq).symm hq hiT hα₀
  have h2 := i.symm.continuousAt (i.map_source hq)
  rw [ContinuousAt, i.left_inv hq] at h2
  have h3 : ∀ᶠ z in 𝓝 (i q), z ∈ i.target := i.open_target.mem_nhds (i.map_source hq)
  have hts (o) : (tube (u o)).source = univ :=
    eq_univ_of_forall fun p => ⟨mem_univ _, hu.source_eq o ▸ mem_univ p.2⟩
  have h4 (o) {p} : p ∈ (tube (u o)).source := (hts o).ge (mem_univ p)
  by_cases h5 : ∃ o p, tube (u o) p = q
  · obtain ⟨o, p, rfl⟩ := h5
    -- the map of the tube, which keeps the coordinate in `S`
    set g := (tube (u o)).trans (i.trans (e.trans (tube (u o)).symm))
    have h6 {p} (hp : tube (u o) p ∈ i.source) : ∃ p', p'.2.2 = p.2.2 ∧
        tube (u o) p' = e (i (tube (u o) p)) := by
      rcases he.apply_left _ hp with h7 | ⟨o', p₁, p₁', -, -, h7, h8, h9⟩
      · exact ⟨p, rfl, h7.symm⟩
      · obtain ⟨rfl, rfl⟩ := hu.tube_eq_iff.1 h8
        exact ⟨p₁', h7, h9⟩
    have h7 {p} (hp : tube (u o) p ∈ i.source) : p ∈ g.source ∧ (g p).2.2 = p.2.2 ∧
        tube (u o) (g p) = e (i (tube (u o) p)) := by
      obtain ⟨p', h8, h9⟩ := h6 hp
      have h10 : g p = p' := (congrArg (tube (u o)).symm h9.symm).trans ((tube (u o)).left_inv (h4 o))
      refine ⟨⟨h4 o, hp, he.source_eq.ge (i.map_source hp), ?_⟩, h10 ▸ h8, h10 ▸ h9⟩
      exact (congrArg (· ∈ (tube (u o)).target) h9).mp ((tube (u o)).map_source (h4 o))
    have h8 : IsPulledBackAt TS.cylinder.cylinder TS.cylinder.cylinder g (fun _ => areaForm) p
        areaForm := isPulledBackAt_areaForm hS
      ((huT o).trans (hiT.trans (heT.trans (huT o).symm))) (h7 hq).1 <| by
        filter_upwards [(tube (u o)).continuousAt (h4 o) |>.eventually_mem
          (i.open_source.mem_nhds hq)] with p hp using (h7 hp).2.1
    have h9 : (tube (u o)).symm (tube (u o) p) = p := (tube (u o)).left_inv (h4 o)
    have h10 : IsPulledBackAt T.cylinder T.cylinder ((tube (u o)).symm.trans (g.trans (tube (u o))))
        α (tube (u o) p) (α (tube (u o) p)) :=
      ((hαu o p).symm (b := fun _ => areaForm) (h4 o) (huT o) hα).trans
        (h9.symm ▸ h8.trans (b := fun _ => areaForm) (hαu o (g p)))
    have h11 : i.symm (i (tube (u o) p)) = tube (u o) p := i.left_inv hq
    refine (h1.trans (h11.symm ▸ h10)).congr hz ?_
    filter_upwards [h3, h2.eventually_mem ((tube (u o)).open_target.mem_nhds
      ((tube (u o)).map_source (h4 o)))] with z hz hz'
    have h12 := (tube (u o)).right_inv hz'
    have h13 := (h7 ((congrArg (· ∈ i.source) h12).mpr (i.map_target hz))).2.2
    rw [h12, i.right_inv hz] at h13
    exact h13.symm
  · refine h1.congr hz ?_
    have h6 : IsClosed (⋃ o, tube (u o) '' {p | ‖toPlane p‖ ≤ far}) := by
      refine isClosed_iUnion_of_finite fun o => (IsCompact.image_of_continuousOn ?_
        ((tube (u o)).continuousOn.mono fun p _ => h4 o)).isClosed
      convert isCompact_preimage_toPlane (X := S) (isCompact_closedBall 0 far) using 1
      ext p
      simp
    have h7 : q ∉ ⋃ o, tube (u o) '' {p | ‖toPlane p‖ ≤ far} := fun h =>
      have ⟨o, p, _, hp⟩ := mem_iUnion.1 h
      h5 ⟨o, p, hp⟩
    filter_upwards [h3, h2.eventually_mem (h6.isOpen_compl.mem_nhds h7)] with z hz hz'
    have h8 := (he.apply_left _ (i.map_target hz)).resolve_right
      fun ⟨o, p, _, hp, _, _, h9, _⟩ => hz' (mem_iUnion.2 ⟨o, p, hp.le, h9⟩)
    rwa [i.right_inv hz] at h8

end FurtherProofs.Orbifold.Join
