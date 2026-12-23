/-
Composites and inverses of isomorphisms of bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Paste
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Extend

/-!
# Composites of isomorphisms of bundles

Isomorphisms of bundles over partial homeomorphisms of orbifolds can be composed and inverted, and
they are given near each point.  Identifications of bundles are covered by the identity.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsCovered.trans`,
  `FurtherProofs.Orbifold.MetricBundle.IsCovered.symm`: composites and inverses.
* `FurtherProofs.Orbifold.MetricBundle.IsCovered.of_forall`: the condition is local.
* `FurtherProofs.Orbifold.MetricBundle.IsIdentification.isCovered`: identifications.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {X'' : Type*}
  [TopologicalSpace X''] [OrbifoldSpace I'' X''] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {T'' : MetricFrame I'' X'' n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}
  {j : OpenPartialHomeomorph X' X} {i : OpenPartialHomeomorph X'' X'} {U : X' → V ≃ₗᵢ[ℝ] V}
  {R : X'' → V ≃ₗᵢ[ℝ] V} {x : X'} {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)}
  {W : Cover I' X' → V ≃ₗᵢ[ℝ] V}

namespace IsCoveredLift

variable (h : F'.IsCoveredLift F j U x e W)
include h

/-- Part of an isomorphism of bundles near the chosen point. -/
theorem restr {s : Set (Cover I' X')} (hs : IsOpen s) (hx : lift x ∈ s) :
    F'.IsCoveredLift F j U x (e.restrOpen s hs) W where
  toIsLift := h.toIsLift.restr hs hx
  isCovered k l _ hy := h.isCovered k l _ hy.1
  apply_eq hy := h.apply_eq hy.1

/-- Only the partial homeomorphism and the maps of the fibres below the lift matter. -/
theorem congr {g : OpenPartialHomeomorph X' X} {U' : X' → V ≃ₗᵢ[ℝ] V} (hg : ∀ y ∈ e.source,
    proj y ∈ g.source ∧ g (proj y) = j (proj y) ∧ U' (proj y) = U (proj y)) :
    F'.IsCoveredLift F g U' x e W where
  toIsLift := h.toIsLift.congr fun y hy => ⟨(hg y hy).1, (hg y hy).2.1⟩
  isCovered := h.isCovered
  apply_eq hy hy' := (h.apply_eq hy hy').trans (hg _ hy).2.2.symm

/-- The inverse of a lift. -/
theorem symm [FiniteDimensional ℝ V] : F.IsCoveredLift F' j.symm (fun y => (U (j.symm y)).symm)
    (j x) e.symm fun y => (W (e.symm y)).symm where
  toIsLift := h.toIsLift.symm
  isCovered := h.isCovered.symm h.contMDiffOn_symm
  apply_eq {y} hy hy' := by
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ e.source, e z = y := ⟨e.symm y, e.map_target hy, e.right_inv hy⟩
    have h1 : z ∈ insert (lift x) regular := hy'.imp
      (fun h2 => e.injOn hz h.lift_mem_source (h2.trans h.apply_lift.symm)) (h.mem_regular_iff hz).1
    rw [e.left_inv hz, h.apply_eq hz h1, h.proj_apply hz, j.left_inv (h.proj_mem_source hz)]

omit h in
/-- Lifts of isomorphisms compose. -/
theorem trans {x : X''} {d : OpenPartialHomeomorph (Cover I'' X'') (Cover I' X')}
    {S : Cover I'' X'' → V ≃ₗᵢ[ℝ] V} (h : F''.IsCoveredLift F' i R x d S)
    (h' : F'.IsCoveredLift F j U (i x) e W) :
    F''.IsCoveredLift F (i.trans j) (fun x => (R x).trans (U (i x))) x (d.trans e)
      fun y => (S y).trans (W (d y)) where
  toIsLift := h.toIsLift.trans h'.toIsLift
  isCovered := h.isCovered.trans h'.isCovered h.contMDiffOn
  apply_eq {y} hy hy' := by
    have h1 : d y ∈ insert (lift (i x)) regular :=
      hy'.imp (fun h2 : y = lift x => by rw [h2, h.apply_lift]) (h.mem_regular_iff hy.1).2
    rw [h.apply_eq hy.1 hy', h'.apply_eq (y := d y) hy.2 h1, h.proj_apply hy.1]

end IsCoveredLift

namespace IsCovered

/-- Isomorphisms compose. -/
theorem trans (h : F''.IsCovered F' i R) (h' : F'.IsCovered F j U) :
    F''.IsCovered F (i.trans j) fun x => (R x).trans (U (i x)) := fun x hx => by
  obtain ⟨d, S, hd⟩ := h x hx.1
  obtain ⟨e, W, he⟩ := h' (i x) hx.2
  exact ⟨_, _, hd.trans he⟩

/-- The inverse of an isomorphism is one. -/
theorem symm [FiniteDimensional ℝ V] (h : F'.IsCovered F j U) :
    F.IsCovered F' j.symm fun y => (U (j.symm y)).symm := fun y hy => by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨j.symm y, j.map_target hy, j.right_inv hy⟩
  obtain ⟨e, W, he⟩ := h x hx
  exact ⟨_, _, he.symm⟩

/-- An isomorphism is one near each point. -/
theorem of_forall (h : ∀ x ∈ j.source, ∃ U', U' =ᶠ[𝓝 x] U ∧ ∃ j' : OpenPartialHomeomorph X' X,
    x ∈ j'.source ∧ j' =ᶠ[𝓝 x] j ∧ F'.IsCovered F j' U') : F'.IsCovered F j U := fun x hx => by
  obtain ⟨U', hU, j', hx', hj, h1⟩ := h x hx
  obtain ⟨e, W, he⟩ := h1 x hx'
  obtain ⟨s, hs, hso, hxs⟩ :=
    eventually_nhds_iff.1 ((j.open_source.eventually_mem hx).and (hj.and hU))
  refine ⟨_, W, (he.restr (hso.preimage continuous_proj) (by rwa [mem_preimage, proj_lift])).congr
    fun y hy => ?_⟩
  obtain ⟨h2, h3, h4⟩ := hs _ hy.2
  exact ⟨h2, h3.symm, h4.symm⟩

end IsCovered

variable [FiniteDimensional ℝ V] [I'.Boundaryless]

/-- An identification of bundles is covered by the identity. -/
theorem IsLift.exists_isCoveredLift (h : F'.IsLift F j x e) :
    ∃ (s : Set (Cover I' X')) (hs : IsOpen s) (W : Cover I' X' → V ≃ₗᵢ[ℝ] V), lift x ∈ s ∧
      F'.IsCoveredLift F j (fun _ => .refl ℝ V) x (e.restrOpen s hs) W := by
  classical
  obtain ⟨A, hA, hA'⟩ := h.exists_transition_index
  have hk := T.cover.mem_source_index (lift (j x))
  have hl := T'.cover.mem_source_index (lift x)
  set k := T.cover.index (lift (j x))
  set l := T'.cover.index (lift x)
  have hA' := eventually_nhdsWithin_iff.1 hA'
  have hn : ∀ᶠ y in 𝓝 (lift x), ∀ p, ‖(A y).toLinearMap p‖ = ‖p‖ := by
    filter_upwards [hA, hA'.eventually_nhds] with y hy hy' p
    have h1 : Tendsto (fun z => ‖A z p‖) (𝓝[regular] y) (𝓝 ‖A y p‖) :=
      ((hy.continuousAt.clm_apply continuousAt_const).norm).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hy', self_mem_nhdsWithin] with z hz hz'
    rw [← hz (.inr hz')]
    simp [InstantonKnot.MetricBundle.transition_apply]
  obtain ⟨s, hs, hso, hxs⟩ := eventually_nhds_iff.1 (hn.and (hA.and (hA'.and
    ((h.tendsto_lift.eventually ((T.cover.isOpen_source k).mem_nhds hk)).and
      ((T'.cover.isOpen_source l).mem_nhds hl)))))
  let W (y : Cover I' X') : V ≃ₗᵢ[ℝ] V := if hy : ∀ p, ‖(A y).toLinearMap p‖ = ‖p‖ then
    (F'.cover.turn l y).trans ((LinearIsometry.toLinearIsometryEquiv ⟨(A y).toLinearMap, hy⟩
      rfl).trans (F.cover.turn k (e y)).symm) else .refl ℝ V
  have hW {y : Cover I' X'} (hy : y ∈ s) (p : V) :
      W y p = (F.cover.turn k (e y)).symm (A y (F'.cover.turn l y p)) := by
    simp only [W, dif_pos (hs y hy).1]
    rfl
  refine ⟨s, hso, W, hxs, h.toIsLift.restr hso hxs, fun k' l' y hy hk' hl' => ?_, fun hy hy' => ?_⟩
  · obtain ⟨-, h1, -, h2, h3⟩ := hs y hy.2
    refine (((F.cover.contMDiffAt_change hk' h2).comp y (h.contMDiffAt hy.1)).clm_comp
      (h1.clm_comp (F'.cover.contMDiffAt_change h3 hl'))).congr_of_eventuallyEq ?_
    filter_upwards [hso.mem_nhds hy.2] with z hz
    refine ContinuousLinearMap.ext fun p => ?_
    show F.cover.turn k' (e z) (W z ((F'.cover.turn l' z).symm p)) = _
    rw [hW hz]
    simp [InstantonKnot.MetricBundle.change_apply]
  · refine LinearIsometryEquiv.ext fun p => ?_
    rw [hW hy.2, ← (hs _ hy.2).2.2.1 hy']
    simp [InstantonKnot.MetricBundle.transition_apply]

/-- **Identifications are covered by the identity.** -/
theorem IsIdentification.isCovered (h : F'.IsIdentification F j) :
    F'.IsCovered F j fun _ => .refl ℝ V := fun x hx => by
  obtain ⟨e, he⟩ := h x hx
  obtain ⟨s, hs, W, -, h1⟩ := he.exists_isCoveredLift
  exact ⟨_, W, h1⟩

end FurtherProofs.Orbifold.MetricBundle
