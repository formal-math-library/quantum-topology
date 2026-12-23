/-
Orientations of orbifolds along connected parts.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FrameDet
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.LiftMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.LocalDiffeomorph

/-!
# Orientations along connected parts

A local diffeomorphism of orbifolds which keeps the orientation of the frames near one point of a
connected part does so on the whole part.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.isPositive_of_isPreconnected`
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X}

/-- The sign of the determinant in the frames is the same for all lifts near a point. -/
private theorem eventually_det_pos_iff (T' : MetricFrame I' X' n) (T : MetricFrame I X n)
    (hj : ∀ x ∈ j.source, ∃ e, OrbifoldSpace.IsLift (I := I) (I' := I') j x e) {x : X'}
    {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} (he : OrbifoldSpace.IsLift j x e) :
    ∀ᶠ y in 𝓝 x, ∀ e₁, OrbifoldSpace.IsLift j y e₁ →
      (0 < (T'.cover.derivMatrix T.cover e₁ (lift y)).det ↔
        0 < (T'.cover.derivMatrix T.cover e (lift x)).det) := by
  have key {x : X'} {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)}
      (he : OrbifoldSpace.IsLift j x e) : ∀ᶠ z in 𝓝 (lift x), z ∈ e.source ∧
        0 < (T'.cover.derivMatrix T.cover e z).det *
          (T'.cover.derivMatrix T.cover e (lift x)).det :=
    (e.open_source.eventually_mem he.lift_mem_source).and
      (((InstantonKnot.MetricFrame.continuousAt_det_derivMatrix he.contMDiffOn he.contMDiffOn_symm
        he.lift_mem_source).mul_const _).eventually_const_lt
          (mul_self_pos.2 (he.det_derivMatrix_ne_zero T' T he.lift_mem_source)))
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 (key he)
  have h1 := (isOpenMap_proj (I := I') (X := X')).image_mem_nhds (hWo.mem_nhds hxW)
  rw [proj_lift] at h1
  filter_upwards [h1]
  rintro _ ⟨z₀, hz₀, rfl⟩ e₁ h₁
  have h2 := (isOpenMap_proj (I := I') (X := X')).image_mem_nhds (key h₁)
  rw [proj_lift] at h2
  obtain ⟨z, hr, hz, z', hz', hzz⟩ :=
    ((mem_closure_iff_frequently.1 (dense_regular z₀)).and_eventually
      ((hWo.eventually_mem hz₀).and (continuous_proj.continuousAt.eventually h2))).exists
  obtain ⟨e₂, h₂⟩ := hj _ (he.proj_mem_source (hW z hz).1)
  have hr' : z' ∈ regular := lift_mem_regular_iff.1 (hzz ▸ lift_mem_regular_iff.2 hr)
  have h3 := he.derivMatrix_eq T' T (hW z hz).1 hr h₂
  have h4 := h₁.derivMatrix_eq T' T hz'.1 hr' (hzz ▸ h₂)
  rw [hzz, ← h3] at h4
  exact (pos_iff_pos_of_mul_pos (h4 ▸ hz'.2)).symm.trans (pos_iff_pos_of_mul_pos (hW z hz).2)

/-- **Orientations** agree on a connected part if they agree near one point. -/
theorem isPositive_of_isPreconnected (hj : ∀ x ∈ j.source, IsLocalDiffeomorphAt I' I j x)
    (hs : IsPreconnected j.source) {s : Set X'} (hso : IsOpen s) (hne : (j.source ∩ s).Nonempty)
    (h : T'.IsPositive T (j.restrOpen s hso)) : T'.IsPositive T j := by
  have hl (x : X') (hx : x ∈ j.source) :
      ∃ e, OrbifoldSpace.IsLift (I := I) (I' := I') j x e := by
    obtain ⟨i, e, he, hi⟩ := hj x hx
    obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.1 (Filter.inter_mem hi (j.open_source.mem_nhds hx))
    exact ⟨_, (he.restrOpen hWo hxW).of_eqOn (fun y hy => (hW hy.2).2) fun y hy => (hW hy.2).1.symm⟩
  let P : Set X' := {x | ∃ e, OrbifoldSpace.IsLift j x e ∧
    0 < (T'.cover.derivMatrix T.cover e (lift x)).det}
  have hP : IsOpen P := isOpen_iff_mem_nhds.2 fun x ⟨e, he, h1⟩ => by
    filter_upwards [eventually_det_pos_iff T' T hl he, j.open_source.mem_nhds he.mem_source]
      with y hy hyj
    obtain ⟨e₁, h₁⟩ := hl y hyj
    exact ⟨e₁, h₁, (hy e₁ h₁).2 h1⟩
  refine isPositive_of_det_pos (hs.subset_of_closure_inter_subset hP (hne.imp fun x hx => ?_) ?_)
  · obtain ⟨e, he, -⟩ := h x hx
    exact ⟨hx.1, e, he.of_eqOn inter_subset_left fun _ _ => rfl, h.det_pos he he.lift_mem_source⟩
  · rintro x ⟨hx, hxj⟩
    obtain ⟨e, he⟩ := hl x hxj
    obtain ⟨y, ⟨e₁, h₁, h1⟩, hy⟩ := ((mem_closure_iff_frequently.1 hx).and_eventually
      (eventually_det_pos_iff T' T hl he)).exists
    exact ⟨e, he, (hy e₁ h₁).1 h1⟩

end FurtherProofs.Orbifold.MetricFrame
