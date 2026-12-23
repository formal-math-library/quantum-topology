/-
The slices of forms on a cylindrical end as forms of the bundle of the limit.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.GaugeAnalysis.WebCompactForm
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Marked
import Canon.Lemmas.GaugeAnalysis.WebRegularChart

/-!
# Slices on a cylindrical end

A change of charts of a 3-dimensional bifold gives one of the charts of a product end, constant in
time.  So where a bundle on the end is constant in time with the changes of frames of a bundle `P`,
the slices of a connection are connections of `P` and those of a 1-form are 1-forms of `P`.

## Main results

* `GaugeAnalysis.WebCobordismIndex.isLift_index`: lifts on an end.
* `GaugeAnalysis.WebCobordismIndex.isOneForm_slice`, `GaugeAnalysis.WebCobordismIndex.isConnection_slice`.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel

noncomputable section

namespace GaugeAnalysis.WebCobordismIndex

open GaugeAnalysis.WebProductCylinder (isFree_map jacobian_joinTime pderiv_spaceProj joinTime_spaceProj
  spaceProj_joinTime)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S₄ : Set (ℝ × M)} {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄} {S : Set M}
  {A₃ : BifoldAtlas 3 I M S} {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {T : Set ℝ}
  (e : ProductEnd g g₃ T)

/-- Time and place in a product chart. -/
theorem mem_domain_joinTime {i : A₃.Index} {t : ℝ} (ht : t ∈ T) {x : Coord 3}
    (hx : x ∈ A₃.domain i) : joinTime t x ∈ A.domain (e.index i) := by
  rw [e.domain_index]
  exact ⟨ht, (spaceProj_joinTime t x).symm ▸ hx⟩

/-- A change of the charts of space is one of the charts of the end, constant in time. -/
theorem isLift_index (hT : IsOpen T) {i j : A₃.Index} {V : Set (Coord 3)}
    {ψ : Coord 3 → Coord 3} (hl : A₃.IsLift i j V ψ) :
    A.IsLift (e.index i) (e.index j) {z | z 0 ∈ T ∧ spaceProj z ∈ V}
      fun z => joinTime (z 0) (ψ (spaceProj z)) := by
  refine ⟨(hT.preimage (PiLp.continuous_apply 2 _ (0 : Fin 4))).inter
      (hl.1.preimage spaceProj.continuous), fun z hz => ?_,
    fun z hz => mem_domain_joinTime e hz.1 (hl.2.2.1 hz.2), ?_, fun z hz => ?_⟩
  · rw [← joinTime_spaceProj z]
    exact mem_domain_joinTime e hz.1 (hl.2.1 hz.2)
  · exact contDiff_joinTime.comp_contDiffOn ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2)
      (E := fun _ : Fin 4 => ℝ)).contDiffOn.prodMk
        (hl.2.2.2.1.comp spaceProj.contDiff.contDiffOn fun _ hz => hz.2))
  · exact (e.chart_index j _ hz.1 _ (hl.2.2.1 hz.2)).trans
      ((congrArg (Prod.mk (z 0)) (hl.2.2.2.2 _ hz.2)).trans
        ((e.chart_index i _ hz.1 _ (hl.2.1 hz.2)).symm.trans
          (congrArg (A.chart (e.index i)) (joinTime_spaceProj z))))

/-- A free point of space gives free points of the end. -/
theorem isFree_joinTime {i : A₃.Index} {x : Coord 3} (hx : IsFree (A₃.axes i) x) (t : ℝ) :
    IsFree (A.axes (e.index i)) (joinTime t x) := by
  rw [e.axes_index]
  exact isFree_map.2 ((spaceProj_joinTime t x).symm ▸ hx)

variable {U₄ w₄ : Set (ℝ × M)} (c : MarkedConnection A U₄ w₄) {P : BifoldBundle A₃}
  (hfr : ∀ i j x y, A₃.IsRegularPoint i x → A₃.IsRegularPoint j y →
    A₃.chart i x = A₃.chart j y → ∀ t ∈ T,
      c.bundle.transition (e.index i) (e.index j) (timeCons t x) (timeCons t y) =
        P.transition i j x y)

include hfr in
/-- Along a change of charts of space the bundle on the end has the changes of frames of `P`. -/
theorem transition_lift {i j : A₃.Index} {V : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hl : A₃.IsLift i j V ψ) {x : Coord 3} (hx : x ∈ V) (hf : IsFree (A₃.axes i) x) {t : ℝ}
    (ht : t ∈ T) :
    c.bundle.transition (e.index i) (e.index j) (joinTime t x) (joinTime t (ψ x)) =
      P.transition i j x (ψ x) :=
  hfr i j x (ψ x) ⟨hl.2.1 hx, hf⟩
    (isRegularPoint_of_chart_eq ⟨hl.2.1 hx, hf⟩ (hl.2.2.1 hx) (hl.2.2.2.2 x hx).symm)
    (hl.2.2.2.2 x hx).symm t ht

/-- The components of the slice at the time `t` in the end's chart. -/
theorem slice_apply (u : FrameOneForm A) (t : ℝ) (i : A₃.Index) (x : Coord 3) (μ : Fin 3) :
    e.slice u t i x μ = u (e.index i) (joinTime t x) μ.succ := rfl

/-- The slice of a smooth form is smooth in space. -/
theorem contDiffOn_slice {u : FrameOneForm A} {ν : Fin 4} {i : A₃.Index}
    (hu : ContDiffOn ℝ ∞ (fun z => u (e.index i) z ν) (A.domain (e.index i))) {t : ℝ}
    (ht : t ∈ T) :
    ContDiffOn ℝ ∞ (fun x => u (e.index i) (joinTime t x) ν) (A₃.domain i) :=
  hu.comp (contDiff_joinTime.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
    fun _ hx => mem_domain_joinTime e ht hx

include hfr in
/-- The slices of a 1-form of the bundle on the end are 1-forms of `P`. -/
theorem isOneForm_slice (hT : IsOpen T) {u : FrameOneForm A} (hu : c.bundle.IsOneForm u) {t : ℝ}
    (ht : t ∈ T) : P.IsOneForm (e.slice u t) := by
  refine ⟨fun i μ => contDiffOn_slice e (hu.1 (e.index i) μ.succ) ht, fun i x hx => ?_,
    fun i x μ => hu.2.2.1 _ _ _, fun i j V ψ hl r hr hf μ => ?_⟩
  · refine funext fun μ => congrFun (hu.2.1 (e.index i) (timeCons t x) fun h => hx ?_) μ.succ
    rw [e.domain_index] at h
    exact (spaceProj_joinTime t x) ▸ h.2
  · have hr' : joinTime t r ∈ {z : Coord 4 | z 0 ∈ T ∧ spaceProj z ∈ V} :=
      ⟨ht, (spaceProj_joinTime t r).symm ▸ hr⟩
    have hd : DifferentiableAt ℝ ψ (spaceProj (joinTime t r)) :=
      (spaceProj_joinTime t r).symm ▸
        (hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hr)).differentiableAt (by simp)
    have h := hu.2.2.2 _ _ _ _ (isLift_index e hT hl) _ hr' (isFree_joinTime e hf t) μ.succ
    simp only [jacobian_joinTime hd, Fin.sum_univ_succ (n := 3), spaceProj_joinTime,
      show joinTime t r 0 = t from rfl, transition_lift e c hfr hl hr hf ht] at h
    simpa [blockOne, slice_apply, zero_smul_end] using h

include hfr in
/-- The slices of the connection on the end are connections of `P`. -/
theorem isConnection_slice (hT : IsOpen T) {t : ℝ} (ht : t ∈ T) :
    P.IsConnection (e.slice c.form t) := by
  have hB := c.isConnection
  refine ⟨fun i μ => contDiffOn_slice e (hB.1 (e.index i) μ.succ) ht, fun i x hx => ?_,
    fun i x μ => hB.2.2.1 _ _ _, fun i j V ψ hl r hr hf μ => ?_⟩
  · refine funext fun μ => congrFun (hB.2.1 (e.index i) (timeCons t x) fun h => hx ?_) μ.succ
    rw [e.domain_index] at h
    exact (spaceProj_joinTime t x) ▸ h.2
  · have hr' : joinTime t r ∈ {z : Coord 4 | z 0 ∈ T ∧ spaceProj z ∈ V} :=
      ⟨ht, (spaceProj_joinTime t r).symm ▸ hr⟩
    have hd : DifferentiableAt ℝ ψ (spaceProj (joinTime t r)) :=
      (spaceProj_joinTime t r).symm ▸
        (hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hr)).differentiableAt (by simp)
    have hev : (fun z : Coord 4 => c.bundle.transition (e.index i) (e.index j) z
        (joinTime (z 0) (ψ (spaceProj z)))) =ᶠ[𝓝 (joinTime t r)]
          fun z => P.transition i j (spaceProj z) (ψ (spaceProj z)) := by
      filter_upwards [(isLift_index e hT hl).1.mem_nhds hr',
        ((GaugeAnalysis.isOpen_setOf_isFree (A₃.axes i)).preimage spaceProj.continuous).mem_nhds
          (show IsFree (A₃.axes i) (spaceProj (joinTime t r)) from
            (spaceProj_joinTime t r).symm ▸ hf)] with z hz hz'
      have := transition_lift e c hfr hl hz.2 hz' hz.1
      rwa [joinTime_spaceProj] at this
    have hP : DifferentiableAt ℝ (fun y => P.transition i j y (ψ y))
        (spaceProj (joinTime t r)) := by
      rw [spaceProj_joinTime]
      obtain ⟨K, hK, hKe⟩ := P.exists_extension _ _ _ _ hl
      refine ((hK.contDiffAt (hl.1.mem_nhds hr)).differentiableAt
        (by simp)).congr_of_eventuallyEq ?_
      filter_upwards [hl.1.mem_nhds hr, (GaugeAnalysis.isOpen_setOf_isFree _).mem_nhds hf] with y hy hy'
        using (hKe y hy hy').symm
    have h := hB.2.2.2 _ _ _ _ (isLift_index e hT hl) _ hr' (isFree_joinTime e hf t) μ.succ
    have hp : pderiv μ.succ (fun z : Coord 4 => c.bundle.transition (e.index i) (e.index j) z
        (joinTime (z 0) (ψ (spaceProj z)))) (joinTime t r) =
          pderiv μ (fun y => P.transition i j y (ψ y)) r := by
      rw [pderiv, hev.fderiv_eq, ← pderiv, (pderiv_spaceProj hP).2 μ, spaceProj_joinTime]
    simp only [hp, jacobian_joinTime hd, Fin.sum_univ_succ (n := 3), spaceProj_joinTime,
      show joinTime t r 0 = t from rfl, transition_lift e c hfr hl hr hf ht] at h
    simpa [blockOne, slice_apply, zero_smul_end] using h

end GaugeAnalysis.WebCobordismIndex

end
