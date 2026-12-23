/-
Self-dual two-forms which are given at the regular points of an end of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Carried
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SmoothUnitForms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TwoForms

/-!
# Self-dual two-forms at the regular points of an end

If a smooth self-dual two-form is given by a smooth one-form at the regular points of an end of a
four-orbifold, then it is so at all points of the end.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.UnitForm.IsSmooth.eq_toFun`
-/

open scoped Manifold Topology
open Set

namespace FurtherProofs.Orbifold

open InstantonKnot (fieldForm)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {w : M → PiLp 2 fun _ : Fin 3 => ℝ}

/-- **A smooth two-form which is given by a smooth one-form** at the regular points of an end is
given by it at all points. -/
theorem SliceDatum.UnitForm.IsSmooth.eq_toFun {N : SliceDatum J} {v : N.UnitForm} (hv : v.IsSmooth)
    {ε R : ℝ} (e : F.EndAt N ε) (hR : 0 ≤ R)
    (hw : (MetricBundle.trivial T ℝ).values.IsSmooth fun x => fieldForm (w x))
    (h : ∀ q : ℝ × N.Slice, R < ε * q.1 → lift (e.map q) ∈ (regular : Set (Cover I M)) →
      w (e.map q) = v.toFun q.2) {p : ℝ × N.Slice} (hp : R < ε * p.1) :
    w (e.map p) = v.toFun p.2 := by
  have h1 := ((e.isIdentification.toIsIdentification.trivial (V := ℝ)).values.isSmoothAt_comp_iff
    ((e.mem_source_map p).2 (hR.trans_lt hp))).2 (hw.isSmoothAt _)
  have h2 : (MetricBundle.trivial N.frame.cylinder ℝ).values.IsSmooth
      fun q => fieldForm (v.toFun q.2) := by
    let G := InstantonKnot.MetricBundle.trivial N.frame.cover ℝ
    have h3 : G.forms.IsSmooth (v.toFun ∘ proj) := hv
    show (InstantonKnot.MetricBundle.trivial N.frame.cover.cylinder ℝ).values.IsSmooth _
    rw [← InstantonKnot.MetricBundle.cylinder_trivial, InstantonKnot.MetricBundle.cylinder_values]
    exact G.isParallel_headForm.isSmooth h3.comp_snd
  have h3 := InstantonKnot.MetricBundle.IsSmoothAt.eq_of_dense h1 (h2.isSmoothAt p) dense_regular ?_
  · simp only [Function.comp_apply, proj_lift] at h3
    exact PiLp.ext fun i => congrArg (fun a : PiLp 2 fun _ : Fin 4 => ℝ => a i.succ) h3
  · have h4 : IsOpen {q : ℝ × N.Slice | R < ε * q.1} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_fst)
    filter_upwards [(h4.preimage continuous_proj).mem_nhds (by rwa [mem_preimage, proj_lift])]
      with y hy hr
    obtain ⟨j, hj⟩ := e.isIdentification.toIsIdentification _
      ((e.mem_source_map _).2 (hR.trans_lt hy))
    refine congrArg fieldForm (h _ hy ?_)
    rw [← hj.apply_lift, hj.mem_regular_iff hj.lift_mem_source]
    exact lift_mem_regular_iff.2 hr

end FurtherProofs.Orbifold
