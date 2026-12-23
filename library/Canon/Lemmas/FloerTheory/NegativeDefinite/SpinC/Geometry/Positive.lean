/-
A reading of orbits which is positive at the end is positive along the orbits.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Lambda.Orientation
import Canon.Lemmas.Manifold.Orientation.Frame

/-!
# Positivity along the orbits

The field and the pushed axes form a continuous frame over the points seen from an end, and an
orientation agrees or disagrees with such a frame locally constantly.  Every point is joined
within this set to a point of time zero, so a reading positive there is positive everywhere.

## Main results

* `FloerTheory.NegativeDefinite.SpinC.OrbitReading.isPositive_of_feet`: the criterion.
-/

open Module Set Filter Function Bundle FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.NegativeDefinite.SpinC

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {Y : Type} [TopologicalSpace Y]
  {T : ∀ x : X, TangentSpace (𝓡∂ 4) x} (R : OrbitReading X Y T)

/-- The orientation of bases continuous near a point compares to `oX` as at the point. -/
theorem eventually_orientation_eq_iff {x₀ : X}
    {v : Fin 4 → ∀ x : X, TangentSpace (𝓡∂ 4) x}
    (hv : ∀ i, ContinuousAt (fun x => (⟨x, v i x⟩ : TangentBundle (𝓡∂ 4) X)) x₀)
    (b₀ : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x₀)) (hb₀ : ∀ i, b₀ i = v i x₀) :
    ∀ᶠ x in 𝓝 x₀, ∀ b : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x), (∀ i, b i = v i x) →
      ((b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oX.toFun x ↔
        (b₀.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oX.toFun x₀) := by
  let e₀ : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := b₀
  let f : X → Fin 4 → EuclideanSpace ℝ (Fin 4) := fun x i =>
    tangentCoordChange (𝓡∂ 4) x x₀ x (v i x)
  have hf : ContinuousAt f x₀ := continuousAt_pi.2 fun i =>
    ((FiberBundle.continuousAt_totalSpace (F := EuclideanSpace ℝ (Fin 4))
      (fun x : X => (⟨x, v i x⟩ : TangentBundle (𝓡∂ 4) X)) (x₀ := x₀)).1 (hv i)).2
  have hone : e₀.det (f x₀) = 1 := by
    rw [show f x₀ = fun i => e₀ i from funext fun i =>
      (tangentCoordChange_self (mem_extChartAt_source x₀)).trans (hb₀ i).symm]
    exact e₀.det_self
  have hdet : ∀ᶠ x in 𝓝 x₀, 0 < e₀.det (f x) :=
    ((Manifold.continuous_basis_det e₀).continuousAt.comp hf).eventually
      (lt_mem_nhds (show (0 : ℝ) < e₀.det (f x₀) by rw [hone]; exact one_pos))
  filter_upwards [hdet, oX.locally_const x₀] with x hx hA b hb
  obtain ⟨A, hA, hAo⟩ := hA
  have e : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) A
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      (b₀.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation := by
    rw [← Basis.orientation_map, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
    refine hx.trans_eq (congrArg b₀.det (funext fun i => ?_))
    simp only [Function.comp_apply, Basis.map_apply, Basis.reindex_apply, finCongr_symm,
      finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, hA, hb]
    rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← e, h, hAo]
  · exact (_root_.Orientation.map _ A).injective (e.trans (h.trans hAo.symm))

namespace OrbitReading

/-- The field and a pushed axis. -/
def frameVector (i : Fin 4) (x : X) : TangentSpace (𝓡∂ 4) x :=
  Fin.cons (α := fun _ => TangentSpace (𝓡∂ 4) x) (T x) (fun k => R.push x (coordBasis k)) i

/-- They form a basis. -/
theorem exists_basis_frameVector {x : X} (hx : x ∈ R.domain) (hT : T x ≠ 0) :
    ∃ b : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x), ∀ i, b i = R.frameVector i x := by
  have hli : LinearIndependent ℝ fun i => R.frameVector i x := by
    refine linearIndependent_finCons.2 ⟨?_, fun h => ?_⟩
    · refine LinearIndependent.of_comp (R.read x).toLinearMap ?_
      rw [show (R.read x).toLinearMap ∘ (fun k => R.push x (coordBasis k)) = ⇑coordBasis from
        funext fun k => R.read_push x hx (coordBasis k)]
      exact coordBasis.linearIndependent
    · obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 h
      have h0 := congrArg (R.read x) hc
      rw [R.read_T x hx, map_sum] at h0
      simp only [map_smul, R.read_push x hx] at h0
      have hc0 := Fintype.linearIndependent_iff.1 coordBasis.linearIndependent c h0
      exact hT (hc.symm.trans (by simp [hc0]))
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hli finrank_euclideanSpace_fin.symm, fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) i⟩

/-- **Positive at the feet is positive along the orbits.** -/
theorem isPositive_of_feet
    (hT : ContinuousOn (fun x => (⟨x, T x⟩ : TangentBundle (𝓡∂ 4) X)) R.domain)
    (hT0 : ∀ x ∈ R.domain, T x ≠ 0)
    (h : ∀ x ∈ R.domain, R.time x = 0 → ∀ b : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x),
      b 0 = T x → (∀ k : Fin 3, b k.succ = R.push x (coordBasis k)) →
        (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oX.toFun x) :
    R.IsPositive oX := by
  classical
  intro x hx b hb0 hbk
  let P : X → Prop := fun z => ∀ b : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) z),
    (∀ i, b i = R.frameVector i z) →
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oX.toFun z
  have hv : ∀ {z}, z ∈ R.domain → ∀ i,
      ContinuousAt (fun z => (⟨z, R.frameVector i z⟩ : TangentBundle (𝓡∂ 4) X)) z :=
    fun {z} hz i => by
    refine Fin.cases ?_ (fun k => ?_) i
    · exact hT.continuousAt (R.isOpen_domain.mem_nhds hz)
    · exact R.continuousAt_push continuousAt_id continuousAt_const hz
  have hloc : ∀ {z₀}, z₀ ∈ R.domain → ∀ᶠ z in 𝓝 z₀, P z ↔ P z₀ := fun {z₀} hz₀ => by
    obtain ⟨b₀, hb₀⟩ := R.exists_basis_frameVector hz₀ (hT0 z₀ hz₀)
    filter_upwards [eventually_orientation_eq_iff (oX := oX) (hv hz₀) b₀ hb₀,
      R.isOpen_domain.mem_nhds hz₀] with z hz hzd
    obtain ⟨bz, hbz⟩ := R.exists_basis_frameVector hzd (hT0 z hzd)
    refine ⟨fun hP b hb => ?_, fun hP b hb => (hz b hb).2 (hP b₀ hb₀)⟩
    have e : b = b₀ := Basis.eq_of_apply_eq fun i => (hb i).trans (hb₀ i).symm
    exact e ▸ (hz bz hbz).1 (hP bz hbz)
  have hmem : ∀ t ∈ Icc (0 : ℝ) (R.time x), R.point t (R.base x) ∈ R.domain := fun t ht =>
    (R.point_mem x hx t ht).1
  have hpath : ContinuousOn (fun t => R.point t (R.base x)) (Icc 0 (R.time x)) :=
    R.continuousOn_point.comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht => ⟨x, hx, rfl, ht⟩
  have hc : ContinuousOn (fun t => decide (P (R.point t (R.base x)))) (Icc 0 (R.time x)) :=
    fun t ht => continuousWithinAt_const.congr_of_eventuallyEq (by
      filter_upwards [(hpath t ht).eventually (hloc (hmem t ht))] with u hu
      exact decide_eq_decide.2 hu) rfl
  have ht0 := R.time_nonneg x hx
  have hP : P (R.point 0 (R.base x)) := fun b hb =>
    h _ (hmem 0 (left_mem_Icc.2 ht0)) (R.point_mem x hx 0 (left_mem_Icc.2 ht0)).2.2 b (hb 0)
      fun k => hb k.succ
  have hPx := decide_eq_decide.1
    (isPreconnected_Icc.constant hc (left_mem_Icc.2 ht0) (right_mem_Icc.2 ht0))
  rw [R.point_time x hx] at hPx
  exact (hPx.1 hP) b fun i => Fin.cases hb0 hbk i

end OrbitReading

end FloerTheory.NegativeDefinite.SpinC

end
