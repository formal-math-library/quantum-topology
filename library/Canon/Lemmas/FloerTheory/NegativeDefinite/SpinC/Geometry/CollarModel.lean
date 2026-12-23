/-
The trace model of two collars with the same lines.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.CollarReading

/-!
# The trace model of two collars

Two collars with the same lines, with frames of their ends, give a field with one zero and its
readings from both ends.

## Main definitions

* `FloerTheory.NegativeDefinite.SpinC.OrbitCollars.traceModel`: the trace model.

## Main results

* `OrbitCollars.lower_apply_bottom`, `OrbitCollars.upper_apply_bottom`: the model on the ends.
-/

open Set Filter Function Topology Manifold Bundle FloerAnalysis.SpinClass
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.NegativeDefinite.SpinC

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

/-- The orbits seen from an end for the opposite field. -/
def OrbitReading.ofNeg {Y : Type} [TopologicalSpace Y] {T T' : ∀ x : X, TangentSpace (𝓡∂ 4) x}
    (R : OrbitReading X Y T) (h : ∀ x ∈ R.domain, T' x = -T x) : OrbitReading X Y T' :=
  { R with
    read_T := fun x hx => by rw [h x hx, map_neg, R.read_T x hx, neg_zero]
    exists_eq_add := fun x hx w => by
      obtain ⟨c, hc⟩ := R.exists_eq_add x hx w
      exact ⟨-c, by rw [h x hx, neg_smul, smul_neg, neg_neg, ← hc]⟩ }

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

namespace OrbitCollars

variable (D : OrbitCollars X M N) [Nonempty M] [Nonempty N]

omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [Nonempty M]
  [Nonempty N] in
/-- The missing point is on no orbit. -/
theorem centre_notMem_domain : D.centre ∉ D.domain :=
  fun h => h.elim D.centre_notMem.1 fun ⟨_, _, hq⟩ => D.centre_notMem.2 ⟨_, hq⟩

variable [CompactSpace M] [CompactSpace N] [T2Space X]
  {eM : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  (heM : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ eM univ)
  {eN : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  (heN : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ eN univ)

/-- The change of frame along the exterior. -/
def crossFrame (eM : Fin 3 → (y : M) → TangentSpace (𝓡 3) y) (y : M) : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
  LinearMap.toContinuousLinearMap ((frameMap heN (D.across y)).comp
    ((mfderiv (𝓡 3) (𝓡 3) D.across y).comp (frameInv eM y)).toLinearMap)

include heM in
omit [Nonempty M] [CompactSpace M] [CompactSpace N] [T2Space X] in
/-- The change of frame is continuous off the core. -/
theorem continuousOn_crossFrame : ContinuousOn (D.crossFrame heN eM) D.coreᶜ := by
  refine continuousOn_clm_apply.2 fun u y hy => ContinuousAt.continuousWithinAt ?_
  have h := ContinuousAt.comp (g := fun v : TangentBundle (𝓡 3) N => frameMap heN v.1 v.2)
    (f := fun z => (⟨D.across z, mfderiv (𝓡 3) (𝓡 3) D.across z (frameVector eM z u)⟩ :
      TangentBundle (𝓡 3) N)) (continuous_frameMap heN).continuousAt
    (D.continuousAt_mfderiv_across heM continuousAt_id continuousAt_const hy)
  refine h.congr (Eventually.of_forall fun z => ?_)
  show frameMap heN (D.across z) (mfderiv (𝓡 3) (𝓡 3) D.across z (frameVector eM z u)) =
    frameMap heN (D.across z) (mfderiv (𝓡 3) (𝓡 3) D.across z (frameInv eM z u))
  rw [frameInv_apply]

/-- **The trace model of two collars and frames of the ends.** -/
def traceModel : TraceModel X M N where
  T x := (D.velocity x : TangentSpace (𝓡∂ 4) x)
  centre := D.centre
  isInterior_centre := D.isInterior_centre
  continuousOn_T := D.continuousOn_velocity
  T_ne_zero _ hx := D.velocity_ne_zero hx
  lower := D.reading heM
  upper := (D.symm.reading heN).ofNeg fun _ hx => D.velocity_eq_neg_symm fun h =>
    D.symm.centre_notMem_domain (h ▸ hx)
  centre_notMem := ⟨D.centre_notMem_domain, D.symm.centre_notMem_domain⟩
  mem_or x hx := (D.mem_or x hx).imp Or.inl Or.inl
  core := D.core
  mem_upper_iff _ hx := D.mem_symm_domain_iff hx
  isClosed_core := D.isClosed_core
  across := D.across
  base_eq _ hx := (D.foot_symm hx.1 hx.2).2.1
  length y := orbitLength (D.ratio y)
  time_add _ hx := (D.foot_symm hx.1 hx.2).2.2
  length_pos _ hy := orbitLength_pos (D.ratio_pos hy)
  continuousOn_length _ hy := (continuousAt_orbitLength_comp D.continuous_ratio.continuousAt
    (D.ratio_pos hy)).continuousWithinAt
  point_length _ _ _ ht := D.orbitPointAt_spec ⟨ht.1, fun _ => ht.2⟩
  length_long y hy n := by
    have h : Tendsto D.ratio (𝓝 y) (𝓝 0) :=
      D.ratio_eq_zero.2 hy ▸ D.continuous_ratio.continuousAt
    filter_upwards [h.eventually (eventually_lt_orbitLength n)] with y' h' hy'
    exact h' (D.ratio_pos hy')
  length_long_upper x hx n := by
    obtain ⟨hu, hl⟩ := hx
    rcases hu with ⟨⟨s', z⟩, rfl⟩ | ⟨⟨s, y⟩, -, rfl⟩
    · have hz : z ∈ D.symm.core := by_contra fun hz => hl (Or.inr ⟨(s', z), ⟨mem_univ _, hz⟩, rfl⟩)
      have hd : D.high (s', z) ∈ D.symm.domain := Or.inl ⟨_, rfl⟩
      have h0 : Tendsto (fun x => D.symm.ratio (D.symm.foot x)) (𝓝 (D.high (s', z))) (𝓝 0) := by
        have h := (D.symm.continuous_ratio.continuousAt.comp
          (D.symm.contMDiffAt_foot hd).continuousAt).tendsto
        rwa [comp_apply, show D.symm.foot (D.high (s', z)) = z from (D.symm.foot_low s' z).1,
          D.symm.ratio_eq_zero.2 hz] at h
      set τ := D.symm.orbitTimeAt (D.high (s', z))
      filter_upwards [h0.eventually (eventually_lt_orbitLength (n + (τ + 1))),
        D.symm.isOpen_domain.mem_nhds hd,
        (D.symm.continuousOn_orbitTimeAt.continuousAt (D.symm.isOpen_domain.mem_nhds hd)).eventually
          (eventually_lt_nhds (lt_add_one τ))] with x' h1 h2 h3 h4
      obtain ⟨hc, hf, ht⟩ := D.foot_symm h4 h2
      have hr := (D.across_symm hc).2.2
      rw [hf] at h1
      rw [hr] at h1
      show n < D.orbitTimeAt x'
      linarith [h1 (D.ratio_pos hc)]
    · exact absurd (Or.inl ⟨_, rfl⟩) hl
  transfer := D.crossFrame heN eM
  continuousOn_transfer := D.continuousOn_crossFrame heM heN
  read_eq x hx (w : EuclideanSpace ℝ (Fin 4)) := by
    have hc := (D.foot_symm hx.1 hx.2).1
    have e : D.symm.foot =ᶠ[𝓝 x] D.across ∘ D.foot := by
      filter_upwards [D.isOpen_domain.mem_nhds hx.1, D.symm.isOpen_domain.mem_nhds hx.2]
        with x' h1 h2
      exact (D.foot_symm h1 h2).2.1
    have h := e.mfderiv_eq (I := 𝓡∂ 4) (I' := 𝓡 3)
    rw [mfderiv_comp x ((D.contMDiffAt_across hc).mdifferentiableAt (by simp))
      ((D.contMDiffAt_foot hx.1).mdifferentiableAt (by simp))] at h
    show D.symm.readAlong heN x w = D.crossFrame heN eM (D.foot x) (D.readAlong heM x w)
    rw [readAlong_apply, (D.foot_symm hx.1 hx.2).2.1, h, readAlong_apply, frameMap_apply heM]
    show frameMap heN _ (mfderiv (𝓡 3) (𝓡 3) D.across (D.foot x) _) =
      frameMap heN _ (mfderiv (𝓡 3) (𝓡 3) D.across (D.foot x)
        (frameInv eM (D.foot x) (frameCoord heM (D.foot x) _)))
    rw [frameInv_apply, frameVector_frameCoord heM]
    rfl

/-- The model on the end `M`: foot, time, field and reading. -/
theorem lower_apply_bottom (y : M) :
    D.low (halfLineMk 0, y) ∈ (D.traceModel heM heN).lower.domain ∧
      (D.traceModel heM heN).lower.base (D.low (halfLineMk 0, y)) = y ∧
      (D.traceModel heM heN).lower.time (D.low (halfLineMk 0, y)) = 0 ∧
      (D.traceModel heM heN).T (D.low (halfLineMk 0, y)) = D.lowVector (halfLineMk 0, y) 1 0 ∧
      ∀ u, (D.traceModel heM heN).lower.read (D.low (halfLineMk 0, y))
        (mfderiv (𝓡 3) (𝓡∂ 4) (fun z => D.low (halfLineMk 0, z)) y (frameVector eM y u)) = u := by
  obtain ⟨h1, h2⟩ := D.foot_low (halfLineMk 0) y
  refine ⟨Or.inl ⟨_, rfl⟩, h1, ?_, ?_, fun u => ?_⟩
  · show D.orbitTimeAt _ = 0
    rw [h2, halfLineCoord_mk_of_nonneg le_rfl, orbitTime_zero]
  · show D.velocity _ = _
    rw [velocity_low, halfLineCoord_mk_of_nonneg le_rfl]
    simp [orbitSpeed]
  · show D.readAlong heM _ _ = u
    have hc : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ fun z : M => D.low (halfLineMk 0, z) :=
      D.isLocalDiffeomorph_low.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    have h := mfderiv_comp y
      ((D.contMDiffAt_foot (Or.inl ⟨(halfLineMk 0, y), rfl⟩)).mdifferentiableAt
      (by simp)) (hc.mdifferentiableAt (x := y) (by simp))
    rw [show D.foot ∘ (fun z => D.low (halfLineMk 0, z)) = id from
      funext fun z => (D.foot_low _ z).1] at h
    refine (D.readAlong_apply heM _ _).trans ?_
    rw [h1]
    refine Eq.trans (congrArg (frameMap heM y) ?_)
      ((frameMap_apply heM y _).trans (frameCoord_frameVector heM y u))
    rw [mfderiv_id] at h
    exact (congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
      A (frameVector eM y u)) h).symm

/-- The model on the end `N`: foot, time, field and reading. -/
theorem upper_apply_bottom (z : N) :
    D.high (halfLineMk 0, z) ∈ (D.traceModel heM heN).upper.domain ∧
      (D.traceModel heM heN).upper.base (D.high (halfLineMk 0, z)) = z ∧
      (D.traceModel heM heN).upper.time (D.high (halfLineMk 0, z)) = 0 ∧
      (D.traceModel heM heN).T (D.high (halfLineMk 0, z)) =
        -D.symm.lowVector (halfLineMk 0, z) 1 0 ∧
      ∀ u, (D.traceModel heM heN).upper.read (D.high (halfLineMk 0, z))
        (mfderiv (𝓡 3) (𝓡∂ 4) (fun z => D.high (halfLineMk 0, z)) z (frameVector eN z u)) = u := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := D.symm.lower_apply_bottom heN heM z
  refine ⟨h1, h2, h3, ?_, h5⟩
  show D.velocity _ = _
  rw [D.velocity_eq_neg_symm fun h => D.centre_notMem.2 ⟨_, h⟩]
  exact congrArg Neg.neg h4

end OrbitCollars

end FloerTheory.NegativeDefinite.SpinC

end
