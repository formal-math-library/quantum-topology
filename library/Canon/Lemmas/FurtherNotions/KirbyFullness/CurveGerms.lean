/-
Germs of curves in the plane are carried to one another by isotopies with compact support.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Canon.Lemmas.FurtherNotions.KirbyFullness.SupportedBalls
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Moving germs of curves in the plane

Finitely many germs of regular curves in the plane, with distinct base points in a connected open
set, are carried to any others by one isotopy with compact support in this set.  Each curve is an
axis of a germ of a disc, and small discs can be moved.

## Main results

* `FurtherNotions.KirbyFullness.exists_contDiff_leftInverse`: the left inverse of a germ of an
  immersion.
* `FurtherNotions.KirbyFullness.exists_isBallFamily`: germs of embeddings with distinct base points
  embed small balls disjointly.
* `FurtherNotions.KirbyFullness.exists_isSupportedFamily_curves`: the isotopy.
-/

open Set Function Filter Module Topology Metric
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbyFullness

open Manifold

section Germs

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [FiniteDimensional ℝ F]

/-- A map which is smooth near a point and has injective differential there has near it a smooth
left inverse. -/
theorem exists_contDiff_leftInverse {g : P → F} {p : P} (hg : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ g x)
    (hinj : Injective (fderiv ℝ g p)) :
    ∃ h : F → P, ContDiff ℝ ∞ h ∧ ∀ᶠ x in 𝓝 p, h (g x) = x := by
  obtain ⟨U, hU, hUo, hpU⟩ := _root_.eventually_nhds_iff.1 hg
  obtain ⟨q, -, L, Θ, V, hVo, hpV, -, hΘ, -, hV⟩ :=
    exists_straightening (n := ∞) (by simp) hUo hpU (fun x hx => (hU x hx).contDiffWithinAt) hinj
  have hs : ∀ᶠ z in 𝓝 (g p), ContDiffAt ℝ ∞ (fun z => (L.symm (Θ z)).1) z := by
    filter_upwards [Θ.open_source.mem_nhds (hV p hpV).1] with z hz
    exact contDiff_fst.contDiffAt.comp z
      (L.symm.contDiff.contDiffAt.comp z (hΘ.contDiffAt (Θ.open_source.mem_nhds hz)))
  obtain ⟨h, hh, he⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt hs
  refine ⟨h, hh, ?_⟩
  filter_upwards [hVo.mem_nhds hpV, (hU p hpU).continuousAt.eventually he] with x hx hx'
  rw [hx', (hV x hx).2, L.symm_apply_apply]

end Germs

section Balls

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} {U : Set E}

/-- Smooth maps with bijective differentials at `0` and distinct values there embed small balls
disjointly. -/
theorem exists_isBallFamily [Finite ι] (hU : IsOpen U) {f : ι → E → E}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hd : ∀ i, Bijective (fderiv ℝ (f i) 0))
    (h0 : Injective fun i => f i 0) (hm : ∀ i, f i 0 ∈ U) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsBallFamily r U f := by
  obtain ⟨V, hV, hdisj⟩ := (finite_range fun i => f i 0).t2_separation
  choose g hg hgf using fun i => exists_contDiff_leftInverse (Eventually.of_forall fun x =>
    (hf i).contDiffAt) (hd i).1
  have hn : ∀ᶠ x in 𝓝 (0 : E), ∀ i, Bijective (fderiv ℝ (f i) x) ∧ f i x ∈ U ∧ g i (f i x) = x ∧
      f i x ∈ V (f i 0) := by
    refine eventually_all.2 fun i => ?_
    have hc := (hf i).continuous.continuousAt (x := (0 : E))
    refine Eventually.and ?_ ((hc.eventually (hU.mem_nhds (hm i))).and
      ((hgf i).and (hc.eventually ((hV _).2.mem_nhds (hV _).1))))
    have hfd : Continuous (fderiv ℝ (f i)) := (hf i).continuous_fderiv (by simp)
    filter_upwards [hfd.continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds (hd i).1)] with x hx
    exact ⟨hx, LinearMap.injective_iff_surjective.1 hx⟩
  obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.1 hn
  filter_upwards [Ioc_mem_nhdsGT hε] with r hr
  have hr' : ∀ x ∈ closedBall (0 : E) r, ∀ i, Bijective (fderiv ℝ (f i) x) ∧ f i x ∈ U ∧
      g i (f i x) = x ∧ f i x ∈ V (f i 0) := fun x hx =>
    hsub (closedBall_subset_closedBall hr.2 hx)
  refine ⟨hf, fun i x hx => (hr' x hx i).1, fun {i j} x hx y hy h => ?_,
    fun i x hx => (hr' x hx i).2.1⟩
  obtain rfl | hij := eq_or_ne i j
  · exact ⟨rfl, by rw [← (hr' x hx i).2.2.1, h, (hr' y hy i).2.2.1]⟩
  · refine absurd (hr' x hx i).2.2.2 fun h1 => disjoint_left.1 (hdisj (mem_range_self i)
      (mem_range_self j) (h0.ne hij)) h1 ?_
    rw [h]
    exact (hr' y hy j).2.2.2

end Balls

section Curves

/-- The plane. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The germ of a disc whose first axis is the curve `X`: the second axis is perpendicular to the
velocity at `0`. -/
def disc (X : ℝ → E2) (v : E2) : E2 :=
  X (v 0) + v 1 • !₂[-deriv X 0 1, deriv X 0 0]

/-- The disc of a smooth curve is smooth. -/
theorem contDiff_disc {X : ℝ → E2} (hX : ContDiff ℝ ∞ X) : ContDiff ℝ ∞ (disc X) := by
  have h := contDiff_euclidean.1 (contDiff_id (𝕜 := ℝ) (E := E2) (n := ∞))
  exact (hX.comp (h 0)).add ((h 1).smul contDiff_const)

/-- The first axis of the disc is the curve. -/
theorem disc_apply (X : ℝ → E2) (t : ℝ) : disc X !₂[t, 0] = X t := by
  simp [disc]

/-- The disc of a regular curve has the orientation of the plane. -/
theorem det_fderiv_disc {X : ℝ → E2} (hX : ContDiff ℝ ∞ X) :
    (fderiv ℝ (disc X) 0).det = ‖deriv X 0‖ ^ 2 := by
  have hp : ∀ i, HasFDerivAt (fun v : E2 => v i) (EuclideanSpace.proj (𝕜 := ℝ) i) 0 := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have h0 : HasFDerivAt (fun v : E2 => X (v 0))
      ((fderiv ℝ X 0).comp (EuclideanSpace.proj (𝕜 := ℝ) 0)) 0 :=
    HasFDerivAt.comp (0 : E2) (hX.differentiable (by simp) 0).hasFDerivAt (hp 0)
  have h : HasFDerivAt (disc X) _ 0 := h0.add ((hp 1).smul_const !₂[-deriv X 0 1, deriv X 0 0])
  rw [h.fderiv, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two,
    EuclideanSpace.real_norm_sq_eq]
  simp [LinearMap.toMatrix_apply]
  ring

variable {U : Set E2} {ι : Type*}

/-- **Moving germs of curves.**  Germs of regular curves with distinct base points in a connected
open set of the plane are carried to others by an isotopy with compact support in the set. -/
theorem exists_isSupportedFamily_curves [Finite ι] (hU : IsOpen U) (hc : IsPreconnected U)
    {X Y : ι → ℝ → E2} (hX : ∀ i, ContDiff ℝ ∞ (X i)) (hY : ∀ i, ContDiff ℝ ∞ (Y i))
    (hX0 : Injective fun i => X i 0) (hY0 : Injective fun i => Y i 0) (hXU : ∀ i, X i 0 ∈ U)
    (hYU : ∀ i, Y i 0 ∈ U) (hX' : ∀ i, deriv (X i) 0 ≠ 0) (hY' : ∀ i, deriv (Y i) 0 ≠ 0) :
    ∃ Θ, IsSupportedFamily U Θ ∧ ∀ i, ∀ᶠ t in 𝓝 0, Θ 1 (X i t) = Y i t := by
  have h0 : ∀ X : ℝ → E2, disc X 0 = X 0 := fun X => by simp [disc]
  have hdet : ∀ {X : ℝ → E2}, ContDiff ℝ ∞ X → deriv X 0 ≠ 0 → 0 < (fderiv ℝ (disc X) 0).det :=
    fun hX hX' => by
      rw [det_fderiv_disc hX]
      exact pow_pos (norm_pos_iff.2 hX') 2
  have hfam : ∀ {X : ι → ℝ → E2}, (∀ i, ContDiff ℝ ∞ (X i)) → (∀ i, deriv (X i) 0 ≠ 0) →
      (Injective fun i => X i 0) → (∀ i, X i 0 ∈ U) →
        ∀ᶠ r in 𝓝[>] (0 : ℝ), IsBallFamily r U fun i => disc (X i) := by
    intro X hX hX' hX0 hXU
    refine exists_isBallFamily hU (fun i => contDiff_disc (hX i)) (fun i => ?_) (by simpa [h0])
      (by simpa [h0])
    exact (LinearEquiv.ofIsUnitDet (f := (fderiv ℝ (disc (X i)) 0 : E2 →ₗ[ℝ] E2))
      (v := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
      (v' := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) (by
        rw [LinearMap.det_toMatrix]
        exact (hdet (hX i) (hX' i)).ne'.isUnit)).bijective
  obtain ⟨r, ⟨hf, hg⟩, hr : 0 < r⟩ :=
    (((hfam hX hX' hX0 hXU).and (hfam hY hY' hY0 hYU)).and self_mem_nhdsWithin).exists
  obtain ⟨Θ, hΘ, h⟩ := IsBallFamily.exists_isSupportedFamily hr (by simp) hU hc hf hg
    fun i => mul_pos (hdet (hX i) (hX' i)) (hdet (hY i) (hY' i))
  refine ⟨Θ, hΘ, fun i => ?_⟩
  filter_upwards [closedBall_mem_nhds (0 : ℝ) hr] with t ht
  have ht' : !₂[t, 0] ∈ closedBall (0 : E2) r := by
    rw [mem_closedBall_zero_iff] at ht ⊢
    rwa [EuclideanSpace.norm_eq, Fin.sum_univ_two, show ‖!₂[t, (0 : ℝ)] 1‖ = 0 by simp,
      show ‖!₂[t, (0 : ℝ)] 0‖ = ‖t‖ by simp, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (norm_nonneg t)]
  simpa only [disc_apply] using h i _ ht'

end Curves

end FurtherNotions.KirbyFullness

end
