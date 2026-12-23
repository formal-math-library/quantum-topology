/-
Maps that are squares across the axes on which a point vanishes.
-/
import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.StatementNotions.ConicalBifold.Time

/-!
# Squares near a point

The chart of a bifold in normal coordinates is, near a singular point and in smooth coordinates, a
square across the axes on which the point vanishes.  This is kept by symmetries of the chart.

## Main definitions

* `GaugeAnalysis.TetrahedralCone.IsSquareNear`

## Main results

* `GaugeAnalysis.TetrahedralCone.IsSquareNear.of_move`: the property is kept by symmetries.
* `GaugeAnalysis.TetrahedralCone.IsSquareNear.isConicalAt`: bifolds in normal coordinates.
-/

open Function Filter InstantonWeb InstantonWeb.FlatModel StatementNotions.ConicalBifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace GaugeAnalysis.TetrahedralCone

variable {n : ℕ}

/-- Near the point `x` the map `f` is an open square across the axes on which `x` vanishes, in
smooth coordinates. -/
def IsSquareNear (f : Coord n → Coord n) (x : Coord n) : Prop :=
  ∃ Φ ψ q : Coord n → Coord n, Φ x = 0 ∧ IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ Φ x ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ ψ 0 ∧ IsSquareAcross {k | x k = 0} q ∧
      Continuous q ∧ IsOpenMap q ∧ ∀ᶠ v in 𝓝 x, f v = ψ (q (Φ v))

/-- A square across some axes after a change of the axes. -/
theorem isSquareAcross_conj {J J' : Finset (Fin n)} {q : Coord n → Coord n}
    (h : IsSquareAcross J q) (P : Coord n ≃ₗᵢ[ℝ] Coord n) (hJ : J'.card = J.card)
    (hP : ∀ r v, stretch J' r (P v) = P (stretch J r v)) :
    IsSquareAcross J' fun v => P (q (P.symm v)) := by
  refine ⟨P.surjective.forall.2 fun v => ?_, fun r hr => P.surjective.forall.2 fun v => ?_,
    P.surjective.forall.2 fun v => ?_, fun hc => ?_,
    fun hc => P.surjective.forall.2 fun v hv => ?_⟩
  · beta_reduce
    rw [P.symm_apply_apply, hP, h.1, hP]
  · beta_reduce
    rw [hP, P.symm_apply_apply, P.symm_apply_apply, h.2.1 r hr, hP]
  · beta_reduce
    rw [P.symm_apply_apply, hP, ← map_sub, ← map_sub, P.norm_map, P.norm_map, h.2.2.1]
  · exact P.contDiff.comp ((h.2.2.2.1 (hJ ▸ hc)).comp P.symm.contDiff)
  · obtain ⟨hd, c, hc⟩ := h.2.2.2.2 (hJ ▸ hc) v fun e => hv (by rw [hP, e])
    have h1 : HasFDerivAt (fun v => P (q (P.symm v))) _ (P v) :=
      (P.toContinuousLinearEquiv.hasFDerivAt (x := q (P.symm (P v)))).comp (P v)
        ((by simpa using hd.hasFDerivAt : HasFDerivAt q (fderiv ℝ q v) (P.symm (P v))).comp (P v)
          (P.symm.toContinuousLinearEquiv.hasFDerivAt (x := P v)))
    refine ⟨h1.differentiableAt, c, P.surjective.forall.2 fun w hw hvw => ?_⟩
    rw [hP] at hw
    rw [P.inner_map_map] at hvw
    rw [h1.fderiv, P.norm_map, ← hc w (P.injective (hw.trans (map_zero P).symm)) hvw]
    simp

variable {f : Coord n → Coord n} {x : Coord n}

/-- A coordinate that vanishes at a point and is multiplied by a function moves at the speed of the
function. -/
theorem fderiv_mul_of_eq_zero {g : Coord n → ℝ} {k : Fin n} (hg : DifferentiableAt ℝ g x)
    (hk : x k = 0) (hf : DifferentiableAt ℝ f x) (h : ∀ v, f v k = v k * g v) (w : Coord n) :
    fderiv ℝ f x w k = w k * g x := by
  have h1 := (EuclideanSpace.proj k : Coord n →L[ℝ] ℝ).hasFDerivAt.comp x hf.hasFDerivAt
  have h2 := ((EuclideanSpace.proj k : Coord n →L[ℝ] ℝ).hasFDerivAt (x := x)).mul hg.hasFDerivAt
  have h3 := DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq (.of_forall h))) w
  simpa [hk, mul_comm] using h3

theorem IsSquareNear.map_nhds (h : IsSquareNear f x) : map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨Φ, ψ, q, h0, hΦ, hψ, hq, hqc, hqo, he⟩ := h
  have hq0 := (differentiableAt_of_isSquareAcross hq).1
  have h1 : map q (𝓝 0) = 𝓝 0 :=
    le_antisymm (show Tendsto q (𝓝 0) (𝓝 0) by simpa [hq0] using hqc.tendsto 0)
      (by simpa [hq0] using hqo.nhds_le 0)
  rw [map_congr he, he.self_of_nhds, h0, hq0, ← hψ.map_nhds_eq', ← h1,
    ← h0, ← hΦ.map_nhds_eq', map_map, map_map]
  rfl

/-- **Symmetries.**  If the map `f` carries a symmetry `P` of the axes to a linear map, it is a
square near `P x` as soon as it is one near `x`. -/
theorem IsSquareNear.of_move (h : IsSquareNear f x) (P : Coord n ≃ₗᵢ[ℝ] Coord n)
    {s : Fin n → ℤˣ} {σ : Equiv.Perm (Fin n)} (hP : ∀ v k, P v k = ((s k : ℤ) : ℝ) * v (σ k))
    (Q : Coord n ≃L[ℝ] Coord n) (hQ : ∀ v, f (P v) = Q (f v)) : IsSquareNear f (P x) := by
  obtain ⟨Φ, ψ, q, h0, hΦ, hψ, hq, hqc, hqo, he⟩ := h
  have hP0 (v : Coord n) (k : Fin n) : P v k = 0 ↔ v (σ k) = 0 := by
    rw [hP]
    rcases Int.units_eq_one_or (s k) with h | h <;> simp [h]
  have hd (P : Coord n ≃L[ℝ] Coord n) (v : Coord n) :
      IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ P v := P.toDiffeomorph.isLocalDiffeomorph v
  refine ⟨fun v => P (Φ (P.symm v)), fun v => Q (ψ (P.symm v)), fun v => P (q (P.symm v)),
    by simp [h0], ?_, ?_, isSquareAcross_conj hq P ?_ fun r v => coord_ext fun k => ?_,
    P.continuous.comp (hqc.comp P.symm.continuous),
    P.toHomeomorph.isOpenMap.comp (hqo.comp P.symm.toHomeomorph.isOpenMap), ?_⟩
  · exact ((hd P.symm.toContinuousLinearEquiv (P x)).comp _ _ (g := Φ) (by simpa using hΦ)).comp _ _
      (hd P.toContinuousLinearEquiv _)
  · exact ((hd P.symm.toContinuousLinearEquiv 0).comp _ _ (g := ψ) (by simpa using hψ)).comp _ _
      (hd Q _)
  · exact Finset.card_equiv σ fun k => by simp [hP0]
  · by_cases hk : x (σ k) = 0 <;> simp [stretch, hP, hk, mul_left_comm]
  · have ht : Tendsto P.symm (𝓝 (P x)) (𝓝 x) := by
      simpa using P.symm.continuous.tendsto (P x)
    filter_upwards [ht.eventually he] with v hv
    rw [P.symm_apply_apply, P.symm_apply_apply, ← hv, ← hQ, P.apply_symm_apply]

/-- **Normal coordinates.**  A bifold is in normal coordinates at a point where a chart is a square
across the axes on which the point vanishes, up to a local diffeomorphism. -/
theorem IsSquareNear.isConicalAt (h : IsSquareNear f x) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {i : A.Index}
    (hi : A.axes i = Finset.univ) (hx : x ∈ A.domain i) {e : Coord n → M}
    (he : IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) I ∞ e (f x))
    (hc : ∀ᶠ v in 𝓝 x, A.chart i v = e (f v)) : A.IsConicalAt (A.chart i x) := by
  obtain ⟨Φ, ψ, q, h0, hΦ, hψ, hq, hqc, hqo, hf⟩ := h
  have h1 : hΦ.localInverse 0 = x := by
    rw [← h0]
    exact hΦ.localInverse_left_inv hΦ.localInverse_mem_target
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ hΦ.localInverse 0 := by
    have := hΦ.localInverse_isLocalDiffeomorphAt
    rwa [h0] at this
  have hq0 := (differentiableAt_of_isSquareAcross hq).1
  refine ⟨i, hΦ.localInverse, e ∘ ψ, q, h1.symm ▸ hx, by rw [h1], h2,
    hψ.comp _ _ (by rwa [hf.self_of_nhds, h0, hq0] at he), by rwa [hi, h1], ?_⟩
  have ht : Tendsto hΦ.localInverse (𝓝 0) (𝓝 x) := by
    have := h2.contMDiffAt.continuousAt.tendsto
    rwa [h1] at this
  have h3 := hΦ.localInverse_eventuallyEq_right
  rw [h0] at h3
  filter_upwards [ht.eventually hf, ht.eventually hc, h3] with v hv hv' hv''
  rw [hv', hv, comp_apply, show Φ (hΦ.localInverse v) = v from hv'']

end GaugeAnalysis.TetrahedralCone
