/-
A coframe at a boundary point in which fields with a Nahm pole have the standard leading term.
-/
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Pole
import Canon.Lemmas.Gauge.NahmPole.OrientedChange
import Canon.Lemmas.FurtherTheory.NahmPole.ScaledLinearization

/-!
# The leading term of a Nahm pole in a chart

In every oriented chart round a boundary point and every trivialisation over it, `y A → 0` at fields
with a Nahm pole, and `y Φ` tends to `c⁻¹ ∑ tₐ eᵃ` in a gauge, where `(e¹, e², e³, c dy)` is an
oriented orthonormal coframe at the point.

## Main results

* `FurtherTheorems.NahmPole.exists_boundaryFrame`: the coframe and the gauge.
-/

open Set Filter Topology KapustinWitten
open scoped Manifold ContDiff Bundle Matrix

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace FurtherTheorems.NahmPole

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}

/-- At a boundary point the normal coordinate of another chart has no tangential derivatives. -/
theorem chartJacobian_castSucc (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z : Coord} (hz : z ∈ domain φ) (h0 : z 3 = 0)
    (hzψ : param φ z ∈ ψ.source) (j : Fin 3) : chartJacobian φ ψ z j.castSucc 3 = 0 := by
  set O := domain φ ∩ param φ ⁻¹' ψ.source
  set e : Coord := Pi.single j.castSucc 1
  have he : e 3 = 0 := Pi.single_eq_of_ne (Fin.castSucc_lt_last j).ne' _
  have hγ : HasDerivAt (fun s : ℝ => z + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
  have hγ0 : z = z + (0 : ℝ) • e := by simp
  have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), z + s • e ∈ O := by
    obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
    have h1 : 𝓝[domain φ] z = 𝓝[{w : Coord | 0 ≤ w 3}] z := by
      rw [hUe, inter_comm]
      exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hUe ▸ hz).1))
    have h2 : O ∈ 𝓝[{w : Coord | 0 ≤ w 3}] z := h1 ▸ overlap_mem_nhdsWithin hφ hz hzψ
    have hlim : Tendsto (fun s : ℝ => z + s • e) (𝓝 0) (𝓝 z) := by
      simpa using hγ.continuousAt.tendsto
    exact (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun s => by simp [he, h0]⟩) h2
  have hd := ((contDiffOn_coords_param hφ hψ z ⟨hz, hzψ⟩).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  refine (((hasFDerivWithinAt_pi'.1 hd) 3).comp_hasDerivAt_of_eq 0 hγ hmem hγ0).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hmem.mono fun s hs => ?_))
  refine le_antisymm (not_lt.1 fun h => ?_) (nonneg_of_mem_domain (coords_mem_domain hs.2))
  simpa [he, h0] using (coords_param_pos_iff hφ hψ hs.1 hs.2).1 h

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}

/-- **The leading term of a Nahm pole in a chart.**  Where the fields have the pole in some chart,
there are an oriented orthonormal coframe at the boundary point, its last member a positive multiple
of `dy`, and an element of the group with which `y A` and `y Φ` have the limits of the standard
pole. -/
theorem exists_boundaryFrame {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞
      (EuclideanSpace ℝ (Fin 4)) (fun x : W => TangentSpace (𝓡∂ 4) x)}
    {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → 𝔸} {F : Fields P} {z : Coord}
    (hpole : ∃ ε > (0 : ℝ), ∃ ψ j, param φ z ∈ ψ.source ∧ IsPoleChart g o t F ε ψ j)
    (hφ : IsOrientedChart o φ) {i : P.ι} (hi : φ.source ⊆ P.baseSet i) (hz : z ∈ domain φ)
    (h0 : z 3 = 0) :
    ∃ (e : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (u v : 𝔸),
      (0 < c ∧ 0 < e.det ∧ eᵀ * e = gram g φ z ∧ e 3 = c • Pi.single 3 1) ∧
      (u ∈ G ∧ v ∈ G ∧ u * v = 1 ∧ v * u = 1) ∧ ∀ μ,
        Tendsto (fun w => w 3 • F.connectionIn φ i w μ) (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 0) ∧
        Tendsto (fun w => w 3 • F.higgsIn φ i w μ) (𝓝[domain φ ∩ {w | 0 < w 3}] z)
          (𝓝 (u * (c⁻¹ • ∑ a : Fin 3, e a.castSucc μ • t a) * v)) := by
  obtain ⟨ε, hε, ψ, j, hxψ, u, v, e₃, C, ⟨hψ, hprod, hj⟩, ⟨hu, hv, huv⟩, ⟨he, hge⟩, hbound⟩ := hpole
  set p := coords ψ (param φ z)
  have hp : p ∈ domain ψ := coords_mem_domain hxψ
  have hp0 : p 3 = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) (nonneg_of_mem_domain hp)
    exact lt_irrefl (0 : ℝ) (h0 ▸ (coords_param_pos_iff hφ.1 hψ.1 hz hxψ).1 h)
  have hpφ : param ψ p ∈ φ.source := by rw [param_coords hxψ]; exact param_mem_source hz
  set J := chartJacobian φ ψ z
  set K := chartJacobian ψ φ p
  set E := extendFrame (e₃ (Fin.init p))
  have hE (a : Fin 3) : E a.castSucc 3 = 0 ∧ E 3 a.castSucc = 0 ∧ E 3 3 = 1 :=
    (extendFrame_apply (e₃ (Fin.init p)) a a).2
  have hJ3 : ∀ j : Fin 3, J j.castSucc 3 = 0 := chartJacobian_castSucc hφ.1 hψ.1 hz h0 hxψ
  have hK3 : ∀ j : Fin 3, K j.castSucc 3 = 0 := chartJacobian_castSucc hψ.1 hφ.1 hp hp0 hpφ
  have hJK : J 3 3 * K 3 3 = 1 := by
    have h : (J * K) 3 3 = (1 : Matrix (Fin 4) (Fin 4) ℝ) 3 3 :=
      congrFun (congrFun (chartJacobian_mul hφ hψ.1 hz hxψ) 3) 3
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply_eq] at h
    simp only [hK3, mul_zero, Finset.sum_const_zero, zero_add] at h
    exact h
  have hc : 0 < J 3 3 := by
    have := FurtherTheory.nhdsWithin_pos_neBot (φ := φ) hz
    refine lt_of_le_of_ne (ge_of_tendsto ((tendsto_div_coords hψ.1 hφ.1 hz h0 hxψ).mono_left
      (nhdsWithin_mono z (inter_subset_right (s := domain φ)))) ?_) fun h => by simp [← h] at hJK
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono z inter_subset_left
      (overlap_mem_nhdsWithin hφ.1 hz hxψ)] with w hw hwO
    exact div_nonneg (nonneg_of_mem_domain (coords_mem_domain hwO.2)) (le_of_lt hw.2)
  refine ⟨E * Jᵀ, J 3 3, P.transition i j (param φ z) * u p, v p * P.transition j i (param φ z),
    ⟨hc, ?_, ?_, ?_⟩, ?_, fun μ => ?_⟩
  · rw [Matrix.det_mul, det_extendFrame, Matrix.det_transpose]
    exact mul_pos (hge p hp).1 (det_chartJacobian_pos hφ hψ hz hxψ)
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ,
      hprod.extendFrame_transpose_mul_self hp (hge p hp).2, ← Matrix.mul_assoc]
    exact (gram_eq_mul g hφ.1 hψ.1 hz hxψ).symm
  · funext μ
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [(hE _).2.1, zero_mul, Finset.sum_const_zero, zero_add, Matrix.transpose_apply]
    rw [show E 3 (Fin.last 3) = 1 from (hE 0).2.2, one_mul]
    induction μ using Fin.lastCases with
    | last => simp [show (Fin.last 3 : Fin 4) = 3 from rfl]
    | cast j =>
      have hj : j.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last j).ne
      simp [Pi.single_eq_of_ne hj, hJ3 j]
  · obtain ⟨huG, hvG, h1, h2⟩ := huv p hp
    have hij : param φ z ∈ P.baseSet i ∩ P.baseSet j := ⟨hi (param_mem_source hz), hj hxψ⟩
    have h3 : P.transition i j (param φ z) * P.transition j i (param φ z) = 1 := by
      rw [P.transition_mul i j i _ ⟨hij, hij.1⟩, P.transition_self i _ hij.1]
    have h4 : P.transition j i (param φ z) * P.transition i j (param φ z) = 1 := by
      rw [P.transition_mul j i j _ ⟨hij.symm, hij.2⟩, P.transition_self j _ hij.2]
    refine ⟨mul_mem (P.transition_mem i j _ hij) huG, mul_mem hvG (P.transition_mem j i _ hij.symm),
      ?_, ?_⟩
    · rw [mul_assoc, ← mul_assoc (u p), h1, one_mul, h3]
    · rw [mul_assoc, ← mul_assoc (P.transition j i _), h4, one_mul, h2]
  · obtain ⟨h1, h2⟩ := tendsto_smul_change hφ.1 hψ.1 hi hj hz h0 hxψ
      (tendsto_div_coords hφ.1 hψ.1 hp hp0 hpφ)
      (tendsto_smul_connectionIn_higgsIn (t := t) (F := F) (i := j) hε hu hv
        (fun z hz => (huv z hz).2.2.1) he hbound hp hp0) μ
    refine ⟨by simpa using h1, ?_⟩
    set S : Fin 4 → 𝔸 := Fin.snoc (fun b => ∑ a, e₃ (Fin.init p) a b • t a) 0
    have hS : ∀ ν, S ν = ∑ a : Fin 3, E a.castSucc ν • t a := fun ν => by
      induction ν using Fin.lastCases with
      | last =>
        refine (Fin.snoc_last _ _).trans (Finset.sum_eq_zero fun a _ => ?_).symm
        exact (congrArg (· • t a) (hE a).1).trans (zero_smul ℝ _)
      | cast b => simp [S, E, fun a => (extendFrame_apply (e₃ (Fin.init p)) a b).1]
    have hsum : ∑ a : Fin 3, (E * Jᵀ) a.castSucc μ • t a = ∑ ν, J μ ν • S ν := by
      simp only [hS, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
        rw [Matrix.transpose_apply, mul_comm]
    have key : u p * (K 3 3 • ∑ ν, J μ ν • S ν) * v p = ∑ ν, J μ ν • K 3 3 • (u p * S ν * v p) := by
      simp only [Finset.smul_sum, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
      exact Finset.sum_congr rfl fun ν _ => smul_comm _ _ _
    convert h2 using 2
    rw [hsum, ← eq_inv_of_mul_eq_one_right hJK, ← mul_assoc, mul_assoc (P.transition i j _), 
      mul_assoc (P.transition i j _), key]
    rfl

end FurtherTheorems.NahmPole
