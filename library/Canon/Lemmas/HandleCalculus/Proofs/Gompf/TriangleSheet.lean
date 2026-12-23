/-
The triangles of a smooth triangulation near the interior of an edge.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SimplexChart
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Shell

/-!
# The triangles of a smooth triangulation near the interior of an edge

In the coordinates of a tube about an edge of a smooth triangulation of a closed four-manifold, the
triangles with this edge are surfaces which leave the axis in different directions.

## Main results

* `HandleCalculus.Gompf.exists_isHalfSheet`: a triangle is such a surface.
* `HandleCalculus.Gompf.IsHalfSheet.ne`: the directions of different triangles are different.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (ClosedFour)
open EulerVect (coords carrier mem_simplex_iff_carrier_subset carrier_subset_iff)
open AbstractSimplicialComplex (closedFace convex_closedFace)
open scoped Manifold ContDiff NNReal RealInnerProductSpace

noncomputable section

namespace HandleCalculus.Gompf

/-- The directions of a triangle, in a frame whose first vector is along an edge. -/
theorem exists_triangleFrame {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {L : (Fin n → ℝ) →L[ℝ] CellModel 1 3}
    (hL : ∀ u, (∀ l, l ∉ ({k, i, j} : Finset (Fin n)) → u l = 0) → ∑ l, u l = 0 → L u = 0 → u = 0)
    (hL0 : (L (Pi.single j 1 - Pi.single i 1)).2 = 0) :
    ∃ (e : EuclideanSpace ℝ (Fin 3)) (D : EuclideanSpace ℝ (Fin 1) × ℝ →L[ℝ] (Fin n → ℝ)) (m : ℝ),
      ‖e‖ = 1 ∧ 0 < m ∧ (∀ q, L (D q) = halfPlane e q) ∧ (∀ q, D q k = m * q.2) ∧
      (∀ q l, l ∉ ({k, i, j} : Finset (Fin n)) → D q l = 0) ∧ (∀ q, ∑ l, D q l = 0) ∧
      ∀ w : Fin n → ℝ, (∀ l, l ∉ ({k, i, j} : Finset (Fin n)) → w l = 0) → ∑ l, w l = 0 →
        ∃ q, D q = w := by
  set d : Fin n → ℝ := Pi.single j 1 - Pi.single i 1
  set u : Fin n → ℝ := Pi.single k 1 - Pi.single i 1
  have hdu : ∀ α β : ℝ, (∀ l, l ∉ ({k, i, j} : Finset (Fin n)) → (α • d + β • u) l = 0) ∧
      ∑ l, (α • d + β • u) l = 0 ∧ (α • d + β • u) k = β ∧ (α • d + β • u) j = α := by
    intro α β
    refine ⟨fun l hl => ?_, ?_, ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp [d, u, hl]
    · simp [d, u, Finset.sum_add_distrib, ← Finset.mul_sum]
    · simp [d, u, hik.symm, hjk.symm]
    · simp [d, u, hij.symm, hjk]
  have hw : ∀ w : Fin n → ℝ, (∀ l, l ∉ ({k, i, j} : Finset (Fin n)) → w l = 0) → ∑ l, w l = 0 →
      w j • d + w k • u = w := by
    intro w hw hw0
    obtain ⟨h1, h2, h3, h4⟩ := hdu (w j) (w k)
    have h5 : ∀ l, l ≠ i → (w j • d + w k • u) l = w l := fun l hl => by
      by_cases hlk : l = k
      · rw [hlk, h3]
      by_cases hlj : l = j
      · rw [hlj, h4]
      have hl' : l ∉ ({k, i, j} : Finset (Fin n)) := by simp [hl, hlk, hlj]
      rw [h1 l hl', hw l hl']
    refine funext fun l => ?_
    by_cases hl : l = i
    · have h6 : ∑ l, ((w j • d + w k • u) l - w l) = 0 := by
        rw [Finset.sum_sub_distrib, h2, hw0, sub_zero]
      rw [Finset.sum_eq_single i (fun l _ hl => sub_eq_zero.2 (h5 l hl)) (by simp)] at h6
      rw [hl]
      exact sub_eq_zero.1 h6
    · exact h5 l hl
  -- the images of the two directions
  have hA : (L d).1 0 ≠ 0 := fun h0 => by
    have h1 : L ((1 : ℝ) • d + (0 : ℝ) • u) = 0 := by
      rw [one_smul, zero_smul, add_zero]
      exact Prod.ext (by ext l; rw [Subsingleton.elim l 0, h0]; rfl) hL0
    have h2 := congrFun (hL _ (hdu 1 0).1 (hdu 1 0).2.1 h1) j
    rw [(hdu 1 0).2.2.2] at h2
    exact one_ne_zero h2
  set A := (L d).1 0
  set B := (L u).2
  set b := (L u).1 0
  have hB : B ≠ 0 := fun h0 => by
    have h1 : L ((-(b / A)) • d + (1 : ℝ) • u) = 0 := by
      rw [map_add, map_smul, map_smul]
      refine Prod.ext ?_ ?_
      · ext l
        rw [Subsingleton.elim l 0]
        show -(b / A) * A + 1 * b = 0
        field_simp
        ring
      · show (-(b / A)) • (L d).2 + (1 : ℝ) • B = 0
        rw [hL0, h0, smul_zero, smul_zero, add_zero]
    have h2 := congrFun (hL _ (hdu _ 1).1 (hdu _ 1).2.1 h1) k
    rw [(hdu _ 1).2.2.1] at h2
    exact one_ne_zero h2
  have hB0 := norm_pos_iff.2 hB
  let D : EuclideanSpace ℝ (Fin 1) × ℝ →L[ℝ] (Fin n → ℝ) :=
    (EuclideanSpace.proj 0 ∘L ContinuousLinearMap.fst ℝ _ _).smulRight (A⁻¹ • d) +
      (ContinuousLinearMap.snd ℝ _ _).smulRight (‖B‖⁻¹ • (u - (b / A) • d))
  have hD : ∀ q, D q = (q.1 0 * A⁻¹ - q.2 * ‖B‖⁻¹ * (b / A)) • d + (q.2 * ‖B‖⁻¹) • u := fun q => by
    show q.1 0 • A⁻¹ • d + q.2 • ‖B‖⁻¹ • (u - (b / A) • d) = _
    module
  refine ⟨‖B‖⁻¹ • B, D, ‖B‖⁻¹, norm_smul_inv_norm hB, inv_pos.2 hB0, fun q => ?_, fun q => ?_,
    fun q => ?_, fun q => ?_, fun w h1 h2 => ?_⟩
  · rw [hD, map_add, map_smul, map_smul]
    refine Prod.ext ?_ ?_
    · ext l
      rw [Subsingleton.elim l 0]
      show (q.1 0 * A⁻¹ - q.2 * ‖B‖⁻¹ * (b / A)) * A + q.2 * ‖B‖⁻¹ * b = q.1 0
      field_simp
      ring
    · show _ • (L d).2 + (q.2 * ‖B‖⁻¹) • B = q.2 • ‖B‖⁻¹ • B
      rw [hL0, smul_zero, zero_add, mul_smul]
  · rw [hD, (hdu _ _).2.2.1, mul_comm]
  · rw [hD]
    exact (hdu _ _).1
  · rw [hD]
    exact (hdu _ _).2.1
  · refine ⟨(EuclideanSpace.single 0 (A * (w j + w k * (b / A))), w k * ‖B‖), ?_⟩
    rw [hD]
    conv_rhs => rw [← hw w h1 h2]
    congr 2
    · simp
      field_simp
      ring
    · field_simp

variable {N : ClosedFour} {T : TriangulationB N.carrier} {φ : CellModel 1 3 → N.carrier}

/-- **A triangle is a half-sheet about the interior of each of its edges.** -/
theorem exists_isHalfSheet (hT : T.IsOfClass (𝓡∂ 4) ∞) (hφ : IsCellTube N φ)
    {i j k : Fin T.numVertices} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ht : ∀ p, φ p ∈ T.simplex {i, j} → p.2 = 0) {a : CellModel 1 3}
    (ha : carrier T (φ a) = {i, j}) (hs : {k, i, j} ∈ T.faces) :
    ∃ e F, IsHalfSheet {v | φ (a + v) ∈ T.simplex {k, i, j}} e F ∧
      ∃ m > 0, ∀ᶠ q in 𝓝 0, 0 ≤ q.2 → coords T (φ (a + F q)) k = m * q.2 := by
  have hts : ({i, j} : Finset (Fin T.numVertices)) ⊆ {k, i, j} := Finset.subset_insert _ _
  obtain ⟨G, L, hG, hGs, hL, hLc⟩ := exists_simplexChart hT hφ hs (ha.trans_subset hts)
  set y₀ := coords T (φ a)
  have hy₀ : y₀ ∈ closedFace {i, j} := carrier_subset_iff.1 ha.le
  have hy₀i : 0 < y₀ i := EulerVect.mem_carrier_iff_pos.1 (ha ▸ Finset.mem_insert_self _ _)
  have hy₀j : 0 < y₀ j := EulerVect.mem_carrier_iff_pos.1 (ha ▸ by simp)
  -- the edge is along the axis
  have hL0 : (L (Pi.single j 1 - Pi.single i 1)).2 = 0 := by
    set d : Fin T.numVertices → ℝ := Pi.single j 1 - Pi.single i 1
    have hd : ∀ᶠ r : ℝ in 𝓝[>] 0, y₀ + r • d ∈ closedFace {i, j} := by
      filter_upwards [Ioo_mem_nhdsGT hy₀i] with r hr
      have h0 : ∀ l, l ∉ ({i, j} : Finset (Fin T.numVertices)) → (y₀ + r • d) l = 0 := by
        intro l hl
        have hl' := hl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl'
        simp [d, hl', hy₀.2 l hl]
      refine ⟨⟨fun l => ?_, ?_⟩, h0⟩
      · by_cases hl : l ∈ ({i, j} : Finset (Fin T.numVertices))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl
          · simp [d, hij, hr.2.le]
          · simp [d, hij.symm]
            linarith [hr.1]
        · exact (h0 l hl).ge
      · simp [d, Finset.sum_add_distrib, ← Finset.mul_sum, hy₀.1.2]
    have hc : Tendsto (fun r : ℝ => y₀ + r • d) (𝓝[>] 0) (𝓝 y₀) := by
      have h1 : Continuous fun r : ℝ => y₀ + r • d := by fun_prop
      have h2 := h1.continuousWithinAt (x := 0) (s := Ioi 0)
      rwa [ContinuousWithinAt, zero_smul, add_zero] at h2
    have hds := hd.mono fun r hr => AbstractSimplicialComplex.closedFace_mono hts hr
    by_contra h
    have hL1 := norm_pos_iff.2 h
    obtain ⟨δ, hδ, hδL⟩ := hLc ⟨‖(L d).2‖ / (2 * (‖d‖ + 1)), by positivity⟩
      (div_pos hL1 (by positivity))
    obtain ⟨r, ⟨hr, hrs⟩, ⟨⟨hrG, -⟩, hrδ⟩, hr0⟩ := ((hd.and hds).and
      ((((tendsto_nhdsWithin_iff.2 ⟨hc, hds⟩).eventually hGs).and
        (hc.eventually (ball_mem_nhds y₀ hδ))).and self_mem_nhdsWithin)).exists
    have hr0' : (0 : ℝ) < r := hr0
    have h1 : (G (y₀ + r • d)).2 = 0 := ht _ (mem_simplex_iff_carrier_subset.2
      (carrier_subset_iff.2 (by rwa [hrG])))
    have h2 : a.2 = 0 := ht a (mem_simplex_iff_carrier_subset.2 ha.le)
    have h3 := (norm_snd_le _).trans (hδL.norm_sub_le (x := y₀ + r • d) ⟨hrs, hrδ⟩ (y := y₀)
      ⟨AbstractSimplicialComplex.closedFace_mono hts hy₀, mem_ball_self hδ⟩)
    rw [hG a (ha.trans_subset hts), add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr0'.le] at h3
    have h4 : (G (y₀ + r • d) - L (y₀ + r • d) - (a - L y₀)).2 = -(r • (L d).2) := by
      rw [map_add, map_smul]
      simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, h1, h2]
      abel
    rw [h4, norm_neg, norm_smul, Real.norm_of_nonneg hr0'.le, mul_left_comm] at h3
    have h5 := le_of_mul_le_mul_left h3 hr0'
    change ‖(L d).2‖ ≤ ‖(L d).2‖ / (2 * (‖d‖ + 1)) * ‖d‖ at h5
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h5
    nlinarith [norm_nonneg d]
  obtain ⟨e, D, m, he, hm, hLD, hDk, hDs, hD0, hDw⟩ := exists_triangleFrame hij hik hjk hL hL0
  -- the points of the half-plane are in the triangle
  have hmem : ∀ᶠ q in 𝓝 0, 0 ≤ q.2 → y₀ + D q ∈ closedFace {k, i, j} := by
    have hc : Continuous fun q => y₀ + D q := continuous_const.add D.continuous
    have hpos : ∀ l, 0 < y₀ l → ∀ᶠ q in 𝓝 0, 0 < (y₀ + D q) l := fun l hl =>
      ((continuous_apply l).comp hc).continuousAt.eventually_const_lt (by simpa using hl)
    filter_upwards [hpos i hy₀i, hpos j hy₀j] with q hqi hqj hq
    have h0 : ∀ l, l ∉ ({k, i, j} : Finset (Fin T.numVertices)) → (y₀ + D q) l = 0 := fun l hl => by
      rw [Pi.add_apply, hDs q l hl, hy₀.2 l fun h => hl (hts h), add_zero]
    refine ⟨⟨fun l => ?_, ?_⟩, h0⟩
    · by_cases hl : l ∈ ({k, i, j} : Finset (Fin T.numVertices))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl
        · rw [Pi.add_apply, hy₀.2 l (by simp [hik.symm, hjk.symm]), hDk, zero_add]
          positivity
        · exact hqi.le
        · exact hqj.le
      · exact (h0 l hl).ge
    · simp only [Pi.add_apply]
      rw [Finset.sum_add_distrib, hD0, add_zero]
      exact hy₀.1.2
  have hc0 : Tendsto (fun q => y₀ + D q) (𝓝 0) (𝓝 y₀) := by
    have h1 : Continuous fun q => y₀ + D q := continuous_const.add D.continuous
    simpa using h1.tendsto 0
  have hGs' : ∀ᶠ q in 𝓝 0, 0 ≤ q.2 → coords T (φ (G (y₀ + D q))) = y₀ + D q ∧
      ContDiffWithinAt ℝ ∞ G (closedFace {k, i, j}) (y₀ + D q) := by
    filter_upwards [hmem, hc0.eventually (eventually_nhdsWithin_iff.1 hGs)] with q h1 h2 hq
    exact h2 (h1 hq)
  have hGa : G y₀ = a := hG a (ha.trans_subset hts)
  have haG : ∀ q, a + (G (y₀ + D q) - a) = G (y₀ + D q) := fun q => by abel
  refine ⟨e, fun q => G (y₀ + D q) - a, ⟨he, by simp [hGa], fun c hc => ?_, ?_, ?_, fun U hU => ?_⟩,
    m, hm, ?_⟩
  · obtain ⟨δ, hδ, hδL⟩ := hLc (c / (‖D‖₊ + 1)) (by positivity)
    obtain ⟨ε, hε, hεm⟩ := Metric.eventually_nhds_iff_ball.1
      (hmem.and (hc0.eventually (ball_mem_nhds y₀ hδ)))
    refine ⟨ε, hε, LipschitzOnWith.of_dist_le_mul fun q hq q' hq' => ?_⟩
    have h1 := hδL.norm_sub_le ⟨(hεm q hq.1).1 hq.2, (hεm q hq.1).2⟩
      ⟨(hεm q' hq'.1).1 hq'.2, (hεm q' hq'.1).2⟩
    have h2 : G (y₀ + D q) - L (y₀ + D q) - (G (y₀ + D q') - L (y₀ + D q')) =
        G (y₀ + D q) - a - halfPlane e q - (G (y₀ + D q') - a - halfPlane e q') := by
      rw [map_add, map_add, hLD, hLD]
      abel
    rw [h2, add_sub_add_left_eq_sub, ← map_sub] at h1
    rw [dist_eq_norm, dist_eq_norm]
    refine h1.trans ?_
    have h3 : ((c / (‖D‖₊ + 1) : ℝ≥0) : ℝ) = c / (‖D‖ + 1) := by simp
    rw [h3, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc c * ‖D (q - q')‖ ≤ c * (‖D‖ * ‖q - q'‖) := by gcongr; exact D.le_opNorm _
      _ ≤ c * ((‖D‖ + 1) * ‖q - q'‖) := by gcongr; linarith
      _ = _ := by ring
  · filter_upwards [eventually_eventually_nhds.2 hmem, hGs'] with q h1 h2 hq
    have h3 : {q' | y₀ + D q' ∈ closedFace {k, i, j}} ∈ 𝓝 q := by
      filter_upwards [h1, continuous_snd.continuousAt.eventually_const_lt hq] with q' h h'
      exact h h'.le
    exact (((h2 hq.le).2.comp q (contDiff_const.add D.contDiff).contDiffWithinAt
      fun _ h => h).contDiffAt h3).sub contDiffAt_const
  · filter_upwards [hmem, hGs'] with q h1 h2 hq
    show φ (a + (G (y₀ + D q) - a)) ∈ _
    rw [haG, mem_simplex_iff_carrier_subset, carrier_subset_iff, (h2 hq).1]
    exact h1 hq
  · have h1 : Tendsto (fun v => planeCoords e (L (coords T (φ (a + v)) - y₀))) (𝓝 0) (𝓝 0) := by
      have h2 : Continuous fun v => planeCoords e (L (coords T (φ (a + v)) - y₀)) :=
        (planeCoords e).continuous.comp (L.continuous.comp ((EulerVect.continuous_coords.comp
          (hφ.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop))).sub continuous_const))
      simpa [y₀] using h2.tendsto 0
    filter_upwards [h1 hU] with v hv hvs
    have h2 := carrier_subset_iff.1 (mem_simplex_iff_carrier_subset.1 hvs)
    obtain ⟨q, hq⟩ := hDw (coords T (φ (a + v)) - y₀)
      (fun l hl => by rw [Pi.sub_apply, h2.2 l hl, hy₀.2 l fun h => hl (hts h), sub_zero])
      (by simp only [Pi.sub_apply]; rw [Finset.sum_sub_distrib, h2.1.2, hy₀.1.2, sub_self])
    refine ⟨q, ?_, ?_, ?_⟩
    · rw [← planeCoords_halfPlane he q, ← hLD, hq]
      exact hv
    · have h3 : m * q.2 = coords T (φ (a + v)) k := by
        rw [← hDk, hq, Pi.sub_apply, hy₀.2 k (by simp [hik.symm, hjk.symm]), sub_zero]
      exact nonneg_of_mul_nonneg_right (h3 ▸ h2.1.1 k) hm
    · show G (y₀ + D q) - a = v
      rw [hq, add_sub_cancel, hG _ (mem_simplex_iff_carrier_subset.1 hvs), add_sub_cancel_left]
  · filter_upwards [hGs'] with q h1 hq
    rw [haG, (h1 hq).1, Pi.add_apply, hDk, hy₀.2 k (by simp [hik.symm, hjk.symm]), zero_add]

/-- The parametrisation of a half-sheet is continuous at the origin. -/
theorem IsHalfSheet.tendsto {X : Set (CellModel 1 3)} {e : EuclideanSpace ℝ (Fin 3)}
    {F : EuclideanSpace ℝ (Fin 1) × ℝ → CellModel 1 3} (h : IsHalfSheet X e F) :
    Tendsto F (𝓝[{q | 0 ≤ q.2}] 0) (𝓝 0) := by
  obtain ⟨δ, hδ, hc⟩ := h.exists_lipschitzOnWith 1 one_pos
  have h1 := ((hc.continuousOn 0 ⟨mem_ball_self hδ, le_refl (0 : ℝ)⟩).add
    (halfPlane e).continuous.continuousWithinAt).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hδ)) self_mem_nhdsWithin)
  have h2 : (fun q => F q - halfPlane e q) + halfPlane e = F := funext fun q => sub_add_cancel _ _
  rwa [h2, ContinuousWithinAt, h.map_zero] at h1

/-- Different triangles leave an edge in different directions. -/
theorem IsHalfSheet.ne (hT : T.IsOfClass (𝓡∂ 4) ∞) (hφ : IsCellTube N φ) {a : CellModel 1 3}
    {X X' : Set (CellModel 1 3)} {e e' : EuclideanSpace ℝ (Fin 3)}
    {F F' : EuclideanSpace ℝ (Fin 1) × ℝ → CellModel 1 3} (h : IsHalfSheet X e F)
    (h' : IsHalfSheet X' e' F') {k : Fin T.numVertices} {m : ℝ} (hm : 0 < m)
    (hk : ∀ᶠ q in 𝓝 0, 0 ≤ q.2 → coords T (φ (a + F q)) k = m * q.2)
    (hk' : ∀ᶠ q in 𝓝 0, 0 ≤ q.2 → coords T (φ (a + F' q)) k = 0) : e ≠ e' := by
  rintro rfl
  obtain ⟨K, δ, hδ, hK⟩ := exists_lipschitzOnWith_coords hT hφ a
  obtain ⟨c, hc, hcm⟩ : ∃ c : ℝ≥0, 0 < c ∧ 2 * K * c < m := by
    refine ⟨⟨m / (2 * K + 1), by positivity⟩, div_pos hm (by positivity), ?_⟩
    show 2 * K * (m / (2 * K + 1)) < m
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨ε, hε, hF⟩ := h.exists_lipschitzOnWith c hc
  obtain ⟨ε', hε', hF'⟩ := h'.exists_lipschitzOnWith c hc
  have h0 : Tendsto (fun r : ℝ => ((0 : EuclideanSpace ℝ (Fin 1)), r)) (𝓝[>] 0)
      (𝓝[{q | 0 ≤ q.2}] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(Continuous.prodMk_right 0).continuousWithinAt,
      eventually_nhdsWithin_of_forall fun r (hr : 0 < r) => hr.le⟩
  have hb : ∀ {ρ : ℝ}, 0 < ρ → ∀ᶠ r : ℝ in 𝓝[>] 0, ((0 : EuclideanSpace ℝ (Fin 1)), r) ∈ ball 0 ρ :=
    fun hρ => h0.eventually (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hρ))
  have hk0 := h0.eventually (eventually_nhdsWithin_of_eventually_nhds (hk.and hk'))
  obtain ⟨r, ⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, hr⟩ :=
    ((((h.tendsto.comp h0).eventually (ball_mem_nhds 0 hδ)).and
      ((h'.tendsto.comp h0).eventually (ball_mem_nhds 0 hδ))).and ((hb hε).and (hb hε')) |>.and
        (hk0.and self_mem_nhdsWithin)).exists
  have hr0 : (0 : ℝ) < r := hr
  have hq : ‖((0 : EuclideanSpace ℝ (Fin 1)), r)‖ = r := by
    simp [Prod.norm_def, hr0.le, abs_of_pos hr0]
  have h7 := h.norm_sub_le hε hF h3 hr0.le
  have h8 := h'.norm_sub_le hε' hF' h4 hr0.le
  have h9 : ‖F (0, r) - F' (0, r)‖ ≤ 2 * c * r := by
    have h10 := norm_sub_le_norm_sub_add_norm_sub (F (0, r)) (halfPlane e (0, r)) (F' (0, r))
    rw [norm_sub_rev (halfPlane e _)] at h10
    rw [hq] at h7 h8
    linarith
  have h10 := hK.norm_sub_le (x := a + F (0, r)) (by simpa using h1) (y := a + F' (0, r))
    (by simpa using h2)
  have h11 := (norm_le_pi_norm _ k).trans h10
  rw [Pi.sub_apply, h5 hr0.le, h6 hr0.le, sub_zero, add_sub_add_left_eq_sub] at h11
  have h12 := (le_abs_self _).trans (h11.trans (mul_le_mul_of_nonneg_left h9 K.coe_nonneg))
  have h13 : m * r ≤ 2 * K * c * r := h12.trans_eq (by ring)
  exact hcm.not_ge (le_of_mul_le_mul_right h13 hr0)

end HandleCalculus.Gompf
