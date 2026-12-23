/-
The first row of the polynomials of matrices bounds the poles of the target.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.CoordinateProducts
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleRow
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RowBlowDown
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TargetCoordinates

/-!
# The first row on the target

The first row of the polynomials of matrices is a continuous function on the target of the strips
with poles, and it bounds the poles of the second row.

## Main results

* `SymplecticKhovanov.IsFirstRow.isPoleRow`: the first row bounds the poles.
* `SymplecticKhovanov.IsPoleRow.totalSpace`: the same on products with planes.
-/

open EmbeddedKahler Filter Function HeegaardFloer FurtherProofs.SeidelSmith SeidelSmith Set
open scoped Manifold Topology

noncomputable section

namespace SymplecticKhovanov

section Products

variable {X B F G F₁ : Type*} [TopologicalSpace X] [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup F₁]
  [NormedSpace ℂ F₁] {Φ : X → F} {U : Set X} {f : X → ℂ} {L : F →L[ℂ] F₁} {ϱ : X → F₁}

/-- Products with further coordinates. -/
theorem IsPoleRow.prodMap (h : IsPoleRow Φ U f L ϱ) (hU : IsOpen U) (hf : ContinuousOn f U)
    {g : B → G} (hg : Continuous g) : IsPoleRow (Prod.map Φ g) (Prod.fst ⁻¹' U) (f ∘ Prod.fst)
      (L.comp (ContinuousLinearMap.fst ℂ F G)) (ϱ ∘ Prod.fst) where
  continuous := h.continuous.comp continuous_fst
  apply_eq p hp := h.apply_eq p.1 hp
  exists_norm_mul_le R := by
    obtain ⟨C, hC⟩ := h.exists_norm_mul_le R
    refine ⟨max C 1, fun p hp h0 hR => ?_⟩
    have h1 : ContinuousAt (fun q : X × B => ‖f q.1‖ * ‖g q.2‖) p :=
      ((hf.continuousAt (hU.mem_nhds hp)).comp continuousAt_fst).norm.mul
        (hg.continuousAt.comp continuousAt_snd).norm
    have h2 : ‖f p.1‖ * ‖g p.2‖ < 1 := by
      rw [show f p.1 = 0 from h0, norm_zero, zero_mul]
      exact one_pos
    filter_upwards [continuousAt_fst.eventually (hC p.1 hp h0 hR), h1.eventually_le_const h2]
      with q hq hq' h0
    exact (mul_max_of_nonneg _ _ (norm_nonneg _)).trans_le (max_le_max (hq h0) hq')

/-- **The total space** of the discs with poles. -/
theorem IsPoleRow.totalSpace (h : IsPoleRow Φ U f L ϱ) (hU : IsOpen U) (hf : ContinuousOn f U)
    (N : ℕ) : ∃ L' : (F × (Fin N → ℂ)) × ((ℂ × ℂ) × (ℂ × ℂ)) →L[ℂ] F₁,
      IsPoleRow (X := (X × (Fin N → ℂ)) × PlanePair)
        (Prod.map (Prod.map Φ id) (Prod.map planeEmbedding planeEmbedding)) {p | p.1.1 ∈ U}
        (fun p => f p.1.1) L' (fun p => ϱ p.1.1) :=
  ⟨_, (h.prodMap hU hf continuous_id).prodMap (hU.preimage continuous_fst)
    (hf.comp continuousOn_fst fun _ hp => hp) (isClosedEmbedding_planeEmbedding.continuous.prodMap
      isClosedEmbedding_planeEmbedding.continuous)⟩

end Products

variable {n : ℕ} {M N X : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace N] [ChartedSpace (Fin (2 * n) → ℂ) N] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * n) → ℂ) X] {ι : M → Slice n} {κ : N → Slice n} {j : M → X} {i : N → X}
  {r : X → Fin 2 → Fin n → ℂ}

/-- **The first row bounds the poles.** -/
theorem IsFirstRow.isPoleRow (hr : IsFirstRow ι κ j i r) (h : IsPoleTarget ι κ j i) (hn : n ≠ 0)
    (hκ : Continuous κ) {μ : Fin (2 * n) → ℂ} (hY : range ι = fibre n μ)
    (hZ : range κ = poleSet n (fibrePolynomial μ)) :
    IsPoleRow (extend j ι 0) (range i) (extend i (fun z => poleFunction n (κ z)) 0)
      (LinearMap.toContinuousLinearMap rowCoeff) r where
  continuous := hr.contMDiff.continuous
  apply_eq x hx := by
    obtain ⟨x, rfl⟩ := (h.setOf_ne_zero hn hY hZ).subset hx
    rw [hr.apply_left, h.isChartExtension.isOpenEmbedding.injective.extend_apply]
    rfl
  exists_norm_mul_le R := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    obtain ⟨C, hC⟩ := exists_norm_poleFunction_mul_le (m := m) R
    have hFi := fun z => h.injective.extend_apply (fun z => poleFunction (m + 1) (κ z)) 0 z
    have hi : Topology.IsOpenEmbedding i := .of_continuous_injective_isOpenMap
      h.isLocalDiffeomorph.isLocalHomeomorph.continuous h.injective h.isLocalDiffeomorph.isOpenMap
    refine ⟨C, ?_⟩
    rintro _ ⟨z, rfl⟩ h0 hR
    rw [hFi] at h0
    rw [hr.apply_right] at hR
    rw [← hi.map_nhds_eq, eventually_map]
    filter_upwards [(hκ.tendsto z).eventually (hC _ h0 hR)] with z' hz' h0'
    rw [hFi] at h0' ⊢
    rw [h.extend_apply_eq_poleMap m.succ_ne_zero hY hZ h0']
    exact hz' h0'

/-- At the poles the polynomials of the first row have a common zero. -/
theorem IsFirstRow.coeffResultant_eq_zero (hr : IsFirstRow ι κ j i r) (h : IsPoleTarget ι κ j i)
    (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} (hY : range ι = fibre n μ)
    (hZ : range κ = poleSet n (fibrePolynomial μ)) {x : X} (hx : x ∉ range j) :
    coeffResultant (r x) = 0 := by
  obtain ⟨z, rfl⟩ := (h.range_union_range.ge (mem_univ x)).resolve_left hx
  have h0 := (h.poleFunction_eq_zero_iff hn hY hZ z).2 hx
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [hr.apply_right, ← poleFunction_mul_rowSlope (hZ.subset (mem_range_self z)), h0, zero_mul]

end SymplecticKhovanov
