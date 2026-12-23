/-
Near a smooth pair the derivatives of a tame perturbation are near those at the pair.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Embedding
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FamilyBound

/-!
# Tame perturbations near a pair

The derivatives of a tame perturbation extend continuously to the completions of the paths on
`[0, 1] × Y`.  For paths which do not depend on the time this says that on the closed
three-manifold they are near those at a smooth pair, for all smooth pairs near it, and bounded.

## Main results

* `FurtherProofs.MonopoleKnot.exists_norm_le_fieldNorm`: the supremum of a pair.
* `FurtherProofs.MonopoleKnot.exists_near_of_extendsContinuously`: derivatives near a pair.
* `FurtherProofs.MonopoleKnot.exists_le_of_extendsContinuously`: bounds near a pair.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory MonopoleFloer Filter
open FarTopology.InstantonClosed (exists_norm_le_jetNorm)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  [MeasurableSpace Y] [BorelSpace Y] {x : MonopoleFloer.Field Y}

/-- The norms grow with the order. -/
theorem fieldNorm_mono {j k : ℕ} (h : j ≤ k) (x : MonopoleFloer.Field Y) :
    fieldNorm e j x ≤ fieldNorm e k x :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right h 1)) fun _ _ _ => integral_nonneg fun _ =>
      add_nonneg (derivNormSq_nonneg _ _ _) (Finset.sum_nonneg fun _ _ => derivNormSq_nonneg _ _ _))

variable [CompactSpace Y]

include he

/-- A smooth pair is bounded by its `L²_2` norm. -/
theorem exists_norm_le_fieldNorm [ConnectedSpace Y] [T2Space Y] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : MonopoleFloer.Field Y, IsSmoothField h → ∀ y,
      ‖h.1 y‖ ≤ C * fieldNorm e 2 h ∧ ‖h.2 y‖ ≤ C * fieldNorm e 2 h := by
  obtain ⟨A, hA, h1⟩ := exists_norm_le_jetNorm (V := ℝ) he finrank_euclideanSpace_fin
  obtain ⟨B, hB, h2⟩ := exists_norm_le_jetNorm (V := ℍ[ℝ]) he finrank_euclideanSpace_fin
  refine ⟨(A + B) * 2 ^ 2, by positivity, fun h hh y => ?_⟩
  have h0 : 0 ≤ fieldNorm e 2 h := Real.sqrt_nonneg _
  obtain ⟨h3, h4⟩ := jetNorm_component_le he hh 2
  constructor
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have h5 := (h1 _ (contMDiff_pi_space.1 hh.1 i) y).trans (mul_le_mul_of_nonneg_left (h4 i) hA)
    nlinarith
  · have h5 := (h2 _ hh.2 y).trans (mul_le_mul_of_nonneg_left h3 hB)
    nlinarith

/-- **Near a pair** the derivatives of a map that extends continuously are near those at the
pair. -/
theorem exists_near_of_extendsContinuously {k m : ℕ} {σ : Fin m → (ℝ → MonopoleFloer.Field Y) → ℝ}
    {l : (ℝ → MonopoleFloer.Field Y) → ℝ} (h : ExtendsContinuously e q k σ l)
    (hx : IsSmoothField x) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ y, IsSmoothField y → fieldNorm e k (y - x) ≤ ε →
      ∀ hs : Fin m → MonopoleFloer.Field Y, (∀ i, IsSmoothField (hs i)) →
        l (fun _ => fieldDerivative q hs y - fieldDerivative q hs x) ≤
          η * ∏ i, σ i fun _ => hs i := by
  by_contra! hcon
  choose y hy hyx hs hhs hlt using fun n : ℕ => hcon (1 / (n + 1)) Nat.one_div_pos_of_nat
  set z : ℕ → MonopoleFloer.Field Y := fun i => if Even i then y (i / 2) else x with hz
  have hzs : ∀ i, IsSmoothField (z i) := fun i => by
    simp only [hz]
    split_ifs
    exacts [hy _, hx]
  have hs0 : ∀ {a b : MonopoleFloer.Field Y}, IsSmoothField a → IsSmoothField b →
      IsSmoothField (a - b) := fun ha hb => ⟨ha.1.sub hb.1, ha.2.sub hb.2⟩
  have hd : ∀ i, fieldNorm e k (z i - x) ≤ 1 / ((i / 2 : ℕ) + 1 : ℝ) := fun i => by
    simp only [hz]
    split_ifs
    · exact hyx _
    · rw [sub_self, ← zero_smul ℝ x, fieldNorm_smul he k hx, abs_zero, zero_mul]
      positivity
  have hlim : Tendsto (fun i : ℕ => 1 / ((i / 2 : ℕ) + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (Nat.tendsto_div_const_atTop two_ne_zero)
  have hcau : Tendsto (fun p : ℕ × ℕ => pathNormNat e k ((fun _ => z p.1) - fun _ => z p.2)) atTop
      (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    have h1 := (hlim.comp (tendsto_fst (f := atTop (α := ℕ)) (g := atTop (α := ℕ)))).add
      (hlim.comp (tendsto_snd (f := atTop (α := ℕ)) (g := atTop (α := ℕ))))
    rw [add_zero] at h1
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun p => ?_) h1
    have h2 := fieldNorm_add_le he k (hs0 (hzs p.1) hx)
      (isSmoothField_smul (hs0 (hzs p.2) hx) (-1))
    rw [fieldNorm_smul he k (hs0 (hzs p.2) hx), abs_neg, abs_one, one_mul, neg_one_smul,
      neg_sub, sub_add_sub_cancel] at h2
    exact (pathNormNat_const k (z p.1 - z p.2)).trans_le
      (h2.trans (add_le_add (hd p.1) (hd p.2)))
  obtain ⟨⟨n₁, n₂⟩, hN⟩ := eventually_atTop.1 (h.2 (fun i _ => z i)
    (fun i => isSmoothFamily_const (hzs i)) hcau η hη)
  set n := max n₁ n₂
  have h3 := hN (2 * n, 2 * n + 1) ⟨by simp only; omega, by simp only; omega⟩ (fun i _ => hs n i)
    fun i => isSmoothFamily_const (hhs n i)
  have h4 : z (2 * n) = y n := by simp [hz]
  have h5 : z (2 * n + 1) = x := by simp [hz]
  simp only [h4, h5] at h3
  exact (hlt n).not_ge h3

/-- **Near a pair** the derivatives of a map that extends continuously are bounded. -/
theorem exists_le_of_extendsContinuously (hq : IsSmoothMap q) {j k m : ℕ}
    {σ : Fin m → (ℝ → MonopoleFloer.Field Y) → ℝ}
    (h : ExtendsContinuously e q k σ (pathNormNat e j)) (hx : IsSmoothField x) :
    ∃ ε > 0, ∃ C : ℝ, ∀ y, IsSmoothField y → fieldNorm e k (y - x) ≤ ε →
      ∀ hs : Fin m → MonopoleFloer.Field Y, (∀ i, IsSmoothField (hs i)) →
        fieldNorm e j (fieldDerivative q hs y) ≤ C * ∏ i, σ i fun _ => hs i := by
  obtain ⟨ε, hε, h1⟩ := exists_near_of_extendsContinuously he h hx one_pos
  obtain ⟨C, hC⟩ := h.1 (fun _ => x) (isSmoothFamily_const hx)
  refine ⟨ε, hε, 1 + C, fun y hy hyx hs hhs => ?_⟩
  have hD : ∀ {z}, IsSmoothField z → IsSmoothField (fieldDerivative q hs z) := fun hz =>
    isSmoothField_of_family (P := ℝ) (isSmoothFamily_fieldDerivative hq
      (fun i => isSmoothFamily_const (hhs i)) (isSmoothFamily_const hz))
  have h2 := h1 y hy hyx hs hhs
  have h3 := hC (fun i _ => hs i) fun i => isSmoothFamily_const (hhs i)
  rw [show slicewiseDerivative q (fun i _ => hs i) (fun _ => x) = fun _ => fieldDerivative q hs x
    from rfl, pathNormNat_const] at h3
  rw [pathNormNat_const] at h2
  have h4 := fieldNorm_add_le he j (x := fieldDerivative q hs y - fieldDerivative q hs x)
    ⟨(hD hy).1.sub (hD hx).1, (hD hy).2.sub (hD hx).2⟩ (hD hx)
  rw [sub_add_cancel] at h4
  linarith

end FurtherProofs.MonopoleKnot
