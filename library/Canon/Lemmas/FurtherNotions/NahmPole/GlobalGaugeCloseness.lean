/-
Fields that differ by less than the pole at the boundary.
-/
import Canon.Lemmas.Gauge.NahmPole.Components
import Canon.Lemmas.Gauge.NahmPole.OrientedChange

/-!
# Fields close at the boundary

Two pairs of fields are close at the boundary when their components differ by `O(y^(ε-1))`.  As the
difference is a tensor it is enough to know this in one chart, where the fields differ at all.

## Main definitions

* `FurtherNotions.NahmPole.IsClose ε F F'`: the fields differ by `O(y^(ε-1))`.

## Main results

* `FurtherNotions.NahmPole.IsClose.trans`: closeness is transitive.
* `FurtherNotions.NahmPole.isClose_of_chart`: closeness from one chart.
-/

open Set Filter Gauge KapustinWitten
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.NahmPole

universe w

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {F F' F'' : Fields P} {ε ε' : ℝ}

/-- The components of `F` and `F'` differ by `O(y^(ε-1))` on the compact parts of every chart inside
a member of the cover. -/
def IsClose (ε : ℝ) (F F' : Fields P) : Prop :=
  ∀ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W, ∀ i, φ.source ⊆ P.baseSet i →
    ∀ K, IsCompact K → K ⊆ domain φ → ∃ C : ℝ, ∀ z ∈ K, 0 < z 3 → ∀ μ,
      ‖F'.connectionIn φ i z μ - F.connectionIn φ i z μ‖ ≤ C * z 3 ^ (ε - 1) ∧
        ‖F'.higgsIn φ i z μ - F.higgsIn φ i z μ‖ ≤ C * z 3 ^ (ε - 1)

/-- Fields are close to themselves. -/
theorem IsClose.refl (ε : ℝ) (F : Fields P) : IsClose ε F F :=
  fun _ _ _ _ _ _ _ => ⟨0, fun _ _ _ _ => by simp⟩

/-- On a compact set powers of the height are bounded by smaller powers. -/
theorem exists_rpow_le_mul_rpow {K : Set Coord} (hK : IsCompact K) {s t : ℝ} (hst : s ≤ t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, 0 < z 3 → z 3 ^ t ≤ B * z 3 ^ s := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_apply 3).continuousOn
  refine ⟨|B| ^ (t - s), by positivity, fun z hz hpos => ?_⟩
  have h1 : z 3 ≤ |B| := ((le_abs_self _).trans (hB z hz)).trans (le_abs_self B)
  calc z 3 ^ t = z 3 ^ (t - s) * z 3 ^ s := by rw [← Real.rpow_add hpos]; ring_nf
    _ ≤ |B| ^ (t - s) * z 3 ^ s := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hpos.le h1 (by linarith)) (Real.rpow_nonneg hpos.le _)

/-- Close fields are close of smaller order. -/
theorem IsClose.mono (h : IsClose ε F F') (hε : ε' ≤ ε) : IsClose ε' F F' := by
  intro φ hφ i hi K hK hKd
  obtain ⟨C, hC⟩ := h φ hφ i hi K hK hKd
  obtain ⟨B, hB0, hB⟩ := exists_rpow_le_mul_rpow hK (show ε' - 1 ≤ ε - 1 by linarith)
  have key : ∀ z ∈ K, 0 < z 3 → C * z 3 ^ (ε - 1) ≤ |C| * B * z 3 ^ (ε' - 1) := fun z hz hpos => by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hpos.le _)).trans
      (mul_le_mul_of_nonneg_left (hB z hz hpos) (abs_nonneg C))
  exact ⟨|C| * B, fun z hz hpos μ => ⟨(hC z hz hpos μ).1.trans (key z hz hpos),
    (hC z hz hpos μ).2.trans (key z hz hpos)⟩⟩

/-- Closeness is transitive. -/
theorem IsClose.trans (h : IsClose ε F F') (h' : IsClose ε F' F'') : IsClose ε F F'' := by
  intro φ hφ i hi K hK hKd
  obtain ⟨C, hC⟩ := h φ hφ i hi K hK hKd
  obtain ⟨C', hC'⟩ := h' φ hφ i hi K hK hKd
  refine ⟨C' + C, fun z hz hpos μ => ?_⟩
  rw [add_mul]
  constructor
  · rw [← sub_add_sub_cancel _ (F'.connectionIn φ i z μ)]
    exact (norm_add_le _ _).trans (add_le_add (hC' z hz hpos μ).1 (hC z hz hpos μ).1)
  · rw [← sub_add_sub_cancel _ (F'.higgsIn φ i z μ)]
    exact (norm_add_le _ _).trans (add_le_add (hC' z hz hpos μ).2 (hC z hz hpos μ).2)

/-- A power of a comparable height. -/
theorem rpow_le_of_comparable {c C y t s : ℝ} (hc : 0 < c) (hy : 0 < y) (h1 : c * y ≤ t)
    (h2 : t ≤ C * y) : t ^ s ≤ (c ^ s + C ^ s) * y ^ s := by
  have hC : 0 < C := pos_of_mul_pos_left ((mul_pos hc hy).trans_le (h1.trans h2)) hy.le
  have ht : 0 < t := (mul_pos hc hy).trans_le h1
  rw [add_mul, ← Real.mul_rpow hc.le hy.le, ← Real.mul_rpow hC.le hy.le]
  rcases le_or_gt 0 s with hs | hs
  · exact (Real.rpow_le_rpow ht.le h2 hs).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg (mul_pos hc hy).le _))
  · exact (Real.rpow_le_rpow_of_nonpos (mul_pos hc hy) h1 hs.le).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (mul_pos hC hy).le _))

/-- The difference of two pairs of fields is a tensor. -/
theorem components_sub_eq_sum {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    {i j : P.ι} (F F' : Fields P) {z : Coord} (hz : z ∈ domain φ) (hpos : 0 < z 3)
    (hzψ : param φ z ∈ ψ.source) (hi : param φ z ∈ P.baseSet i) (hj : param φ z ∈ P.baseSet j)
    (μ : Fin 4) :
    F'.connectionIn φ i z μ - F.connectionIn φ i z μ = P.transition i j (param φ z) *
        (∑ ν, chartJacobian φ ψ z μ ν • (F'.connectionIn ψ j (coords ψ (param φ z)) ν -
          F.connectionIn ψ j (coords ψ (param φ z)) ν)) * P.transition j i (param φ z) ∧
      F'.higgsIn φ i z μ - F.higgsIn φ i z μ = P.transition i j (param φ z) *
        (∑ ν, chartJacobian φ ψ z μ ν • (F'.higgsIn ψ j (coords ψ (param φ z)) ν -
          F.higgsIn ψ j (coords ψ (param φ z)) ν)) * P.transition j i (param φ z) := by
  have hs := fun η => component_eq_sum (𝔸 := 𝔸) η hφ hψ hz hpos hzψ μ
  have h1 : ∀ H : Fields P, H.connectionIn φ j z μ =
      ∑ ν, chartJacobian φ ψ z μ ν • H.connectionIn ψ j (coords ψ (param φ z)) ν :=
    fun H => hs _
  have h2 : ∀ H : Fields P, H.higgsIn φ j z μ =
      ∑ ν, chartJacobian φ ψ z μ ν • H.higgsIn ψ j (coords ψ (param φ z)) ν := fun H => hs _
  simp only [smul_sub, Finset.sum_sub_distrib, ← h1, ← h2]
  rw [connectionIn_change F hφ hz hpos hi hj μ, connectionIn_change F' hφ hz hpos hi hj μ,
    higgsIn_change F hφ hz hpos hi hj μ, higgsIn_change F' hφ hz hpos hi hj μ]
  constructor <;> simp only [mul_sub, sub_mul]
  abel

/-- **Closeness from one chart.**  Fields that agree off the image of a compact set of coordinates
of one chart, and on it differ by `O(y^(ε-1))` in this chart, are close. -/
theorem isClose_of_components [T2Space W] {ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {j : P.ι} (hj : ψ.source ⊆ P.baseSet j)
    {S : Set Coord} (hS : IsCompact S) (hSd : S ⊆ domain ψ)
    (h0 : ∀ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W, ∀ i, ∀ z ∈ domain φ, param φ z ∉ param ψ '' S →
      F'.connectionIn φ i z = F.connectionIn φ i z ∧ F'.higgsIn φ i z = F.higgsIn φ i z)
    {C : ℝ} (hC : ∀ z ∈ S, 0 < z 3 → ∀ μ,
      ‖F'.connectionIn ψ j z μ - F.connectionIn ψ j z μ‖ ≤ C * z 3 ^ (ε - 1) ∧
        ‖F'.higgsIn ψ j z μ - F.higgsIn ψ j z μ‖ ≤ C * z 3 ^ (ε - 1)) : IsClose ε F F' := by
  intro φ hφ i hi K hK hKd
  have hM : IsCompact (param ψ '' S) :=
    hS.image_of_continuousOn ((contMDiffOn_param hψ).continuousOn.mono hSd)
  set K' := K ∩ param φ ⁻¹' (param ψ '' S)
  have hK' : IsCompact K' := hK.of_isClosed_subset
    (((contMDiffOn_param hφ).continuousOn.mono hKd).preimage_isClosed_of_isClosed hK.isClosed
      hM.isClosed) inter_subset_left
  have hsrc : ∀ z ∈ K', param φ z ∈ ψ.source := fun z hz => by
    obtain ⟨w, hw, hwz⟩ := hz.2
    exact hwz ▸ param_mem_source (hSd hw)
  have hcS : ∀ z ∈ K', coords ψ (param φ z) ∈ S := fun z hz => by
    obtain ⟨w, hw, hwz⟩ := hz.2
    rw [← hwz, coords_param (hSd hw)]
    exact hw
  have hK'd : K' ⊆ domain φ ∩ param φ ⁻¹' ψ.source := fun z hz => ⟨hKd hz.1, hsrc z hz⟩
  obtain ⟨c, D, hc, -, hcD⟩ := exists_mul_le_coords_le_mul hφ hψ hK' hK'd
  have hJ : ∀ μ ν, ∃ B, ∀ z ∈ K', ‖chartJacobian φ ψ z μ ν‖ ≤ B := fun μ ν =>
    hK'.exists_bound_of_continuousOn ((continuousOn_chartJacobian hφ hψ μ ν).mono hK'd)
  choose B hB using hJ
  have hT : ∀ a b, (∀ z ∈ K', param φ z ∈ P.baseSet a ∩ P.baseSet b) →
      ∃ B, ∀ z ∈ K', ‖P.transition a b (param φ z)‖ ≤ B := fun a b hab =>
    hK'.exists_bound_of_continuousOn ((contDiffOn_transition_param hφ a b).continuousOn.mono
      fun z hz => ⟨hKd hz.1, hab z hz⟩)
  have hij : ∀ z ∈ K', param φ z ∈ P.baseSet i ∩ P.baseSet j := fun z hz =>
    ⟨hi (param_mem_source (hKd hz.1)), hj (hsrc z hz)⟩
  obtain ⟨B₁, hB₁⟩ := hT i j hij
  obtain ⟨B₂, hB₂⟩ := hT j i fun z hz => (hij z hz).symm
  set D' := |C| * (c ^ (ε - 1) + D ^ (ε - 1))
  refine ⟨∑ μ, |B₁| * (∑ ν, |B μ ν| * |D'|) * |B₂|, fun z hz hpos μ => ?_⟩
  have hnn : 0 ≤ z 3 ^ (ε - 1) := Real.rpow_nonneg hpos.le _
  have hle : |B₁| * (∑ ν, |B μ ν| * |D'|) * |B₂| ≤ ∑ μ, |B₁| * (∑ ν, |B μ ν| * |D'|) * |B₂| :=
    Finset.single_le_sum (f := fun μ => |B₁| * (∑ ν, |B μ ν| * |D'|) * |B₂|)
      (fun κ _ => by positivity) (Finset.mem_univ μ)
  by_cases hzM : param φ z ∈ param ψ '' S
  · have hzK : z ∈ K' := ⟨hz, hzM⟩
    obtain ⟨hci, hcj⟩ := hij z hzK
    obtain ⟨e1, e2⟩ := components_sub_eq_sum hφ hψ F F' (hKd hz) hpos (hsrc z hzK) hci hcj μ
    have hpos' := (coords_param_pos_iff hφ hψ (hKd hz) (hsrc z hzK)).2 hpos
    have hb := hC _ (hcS z hzK) hpos'
    have hpow : C * coords ψ (param φ z) 3 ^ (ε - 1) ≤ |D'| * z 3 ^ (ε - 1) := by
      refine (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hpos'.le _)).trans ?_
      refine (mul_le_mul_of_nonneg_left (rpow_le_of_comparable (s := ε - 1) hc hpos
        (hcD z hzK).1 (hcD z hzK).2) (abs_nonneg C)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hnn
    have key : ∀ f : Fin 4 → 𝔸, (∀ ν, ‖f ν‖ ≤ |D'| * z 3 ^ (ε - 1)) →
        ‖P.transition i j (param φ z) * (∑ ν, chartJacobian φ ψ z μ ν • f ν) *
          P.transition j i (param φ z)‖ ≤
            |B₁| * (∑ ν, |B μ ν| * |D'|) * |B₂| * z 3 ^ (ε - 1) := fun f hf => by
      have h1 : ‖∑ ν, chartJacobian φ ψ z μ ν • f ν‖ ≤ (∑ ν, |B μ ν| * |D'|) * z 3 ^ (ε - 1) := by
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
        rw [mul_assoc]
        exact (norm_smul_le _ _).trans (mul_le_mul ((hB μ ν z hzK).trans (le_abs_self _)) (hf ν)
          (norm_nonneg _) (abs_nonneg _))
      calc _ ≤ |B₁| * ((∑ ν, |B μ ν| * |D'|) * z 3 ^ (ε - 1)) * |B₂| :=
            (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
              (mul_le_mul ((hB₁ z hzK).trans (le_abs_self _)) h1 (norm_nonneg _) (abs_nonneg _)))
              ((hB₂ z hzK).trans (le_abs_self _)) (norm_nonneg _) (by positivity))
        _ = _ := by ring
    rw [e1, e2]
    exact ⟨(key _ fun ν => (hb ν).1.trans hpow).trans (mul_le_mul_of_nonneg_right hle hnn),
      (key _ fun ν => (hb ν).2.trans hpow).trans (mul_le_mul_of_nonneg_right hle hnn)⟩
  · obtain ⟨e1, e2⟩ := h0 φ hφ i z (hKd hz) hzM
    rw [e1, e2, sub_self, sub_self, norm_zero, and_self]
    exact mul_nonneg (Finset.sum_nonneg fun κ _ => by positivity) hnn

/-- Closeness from one chart, for fields whose forms agree off a compact set. -/
theorem isClose_of_chart [T2Space W] {ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {j : P.ι} (hj : ψ.source ⊆ P.baseSet j)
    {S : Set Coord} (hS : IsCompact S) (hSd : S ⊆ domain ψ)
    (h0 : ∀ i, ∀ x : interiorOpens W, (x : W) ∉ param ψ '' S →
      F'.connection.form i x = F.connection.form i x ∧ F'.higgs.1 i x = F.higgs.1 i x)
    {C : ℝ} (hC : ∀ z ∈ S, 0 < z 3 → ∀ μ,
      ‖F'.connectionIn ψ j z μ - F.connectionIn ψ j z μ‖ ≤ C * z 3 ^ (ε - 1) ∧
        ‖F'.higgsIn ψ j z μ - F.higgsIn ψ j z μ‖ ≤ C * z 3 ^ (ε - 1)) : IsClose ε F F' := by
  refine isClose_of_components hψ hj hS hSd (fun φ _ i z _ hzS => ?_) hC
  by_cases hm : param φ z ∈ interiorOpens W
  · obtain ⟨e1, e2⟩ := h0 i ⟨param φ z, hm⟩ hzS
    constructor <;> funext μ <;>
      simp only [Fields.connectionIn, Fields.higgsIn, component, dif_pos hm, e1, e2]
  · constructor <;> funext μ <;>
      simp only [Fields.connectionIn, Fields.higgsIn, component, dif_neg hm]

end FurtherNotions.NahmPole

end
