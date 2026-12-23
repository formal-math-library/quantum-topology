/-
A push away from the discs of a fan.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.BaseGrowth
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.BaseLoops
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.DiscPlane
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.RimChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.TotalPush

/-!
# A push away from the discs of a fan

Near the base points of the circles the lines of a fan may approach the discs slowly. A push away
from the discs outweighs this for two fans over the same discs at once.

## Main results

* `exists_baseChart`: the charts at the base points in which the points are pushed.
* `exists_fanPush`: the push and its properties.
-/

open Set Metric Filter Function Topology Kuperberg Manifold Canon.Chartwise Manifold3.KKT
open IsPresentedFraming (IsFan fanVelocity fanInversion)
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

/-- **A chart at a rim point** in which the surface, the disc and the handlebody without the discs
are given by the first two coordinates. -/
theorem exists_baseChart {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {k : M → ℝ}
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) {g : ℕ} {e : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M}
    (he : ∀ j, IsMeridianChart k (e j))
    (hd : Pairwise fun i j => Disjoint (meridianDisc (e i)) (meridianDisc (e j))) {U : Set M}
    (hU : U = ({p | 0 ≤ k p} \ {p | k p ≤ 0}) \ ⋃ j, meridianDisc (e j)) {j : Fin g} {p : M}
    (hp : p ∈ meridianDisc (e j)) (hp0 : k p = 0) (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k p ≠ 0)
    {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ φ.source ∧ φ.source ⊆ N ∧
      ∀ x ∈ φ.source, φ x 0 = ((e j).symm x).2 ∧ φ x 1 = k x ∧
        (x ∈ U ↔ 0 < φ x 1 ∧ φ x 0 ≠ 0) := by
  obtain ⟨φ, hφ, hpφ, -, h01⟩ := exists_rimChart hk (he j) hp hp0 hreg
  obtain ⟨O, hON, hO, hpO⟩ := mem_nhds_iff.1
    (inter_mem hN (eventually_mem_iff_of_mem_meridianDisc he hd hU hp))
  have hs : (φ.restr O).source = φ.source ∩ O := by rw [φ.restr_source, hO.interior_eq]
  refine ⟨φ.restr O, restr_mem_maximalAtlas _ hφ hO, hs ▸ ⟨hpφ, hpO⟩,
    fun x hx => (hON (hs.subset hx).2).1, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := h01 x (hs.subset hx).1
  refine ⟨h1, h2, ?_⟩
  have h3 := (hON (hs.subset hx).2).2
  rw [φ.restr_apply, h1, h2]
  exact h3

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ}
  {σ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ Θ Θ' : EuclideanSpace ℝ (Fin 3) → M}
  {E G G' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {w w' : OpenPartialHomeomorph M VecThree} {e : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M}

/-- **A common push for two fans** away from the discs near their base points, which outweighs the
approach of the fans to the discs. -/
theorem exists_fanPush (hσ : σ = 1 ∨ σ = -1) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hχ : IsSurfaceChart o h χ)
    (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z)
    (hΘ : IsFan G {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    (hΘ' : IsFan G' {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ')
    (hU : Θ' '' {v | 0 < σ * v 2} = Θ '' {v | 0 < σ * v 2})
    (he : ∀ j, IsMeridianChart (fun p => σ * h p) (e j))
    (hrim : ∀ j, e j '' (sphere 0 1 ×ˢ {0}) = range (γ j))
    (hd : Pairwise fun i j => Disjoint (meridianDisc (e i)) (meridianDisc (e j)))
    (hUe : Θ '' {v | 0 < σ * v 2} =
      ({p | 0 ≤ σ * h p} \ {p | σ * h p ≤ 0}) \ ⋃ j, meridianDisc (e j))
    (hwt : w.target = {v | 0 < σ * v 2}) (hwΘ : ∀ v, w.symm v = Θ v)
    (hwt' : w'.target = {v | 0 < σ * v 2}) (hwΘ' : ∀ v, w'.symm v = Θ' v) :
    ∃ (φ : Fin g → OpenPartialHomeomorph M VecThree) (c c' : Fin g → ℝ) (Y : M → M → M),
      (∀ j, φ j ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M ∧ γ j 1 ∈ (φ j).source ∧ φ j (γ j 1) 0 = 0 ∧
        ∀ x ∈ (φ j).source, φ j x 0 = ((e j).symm x).2 ∧
          (x ∈ Θ '' {v | 0 < σ * v 2} → φ j x 0 ≠ 0)) ∧
      (∀ j, 0 ≤ c j ∧ 0 ≤ c' j ∧ IsGrowing w (φ j) (EuclideanSpace.single 2 σ) (c j) (γ j 1) ∧
        IsGrowing w' (φ j) (EuclideanSpace.single 2 σ) (c' j) (γ j 1)) ∧
      (∀ q₀, ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, ∃ κ D, IsPush ψ κ D ∧
        ∀ᶠ q in 𝓝 q₀, ∀ z, Y q z = pushPoint ψ κ D q z) ∧
      (∀ z ∈ χ '' closedBall !₂[0, σ / 2, 0] (1 / 2), ∀ q, Y q z = z) ∧
      (∀ z ∈ Θ '' {v | 0 < σ * v 2}, ∀ q, Y q z ∈ Θ '' {v | 0 < σ * v 2}) ∧
      (∀ z q, h (Y q z) = h z) ∧
      (∀ j, ∀ p ∈ meridianDisc (e j), ∀ᶠ z in 𝓝 p, ∀ q,
        ((e j).symm z).2 ^ 2 ≤ ((e j).symm (Y q z)).2 ^ 2) ∧
      ∀ j, ∀ᶠ x in 𝓝 (γ j 1) ×ˢ 𝓝 (γ j 1), Y x.1 x.2 ∈ (φ j).source ∧ φ j (Y x.1 x.2) = φ j x.2 +
        ((2 * c' j + 2 * (2 * c j + 1)) * ‖φ j x.2 - φ j x.1‖ * φ j x.2 0) •
          EuclideanSpace.single 0 1 := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσσ : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let k : M → ℝ := fun p => σ * h p
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k := contMDiff_const.mul hh
  have hkreg : ∀ p, k p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k p ≠ 0 := fun p hp => by
    have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k p = σ • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p :=
      const_smul_mfderiv (hh.mdifferentiableAt (by simp)) σ
    rw [h1]
    exact smul_ne_zero hσ0 (hreg p ((mul_eq_zero.1 hp).resolve_left hσ0))
  have hc : ‖(!₂[0, σ / 2, 0] : VecThree)‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [hσσ]
  have hγd : ∀ j, γ j 1 ∈ meridianDisc (e j) ∧ k (γ j 1) = 0 := fun j => by
    obtain ⟨x, hx, hxγ⟩ := (hrim j).symm.subset (mem_range_self 1)
    have hx' : x ∈ closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) := ⟨sphere_subset_closedBall hx.1, hx.2⟩
    rw [← hxγ]
    exact ⟨mem_image_of_mem _ hx', ((he j).eq_zero_iff x ((he j).disc_subset hx')).2
      (mem_sphere_zero_iff_norm.1 hx.1)⟩
  have hball : ∀ j, γ j 1 ∉ χ '' closedBall !₂[0, σ / 2, 0] (1 / 2) := by
    rintro j ⟨v, hv, hvγ⟩
    refine hoff v ?_ j 1 hvγ
    have h1 := norm_add_le (v - !₂[0, σ / 2, 0]) !₂[0, σ / 2, 0]
    rw [sub_add_cancel, hc] at h1
    linarith [mem_closedBall_iff_norm.1 hv]
  have hN : ∀ j, (χ '' closedBall !₂[0, σ / 2, 0] (1 / 2))ᶜ ∩
      {x | ∀ i, i ≠ j → x ∉ meridianDisc (e i)} ∈ 𝓝 (γ j 1) := fun j =>
    inter_mem (((isCompact_closedBall _ _).image
      hχ.1.continuous).isClosed.isOpen_compl.mem_nhds (hball j)) (eventually_all.2 fun i => by
        by_cases hij : i = j
        · simp [hij]
        · filter_upwards [(isCompact_meridianDisc (he i)).isClosed.isOpen_compl.mem_nhds
            (disjoint_right.1 (hd hij) (hγd j).1)] with q hq _ using hq)
  choose φ hφ hγφ hφN hφ01 using fun j =>
    exists_baseChart hk he hd hUe (hγd j).1 (hγd j).2 (hkreg _ (hγd j).2) (hN j)
  have h0 : ∀ j, φ j (γ j 1) 0 = 0 := fun j => by
    obtain ⟨x, hx, hxγ⟩ := (hγd j).1
    rw [(hφ01 j _ (hγφ j)).1, ← hxγ, (e j).left_inv ((he j).disc_subset hx)]
    exact hx.2
  have hnear : ∀ j, ∀ᶠ x in 𝓝 (γ j 1), x ∈ (φ j).source := fun j =>
    (φ j).open_source.mem_nhds (hγφ j)
  have hγU : ∀ j, γ j 1 ∉ Θ '' {v | 0 < σ * v 2} := fun j hj => by
    have h1 := (hUe.subset hj).1.2
    exact h1 (hγd j).2.le
  have hgrow : ∀ {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
      {Ξ : VecThree → M} {v : OpenPartialHomeomorph M VecThree},
      IsFan F {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Ξ →
      Ξ '' {v | 0 < σ * v 2} = Θ '' {v | 0 < σ * v 2} → v.target = {v | 0 < σ * v 2} →
      (∀ x, v.symm x = Ξ x) → ∀ j, ∃ c ≥ 0,
        IsGrowing v (φ j) (EuclideanSpace.single 2 σ) c (γ j 1) := by
    intro F Ξ v hΞ hΞU hvt hvΞ j
    have h1 : ∀ᶠ x in 𝓝 (γ j 1), x ∈ {p | 0 ≤ σ * h p} \ {p | σ * h p ≤ 0} ↔ 0 < φ j x 1 := by
      filter_upwards [hnear j] with x hx
      rw [(hφ01 j x hx).2.1]
      exact ⟨fun h1 => not_le.1 h1.2, fun h1 => ⟨h1.le, h1.not_ge⟩⟩
    obtain ⟨c, hc0, O, hO, hgr⟩ := exists_growth_of_isFanNear hσ hχ.1.continuous.continuousAt hΞ j
      (by rw [hΞU]; exact hγU j) (fun h1 => hball j ⟨_, mem_closedBall_self (by norm_num), h1.symm⟩)
      (hφ j) (hγφ j) (h0 j) (by rw [(hφ01 j _ (hγφ j)).2.1]; exact (hγd j).2) h1
      ((hnear j).mono fun x hx => by rw [hΞU]; exact (hφ01 j x hx).2.2)
    refine ⟨c, hc0, O, hO, fun x r hx hr hseg => ?_⟩
    simp only [hvΞ] at hseg ⊢
    exact hgr x r (hvt.subset hx) hr hseg
  choose c hc0 hcg using hgrow hΘ rfl hwt hwΘ
  choose c' hc0' hcg' using hgrow hΘ' hU hwt' hwΘ'
  have hb : Injective fun j => γ j 1 := fun i j hij => by
    by_contra hne
    exact disjoint_left.1 (hd hne) (hγd i).1 (by
      have h1 : γ i 1 = γ j 1 := hij
      exact h1 ▸ (hγd j).1)
  obtain ⟨Y, hY, hYc, hYp⟩ := exists_totalPush hb hφ hγφ h0
    (C := fun j => 2 * c' j + 2 * (2 * c j + 1)) fun j => by linarith [hc0 j, hc0' j]
  have hY1 : ∀ {j q z a}, Y q z ∈ (φ j).source → φ j (Y q z) = φ j z +
      (a * φ j z 0) • EuclideanSpace.single 0 1 → φ j (Y q z) 0 = (1 + a) * φ j z 0 ∧
        φ j (Y q z) 1 = φ j z 1 := fun {j q z a} h1 h2 => by
    rw [h2]
    constructor <;> simp
    ring
  refine ⟨φ, c, c', Y, fun j => ⟨hφ j, hγφ j, h0 j, fun x hx => ⟨(hφ01 j x hx).1, fun hxU =>
    ((hφ01 j x hx).2.2.1 hxU).2⟩⟩, fun j => ⟨hc0 j, hc0' j, hcg j, hcg' j⟩, hY, fun z hz q => ?_,
    fun z hz q => ?_, fun z q => ?_, fun j p hp => ?_, hYp⟩
  · rcases hYc z with h1 | ⟨j, hj, -⟩
    · exact h1.self_of_nhds q
    · exact ((hφN j hj).1 hz).elim
  · rcases hYc z with h1 | ⟨j, hj, h1⟩
    · rwa [h1.self_of_nhds q]
    · obtain ⟨h2, a, ha, h3⟩ := h1.self_of_nhds q
      obtain ⟨h4, h5⟩ := hY1 h2 h3
      obtain ⟨h6, h7⟩ := (hφ01 j z hj).2.2.1 hz
      refine (hφ01 j _ h2).2.2.2 ⟨h5 ▸ h6, ?_⟩
      rw [h4]
      exact mul_ne_zero (by linarith) h7
  · rcases hYc z with h1 | ⟨j, hj, h1⟩
    · rw [h1.self_of_nhds q]
    · obtain ⟨h2, a, ha, h3⟩ := h1.self_of_nhds q
      have h5 := (hY1 h2 h3).2
      rw [(hφ01 j _ h2).2.1, (hφ01 j z hj).2.1] at h5
      exact mul_left_cancel₀ hσ0 h5
  · rcases hYc p with h1 | ⟨i, hi, h1⟩
    · filter_upwards [h1] with z hz q
      rw [hz q]
    · obtain rfl : i = j := by
        by_contra hij
        exact (hφN i hi).2 j (Ne.symm hij) hp
      filter_upwards [h1, (φ i).open_source.mem_nhds hi] with z hz hzφ q
      obtain ⟨h2, a, ha, h3⟩ := hz q
      rw [← (hφ01 i _ h2).1, ← (hφ01 i z hzφ).1, (hY1 h2 h3).1, mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith))

end FurtherProofs.KuperbergFramed
