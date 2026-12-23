/-
Charts around the discs of a fan.
-/
import Canon.Bridge.Proofs.Kuperberg.NeatMeridian
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.DiscMap
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.FanBall

/-!
# The discs of a fan

The discs along which a fan cuts a handlebody are the middle discs of meridian charts, and they are
off the ball in which the fan starts.

## Main results

* `exists_fanCharts`: the charts.
-/

open Set Metric Function Filter Canon.Chartwise Kuperberg Manifold
open IsPresentedFraming (IsFan fanInversion)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ}
  {σ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ Θ : EuclideanSpace ℝ (Fin 3) → M}
  {F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **The discs of a fan** are the middle discs of meridian charts. -/
theorem exists_fanCharts (hσ : σ = 1 ∨ σ = -1) (hF : IsFraming o F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hχ : IsSurfaceChart o h χ) (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z)
    (hΘ : IsFan G {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ) :
    ∃ e : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M,
      (∀ j, IsMeridianChart (fun p => σ * h p) (e j)) ∧
      (∀ j, e j '' (sphere 0 1 ×ˢ {0}) = range (γ j)) ∧
      (Pairwise fun i j => Disjoint (meridianDisc (e i)) (meridianDisc (e j))) ∧
      (∀ j, Disjoint (χ '' startBall σ) (meridianDisc (e j))) ∧
      Θ '' {v | 0 < σ * v 2} =
        ({p | 0 ≤ σ * h p} \ {p | σ * h p ≤ 0}) \ ⋃ j, meridianDisc (e j) := by
  obtain ⟨-, -, -, -, ⟨d, hd, hdd, hΘD, -⟩, hΘχ, -⟩ := hΘ
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hreg' : ∀ p, σ * h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun p => σ * h p) p ≠ 0 := fun p hp h0 =>
      by
    have h1 := const_smul_mfderiv (I := 𝓡 3) (z := p) (hh.mdifferentiableAt (by simp)) σ
    exact hreg p ((mul_eq_zero.1 hp).resolve_left hσ0)
      ((smul_eq_zero.1 (h1.symm.trans h0)).resolve_left hσ0)
  choose e he hed using fun j => exists_isMeridianChart_of_isNeatAt hF (h := fun p => σ * h p)
    (contMDiff_const.mul hh) hreg' (hd j).1 (fun z => (hd j).2.1 (mem_range_self z)) (hd j).2.2.1
      (hd j).2.2.2.2
  have hdisc : ∀ j, meridianDisc (e j) = range (d j) := fun j => by
    rw [← hed j, meridianDisc, prod_singleton, image_image]
  -- the points of a disc on the surface
  have hrim : ∀ j, ∀ x ∈ range (d j), σ * h x ≤ 0 → x ∈ range (γ j) := by
    rintro j _ ⟨z, rfl⟩ hz
    have h1 := ((hd j).2.2.1 z).1 hz
    exact ⟨⟨z, mem_sphere_zero_iff_norm.2 h1⟩, ((hd j).2.2.2.1 z _ rfl).symm⟩
  have hγ : ∀ j u, γ j u ∈ range (d j) ∧ σ * h (γ j u) = 0 := fun j u => by
    have hu : (u : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 u.norm_coe.le
    have h1 : d j ⟨u, hu⟩ = γ j u := (hd j).2.2.2.1 ⟨u, hu⟩ u rfl
    exact h1 ▸ ⟨mem_range_self _, le_antisymm (((hd j).2.2.1 ⟨u, hu⟩).2 u.norm_coe)
      ((hd j).2.1 (mem_range_self _))⟩
  refine ⟨e, he, fun j => Subset.antisymm ?_ ?_, fun i j hij => ?_, fun j => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hpD : p ∈ closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) := ⟨sphere_subset_closedBall hp.1, hp.2⟩
    exact hrim j _ ((hdisc j).subset (mem_image_of_mem _ hpD))
      (((he j).eq_zero_iff p ((he j).disc_subset hpD)).2 (mem_sphere_zero_iff_norm.1 hp.1)).le
  · rintro _ ⟨u, rfl⟩
    obtain ⟨p, hp, hpu⟩ := (hdisc j).superset (hγ j u).1
    refine ⟨p, ⟨mem_sphere_zero_iff_norm.2 ?_, hp.2⟩, hpu⟩
    exact ((he j).eq_zero_iff p ((he j).disc_subset hp)).1 (hpu ▸ (hγ j u).2)
  · simp only [hdisc]
    exact hdd hij
  · rw [hdisc]
    refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ hwd
    by_cases hpos : 0 < σ * h (χ w)
    · obtain ⟨v, hv, -, hvw⟩ := exists_apply_eq_of_mem_startBall hσ hχ.2.2.2 hΘχ hw hpos
      exact (hΘD.subset ⟨v, hv, hvw⟩).2 (mem_iUnion.2 ⟨j, hwd⟩)
    · obtain ⟨u, hu⟩ := hrim j _ hwd (not_lt.1 hpos)
      exact hoff w (norm_le_one_of_mem_startBall hσ hw) j u hu.symm
  · rw [iUnion_congr hdisc]
    exact hΘD

end FurtherProofs.KuperbergFramed
