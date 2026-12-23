/-
The longitude family of a frame is in subordinate position to the meridian family.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.Proofs.FrameTriple

/-!
# The position of the longitude family

The longitude family of a frame for the surgery triangle consists of small translates of the cores,
each of which meets its core in two points, and of the longitude, which meets the meridian in one
point.

## Main results

* `FurtherProofs.OpenBook.meridian_inter_longitude`: the points of both families.
* `FurtherProofs.OpenBook.hasSubordinatePosition_longitudeSystem`: the position.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame FloerTheory.NegativeDefinite
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace FurtherProofs.OpenBook

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t) {ε : ℝ}
  (hε : 0 < ε) (hε' : ε < 1 / 2)
include hε hε'

/-- A point of a tunnel on a circle of the third family is on the circle of that tunnel. -/
theorem eq_castSucc_of_band_mem_longitudeSystem {i : Fin (t + 1)} {k : Fin t} {p : ℝ × ℝ}
    (hp : |p.2| < 1) (h : F.band k p ∈ range (F.longitudeSystem ε i)) : i = k.castSucc := by
  obtain ⟨v, hv⟩ := h
  induction i using Fin.lastCases with
  | last =>
    simp only [longitudeSystem, Fin.snoc_last, graphCircle, circleDescent] at hv
    exact absurd hv.symm (F.band_ne_torus k p hp _ (F.longitude_mem_cross _))
  | cast i =>
    simp only [longitudeSystem, Fin.snoc_castSucc, graphCircle, circleDescent] at hv
    rw [F.band_disjoint i k _ p (abs_longitudeGraph_lt hε hε' _) hp hv]

/-- **A meridian circle meets only its partner in the third family**, in one point on the torus and
in two points in a tunnel. -/
theorem meridian_inter_longitude :
    (∀ i j, j ≠ i → Disjoint (range (F.meridianSystem i)) (range (F.longitudeSystem ε j))) ∧
    (range (F.meridianSystem (Fin.last t)) ∩ range (F.longitudeSystem ε (Fin.last t))).ncard = 1 ∧
    ∀ k : Fin t, (range (F.meridianSystem k.castSucc) ∩
        range (F.longitudeSystem ε k.castSucc)).ncard = 2 := by
  have h0 : F.torus (0, 3 / 10 * 0) = F.torus (0, 0) := by rw [mul_zero]
  have hl : F.torus (0, 0) ∈ range (F.meridianSystem (Fin.last t)) ∩
      range (F.longitudeSystem ε (Fin.last t)) := by
    simp only [meridianSystem, longitudeSystem, Fin.snoc_last, range_meridian, range_longitude]
    exact ⟨⟨0, rfl⟩, 0, rfl⟩
  have hmem : ∀ {i j p}, p ∈ range (F.meridianSystem i) → p ∈ range (F.longitudeSystem ε j) →
      (∃ k s, Real.sin (s - π / 3) = 0 ∧ p = F.band k (s, 0) ∧ i = k.castSucc ∧ j = k.castSucc) ∨
        (p = F.torus (0, 0) ∧ i = Fin.last t ∧ j = Fin.last t) := fun {i j p} hb hc => by
    rcases F.mem_meridian_longitude
      ⟨mem_iUnion.2 ⟨i, hb⟩, mem_iUnion.2 ⟨j, hc⟩⟩ hε hε' with ⟨k, s, hs, rfl⟩ | rfl
    · exact Or.inl ⟨k, s, hs, rfl, eq_castSucc_of_band_mem_meridianSystem F (by simp) hb,
        eq_castSucc_of_band_mem_longitudeSystem F hε hε' (by simp) hc⟩
    · refine Or.inr ⟨rfl, eq_last_of_torus_mem_meridianSystem F (ε := 0) (h0 ▸ hb), ?_⟩
      by_contra hj
      exact disjoint_left.1 (F.disjoint_longitudeSystem hε hε' hj) hc hl.2
  refine ⟨fun i j hji => disjoint_left.2 fun p hb hc => ?_, ?_, fun k => ?_⟩
  · rcases hmem hb hc with ⟨k, s, -, -, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> exact hji rfl
  · refine ncard_eq_one.2 ⟨F.torus (0, 0), Subset.antisymm (fun p hp => ?_)
      (singleton_subset_iff.2 hl)⟩
    rcases hmem hp.1 hp.2 with ⟨k, s, -, -, hk, -⟩ | ⟨e, -, -⟩
    · exact absurd hk.symm (Fin.castSucc_ne_last k)
    · exact e
  · have hne : F.band k (π / 3, 0) ≠ F.band k (π / 3 + π, 0) := fun e => by
      obtain ⟨-, l, hl⟩ := (F.isBand k).injective (π / 3, 0) (π / 3 + π, 0) (by simp) (by simp) e
      have h2 : (2 * l + 1 : ℤ) = (0 : ℤ) := by
        have hl' : ((2 * l + 1 : ℤ) : ℝ) * π = 0 := by push_cast; simp only at hl; linarith
        exact_mod_cast (mul_eq_zero.1 hl').resolve_right Real.pi_pos.ne'
      omega
    rw [← ncard_pair hne]
    refine congrArg ncard (Subset.antisymm (fun p hp => ?_) ?_)
    · rcases hmem hp.1 hp.2 with ⟨k', s, hs, rfl, hk, -⟩ | ⟨-, hk, -⟩
      · obtain rfl := Fin.castSucc_injective t hk
        obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hs
        have hper : Periodic (fun u => F.band k (u, (0 : ℝ))) (2 * π) := fun u =>
          (F.isBand k).periodic u 0
        rcases Int.even_or_odd' m with ⟨l, rfl | rfl⟩
        · left
          rw [show s = π / 3 + l * (2 * π) by push_cast at hm; linarith]
          exact (hper.int_mul l) _
        · right
          rw [show s = π / 3 + π + l * (2 * π) by push_cast at hm; linarith]
          exact (hper.int_mul l) _
      · exact absurd hk (Fin.castSucc_ne_last k)
    · rintro _ (rfl | rfl) <;>
        refine ⟨?_, ?_⟩ <;>
        simp only [meridianSystem, longitudeSystem, Fin.snoc_castSucc] <;>
        exact F.mem_range_graphCircle_band k
          (fun s => by simp [show s + 2 * π - π / 3 = s - π / 3 + 2 * π by ring]) (by simp)

omit hε' in
/-- **The third family is subordinate to the meridian system**: one framing and translates. -/
theorem hasSubordinatePosition_longitudeSystem [RiemannSurface S] (hε4 : ε < 1 / 4) :
    HasSubordinatePosition F.meridianSystem (F.longitudeSystem ε) F.base 1 := by
  have hε' : ε < 1 / 2 := by linarith
  obtain ⟨hdisj, hone, htwo⟩ := meridian_inter_longitude F hε hε'
  refine ⟨Equiv.refl _, {Fin.last t}, Finset.card_singleton _, hdisj,
    fun i hi => by rw [Finset.mem_singleton.1 hi]; exact hone, fun i hi => ?_⟩
  induction i using Fin.lastCases with
  | last => simp at hi
  | cast k =>
    have hper : ∀ r : ℝ, Periodic (fun s => F.band k (s, r * (2 * ε * Real.sin (s - π / 3))))
        (2 * π) := fun r => (F.isBand k).periodic_graph fun s => by
      simp [show s + 2 * π - π / 3 = s - π / 3 + 2 * π by ring]
    set H : I × Circle → S := fun p =>
      circleDescent (fun s => F.band k (s, (p.1 : ℝ) * (2 * ε * Real.sin (s - π / 3)))) p.2 with hH
    have h1 : (fun u => H (1, u)) = F.longitudeSystem ε k.castSucc := funext fun u => by
      simp [hH, longitudeSystem, graphCircle, circleDescent]
    refine ⟨htwo k, H, ?_, fun u => ?_, ?_, ?_, fun p => ?_⟩
    · refine (IsOpenQuotientMap.id.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
        Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩).isQuotientMap
          |>.continuous_iff.2 ?_
      have hc : Continuous fun p : I × ℝ =>
          F.band k (p.2, (p.1 : ℝ) * (2 * ε * Real.sin (p.2 - π / 3))) :=
        (F.isBand k).contMDiff.continuous.comp (by fun_prop)
      exact hc.congr fun p => (circleDescent_exp (hper p.1) p.2).symm
    · simp [hH, meridianSystem, graphCircle, circleDescent]
    · rw [h1]
      exact (F.isSmoothEmbedding_longitudeSystem hε hε' k.castSucc).isEmbedding.injective
    · rw [h1]
      rfl
    · obtain ⟨r, u⟩ := p
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      have hy : |(r : ℝ) * (2 * ε * Real.sin (s - π / 3))| < 1 / 2 := by
        have h2 : |2 * ε * Real.sin (s - π / 3)| ≤ 2 * ε := by
          rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * ε)]
          exact mul_le_of_le_one_right (by linarith) (Real.abs_sin_le_one _)
        rw [abs_mul, abs_of_nonneg r.2.1]
        exact (mul_le_mul r.2.2 h2 (abs_nonneg _) zero_le_one).trans_lt (by linarith)
      have hy1 : |(r : ℝ) * (2 * ε * Real.sin (s - π / 3))| < 1 := by linarith
      have e : H (r, Circle.exp s) = F.band k (s, (r : ℝ) * (2 * ε * Real.sin (s - π / 3))) :=
        circleDescent_exp (hper r) s
      rw [e]
      rintro (hz | hm | hm)
      · exact F.base_outside (Or.inl (mem_iUnion.2 ⟨k, _, hy, hz⟩))
      · obtain hm | hm := hm
        · exact hm
        · obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hm
          exact hj (eq_castSucc_of_band_mem_meridianSystem F hy1 hm)
      · obtain hm | hm := hm
        · exact hm
        · obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hm
          exact hj (eq_castSucc_of_band_mem_longitudeSystem F hε hε' hy1 hm)

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
