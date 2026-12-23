/-
Lemmas only: the small triangles at the top of two waves of a band family.
-/
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.AntichainEnds
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.RegionUnits
import Canon.Lemmas.FloerAnalysis.CONT.Transport.SymmetricMap
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerApplications.Signs.Finger.FingerRegions

/-!
# Small triangles at the top of two waves

Where the second and third family are two waves of a band family, the regions along a short shift
lie in the bands about the angles of the top, off the basepoints and disjoint.  So an antichain of
triangle domains read off that part of the bands makes them small triangles (Ozsváth and Szabó,
the proof of Theorem 7.3).

## Main definitions

* `FurtherTheory.TriangleLevels.topZone`: the bands about the angles of the top.

## Main results

* `FurtherTheory.TriangleLevels.hasSmallTriangles_of_waveRegions`: the small triangles.
-/

open Set Function Metric HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily bandCurve wave topAngle topPoint abs_wave_le)
open FarFloer.Signs (HasWaveRegion')
open scoped Manifold Real

noncomputable section

namespace FurtherTheory.TriangleLevels

open FloerTheory
/-- The points of the bands with an angle at a margin `ε` from the one opposite to the top. -/
def topZone {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (G : Fin d → ℝ × ℝ → S)
    (ε : ℝ) (v v' : ℝ × ℝ) : Set S :=
  ⋃ i, G i '' {q | |q.2| < 1 ∧ ε - 1 < Real.cos (q.1 - topAngle G v v' i)}

/-- **Small triangles of short shifts.**  Where a generator and its shift have regions at the top
of two waves, an antichain read off the bands about the top makes small triangles. -/
theorem hasSmallTriangles_of_waveRegions {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}
    {K₀ : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface} (hG : IsBandFamily K₀ G)
    (hw : range D.w ⊆ K₀) {v v' : ℝ × ℝ} (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1)
    (hj : D.curve j = bandCurve G v) (hl : D.curve l = bandCurve G v') {ε : ℝ}
    {x : D.Generator i j} {θ : D.Generator j l} {y : D.Generator i l}
    (hθ : θ.1 = SymmetricProductSpace.mk (topPoint G v v')) (τ : Equiv.Perm (Fin D.d))
    {r r' : Fin D.d → D.Surface} (hx : x.1 = SymmetricProductSpace.mk r)
    (hy : y.1 = SymmetricProductSpace.mk r')
    (hreg : ∀ k, HasWaveRegion' G (D.curve i) ε v v' k (τ k) (r k) (r' k))
    (hanti : HasTriangleAntichain (topZone G ε v v') x θ y) : HasSmallTriangles x θ y := by
  choose K E Φ Ψ χ hT hKG hΨx hΨy hΨθ using hreg
  have hwave : ∀ {u : ℝ × ℝ}, |u.1| + |u.2| < 1 → ∀ t, |wave u t| < 1 := fun h t =>
    (abs_wave_le _ t).trans_lt h
  -- the regions meet the waves of their own band only
  have hband : ∀ k, ∀ z ∈ K k, ∀ b (q : ℝ × ℝ), |q.2| < 1 → G b q = z → b = τ k := by
    intro k z hz b q hq e
    obtain ⟨s, ⟨hs, -⟩, hsz⟩ := hKG k hz
    exact hG.eq_of_apply_eq b (τ k) q s hq hs (e.trans hsz.symm)
  have hdisj : Pairwise (onFun Disjoint K) := fun k k' hkk => disjoint_left.2 fun z hz hz' => by
    obtain ⟨s, ⟨hs, -⟩, hsz⟩ := hKG k hz
    exact hkk (τ.injective (hband k' z hz' (τ k) s hs hsz))
  have hown : ∀ {u : ℝ × ℝ}, |u.1| + |u.2| < 1 → ∀ k,
      circleSet (bandCurve G u) ∩ K k ⊆ range (bandCurve G u (τ k)) := fun {u} hu k z hz => by
    obtain ⟨b, hb⟩ := mem_iUnion.1 hz.1
    have hb' := hb
    rw [hG.range_bandCurve] at hb'
    obtain ⟨t, ht⟩ := hb'
    rwa [← hband k z hz.2 b (t, wave u t) (hwave hu t) ht]
  refine ⟨τ, K, E, Φ, Ψ, χ, fun k => by rw [hj, hl]; exact hT k, hdisj, ?_, ?_,
    hx.trans (congrArg _ (funext fun k => (hΨx k).symm)), ?_,
    hy.trans (congrArg _ (funext fun k => (hΨy k).symm)), fun m k hm => ?_,
    hanti.mono (iUnion_subset fun k => (hKG k).trans
      (subset_iUnion (fun b => G b '' {q | |q.2| < 1 ∧
        ε - 1 < Real.cos (q.1 - topAngle G v v' b)}) (τ k)))⟩
  · rw [hj]
    exact hown hv
  · rw [hl]
    exact hown hv'
  · rw [hθ]
    exact (FloerAnalysis.Transport.mk_comp_perm (topPoint G v v') τ).symm.trans
      (congrArg _ (funext fun k => (hΨθ k).symm))
  · obtain ⟨s, ⟨hs, -⟩, hsz⟩ := hKG k hm
    exact hG.notMem _ s hs (hsz ▸ hw ⟨m, rfl⟩)

end FurtherTheory.TriangleLevels
end
