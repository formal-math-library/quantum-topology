/-
Lemmas only: the lens, the shift and the small regions of a small finger.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.FarPoints
import Canon.Lemmas.FloerApplications.Signs.Finger.Generators
import Canon.Lemmas.FloerApplications.Signs.Finger.Proofs.FingerRegions
import Canon.Lemmas.FloerApplications.Signs.Finger.PushedRegions
import Canon.Lemmas.FloerApplications.Signs.Finger.Slices

/-!
# A small finger

At a tangency of circles with the cores of bands every small finger has a lens between two new
crossings that misses given points off the circles, and a shift of the other crossings along the
bands whose translates are the corners of small regions at the tops of the two waves (Ozsváth and
Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, Section 7.3).

## Main results

* `FloerTheory.Finger.eventually_birth`: the data of a small finger.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily IsCircleSystem bandCurve wave)
open FarFloer.Signs (IsTangencyAt IsBandShift IsBirthCrossing IsGraphLens openGraphLens
  HasWaveRegion)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.Finger

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [PreconnectedSpace S] {d : ℕ} {K w : Set S} {G : Fin d → ℝ × ℝ → S} {a : Fin d → Circle → S}
  {A : ℝ} {i₀ : Fin d} {u₀ ρ : ℝ} {q : ℝ → ℝ}

omit [RiemannSurface S] [CompactSpace S] [PreconnectedSpace S] in
/-- The waves of a finger are its graphs. -/
theorem range_bandCurve_eq_bandGraph (hG : IsBandFamily K G) (k : ℝ) (i : Fin d) :
    range (bandCurve G (k * A, 0) i) =
      range (FarFloer.Signs.bandGraph G (fun _ u => A * Real.sin u) k i) := by
  rw [hG.range_bandCurve]
  exact congrArg range (funext fun u => by simp [FarFloer.Signs.bandGraph, wave, mul_assoc])

/-- **A small finger.**  For small positive `k` the finger from the wave `-k A sin` to `k A sin`
has a lens between two angles, off the given points, and a shift that makes the two a birth of
crossings, with a region at the top of the waves for each translate. -/
theorem eventually_birth (hG : IsBandFamily K G)
    (W : IsTangencyAt G (fun _ u => A * Real.sin u) (fun j => a j ∘ Circle.exp) i₀ u₀ q ρ)
    (ha : CurveFamily.IsCurveFamily a) (hα : IsCircleSystem (∅ : Set S) fun j => a j ∘ Circle.exp)
    (hb : CurveFamily.IsCurveFamily (bandCurve G 0)) (hw : w.Finite)
    (hwoff : w ⊆ univ \ (circleSet a ∪ circleSet (bandCurve G 0))) :
    ∃ ε > 0, ∀ᶠ k in 𝓝[>] (0 : ℝ),
      CurveFamily.IsCurveFamily (bandCurve G (-(k * A), 0)) →
      CurveFamily.IsCurveFamily (bandCurve G (k * A, 0)) →
      CurveFamily.Crosses a (bandCurve G (-(k * A), 0)) →
      ∃ ua ∈ Ioo (u₀ - ρ) u₀, ∃ ub ∈ Ioo u₀ (u₀ + ρ),
        q ua = k * (A * Real.sin ua) ∧ q ub = k * (A * Real.sin ub) ∧
        (∀ u ∈ Ioo ua ub, q u ≠ k * (A * Real.sin u)) ∧
        Disjoint w (G i₀ '' openGraphLens q (fun u => k * (A * Real.sin u)) ua ub) ∧
        (∃ lo hi, IsGraphLens q (fun u => k * (A * Real.sin u)) lo ua ub hi ρ ∧
          ∀ u ∈ Ioo lo hi, ∀ y, |y| < ρ → (G i₀ (u, y) ∈ circleSet a ↔ y = q u) ∧
            (G i₀ (u, y) ∈ circleSet (bandCurve G (k * A, 0)) ↔ y = k * (A * Real.sin u))) ∧
        ∃ (k₀ : Fin d) (T : S → S),
          (∀ p p' : S, p ≠ p' → ({p, p'} : Set S) = {G i₀ (ua, q ua), G i₀ (ub, q ub)} →
            IsBirthCrossing (range ∘ a) (range ∘ bandCurve G (-(k * A), 0))
              (range ∘ bandCurve G (k * A, 0)) k₀ i₀ T p p') ∧
          ∀ j i, ∀ x ∈ range (a j) ∩ range (bandCurve G (-(k * A), 0) i),
            HasWaveRegion G a ε (-(k * A), 0) (k * A, 0) j i x (T x) := by
  obtain ⟨δ, hδ, ε, hε, hreg⟩ := W.exists_fingerRegions hG ha hα
  have hGb : ∀ i u, bandCurve G 0 i (Circle.exp u) = G i (u, 0) := fun i u => by
    have hper : Periodic (FloerAnalysis.Isotopy.waveGraph G (0 : ℝ × ℝ) i) (2 * π) := fun t => by
      simp only [FloerAnalysis.Isotopy.waveGraph, FloerAnalysis.Isotopy.periodic_wave _ t,
        (hG.isBand i).periodic]
    rw [bandCurve, Manifold.circleDescent_exp hper, FloerAnalysis.Isotopy.waveGraph]
    simp [wave]
  have hcore : ∀ x ∈ circleSet (bandCurve G 0), ∃ i u, G i (u, 0) = x := fun x hx => by
    obtain ⟨i, v, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨u, rfl⟩ := Circle.exp_surjective v
    exact ⟨i, u, (hGb i u).symm⟩
  obtain ⟨V, hV, hshort⟩ := FarFloer.Signs.exists_slices hG hcore hδ
  refine ⟨ε, hε, ?_⟩
  filter_upwards [W.eventually_farPoints hG ha hα.contMDiff hb hGb hw hwoff fun p hp => hV p hp.2,
    nhdsWithin_le_nhds (W.eventually_isGraphLens hG hα), hreg, self_mem_nhdsWithin]
    with k hk hlens hk' hk0 hX hY hx
  obtain ⟨ua, hua, ub, hub, hqa, hqb, hno, hne, hwlens, k₀, lo₀, hi₀, Q, Kf, circ, lo, hi, ch, qq,
    T, side, -, -, -, -, hbirth, hshift, -⟩ := hk _ _ hX hY hx
      (fun i => by rw [← range_bandCurve_eq_bandGraph hG, neg_mul])
      (range_bandCurve_eq_bandGraph hG k)
  obtain ⟨lo', hi', L, hbox⟩ := hlens hk0 ua hua ub hub hqa hqb hno
  refine ⟨ua, hua, ub, hub, hqa, hqb, hno, hwlens, ⟨lo', hi', L, fun u hu y hy => ⟨?_, ?_⟩⟩, k₀, T,
    fun p p' hpp hpair => (hbirth p p' hpp hpair).1, fun j i x hx' => ?_⟩
  · rw [← (hbox u hu y hy).1]
    exact iff_of_eq (congrArg (G i₀ (u, y) ∈ ·)
      (iUnion_congr fun j => (Circle.exp_surjective.range_comp (a j)).symm))
  · rw [← (hbox u hu y hy).2]
    exact iff_of_eq (congrArg (G i₀ (u, y) ∈ ·)
      (iUnion_congr fun i => range_bandCurve_eq_bandGraph hG k i))
  · have hcr := (hbirth _ _ hne rfl).1
    refine (hk' rfl rfl (fun x hx => ?_) j i x hx').2.1
    obtain ⟨_, -, hxV, hTV⟩ := hshift x hx
    exact ⟨sdiff_subset (hcr.bijOn.mapsTo hx), hshort _ x hxV (T x) hTV⟩

end FloerTheory.Finger

end
