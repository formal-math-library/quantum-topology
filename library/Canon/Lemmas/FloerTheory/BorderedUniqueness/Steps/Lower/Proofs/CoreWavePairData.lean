/-
Lemmas only: the discs and triangles of the half of the lower circles and a wave.
-/
import Canon.Lemmas.BorderedFloer.Gluing.NiceBordered
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.BandCores
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.PieceFree
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Proofs.LeftTimes
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.PairDiscs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.CoreCycle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.GeneratorSplit
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.LeftIndex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.MapData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.WaveTop

/-!
# The pieces of the half of the cores

Together with a small wave of their bands the lower circles are a band pair on the glued surface
and on each capped piece, so their non-constant discs free at the basepoint have index at least one
and their differential vanishes modulo two.  On the left the circles and the wave are those of a
nice piece and small translates of them, and their triangles on a capped piece that are free at
the basepoint stay in the right band core.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.eventually_isLowerPairData_coreWave`: the data of the half.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric HeegaardFloer BorderedFloer BorderedFloer.Gluing
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open FarFloer.Based
open FarFloer.Based.Isotopy (withCircles)
open FloerTheory.BorderedUniqueness.Cap
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- The free discs of a band pair have index at least zero, at least one if not constant. -/
private theorem exists_nonneg_index_of_isBandPair {D : BasedDiagram}
    {G : Fin D.d → ℝ × ℝ → D.Surface} (h : FarFloer.Based.Isotopy.IsBandPair D G)
    {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hφ : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
      (complexStructurePath (SymmetricProductSpace D.Surface D.d))
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ) :
    ∃ ν, 0 ≤ ν ∧ ((∃ z z', u z ≠ u z') → 1 ≤ ν) ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ ν := by
  by_cases hne : ∃ z z', u z ≠ u z'
  · obtain ⟨ν, hν, hind⟩ := exists_one_le_index_of_isBandPair h hφ hu hne
    exact ⟨ν, zero_le_one.trans hν, fun _ => hν, hind⟩
  push Not at hne
  obtain ⟨hW, rfl, -⟩ := hu.2
  exact ⟨0, le_rfl, fun ⟨z, z', hz⟩ => absurd (hne z z') hz, isMaslovIndex_zero_of_forall_eq hW
    fun z => (hne z ⟨-Complex.I, by simp⟩).trans (hW.1 _ rfl)⟩

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

variable {Q : Set (GluedSurface L H)} {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}
  {s j : Fin (L.genus + H.genus)} {ψ : ℝ × ℝ → GluedSurface L H} {u₀ w₀ δ : ℝ}

/-- **Beyond a compact part of the left core** the left regions of the lower circles and of small
waves of them reach the basepoint. -/
private theorem exists_compact_reach (hG : IsNeckBands L H Q G) :
    ∃ C : Set (GluedSurface L H), IsCompact C ∧ C ⊆ interior (leftCore L H) ∧
      circleSet (leftUpper L H) ⊆ interior C ∧
      ∀ᶠ τ in 𝓝 (0 : ℝ),
        ∀ c ∈ ({(gluedBased L H).lower, bandCurve G (τ, 0)} :
          Set (Fin (L.genus + H.genus) → Circle → GluedSurface L H)),
        ∀ (i : Fin 2) (p : GluedSurface L H), p ∉ interior C →
          ∀ᶠ q in 𝓝 p, q ∉ circleSet (leftSelect c i) ∪ circleSet (leftUpper L H) →
            gluedBasepoint L H ∈
              connectedComponentIn (circleSet (leftSelect c i) ∪ circleSet (leftUpper L H))ᶜ q := by
  obtain ⟨C, hC, hCsub, hFC, hup⟩ := exists_compact_leftOutside L H
  refine ⟨C, hC, hCsub, hup.trans hFC, ?_⟩
  have hwave : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ (i : Fin 2), ∀ p ∉ interior C, ∀ᶠ q in 𝓝 p,
      q ∉ circleSet (leftSelect (bandCurve G (τ, 0)) i) ∪ circleSet (leftUpper L H) →
        gluedBasepoint L H ∈ connectedComponentIn
          (circleSet (leftSelect (bandCurve G (τ, 0)) i) ∪ circleSet (leftUpper L H))ᶜ q :=
    eventually_all.2 fun i =>
      ((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) (0 : ℝ × ℝ) rfl).eventually
        (hG.eventually_basepoint_mem_nearby (i := i) hFC hup)
  filter_upwards [hwave] with τ hτ c hc i p hp
  rcases hc with rfl | rfl
  · refine eventually_basepoint_mem_beyond L H i (iUnion_subset fun l => ?_) hup
      fun h => hp (hFC h)
    exact subset_iUnion_of_subset l
      (congrArg (range ∘ lowerCircle L H) ((lowerIndex L H).apply_symm_apply _)).subset
  · exact hτ i p hp

/-- **The second half.**  Eventually the discs and triangles of the lower circles and a small wave
of their bands are those of a half through the zeros of the wave at `0`. -/
theorem eventually_isLowerPairData_coreWave (hS : IsSlideSetting L H Q G s j ψ u₀ w₀ δ)
    (hN : IsNiceBordered L) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) :
    EventuallyHalved L H Q G s j ψ u₀ w₀ fun _A _hx τ =>
      ∀ h₂ : IsLowerTriple (gluedBased L H).lower (bandCurve G (τ, 0)),
        IsLowerPairData h₂ (fun k => G k (0, 0)) fun i => rightBandCore L H G i ρ κ := by
  have hG := hS.bands
  obtain ⟨C, hC, hCsub, hupC, hreach⟩ := exists_compact_reach hG
  have hindex : ∀ᶠ τ in 𝓝 (0 : ℝ), _ :=
    eventually_all.2 fun i => eventually_one_le_index_lowerWave hG hS.zeros hN i
  have hfree : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ i : Fin 2, _ := eventually_all.2 fun i => by
    obtain ⟨τ₀, hτ₀, h⟩ :=
      hG.exists_pieceFree_snd i (hS.path.positive (arcPlace L H i)) hρ.le hκ
    exact eventually_of_mem (Ioo_mem_nhdsGT hτ₀) h
  have hw : IsBandFamily (range (gluedBased L H).w ∪ Q) G :=
    ⟨hG.bands.isBand, hG.bands.eq_of_apply_eq, fun k p hp h =>
      hG.bands.notMem k p hp (h.imp (fun ⟨m, hm⟩ => hm.symm) id)⟩
  have hcore : ∀ k, range ((gluedBased L H).lower k) = range fun u => G k (u, 0) := fun k =>
    (hG.core k).symm
  have hcycle := eventually_coreWave_hatMatrix_eq_zero (D := gluedBased L H) hw hcore
  have hsplit := eventually_lowerGenerators_split hS (add_comm H.genus L.genus) hρ hκ
  filter_upwards [hsplit] with ε he
  filter_upwards [he] with η hn A hx hs hwit
  filter_upwards [hn A hx hs hwit, hcycle, hfree, hreach.filter_mono nhdsWithin_le_nhds,
    hindex.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT one_pos]
    with τ hspl hcyc hpf hbase hind hτ h₂
  have hv : |(τ, (0 : ℝ)).1| + |(τ, (0 : ℝ)).2| < 1 := by simpa [abs_of_pos hτ.1] using hτ.2
  have hv₀ : |(((0 : ℝ), (0 : ℝ)) : ℝ × ℝ).1| + |(((0 : ℝ), (0 : ℝ)) : ℝ × ℝ).2| < 1 := by simp
  have hne : ((0 : ℝ), (0 : ℝ)) ≠ (τ, 0) := fun e => hτ.1.ne (congrArg Prod.fst e)
  have hlow : ∀ k, range ((gluedBased L H).lower k) = range (bandCurve G (0, 0) k) := fun k =>
    (hcore k).trans (hG.bands.range_bandCurve_zero k).symm
  have hw' : IsBandFamily (range (gluedBased L H).w) G :=
    ⟨hw.isBand, hw.eq_of_apply_eq, fun k p hp h => hw.notMem k p hp (Or.inl h)⟩
  have hcap : ∀ i, cappedSelect (gluedBased L H).lower i = (cappedBased L H i).lower := fun i =>
    funext (lower_pieceLower L H i)
  refine
    { theta_mem := fun k => ⟨(hcore k).superset ⟨0, rfl⟩,
        (hG.bands.range_bandCurve _ k).superset ⟨0, by simp [FloerAnalysis.Isotopy.wave]⟩⟩
      split := fun c hc z hz =>
        hspl.2 c (hc.elim (fun e => .inr (.inr e)) fun e => .inr (.inl e)) z hz
      left_base := ⟨C, hC, hCsub, hupC, hbase⟩
      left_index := ?_
      piece_index := fun i g g' φ hφ u hu => ?_
      glued_index := fun g g' φ hφ u hu hne' => ?_
      cycle := fun E => hcyc h₂.snd h₂.crosses E
      piece_free := fun i y v f hy _ hdom h0 hnn q hq hqn => ?_ }
  · intro c hc i g g' φ hg hg' hφ u hu hne'
    rcases hc with rfl | rfl
    · exact one_le_index_leftBased hN i
        (funext fun l => congrArg (lowerCircle L H) ((lowerIndex L H).apply_symm_apply _)) hg hg'
        (fun _ => (hφ 0 0).2 rfl) hu hne'
    · exact hind i g g' φ hg hg' hφ u hu hne'
  · let D := withCircles (h₂.capped_fst i) (h₂.capped_snd i) (h₂.capped_crosses i).1
    let G' : Fin D.d → ℝ × ℝ → D.Surface := fun k => G (pieceLower L H i (.inr k))
    have hG' : IsBandFamily (range D.w) G' := ⟨fun k => hG.bands.isBand _,
      fun k l p p' hp hp' he => Sum.inr_injective ((pieceLower L H i).injective
        (hG.bands.eq_of_apply_eq _ _ p p' hp hp' he)),
      fun k p hp ⟨m, hm⟩ => hG.bands.notMem _ p hp (Or.inl hm.symm)⟩
    obtain ⟨G'', hG'', -⟩ := FarFloer.Based.Isotopy.exists_isBandPair_wave (D := D) hG' hv₀ hv hne
      (fun k => hlow _) fun k => rfl
    obtain ⟨ν, hν, -, hm⟩ := exists_nonneg_index_of_isBandPair hG'' (x := g) (y := g') hφ hu
    exact ⟨ν, hν, hm⟩
  · obtain ⟨G'', hG'', -⟩ := FarFloer.Based.Isotopy.exists_isBandPair_wave
      (D := withCircles h₂.fst h₂.snd h₂.crosses) hw' hv₀ hv hne hlow fun k => rfl
    obtain ⟨ν, hν, h1, hm⟩ := exists_nonneg_index_of_isBandPair hG'' (x := g) (y := g') hφ hu
    exact ⟨ν, hν, fun _ => h1 hne', hm⟩
  · rw [hcap i] at hdom hnn hqn
    refine hpf i y v f (fun p hp => ?_) hdom h0 hnn q hq hqn
    obtain ⟨t, ht, rfl⟩ := hy
    rw [SymmetricProductSpace.points_mk, Multiset.mem_coe, List.mem_ofFn] at hp
    obtain ⟨k, rfl⟩ := hp
    exact mem_iUnion.2 ⟨k, ht k⟩

end FloerTheory.BorderedUniqueness.Lower

end
