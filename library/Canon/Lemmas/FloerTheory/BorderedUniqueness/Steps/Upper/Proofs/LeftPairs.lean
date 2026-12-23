/-
Lemmas only: the left discs of the pairs of small waves have positive index.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.BandModel
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.BandTopCycle
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Isotopy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.Proofs.LeftDisc
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.SmallWaveIndex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.WaveTop

/-!
# Left discs of small waves

Let the left piece be nice and the right one have a generator at an arc.  Small waves in the left
bands and the left lower circles of the arc then have only trivial non-negative classes of index at
most zero that are zero at the basepoint, as the cores do, and two waves form a band pair.  So the
free non-constant discs of any two of these families at the complex structure have index at least
one.

## Main results

* `FloerTheory.BorderedUniqueness.exists_one_le_index_leftPairs`: the index.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 CurveFamily
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The left bands avoid the glued basepoint. -/
theorem IsLeftBands.isBandFamily_basepoint {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hGL : IsLeftBands L H GB) : IsBandFamily {gluedBasepoint L H} GB :=
  ⟨hGL.bands.isBand, hGL.bands.eq_of_apply_eq, fun l p hp h => hGL.bands.notMem l p hp
    ((show GB l p = gluedBasepoint L H from h).symm ▸ gluedBasepoint_notMem_leftCore)⟩

/-- Smooth circles with the points of those of a diagram family form a diagram family. -/
private theorem isDiagramFamily_of_range_eq {D} {c} (h : IsDiagramFamily D c)
    {c' : Fin D.d → Circle → D.Surface}
    (hs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c' i))
    (hr : ∀ i, range (c' i) = range (c i)) : IsDiagramFamily D c' := by
  have hf : range ∘ c' = range ∘ c := funext hr
  have hU : (⋃ i, range (c' i)) = ⋃ i, range (c i) := iUnion_congr hr
  have hS : circleSet c' = circleSet c := by simp only [circleSet, hr]
  cases h
  constructor
  all_goals first
    | exact hs
    | (simp only [hr]; assumption)
    | (rw [hS]; assumption)
    | (rw [hU]; assumption)
    | (rw [hf]; assumption)
    | (simp only [hS, hf, hr]; assumption)
    | assumption

/-- **The left discs of the pairs of small waves have positive index.** -/
theorem exists_one_le_index_leftPairs {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hGL : IsLeftBands L H GB) (hN : IsNiceBordered L) :
    ∃ τ > 0, ∀ v v' : ℝ, |v| < τ → |v'| < τ → v ≠ v' →
    ∀ {Qw : Set (GluedSurface L H)} {a : Fin H.genus → Circle → GluedSurface L H}
      (h : IsRightNode L H Qw a) (i : Fin 2),
      (∃ y : h.diagram.Generator, i ∈ h.diagram.occupied y) →
    ∀ A ∈ ({leftLower L H i, bandCurve GB (v, 0)} : Set (Fin L.genus → Circle → GluedSurface L H)),
    ∀ Bc ∈ ({bandCurve GB (v, 0), bandCurve GB (v', 0)} :
        Set (Fin L.genus → Circle → GluedSurface L H)),
    A ≠ Bc → ∀ g g', g ∈ torus (range ∘ A) ∩ torus (range ∘ Bc) →
      g' ∈ torus (range ∘ A) ∩ torus (range ∘ Bc) →
    ∀ (φ : WhitneyClass (torus (range ∘ A)) (torus (range ∘ Bc)) g g'),
      IsWFree (range ∘ A) (range ∘ Bc) (fun _ : Fin 1 => gluedBasepoint L H) φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
        (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
        (torus (range ∘ A)) (torus (range ∘ Bc)) g g' φ, (∃ z z', u z ≠ u z') →
        ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ A) (range ∘ Bc) φ ν := by
  have hK : ∀ i, range (leftBased L H i).w ⊆ {gluedBasepoint L H} := fun i => by
    rintro _ ⟨m, rfl⟩; rfl
  have hG := hGL.isBandFamily_basepoint
  have hs₀ := hG.isCircleSystem_waveGraph (v := 0) (by simp)
  have hr : ∀ l, range (bandCurve GB 0 l) = range (leftUpper L H l) := hGL.core
  have hc₀ : ∀ i, IsDiagramFamily (leftBased L H i) (bandCurve GB 0) := fun i =>
    isDiagramFamily_of_range_eq (FarFloer.Based.Isotopy.isDiagramFamily_upper (leftBased L H i))
      hs₀.isSmoothEmbedding_circleDescent hr
  have hx₀ : ∀ i, Crosses (leftBased L H i).lower (bandCurve GB 0) := fun i =>
    have : CompactSpace (GluedSurface L H) := (leftBased L H i).isOfType.compactSpace
    FarFloer.Signs.crosses_of_range_eq (leftBased L H i).lower_isSmoothEmbedding
      (leftBased L H i).lower_disjoint (leftBased L H i).upper_isSmoothEmbedding
      (leftBased L H i).upper_disjoint (hc₀ i).isSmoothEmbedding (hc₀ i).disjoint
      (leftBased L H i).transverse (congrArg range (funext hr))
  have hoff : ∀ i l u, Real.sin u = 0 → GB l (u, 0) ∉ circleSet (leftBased L H i).lower :=
    fun i l u hu hm => hGL.off l u hu
      ((circleSet_comp (lowerCircle L H) (lowerIndex L H)).symm ▸
        (iUnion_subset fun k => subset_iUnion (fun q => range (lowerCircle L H q)) _) hm)
  -- the bound of each arc
  have hone : ∀ i, ∃ τ > 0, ∀ c : ℝ, |c| < τ → ∀ g g', g ∈ torus (range ∘ leftLower L H i) ∩
        torus (range ∘ bandCurve GB (c, 0)) →
      g' ∈ torus (range ∘ leftLower L H i) ∩ torus (range ∘ bandCurve GB (c, 0)) →
      ∀ φ : WhitneyClass (torus (range ∘ leftLower L H i)) (torus (range ∘ bandCurve GB (c, 0)))
        g g',
      IsWFree (range ∘ leftLower L H i) (range ∘ bandCurve GB (c, 0))
        (fun _ : Fin 1 => gluedBasepoint L H) φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
        (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
        (torus (range ∘ leftLower L H i)) (torus (range ∘ bandCurve GB (c, 0))) g g' φ,
      (∃ z z', u z ≠ u z') →
      ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ leftLower L H i) (range ∘ bandCurve GB (c, 0)) φ ν :=
    fun i => exists_one_le_index_smallWave (D := leftBased L H i) hG (hK i) (hc₀ i) (hx₀ i)
      (hoff i) fun g₁ g₂ φ g ν hg₁ hg₂ hg hν hnn hw hν0 => by
        obtain ⟨he, -, h0⟩ := trivial_disc_of_leftBased hN (Equiv.refl _) hr g₁ g₂ φ g ν hg₁ hg₂
          hg hν hnn (hw ⟨0, Nat.one_pos⟩) hν0
        exact ⟨he, h0⟩
  choose τi hτi hi using hone
  refine ⟨min 1 (min (τi 0) (τi 1)), lt_min one_pos (lt_min (hτi 0) (hτi 1)),
    fun v v' hv hv' hne Qw a h i hcap A hA Bc hB hAB g g' hg hg' φ hφ u hu hu0 => ?_⟩
  have hlt : ∀ {w : ℝ}, |w| < min 1 (min (τi 0) (τi 1)) → |w| < τi i := fun hw => by
    obtain ⟨-, h0, h1⟩ := by simpa only [lt_min_iff] using hw
    fin_cases i
    exacts [h0, h1]
  rcases hA with rfl | rfl
  · rcases hB with rfl | rfl
    exacts [hi i v (hlt hv) g g' hg hg' φ hφ u hu hu0,
      hi i v' (hlt hv') g g' hg hg' φ hφ u hu hu0]
  rcases hB with rfl | rfl
  · exact absurd rfl hAB
  -- two waves form a band pair
  have hd : ∀ {w : ℝ}, |w| < min 1 (min (τi 0) (τi 1)) →
      IsDiagramFamily (leftBased L H i) (bandCurve GB (w, 0)) := fun {w} hw => by
    have hw1 : |(w, (0 : ℝ)).1| + |(w, (0 : ℝ)).2| < 1 := by
      simpa using hw.trans_le (min_le_left _ _)
    have hs := hG.isCircleSystem_waveGraph hw1
    refine (hc₀ i).move (finite_range _).isClosed subset_rfl
      (FloerAnalysis.Isotopy.isSmoothCircleIsotopy_mono
        (hG.isSmoothCircleIsotopy_bandCurve (v := 0) (by simp) hw1) (hK i))
      hs.isSmoothEmbedding_circleDescent fun k l hkl => ?_
    simp only [bandCurve, Manifold.range_circleDescent (hs.periodic _)]
    exact hs.disjoint hkl
  have h1 : ∀ {w : ℝ}, |w| < min 1 (min (τi 0) (τi 1)) →
      |(w, (0 : ℝ)).1| + |(w, (0 : ℝ)).2| < 1 := fun hw => by
    simpa using hw.trans_le (min_le_left _ _)
  have hne2 : (v, (0 : ℝ)) ≠ (v', 0) := fun e => hne (congrArg Prod.fst e)
  have hxx : Crosses (S := (gluedBased L H).Surface) (bandCurve GB (v, 0))
      (bandCurve GB (v', 0)) := fun k l s t hst =>
    (hG.isTransverse_waveGraph (h1 hv) (h1 hv') hne2).velocity_circleDescent
      (hG.isCircleSystem_waveGraph (h1 hv)) (hG.isCircleSystem_waveGraph (h1 hv')) k l s t hst
  obtain ⟨G', hG', -⟩ := FarFloer.Based.Isotopy.exists_isBandPair_wave
    (D := withCircles (hd hv) (hd hv') hxx) (G := GB)
    ⟨hG.isBand, hG.eq_of_apply_eq, fun l p hp hm => hG.notMem l p hp (hK i hm)⟩
    (h1 hv) (h1 hv') hne2 (fun _ => rfl) fun _ => rfl
  exact exists_one_le_index_of_isBandPair hG' (x := ⟨g, hg⟩) (y := ⟨g', hg'⟩) hφ hu hu0

end FloerTheory.BorderedUniqueness

end
