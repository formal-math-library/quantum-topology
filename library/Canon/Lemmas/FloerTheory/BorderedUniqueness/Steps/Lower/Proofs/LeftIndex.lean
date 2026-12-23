/-
Lemmas only: left discs of the lower families of a slide have positive index.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Slide
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Isotopy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.BandCores
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.Proofs.LeftDisc
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Map
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.PieceMap
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.Triples
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Setting
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.SmallWaveIndex
import Canon.Lemmas.FloerAnalysis.ISO.DualDifferential

/-!
# Left discs of the lower families of a slide

Let the left piece be nice.  The left circles of the glued lower family and those of the slid one
are the lower circles of a capped left piece, so their non-constant discs with the left upper
circles that are zero at the basepoint have index at least one.  For a small wave of the neck bands
the pair is turned by a half turn, so that the wave is the second family, and the index follows
from that of the cores.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.eventually_one_le_index_lowerWave`: the index at waves.
* `FloerTheory.BorderedUniqueness.Lower.eventually_one_le_index_leftDiscs`: the index.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily isDiagramFamily_upper)
open FloerTheory.BorderedUniqueness.Cap
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- A class with multiplicity zero at the basepoint off the circles is free. -/
theorem isWFree_of_multiplicity_zero {a b : Fin L.genus → Circle → GluedSurface L H}
    {x y : SymmetricProductSpace (GluedSurface L H) L.genus}
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y}
    (hd : gluedBasepoint L H ∉ circleSet a ∪ circleSet b)
    (h0 : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b)
      (gluedBasepoint L H) φ 0) :
    IsWFree (range ∘ a) (range ∘ b) (fun _ : Fin 1 => gluedBasepoint L H) φ := by
  obtain ⟨f, hf⟩ := exists_isDomain (a := range ∘ a) (b := range ∘ b) φ
  exact fun _ n => ⟨fun h => ((hf _ hd n).1 h).trans ((hf _ hd 0).1 h0).symm, fun h => h ▸ h0⟩

/-- The free non-constant discs of a capped nice left piece have index at least one. -/
theorem one_le_index_leftBased (hN : IsNiceBordered L) (i : Fin 2)
    {a : Fin L.genus → Circle → GluedSurface L H} (ha : a = leftLower L H i)
    {x y : SymmetricProductSpace (GluedSurface L H) L.genus}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ leftUpper L H))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ leftUpper L H))
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ leftUpper L H)) x y}
    (h0 : gluedBasepoint L H ∉ circleSet a ∪ circleSet (leftUpper L H) →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ leftUpper L H)
        (gluedBasepoint L H) φ 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (GluedSurface L H) L.genus)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
      (complexStructurePath (SymmetricProductSpace (GluedSurface L H) L.genus))
      (torus (range ∘ a)) (torus (range ∘ leftUpper L H)) x y φ)
    (hne : ∃ z z', u z ≠ u z') :
    ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ a) (range ∘ leftUpper L H) φ ν := by
  subst ha
  have hd : gluedBasepoint L H ∉ circleSet (leftLower L H i) ∪ circleSet (leftUpper L H) :=
    (leftBased L H i).w_notMem ⟨0, Nat.one_pos⟩
  exact exists_one_le_index_of_trivial (D := leftBased L H i) (isDiagramFamily_upper _)
    (leftBased L H i).crosses hx hy
    (fun f ν hf hν hnn hw hν0 => (trivial_disc_of_leftBased hN (Equiv.refl _) (fun _ => rfl) x y φ
      f ν hx hy hf hν hnn (hw ⟨0, Nat.one_pos⟩) hν0).2.2)
    (isWFree_of_multiplicity_zero hd (h0 hd)) hu hne

/-- Trivial discs of a capped nice left piece with the two families exchanged. -/
theorem trivial_disc_swapped (hN : IsNiceBordered L) {i : Fin 2}
    {a : Fin L.genus → Set (GluedSurface L H)} (ha : a = range ∘ leftLower L H i)
    (g₁ g₂ : SymmetricProductSpace (GluedSurface L H) L.genus)
    (φ : WhitneyClass (torus (range ∘ leftUpper L H)) (torus a) g₁ g₂)
    (f : GluedSurface L H → ℤ) (ν : ℤ)
    (h₁ : g₁ ∈ torus (range ∘ leftUpper L H) ∩ torus a)
    (h₂ : g₂ ∈ torus (range ∘ leftUpper L H) ∩ torus a)
    (hf : IsDomain (range ∘ leftUpper L H) a φ f)
    (hν : IsMaslovIndex (range ∘ leftUpper L H) a φ ν)
    (hnn : ∀ q ∈ offCurves (range ∘ leftUpper L H) a, 0 ≤ f q)
    (hw : f (gluedBasepoint L H) = 0) (hν0 : ν ≤ 0) :
    g₁ = g₂ ∧ ∀ q ∈ offCurves (range ∘ leftUpper L H) a, f q = 0 := by
  subst ha
  have hoff : offCurves (range ∘ leftLower L H i) (range ∘ leftUpper L H) =
      offCurves (range ∘ leftUpper L H) (range ∘ leftLower L H i) := offCurves_swap
  have hν' : IsMaslovIndex (range ∘ leftLower L H i) (range ∘ leftUpper L H)
      (Duality.classEquiv φ) ν :=
    (Duality.hasClassMaslovIndex_classEquiv_iff
      (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p')
      (leftBased L H i).isCurveFamily_upper (leftBased L H i).isCurveFamily_lower
      (Duality.crosses_symm (leftBased L H i).crosses) φ ν).2 hν
  obtain ⟨he, -, h0⟩ := trivial_disc_of_leftBased hN (Equiv.refl _) (fun _ => rfl) g₂ g₁
    (Duality.classEquiv φ) f ν ⟨h₂.2, h₂.1⟩ ⟨h₁.2, h₁.1⟩
    (fun p hp n => (Duality.hasClassMultiplicity_classEquiv_iff φ n).trans
      (hf p (hoff ▸ hp) n)) hν' (fun q hq => hnn q (hoff ▸ hq)) hw hν0
  exact ⟨he.symm, fun q hq => h0 q (hoff ▸ hq)⟩

variable {Q : Set (GluedSurface L H)}
  {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}

/-- **The index at small lower waves.**  Below a bound the free non-constant discs of the left
circles of a wave of the neck bands and the left upper circles have index at least one. -/
theorem eventually_one_le_index_lowerWave (hG : IsNeckBands L H Q G)
    (hz : ∀ k, G k (0, 0) ∉ circleSet (gluedBased L H).upper ∧
      G k (π, 0) ∉ circleSet (gluedBased L H).upper)
    (hN : IsNiceBordered L) (i : Fin 2) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ (g g' : SymmetricProductSpace (GluedSurface L H) L.genus)
      (φ : WhitneyClass (torus (range ∘ leftSelect (bandCurve G (τ, 0)) i))
        (torus (range ∘ leftUpper L H)) g g'),
      g ∈ torus (range ∘ leftSelect (bandCurve G (τ, 0)) i) ∩ torus (range ∘ leftUpper L H) →
      g' ∈ torus (range ∘ leftSelect (bandCurve G (τ, 0)) i) ∩ torus (range ∘ leftUpper L H) →
      IsWFree (range ∘ leftSelect (bandCurve G (τ, 0)) i) (range ∘ leftUpper L H)
        (fun _ : Fin 1 => gluedBasepoint L H) φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
        (complexStructurePath (SymmetricProductSpace (GluedSurface L H) L.genus))
        (torus (range ∘ leftSelect (bandCurve G (τ, 0)) i)) (torus (range ∘ leftUpper L H)) g g' φ,
        (∃ z z', u z ≠ u z') →
        ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ leftSelect (bandCurve G (τ, 0)) i)
          (range ∘ leftUpper L H) φ ν := by
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  set D := leftBased L H i
  set G' : Fin L.genus → ℝ × ℝ → GluedSurface L H := fun l => G (pieceLower L H i (.inl l))
  have hG' : IsBandFamily (insert (gluedBasepoint L H) Q) G' :=
    ⟨fun l => hG.bands.isBand _, fun l l' p p' hp hp' he =>
      Sum.inl_injective ((pieceLower L H i).injective (hG.bands.eq_of_apply_eq _ _ p p' hp hp' he)),
      fun l p hp => hG.bands.notMem _ p hp⟩
  have hK : range D.dual.w ⊆ insert (gluedBasepoint L H) Q := by
    rintro _ ⟨m, rfl⟩; exact mem_insert _ _
  have hs₀ := hG'.isCircleSystem_waveGraph (v := 0) (by simp)
  have hcore : ∀ l, range (leftLower L H i l) = range fun t => G' l (t, 0) := fun l => by
    rw [show (range fun t => G' l (t, 0)) = _ from hG.core _]
    show _ = range (lowerCircle L H (lowerIndex L H ((lowerIndex L H).symm _)))
    rw [Equiv.apply_symm_apply]
    rfl
  have hr : ∀ l, range (bandCurve G' 0 l) = range (leftLower L H i l) := fun l =>
    (hG'.range_bandCurve_zero l).trans (hcore l).symm
  have hc₀ : IsDiagramFamily D.dual (bandCurve G' 0) :=
    (isDiagramFamily_upper D.dual).of_range_eq hs₀.isSmoothEmbedding_circleDescent hr
  have hx₀ : CurveFamily.Crosses D.dual.lower (bandCurve G' 0) :=
    FarFloer.Signs.crosses_of_range_eq D.dual.lower_isSmoothEmbedding D.dual.lower_disjoint
      D.dual.upper_isSmoothEmbedding D.dual.upper_disjoint hc₀.isSmoothEmbedding hc₀.disjoint
      D.dual.transverse (congrArg range (funext hr))
  have hoff : ∀ l u, Real.sin u = 0 → G' l (u, 0) ∉ circleSet D.dual.lower := by
    intro l u hu
    have hsub : circleSet D.dual.lower ⊆ circleSet (gluedBased L H).upper :=
      iUnion_subset fun k => by
        show range (upperCircle L H (.inl k)) ⊆ _
        rw [← upper_pieceUpper L H (.inl k)]
        exact subset_iUnion (fun q => range ((gluedBased L H).upper q)) _
    obtain ⟨n, rfl⟩ := Real.sin_eq_zero_iff.1 hu
    obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := Int.even_or_odd n
    · have hp : G' l (((m + m : ℤ) : ℝ) * π, 0) = G' l (0, 0) := by
        have := (hG'.isBand l).periodic
        have h := (show Function.Periodic (fun t => G' l (t, (0 : ℝ))) (2 * π) from
          fun t => this t 0).int_mul m 0
        rw [zero_add] at h
        rw [show ((m + m : ℤ) : ℝ) * π = (m : ℝ) * (2 * π) by push_cast; ring]
        exact h
      exact fun h => (hz _).1 (hsub (hp ▸ h))
    · have hp : G' l (((2 * m + 1 : ℤ) : ℝ) * π, 0) = G' l (π, 0) := by
        have := (hG'.isBand l).periodic
        have h := (show Function.Periodic (fun t => G' l (t, (0 : ℝ))) (2 * π) from
          fun t => this t 0).int_mul m π
        rw [show ((2 * m + 1 : ℤ) : ℝ) * π = π + (m : ℝ) * (2 * π) by push_cast; ring]
        exact h
      exact fun h => (hz _).2 (hsub (hp ▸ h))
  obtain ⟨τ₀, hτ₀, hwave⟩ := exists_one_le_index_smallWave (D := D.dual) hG' hK hc₀ hx₀ hoff
    fun g₁ g₂ φ f ν h₁ h₂ hf hν hnn hw hν0 =>
      trivial_disc_swapped hN (funext hr) g₁ g₂ φ f ν h₁ h₂ hf hν hnn (hw ⟨0, Nat.one_pos⟩) hν0
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hτ₀, Metric.ball_mem_nhds (0 : ℝ) one_pos,
    eventually_crosses_wave_upper (D := D) ⟨hG'.isBand, hG'.eq_of_apply_eq,
      fun l p hp h => hG'.notMem l p hp (h.elim (fun h => hK h) Or.inr)⟩ hcore]
    with τ hτ hτ1 hx g g' φ hg hg' hφ u hu hne
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hτ hτ1
  have hv : |(τ, (0 : ℝ)).1| + |(τ, (0 : ℝ)).2| < 1 := by simpa using hτ1
  obtain ⟨z, z', hzz⟩ := hne
  have hne' : ∃ a b, Duality.halfTurn u a ≠ Duality.halfTurn u b := by
    refine ⟨Duality.negDisk z, Duality.negDisk z', ?_⟩
    show u (Duality.negDisk (Duality.negDisk z)) ≠ u (Duality.negDisk (Duality.negDisk z'))
    simpa [Duality.negDisk] using hzz
  obtain ⟨ν, hν1, hν⟩ := hwave τ hτ g' g ⟨hg'.2, hg'.1⟩ ⟨hg.2, hg.1⟩ (Duality.classEquiv φ)
    (fun m n => (Duality.hasClassMultiplicity_classEquiv_iff φ n).trans (hφ m n))
    (Duality.halfTurn u) (Duality.halfTurn_mem_moduliSpace _ hu) hne'
  refine ⟨ν, hν1, ?_⟩
  exact (Duality.hasClassMaslovIndex_classEquiv_iff
    (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') (hG'.isCurveFamily_bandCurve hv)
    D.isCurveFamily_upper hx φ ν).1 hν

variable {s j : Fin (L.genus + H.genus)} {ψ : ℝ × ℝ → GluedSurface L H} {u₀ w₀ δ : ℝ}

/-- **Left discs of a slide.**  Eventually the non-constant left discs of each of the three lower
families with the left upper circles whose classes vanish at the basepoint have positive index. -/
theorem eventually_one_le_index_leftDiscs (hS : IsSlideSetting L H Q G s j ψ u₀ w₀ δ)
    (hN : IsNiceBordered L) (i : Fin 2)
    {U V : Set (GluedSurface L H)} (hbase : gluedBasepoint L H ∉ U ∪ V) :
    EventuallyHalved L H Q G s j ψ u₀ w₀ fun A hx τ =>
      ∀ c ∈ ({slidLower A hx, bandCurve G (τ, 0), (gluedBased L H).lower} :
          Set (Fin (L.genus + H.genus) → Circle → GluedSurface L H)),
      ∀ (g g' : SymmetricProductSpace (gluedBased L H).Surface L.genus)
        (φ : WhitneyClass (torus (range ∘ leftSelect c i)) (torus (range ∘ leftUpper L H)) g g'),
        g ∈ torus (range ∘ leftSelect c i) ∩ torus (range ∘ leftUpper L H) →
        g' ∈ torus (range ∘ leftSelect c i) ∩ torus (range ∘ leftUpper L H) →
        (∀ q : GluedSurface L H, q ∉ U ∪ V →
          q ∉ circleSet (leftSelect c i) ∪ circleSet (leftUpper L H) →
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ leftSelect c i)
            (range ∘ leftUpper L H) q φ 0) →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
          (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
          (torus (range ∘ leftSelect c i)) (torus (range ∘ leftUpper L H)) g g' φ,
          (∃ z z', u z ≠ u z') →
          ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ leftSelect c i) (range ∘ leftUpper L H) φ ν := by
  have hwave := eventually_one_le_index_lowerWave hS.bands hS.zeros hN i
  refine Eventually.of_forall fun ε => Eventually.of_forall fun η A hx _ _ => ?_
  filter_upwards [(((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const
    zero_lt_one).and hwave).filter_mono nhdsWithin_le_nhds] with τ hτ
  intro c hc g g' φ hg hg' hzero u hu hne
  rcases hc with rfl | rfl | rfl
  · exact one_le_index_leftBased (H := Glue.alphaDiagram A hx) hN i
      (funext fun l => congrArg (lowerCircle L (Glue.alphaDiagram A hx))
        ((lowerIndex L H).apply_symm_apply _)) hg hg' (hzero _ hbase) hu hne
  · have hd : gluedBasepoint L H ∉
        circleSet (leftSelect (bandCurve G (τ, 0)) i) ∪ circleSet (leftUpper L H) := by
      rintro (h | h)
      · obtain ⟨l, hl⟩ := mem_iUnion.1 h
        obtain ⟨t, ht⟩ := (hS.bands.bands.range_bandCurve _ _).le hl
        have hlt : |(τ, (0 : ℝ)).1| + |(τ, (0 : ℝ)).2| < 1 := by simpa using hτ.1
        exact hS.bands.bands.notMem _ _ ((FloerAnalysis.Isotopy.abs_wave_le _ t).trans_lt hlt)
          (Or.inl ht)
      · exact (leftBased L H i).w_notMem ⟨0, Nat.one_pos⟩ (Or.inr h)
    exact hτ.2 g g' φ hg hg' (isWFree_of_multiplicity_zero hd (hzero _ hbase hd)) u hu hne
  · exact one_le_index_leftBased hN i
      (funext fun l => congrArg (lowerCircle L H) ((lowerIndex L H).apply_symm_apply _)) hg hg'
      (hzero _ hbase) hu hne

end FloerTheory.BorderedUniqueness.Lower

end
