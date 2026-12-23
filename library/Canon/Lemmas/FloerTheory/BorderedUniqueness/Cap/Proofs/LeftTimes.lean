/-
Times at which the triangles of a left triple leave a compact part of the left core.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.ThinTriple
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.LeftEdge
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.EdgesAvoidance

/-!
# Times of leaving the left core

On the capped left piece let `C` be a compact set with the left outside in its interior.  The
holomorphic triangles of an admissible triple that avoid the basepoint, from any vertices, have a
point outside the interior of `C` only at the times of one compact part of the disc: off the edge
of the last family if this lies in the interior of `C` and the regions of the two others with it
hold the basepoint outside, and off two edges for the lower circles of the piece and two families
in the left outside, such as small waves of the left upper circles.

## Main results

* `FloerTheory.BorderedUniqueness.Cap.exists_compact_lastEdgeTimes`: one edge.
* `FloerTheory.BorderedUniqueness.Cap.exists_compact_upperTimes`: two edges.
* `FloerTheory.BorderedUniqueness.Cap.IsNeckBands.eventually_basepoint_mem_nearby`: the hypothesis
  at small translates.
* `FloerTheory.BorderedUniqueness.Cap.eventually_bandCurve_subset`: small waves keep to an open set.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withTriple isDiagramFamily_lower)
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

/-- Small waves along bands whose cores lie in an open set keep to it. -/
theorem eventually_bandCurve_subset {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {n : Type*} [Finite n] {B : Set S} {G : n → ℝ × ℝ → S} (hG : Isotopy.IsBandFamily B G)
    {O : Set S} (hO : IsOpen O) (h : ∀ l, range (Isotopy.bandCurve G 0 l) ⊆ O) :
    ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), circleSet (Isotopy.bandCurve G v) ⊆ O := by
  have hev : ∀ l, ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), ∀ s ∈ Icc 0 (2 * Real.pi),
      G l (s, Isotopy.wave v s) ∈ O := fun l =>
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ × ℝ)) (P := fun v s => G l (s, Isotopy.wave v s) ∈ O) fun s _ => by
      have hc : Continuous fun z : (ℝ × ℝ) × ℝ => G l (z.2, Isotopy.wave z.1 z.2) :=
        (hG.isBand l).contMDiff.continuous.comp (continuous_snd.prodMk
          (((continuous_fst.fst).mul (Real.continuous_sin.comp continuous_snd)).add
            ((continuous_fst.snd).mul (Real.continuous_cos.comp continuous_snd))))
      refine hc.continuousAt.preimage_mem_nhds (hO.mem_nhds (h l ?_))
      rw [hG.range_bandCurve_zero]
      exact ⟨s, by simp [Isotopy.wave]⟩
  filter_upwards [eventually_all.2 hev] with v hv
  refine iUnion_subset fun l => ?_
  rw [hG.range_bandCurve]
  rintro _ ⟨t, rfl⟩
  have hper : Function.Periodic (fun s => G l (s, Isotopy.wave v s)) (2 * Real.pi) := fun s => by
    simp only [Isotopy.periodic_wave v s]
    exact (hG.isBand l).periodic s _
  obtain ⟨s, hs, he⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos t
  exact mem_of_eq_of_mem he (hv l s (Ico_subset_Icc_self hs))

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {i : Fin 2}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- **Times off the last edge.**  If the last family of an admissible triple on the capped left
piece is in the interior of `C` and outside every region of it with either other family holds the
basepoint, then one compact part of the disc off the closed last edge holds all times at which a
triangle that avoids the basepoint has a point outside. -/
theorem exists_compact_lastEdgeTimes {a b c : Fin L.genus → Circle → GluedSurface L H}
    {ha : IsDiagramFamily (leftBased L H i) a} {hb : IsDiagramFamily (leftBased L H i) b}
    {hc : IsDiagramFamily (leftBased L H i) c}
    {hab : CurveFamily.Crosses (S := (leftBased L H i).Surface) a b}
    {hbc : CurveFamily.Crosses (S := (leftBased L H i).Surface) b c}
    {hac : CurveFamily.Crosses (S := (leftBased L H i).Surface) a c}
    {h3 : circleSet a ∩ circleSet b ∩ circleSet c = ∅}
    (Δ : MultiAnalyticData (withTriple ha hb hc hab hbc hac h3))
    (hadm : (withTriple ha hb hc hab hbc hac h3).IsAdmissible)
    {C : Set (GluedSurface L H)} (hcC : circleSet c ⊆ interior C)
    (hbase : ∀ e ∈ ({a, b} : Set (Fin L.genus → Circle → GluedSurface L H)), ∀ p ∉ interior C,
      ∀ᶠ q in 𝓝 p, q ∉ circleSet e ∪ circleSet c →
        gluedBasepoint L H ∈ connectedComponentIn (circleSet e ∪ circleSet c)ᶜ q) :
    ∃ Ω : Set ℂ, IsCompact Ω ∧ Ω ⊆ closedBall 0 1 ∧
      Disjoint Ω {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ 0 ≤ z.im} ∧
      ∀ (x : (withTriple ha hb hc hab hbc hac h3).Generator 0 1)
        (y : (withTriple ha hb hc hab hbc hac h3).Generator 1 2)
        (v : SymmetricProductSpace (GluedSurface L H) L.genus)
        (f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (GluedSurface L H) L.genus)),
        IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
          x.1 y.1 v f →
        IsHolomorphicDisk 𝓘(ℝ, Fin L.genus → ℂ) StandardDisk.smulI f →
        (∀ z, gluedBasepoint L H ∉ points (f z)) →
        ∀ z : closedBall (0 : ℂ) 1, (∃ p ∈ points (f z), p ∉ interior C) → (z : ℂ) ∈ Ω := by
  set M := withTriple ha hb hc hab hbc hac h3
  have h := fun (x : M.Generator 0 1) (y : M.Generator 1 2) =>
    exists_compact_edge_times Δ (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
      hadm (D₀ := {gluedBasepoint L H}) (range_subset_iff.2 fun _ => rfl)
      (fun q hq => by
        rw [mem_singleton_iff.1 hq]
        rintro ((hm | hm) | hm) <;> exact M.w_notMem (0 : Fin 1) _ hm)
      (K := (interior C)ᶜ) isOpen_interior.isClosed_compl
      (disjoint_compl_left.mono_right hcC)
      (fun e he p hp => by
        rcases he with rfl | rfl
        · exact (hbase a (Or.inl rfl) p hp).mono fun q hq h => ⟨_, rfl, hq h⟩
        · exact (hbase b (Or.inr rfl) p hp).mono fun q hq h => ⟨_, rfl, hq h⟩) x y
  choose Ω hΩ hsub hd hmem using h
  have : Finite (M.Generator 0 1) := (M.pair 0 1 (by decide)).finite_generator
  have : Finite (M.Generator 1 2) := (M.pair 1 2 (by decide)).finite_generator
  refine ⟨⋃ x, ⋃ y, Ω x y, isCompact_iUnion fun x => isCompact_iUnion (hΩ x),
    iUnion₂_subset hsub, disjoint_iUnion₂_left.2 hd, fun x y v f hf hhol hfw z hz =>
      mem_iUnion₂.2 ⟨x, y, ?_⟩⟩
  exact hmem x y f v hf hhol (fun z' r hr hr' => hfw z' (hr' ▸ hr)) z hz

/-- **Near a point outside `C` the regions of small translates** of the circles of the capped left
piece hold the basepoint, if the left outside is in the interior of `C`. -/
theorem IsNeckBands.eventually_basepoint_mem_nearby {K : Set (GluedSurface L H)}
    {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H} (hG : IsNeckBands L H K G)
    {C X : Set (GluedSurface L H)}
    (hC : left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ ⊆ interior C)
    (hX : X ⊆ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ) :
    let f := fun l => (lowerIndex L H).symm (lowerPlace L H i (.inl l))
    ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), ∀ p ∉ interior C, ∀ᶠ q in 𝓝 p,
      q ∉ circleSet (fun l => Isotopy.bandCurve G v (f l)) ∪ X →
        gluedBasepoint L H ∈ connectedComponentIn
          (circleSet (fun l => Isotopy.bandCurve G v (f l)) ∪ X)ᶜ q := by
  intro f
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  obtain ⟨C₁, hC₁, hF, hC₁C⟩ :=
    exists_compact_between (isClosed_leftOutside L H).isCompact isOpen_interior hC
  filter_upwards [hG.eventually_basepoint_mem_translate i
    (E := (interior C₁)ᶜ) isOpen_interior.isClosed_compl
    (disjoint_compl_left.mono_right hF) hX] with v hv p hp
  filter_upwards [hC₁.isClosed.isOpen_compl.mem_nhds fun h => hp (hC₁C h)] with q hq using
    hv q fun h => hq (interior_subset h)

/-- **Times off two edges.**  For the lower circles of the capped left piece and two families in
the left outside one compact part of the disc off the closed edges of both holds all times at
which a triangle of the admissible triple that avoids the basepoint has a point outside `C`. -/
theorem exists_compact_upperTimes {b c : Fin L.genus → Circle → GluedSurface L H}
    {hb : IsDiagramFamily (leftBased L H i) b} {hc : IsDiagramFamily (leftBased L H i) c}
    {hab : CurveFamily.Crosses (S := (leftBased L H i).Surface) (leftBased L H i).lower b}
    {hbc : CurveFamily.Crosses (S := (leftBased L H i).Surface) b c}
    {hac : CurveFamily.Crosses (S := (leftBased L H i).Surface) (leftBased L H i).lower c}
    {h3 : circleSet (leftBased L H i).lower ∩ circleSet b ∩ circleSet c = ∅}
    (Δ : MultiAnalyticData
      (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac h3))
    (hadm :
      (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac h3).IsAdmissible)
    {C : Set (GluedSurface L H)}
    (hC : left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ ⊆ interior C)
    (hbF : circleSet b ⊆ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ)
    (hcF : circleSet c ⊆ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ) :
    ∃ Ω : Set ℂ, IsCompact Ω ∧ Ω ⊆ closedBall 0 1 ∧
      Disjoint Ω {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0} ∧
      ∀ (x : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac h3).Generator
          0 1)
        (y : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac h3).Generator
          1 2)
        (v : SymmetricProductSpace (GluedSurface L H) L.genus)
        (f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (GluedSurface L H) L.genus)),
        IsWhitneyTriangle (torus (range ∘ leftLower L H i)) (torus (range ∘ b)) (torus (range ∘ c))
          x.1 y.1 v f →
        IsHolomorphicDisk 𝓘(ℝ, Fin L.genus → ℂ) StandardDisk.smulI f →
        (∀ z, gluedBasepoint L H ∉ points (f z)) →
        ∀ z : closedBall (0 : ℂ) 1, (∃ p ∈ points (f z), p ∉ interior C) → (z : ℂ) ∈ Ω := by
  set M := withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac h3
  have hreg : ∀ {A X : Set (GluedSurface L H)}, A ⊆ circleSet (leftLower L H i) →
      X ⊆ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ → ∀ p ∈ (interior C)ᶜ,
      ∀ᶠ q in 𝓝 p, q ∉ A ∪ X → ∃ q₀ ∈ ({gluedBasepoint L H} : Set (GluedSurface L H)),
        q₀ ∈ connectedComponentIn (A ∪ X)ᶜ q := fun hA hX p hp =>
    (eventually_basepoint_mem_beyond L H i hA hX fun h => hp (hC h)).mono
      fun q hq h => ⟨_, rfl, hq h⟩
  have hbc' := union_subset hbF hcF
  have h := fun (x : M.Generator 0 1) (y : M.Generator 1 2) =>
    exists_compact_two_edge_times Δ (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
      hadm (D₀ := {gluedBasepoint L H}) (range_subset_iff.2 fun _ => rfl)
      (fun q hq => by
        rw [mem_singleton_iff.1 hq]
        rintro ((hm | hm) | hm) <;> exact M.w_notMem (0 : Fin 1) _ hm)
      (K := (interior C)ᶜ) isOpen_interior.isClosed_compl
      (disjoint_compl_left.mono_right (hbF.trans hC))
      (disjoint_compl_left.mono_right (hcF.trans hC))
      (fun e he p hp => by
        rcases he with rfl | rfl
        · exact hreg subset_rfl hcF p hp
        · have := hreg (empty_subset _) hbc' p hp
          rwa [empty_union] at this)
      (fun e he p hp => by
        rcases he with rfl | rfl
        · have := hreg (empty_subset _) hbc' p hp
          rwa [empty_union, union_comm] at this
        · exact hreg subset_rfl hbF p hp) x y
  choose Ω hΩ hsub hd hmem using h
  have : Finite (M.Generator 0 1) := (M.pair 0 1 (by decide)).finite_generator
  have : Finite (M.Generator 1 2) := (M.pair 1 2 (by decide)).finite_generator
  refine ⟨⋃ x, ⋃ y, Ω x y, isCompact_iUnion fun x => isCompact_iUnion (hΩ x),
    iUnion₂_subset hsub, disjoint_iUnion₂_left.2 hd, fun x y v f hf hhol hfw z hz =>
      mem_iUnion₂.2 ⟨x, y, ?_⟩⟩
  exact hmem x y f v hf hhol (fun z' r hr hr' => hfw z' (hr' ▸ hr)) z hz

end FloerTheory.BorderedUniqueness.Cap

end
