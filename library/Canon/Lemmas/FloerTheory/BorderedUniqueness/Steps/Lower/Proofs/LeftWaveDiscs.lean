/-
Lemmas only: discs of left waves and left upper circles at test points.
-/
import Canon.Lemmas.FloerApplications.Based.NICE.CellsIndex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.LeftIndex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.LeftReach

/-!
# Discs of left waves at test points

Let finitely many points off thin bands meet every region of the left lower and the left upper
circles of a nice left piece.  A class of discs of a small wave and the left upper circles that is
zero at these points is zero, and one that is non-negative there, zero at the basepoint and of
index at most zero is trivial, as it differs from a class of the cores only in the bands.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_pair_reps`: a point in each region, in an open set.
* `FloerTheory.BorderedUniqueness.Lower.exists_leftWave_discs`: the discs.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower
  isDiagramFamily_upper)
open FloerTheory.BorderedUniqueness.Cap

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- Two families that cross in an open set, which all their curves meet, have a point of it off a
given thin set in each of their regions. -/
theorem exists_pair_reps {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [CompactSpace S] [PreconnectedSpace S] {d : ℕ} {a b : Fin d → Circle → S}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b) {U Z : Set S} (hU : IsOpen U)
    (hne : U.Nonempty) (hin : circleSet a ∩ circleSet b ⊆ U)
    (haU : ∀ k, (range (a k) ∩ U).Nonempty) (hbU : ∀ k, (range (b k) ∩ U).Nonempty)
    (hZ : interior Z = ∅) :
    ∃ F : Set S, F.Finite ∧ F ⊆ U \ Z ∧ F ⊆ offCurves (range ∘ a) (range ∘ b) ∧
      ∀ p ∈ offCurves (range ∘ a) (range ∘ b),
        ∃ q ∈ F, q ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) p := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨F, hF, hFs, hmeet⟩ := exists_finite_reps (C := circleSet a ∪ circleSet b)
    (fun _ => Diag.exists_preconnected_cover_of_eventually ha hb hab
      (Eventually.of_forall fun _ h => h))
    ((isClosed_iUnion_of_finite ha.isClosed_range).union
      (isClosed_iUnion_of_finite hb.isClosed_range)) hU hZ
  exact ⟨F, hF, fun q hq => (hFs hq).1, fun q hq => (hFs hq).2,
    fun p hp => hmeet p hp (exists_mem_component_inter ha hb hU hne hin haU hbU hp)⟩

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- **Discs of a small left wave at test points.** -/
theorem exists_leftWave_discs (hN : IsNiceBordered L) {i : Fin 2} {K : Set (GluedSurface L H)}
    {G : Fin L.genus → ℝ × ℝ → GluedSurface L H} (hG : IsBandFamily K G)
    (hw : gluedBasepoint L H ∈ K) (hr : ∀ l, range (bandCurve G 0 l) = range (leftLower L H i l))
    (hoff : ∀ l u, Real.sin u = 0 → G l (u, 0) ∉ circleSet (leftUpper L H))
    {F : Set (GluedSurface L H)}
    (hF : ∀ p ∈ offCurves (range ∘ leftLower L H i) (range ∘ leftUpper L H),
      ∃ q ∈ F, q ∈ connectedComponentIn
        (offCurves (range ∘ leftLower L H i) (range ∘ leftUpper L H)) p)
    (hfar : ∀ q ∈ F, ∀ l (r : ℝ × ℝ), |r.2| < 1 → G l r ≠ q) :
    ∃ τ > 0, ∀ c : ℝ, c ≠ 0 → |c| < τ →
      ∀ (g g' : SymmetricProductSpace (GluedSurface L H) L.genus)
        (φ : WhitneyClass (torus (range ∘ bandCurve G (c, 0))) (torus (range ∘ leftUpper L H)) g g')
        (f : GluedSurface L H → ℤ) (ν : ℤ),
        g ∈ torus (range ∘ bandCurve G (c, 0)) ∩ torus (range ∘ leftUpper L H) →
        g' ∈ torus (range ∘ bandCurve G (c, 0)) ∩ torus (range ∘ leftUpper L H) →
        IsDomain (range ∘ bandCurve G (c, 0)) (range ∘ leftUpper L H) φ f →
        IsMaslovIndex (range ∘ bandCurve G (c, 0)) (range ∘ leftUpper L H) φ ν →
        ((∀ q ∈ F, 0 ≤ f q) → f (gluedBasepoint L H) = 0 → ν ≤ 0 →
          g = g' ∧ ∀ q ∈ offCurves (range ∘ bandCurve G (c, 0)) (range ∘ leftUpper L H), f q = 0) ∧
        ((∀ q ∈ F, f q = 0) →
          ∀ q ∈ offCurves (range ∘ bandCurve G (c, 0)) (range ∘ leftUpper L H), f q = 0) := by
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  set D := leftBased L H i
  have hK : range D.dual.w ⊆ K := by
    rintro _ ⟨m, rfl⟩; exact hw
  have hs₀ := hG.isCircleSystem_waveGraph (v := 0) (by simp)
  have hc₀ : IsDiagramFamily D.dual (bandCurve G 0) :=
    (isDiagramFamily_upper D.dual).of_range_eq hs₀.isSmoothEmbedding_circleDescent hr
  have hx₀ : CurveFamily.Crosses D.dual.lower (bandCurve G 0) :=
    FarFloer.Signs.crosses_of_range_eq D.dual.lower_isSmoothEmbedding D.dual.lower_disjoint
      D.dual.upper_isSmoothEmbedding D.dual.upper_disjoint hc₀.isSmoothEmbedding hc₀.disjoint
      D.dual.transverse (congrArg range (funext hr))
  obtain ⟨τ, hτ, hall⟩ := exists_waveTriangles (D := D.dual) hG hK hc₀ hx₀ hoff
  refine ⟨τ, hτ.1, fun c hc0 hc g g' φ f ν hg hg' hf hν => ?_⟩
  obtain ⟨hd, hx, hrest⟩ := hall c hc
  obtain ⟨hbc, R, hR, hthin⟩ := hrest hc0
  have hc1 : |c| < 1 := hc.trans_le hτ.2
  have hswap : offCurves (range ∘ bandCurve G (c, 0)) (range ∘ leftUpper L H) =
      offCurves (range ∘ leftUpper L H) (range ∘ bandCurve G (c, 0)) := offCurves_swap
  have hfd : IsDomain (range ∘ leftUpper L H) (range ∘ bandCurve G (c, 0))
      (Duality.classEquiv φ) f := fun p hp n =>
    (Duality.hasClassMultiplicity_classEquiv_iff φ n).trans (hf p (hswap ▸ hp) n)
  have hνd : IsMaslovIndex (range ∘ leftUpper L H) (range ∘ bandCurve G (c, 0))
      (Duality.classEquiv φ) ν :=
    (Duality.hasClassMaslovIndex_classEquiv_iff
      (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p')
      (hG.isCurveFamily_bandCurve (v := (c, 0)) (by simpa using hc1))
      D.isCurveFamily_upper (Duality.crosses_symm hx) φ ν).2 hν
  have hrf : range ∘ bandCurve G 0 = range ∘ leftLower L H i := funext hr
  set O := offCurves (range ∘ leftUpper L H) (range ∘ bandCurve G 0) with hO
  have hOeq : O = offCurves (range ∘ leftLower L H i) (range ∘ leftUpper L H) := by
    rw [hO, hrf, offCurves_swap]
  -- a class of the cores that agrees outside the bands has the values at the test points
  have hreach : ∀ {g₁ g₂ : SymmetricProductSpace (GluedSurface L H) L.genus}
      {φ' : WhitneyClass (torus (range ∘ leftUpper L H)) (torus (range ∘ bandCurve G 0)) g₁ g₂}
      {h : GluedSurface L H → ℤ}, IsDomain (range ∘ leftUpper L H) (range ∘ bandCurve G 0) φ' h →
      (∀ q ∈ O, (∀ l (r : ℝ × ℝ), |r.2| < 1 → G l r ≠ q) → h q = f q) →
      ∀ p ∈ O, ∃ q ∈ F, h p = f q := fun {g₁ g₂ φ' h} hh hgf p hp => by
    obtain ⟨q, hq, hqc⟩ := hF p (hOeq ▸ hp)
    rw [← hOeq] at hqc
    refine ⟨q, hq, ?_⟩
    rw [← hh.eq_of_mem_connectedComponentIn D.isCurveFamily_upper.isClosed_range
      (hG.isCurveFamily_bandCurve (by simp)).isClosed_range hp hqc]
    exact hgf q (connectedComponentIn_subset _ _ hqc) (hfar q hq)
  -- zero classes have equal ends
  have hends : ∀ {e : Fin L.genus → Circle → GluedSurface L H} (he : IsDiagramFamily D.dual e)
      (hxe : CurveFamily.Crosses D.dual.lower e)
      {g₁ g₂ : SymmetricProductSpace (GluedSurface L H) L.genus}
      {φ' : WhitneyClass (torus (range ∘ leftUpper L H)) (torus (range ∘ e)) g₁ g₂}
      {h : GluedSurface L H → ℤ},
      g₁ ∈ torus (range ∘ leftUpper L H) ∩ torus (range ∘ e) →
      g₂ ∈ torus (range ∘ leftUpper L H) ∩ torus (range ∘ e) →
      IsDomain (range ∘ leftUpper L H) (range ∘ e) φ' h →
      (∀ q ∈ offCurves (range ∘ leftUpper L H) (range ∘ e), h q = 0) → g₁ = g₂ :=
    fun {e} he hxe {g₁ g₂ φ' h} h₁ h₂ hh h0 =>
      congrArg Subtype.val (FarFloer.Based.Cells.eq_of_dartValue_eq_zero
        (D := withCircles (isDiagramFamily_lower D.dual) he hxe)
        (x := ⟨g₁, h₁⟩) (y := ⟨g₂, h₂⟩) hh
        (funext fun d => h0 _ (Cells.CurvePair.cornerPoint_mem_off _ d)))
  refine ⟨fun hnn hfw hν0 => ?_, fun hzero q hq => ?_⟩
  · have hz := eq_zero_of_waveTriangles_of_cores (D := D.dual) hG hK hc1 hc₀ hx₀ hd hx hbc hR
      hthin ⟨hg'.2, hg'.1⟩ ⟨hg.2, hg.1⟩ hfd hνd fun g₁ g₂ φ' h h₁ h₂ hh hμ hgf => by
        refine trivial_disc_swapped hN hrf g₁ g₂ φ' h ν h₁ h₂ hh hμ (fun p hp => ?_) ?_ hν0
        · obtain ⟨q, hq, he⟩ := hreach hh hgf p hp
          exact he ▸ hnn q hq
        · have hwO : gluedBasepoint L H ∈ O := hOeq ▸ D.w_notMem ⟨0, Nat.one_pos⟩
          exact (hgf _ hwO fun l r hr he => hG.notMem l r hr (he.symm ▸ hw)).trans hfw
    exact ⟨(hends hd hx ⟨hg'.2, hg'.1⟩ ⟨hg.2, hg.1⟩ hfd hz).symm, fun q hq => hz q (hswap ▸ hq)⟩
  · refine eq_zero_of_waveTriangles_of_cores (D := D.dual) hG hK hc1 hc₀ hx₀ hd hx hbc hR
      hthin ⟨hg'.2, hg'.1⟩ ⟨hg.2, hg.1⟩ hfd hνd (fun g₁ g₂ φ' h h₁ h₂ hh _ hgf => ?_) q (hswap ▸ hq)
    have h0 : ∀ p ∈ O, h p = 0 := fun p hp => by
      obtain ⟨q', hq', he⟩ := hreach hh hgf p hp
      exact he.trans (hzero q' hq')
    exact ⟨hends hc₀ hx₀ h₁ h₂ hh h0, h0⟩

end FloerTheory.BorderedUniqueness.Lower

end
