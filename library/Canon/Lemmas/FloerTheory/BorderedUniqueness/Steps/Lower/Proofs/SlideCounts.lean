/-
Lemmas only: the counts on the matched generators along a slide of lower circles.
-/
import Canon.Lemmas.FloerApplications.Based.HS.SmallTranslateIso
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.MatchedGenerators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Finger.Proofs.Entries
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.CappedMatched
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.Numbering
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.TwoMaps
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.Nearby
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.UpperTuples

/-!
# The counts along a slide

A slide of lower circles is matched on both capped pieces.  The matched generators are those of
the capped pieces, and the middle generators near their points are the partners with the wave.  So
near the complex structure the entries at partners and at pairs are one, and the other non-zero
entries follow the steps of the two pieces, which form no cycle.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.IsSlideMatched.exists_nhds_fst`,
  `IsSlideMatched.exists_nhds_snd`, `IsSlideMatched.exists_nhds_pair`: the counts of a piece.
* `FloerTheory.BorderedUniqueness.Lower.eventually_slideCounts`: those of the two halves.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (bandCurve)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower
  isDiagramFamily_upper)
open FloerTheory.BorderedUniqueness.Cap

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

section Piece

variable {D : BasedDiagram} {G : Fin D.d → ℝ × ℝ → D.Surface} {v : ℝ × ℝ}
  {c : Fin D.d → Circle → D.Surface} {hM : IsDiagramFamily D (bandCurve G v)}
  {hc : IsDiagramFamily D c} {hMβ : CurveFamily.Crosses (bandCurve G v) D.upper}
  {hcβ : CurveFamily.Crosses c D.upper} {E : Type}
  {σ : D.Generator ≃ WaveGenerator hM hMβ} {e : D.Generator ⊕ (E ⊕ E) ≃ SlidGenerator hc hcβ}
  {hMc : CurveFamily.Crosses (bandCurve G v) c}
  {hlM : CurveFamily.Crosses D.lower (bandCurve G v)}
  {hlu : CurveFamily.Crosses D.lower D.upper}
  {h₁ : circleSet (bandCurve G v) ∩ circleSet c ∩ circleSet D.upper = ∅}
  {h₂ : circleSet D.lower ∩ circleSet (bandCurve G v) ∩ circleSet D.upper = ∅}
  (h : IsSlideMatched σ e hMc hlM hlu h₁ h₂)

include h

/-- **The first triangles near the complex structure**: one at each pair of partners, and steps
where there are others. -/
theorem IsSlideMatched.exists_nhds_fst
    (Δ : MultiAnalyticData (withTriple hM hc (isDiagramFamily_upper D) hMc hcβ hMβ h₁)) {T : ℝ}
    (hT : 1 ≤ T) :
    ∃ O ∈ nhds (X := EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
        (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)),
    ∃ N ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
    ∀ J ∈ N, ∀ J' ∈ N,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J' →
      ∀ K ∈ O, IsTriangleFamily (range ∘ bandCurve G v) (range ∘ c) (range ∘ D.upper)
        Δ.marked Δ.nearDiagonal Δ.metric
        (complexStructurePath (SymmetricProductSpace D.Surface D.d)) J J' T K →
      (∀ x, (rigidTriangles (range ∘ bandCurve G v) (range ∘ c) (range ∘ D.upper) D.w K
        (halfTurnPoint G) (e (.inl x)).1 (σ x).1).ncard = 1) ∧
      ∀ p x, (rigidTriangles (range ∘ bandCurve G v) (range ∘ c) (range ∘ D.upper) D.w K
        (halfTurnPoint G) (e (Sum.map id Sum.inl p)).1 (σ x).1).ncard ≠ 0 →
        p = .inl x ∨ SlideStep σ e p (.inl x) := by
  obtain ⟨O, hO, N, hN, hu⟩ := exists_nhds_of_forall_seq Δ 0 1 2 T
    (P := fun K => ∀ x, (rigidTriangles (range ∘ bandCurve G v) (range ∘ c) (range ∘ D.upper) D.w K
      (halfTurnPoint G) (e (.inl x)).1 (σ x).1).ncard = 1)
    (fun J hJ hlim L hL hLlim => h.units_fst Δ J hJ hlim T hT L hL hLlim)
  refine ⟨O, hO, N, hN, fun J hJ J' hJ' hJp hJp' K hK hfam => ⟨hu _ (mem_of_mem_nhds hN) J hJ J'
    hJ' Δ.isNearlySymmetricPathFor_complexStructurePath hJp hJp' K hK hfam, fun p x hne => ?_⟩⟩
  refine or_iff_not_imp_left.2 fun hp => ⟨hp, Or.inl ?_⟩
  obtain ⟨u, ψ, hw, -, hu⟩ := nonempty_of_ncard_ne_zero hne
  obtain ⟨f, hf, hfw, hnn, -⟩ := FarFloer.Based.HS.exists_nonneg_domain_of_mem_moduli Δ
    (i := 0) (j := 1) (l := 2) hfam hw hu
  exact ⟨x, f, rfl, hf, hfw, hnn⟩

/-- **The second triangles near the complex structure**, with the lower circles as a family. -/
theorem IsSlideMatched.exists_nhds_snd {a : Fin D.d → Circle → D.Surface} (ha : a = D.lower)
    {had : IsDiagramFamily D a} {haM : CurveFamily.Crosses a (bandCurve G v)}
    {hau : CurveFamily.Crosses a D.upper}
    {h₂' : circleSet a ∩ circleSet (bandCurve G v) ∩ circleSet D.upper = ∅}
    (Δ : MultiAnalyticData (withTriple had hM (isDiagramFamily_upper D) haM hMβ hau h₂')) {T : ℝ}
    (hT : 1 ≤ T) :
    ∃ O ∈ nhds (X := EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
        (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)),
    ∃ N ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
    ∀ J ∈ N, ∀ J' ∈ N,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J' →
      ∀ K ∈ O, IsTriangleFamily (range ∘ a) (range ∘ bandCurve G v) (range ∘ D.upper)
        Δ.marked Δ.nearDiagonal Δ.metric
        (complexStructurePath (SymmetricProductSpace D.Surface D.d)) J J' T K →
      (∀ x, (rigidTriangles (range ∘ a) (range ∘ bandCurve G v) (range ∘ D.upper) D.w K
        (startPoint G) (σ x).1 x.1).ncard = 1) ∧
      ∀ x x', (rigidTriangles (range ∘ a) (range ∘ bandCurve G v) (range ∘ D.upper) D.w K
        (startPoint G) (σ x).1 x'.1).ncard ≠ 0 →
        x = x' ∨ SlideStep σ e (.inl x) (.inl x') := by
  subst ha
  obtain ⟨O, hO, N, hN, hu⟩ := exists_nhds_of_forall_seq Δ 0 1 2 T
    (P := fun K => ∀ x : D.Generator, (rigidTriangles (range ∘ D.lower) (range ∘ bandCurve G v)
      (range ∘ D.upper) D.w K (startPoint G) (σ x).1 x.1).ncard = 1)
    (fun J hJ hlim L hL hLlim => h.units_snd Δ J hJ hlim T hT L hL hLlim)
  refine ⟨O, hO, N, hN, fun J hJ J' hJ' hJp hJp' K hK hfam => ⟨hu _ (mem_of_mem_nhds hN) J hJ J'
    hJ' Δ.isNearlySymmetricPathFor_complexStructurePath hJp hJp' K hK hfam, fun x x' hne => ?_⟩⟩
  refine or_iff_not_imp_left.2 fun hp => ⟨fun he => hp (Sum.inl_injective he), Or.inr (Or.inl ?_)⟩
  obtain ⟨u, ψ, hw, -, hu⟩ := nonempty_of_ncard_ne_zero hne
  obtain ⟨f, hf, hfw, hnn, -⟩ := FarFloer.Based.HS.exists_nonneg_domain_of_mem_moduli Δ
    (i := 0) (j := 1) (l := 2) hfam hw hu
  exact ⟨x, x', f, rfl, rfl, hf, hfw, hnn⟩

/-- **The discs near the complex structure**: the pairs count one, and steps where others do. -/
theorem IsSlideMatched.exists_nhds_pair
    (A : AnalyticData (withCircles hc (isDiagramFamily_upper D) hcβ)) :
    ∃ N ∈ 𝓝 (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)),
    ∀ J ∈ N, A.IsPath J →
      (∀ i, hatMatrix (withCircles hc (isDiagramFamily_upper D) hcβ) J (e (.inr (.inl i)))
        (e (.inr (.inr i))) = 1) ∧
      ∀ p i, hatMatrix (withCircles hc (isDiagramFamily_upper D) hcβ) J
        (e (Sum.map id Sum.inl p)) (e (.inr (.inr i))) ≠ 0 →
        p = .inr i ∨ SlideStep σ e p (.inr i) := by
  obtain ⟨N, hN, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (h.units_pair A)
  refine ⟨N, hN, fun J hJ hJp => ⟨hsub ⟨hJ, hJp⟩, fun p i hne => ?_⟩⟩
  refine or_iff_not_imp_left.2 fun hp => ⟨hp, Or.inr (Or.inr ?_)⟩
  obtain ⟨φ, f, hf, hfw, hnn⟩ := Finger.exists_domain_of_hatMatrix_ne_zero A hJp hne
  exact ⟨i, φ, f, rfl, hf, hfw, fun u hu => hnn u fun hu' =>
    hu'.elim (fun h => hu.1.2 (Or.inl h)) hu.2⟩

end Piece

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- Tuples over the points of a right generator are equal up to order. -/
theorem mk_eq_mk_of_range_right (y : H.Generator) {t t' : Fin H.genus → GluedSurface L H}
    (ht : range t = right L H '' y.1) (ht' : range t' = right L H '' y.1) :
    SymmetricProductSpace.mk t = SymmetricProductSpace.mk t' := by
  obtain ⟨g, hg, hgr⟩ := exists_range_eq y
  have hsrc : y.1 ⊆ (right L H).source := fun q hq => mem_piece' L H
    (notMem_disc H (crossings_notMem H (generator_subset H y hq))
      (Metric.ball_subset_ball (by norm_num)))
  have hinj : Injective (right L H ∘ g) := fun a b hab =>
    hg ((right L H).injOn (hsrc (hgr.subset (mem_range_self a)))
      (hsrc (hgr.subset (mem_range_self b))) hab)
  have hrange : range (right L H ∘ g) = right L H '' y.1 := by rw [range_comp, hgr]
  exact (mk_eq_mk_of_range_eq hinj (hrange.trans ht.symm)).symm.trans
    (mk_eq_mk_of_range_eq hinj (hrange.trans ht'.symm))

section Setting

variable {Q : Set (GluedSurface L H)} {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}
  {s j : Fin (L.genus + H.genus)} {ψ : ℝ × ℝ → GluedSurface L H} {u₀ w₀ δ : ℝ}

/-- **The counts along a slide.**  Near the complex structure the counts of the two halves and of
the slid piece match. -/
theorem eventually_slideCounts (hS : IsSlideSetting L H Q G s j ψ u₀ w₀ δ) {ι : Type}
    (eL : ι → L.Generator) :
    ∃ U : GluedSurface L H → Set (GluedSurface L H),
    (∀ p ∈ circleSet (gluedBased L H).lower ∩ circleSet (gluedBased L H).upper, U p ∈ 𝓝 p) ∧
    EventuallyHalved L H Q G s j ψ u₀ w₀ fun A hx τ =>
    ∀ (h₁ : IsLowerTriple (bandCurve G (τ, 0)) (slidLower A hx))
      (h₂ : IsLowerTriple (gluedBased L H).lower (bandCurve G (τ, 0)))
      (r₀ : MatchedGenerator L (Glue.alphaDiagram A hx) eL →
        Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus)
      (r₁ r₂ : MatchedGenerator L H eL → Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus),
      (∀ y, (r₀ y).1 ∈ (Glue.alphaDiagram A hx).occupied y.1 ∧
        ∀ t, SymmetricProductSpace.mk t = (r₀ y).2 → range t = right L H '' y.1.1) →
      (∀ y, (r₂ y).1 ∈ H.occupied y.1 ∧
        ∀ t, SymmetricProductSpace.mk t = (r₂ y).2 → range t = right L H '' y.1.1) →
      (∀ y, (r₁ y).1 ∈ H.occupied y.1 ∧
        (r₁ y).2 ∈ torus (range ∘ cappedSelect (bandCurve G (τ, 0)) (r₁ y).1) ∩
          torus (range ∘ (cappedBased L H (r₁ y).1).upper) ∧
        ∃ t, SymmetricProductSpace.mk t = (r₁ y).2 ∧
          (∀ k, ∃ p ∈ right L H '' y.1.1, t k ∈ U p) ∧
          ∀ p ∈ right L H '' y.1.1, ∃ k, t k ∈ U p) →
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E)
      (σ : MatchedGenerator L (Glue.alphaDiagram A hx) eL ≃ MatchedGenerator L H eL ⊕ (E ⊕ E))
      (R : MatchedGenerator L H eL ⊕ E → MatchedGenerator L H eL ⊕ E → Prop),
      (∀ p, ¬ Relation.TransGen R p p) ∧
      (∀ (Δ : (i : Fin 2) → MultiAnalyticData (h₁.piece i)) (T : ℝ), 1 ≤ T →
        ∃ O ∈ nhds (X := EndomorphismFamily 𝓘(ℝ, Fin H.genus → ℂ)
            (SymmetricProductSpace (gluedBased L H).Surface H.genus))
            (fun _ => complexStructure (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
        ∃ N ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
        ∀ J ∈ N, ∀ J' ∈ N,
          (∀ i, ((Δ i).pairData 1 2 (by decide)).IsPath J ∧
            ((Δ i).pairData 1 2 (by decide)).IsPath J') →
          ∀ K ∈ O, (∀ i, IsTriangleFamily (S := (cappedBased L H i).Surface)
            (range ∘ cappedSelect (bandCurve G (τ, 0)) i)
            (range ∘ cappedSelect (slidLower A hx) i)
            (range ∘ (cappedBased L H i).upper) (Δ i).marked (Δ i).nearDiagonal (Δ i).metric
            (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus))
            J J' T K) →
          ∀ F, IsIdemCompatible (matchedIdem L (Glue.alphaDiagram A hx)) (matchedIdem L H) F →
            (∀ y y', (r₀ y).1 = (r₁ y').1 → F y y' =
              ((rigidTriangles (S := (gluedBased L H).Surface)
                (range ∘ cappedSelect (bandCurve G (τ, 0)) (r₀ y).1)
                (range ∘ cappedSelect (slidLower A hx) (r₀ y).1)
                (range ∘ (cappedBased L H (r₀ y).1).upper) (cappedBased L H (r₀ y).1).w K
                (SymmetricProductSpace.mk (cappedSelect (fun k => G k (π, 0)) (r₀ y).1))
                (r₀ y).2 (r₁ y').2).ncard : ZMod 2)) →
            (∀ z, F (σ.symm (.inl z)) z = 1) ∧
              ∀ p z, p ≠ .inl z → F (σ.symm (Sum.map id Sum.inl p)) z ≠ 0 → R p (.inl z)) ∧
      (∀ (Δ : (i : Fin 2) → MultiAnalyticData (h₂.piece i)) (T : ℝ), 1 ≤ T →
        ∃ O ∈ nhds (X := EndomorphismFamily 𝓘(ℝ, Fin H.genus → ℂ)
            (SymmetricProductSpace (gluedBased L H).Surface H.genus))
            (fun _ => complexStructure (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
        ∃ N ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
        ∀ J ∈ N, ∀ J' ∈ N,
          (∀ i, ((Δ i).pairData 1 2 (by decide)).IsPath J ∧
            ((Δ i).pairData 1 2 (by decide)).IsPath J') →
          ∀ K ∈ O, (∀ i, IsTriangleFamily (S := (cappedBased L H i).Surface)
            (range ∘ cappedSelect (gluedBased L H).lower i)
            (range ∘ cappedSelect (bandCurve G (τ, 0)) i)
            (range ∘ (cappedBased L H i).upper) (Δ i).marked (Δ i).nearDiagonal (Δ i).metric
            (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus))
            J J' T K) →
          ∀ F, IsIdemCompatible (matchedIdem L H) (matchedIdem L H) F →
            (∀ y y', (r₁ y).1 = (r₂ y').1 → F y y' =
              ((rigidTriangles (S := (gluedBased L H).Surface)
                (range ∘ cappedSelect (gluedBased L H).lower (r₁ y).1)
                (range ∘ cappedSelect (bandCurve G (τ, 0)) (r₁ y).1)
                (range ∘ (cappedBased L H (r₁ y).1).upper) (cappedBased L H (r₁ y).1).w K
                (SymmetricProductSpace.mk (cappedSelect (fun k => G k (0, 0)) (r₁ y).1))
                (r₁ y).2 (r₂ y').2).ncard : ZMod 2)) →
            (∀ z, F z z = 1) ∧ ∀ z b, z ≠ b → F z b ≠ 0 → R (.inl z) (.inl b)) ∧
      ∀ D : (i : Fin 2) → AnalyticData (cappedBased L (Glue.alphaDiagram A hx) i),
        ∃ N ∈ 𝓝 (complexStructurePath
          (SymmetricProductSpace (gluedBased L (Glue.alphaDiagram A hx)).Surface
            (Glue.alphaDiagram A hx).genus)),
        ∀ J ∈ N, (∀ i, (D i).IsPath J) →
          ∀ dR, IsIdemCompatible (matchedIdem L (Glue.alphaDiagram A hx))
              (matchedIdem L (Glue.alphaDiagram A hx)) dR →
            (∀ i y y' (z z' : (cappedBased L (Glue.alphaDiagram A hx) i).Generator),
              (r₀ y).1 = i → (r₀ y').1 = i → z.1 = (r₀ y).2 → z'.1 = (r₀ y').2 →
              dR y y' = hatMatrix (cappedBased L (Glue.alphaDiagram A hx) i) J z z') →
            (∀ i, dR (σ.symm (.inr (.inl i))) (σ.symm (.inr (.inr i))) = 1) ∧
              ∀ p i, p ≠ .inr i →
                dR (σ.symm (Sum.map id Sum.inl p)) (σ.symm (.inr (.inr i))) ≠ 0 → R p (.inr i) := by
  classical
  set X := circleSet (gluedBased L H).lower ∩ circleSet (gluedBased L H).upper with hXdef
  -- disjoint neighbourhoods of the crossings
  have : T2Space (GluedSurface L H) := RiemannSurface.toT2Space
  have hXfin : X.Finite := finite_curves_inter (gluedBased L H).isCurveFamily_lower
    (gluedBased L H).isCurveFamily_upper (gluedBased L H).crosses
  obtain ⟨U, hUo, hUd⟩ := hXfin.t2_separation
  have hU : ∀ p ∈ X, U p ∈ 𝓝 p := fun p _ => (hUo p).2.mem_nhds (hUo p).1
  refine ⟨U, hU, ?_⟩
  have hcopy : EventuallyHalved L H Q G s j ψ u₀ w₀ fun _ _ τ =>
      CurveFamily.IsCurveFamily (bandCurve G (τ, 0)) →
      ∃ T : GluedSurface L H → GluedSurface L H,
        BijOn T X (circleSet (bandCurve G (τ, 0)) ∩ circleSet (gluedBased L H).upper) ∧
        ∀ p ∈ X, T p ∈ U p :=
    Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ _ _ => by
      filter_upwards [exists_waveCopy (D := gluedBased L H) hS.bands.bands
        (fun k => (hS.bands.core k).symm) hU] with τ hτ hc
      obtain ⟨T, hT, hTU⟩ := hτ hc
      exact ⟨T, hT, fun p hp => (hTU p hp).1⟩
  filter_upwards [(eventually_cappedMatched hS hU).and hcopy] with ε he
  filter_upwards [he] with η hn A hx hs hw
  filter_upwards [hn A hx hs hw] with τ hτ h₁ h₂ r₀ r₁ r₂ hr₀ hr₂ hr₁
  obtain ⟨hmatched, hT⟩ := hτ
  obtain ⟨T, hTbij, hTU⟩ := hT
    (withCircles h₁.fst (isDiagramFamily_upper (gluedBased L H)) h₁.crosses_fst).isCurveFamily_lower
  -- the pieces
  have hlM : ∀ i, CurveFamily.Crosses (cappedBased L H i).lower
      (bandCurve (fun k => G (pieceLower L H i (.inr k))) (τ, 0)) := fun i =>
    cappedSelect_lower i ▸ (h₂.capped_crosses i).1
  have h3 : ∀ i, circleSet (cappedBased L H i).lower ∩
      circleSet (cappedSelect (bandCurve G (τ, 0)) i) ∩ circleSet (cappedBased L H i).upper = ∅ :=
    fun i => cappedSelect_lower i ▸ (h₂.capped_crosses i).2.2.2
  choose E hE σ e hm hpart using fun i => hmatched i (h₁.capped_fst i) (h₁.capped_snd i)
    (h₁.capped_crosses i).2.1 (h₁.capped_crosses i).2.2.1 (h₁.capped_crosses i).1 (hlM i)
    (cappedBased L H i).crosses (h₁.capped_crosses i).2.2.2 (h3 i)
  -- the generators of the pieces
  obtain ⟨f₀, hf₀⟩ := exists_matched_equiv L (Glue.alphaDiagram A hx) eL
  obtain ⟨f, hf⟩ := exists_matched_equiv L H eL
  let S := {i : Fin 2 // ∃ a, chosenIdem L eL a = ((i : ℕ) : ZMod 2) + 1}
  let u : ∀ i, (cappedBased L (Glue.alphaDiagram A hx) i).Generator ≃
      SlidGenerator (D := cappedBased L H i) (h₁.capped_snd i) (h₁.capped_crosses i).2.2.1 :=
    fun i => Equiv.setCongr (by rw [← cappedSelect_lower (H := Glue.alphaDiagram A hx) i]; rfl)
  let g : (Σ i : S, (cappedBased L (Glue.alphaDiagram A hx) i.1).Generator) ≃
      Σ i : S, ((cappedBased L H i.1).Generator ⊕ (E i.1 ⊕ E i.1)) :=
    Equiv.sigmaCongrRight fun i => (u i.1).trans (e i.1).symm
  let σ' : MatchedGenerator L (Glue.alphaDiagram A hx) eL ≃
      MatchedGenerator L H eL ⊕ ((Σ i : S, E i.1) ⊕ (Σ i : S, E i.1)) :=
    (f₀.symm.trans g).trans ((Equiv.sigmaSumDistrib _ _).trans
      (Equiv.sumCongr f (Equiv.sigmaSumDistrib _ _)))
  let Φ : (Σ i : S, ((cappedBased L H i.1).Generator ⊕ E i.1)) →
      MatchedGenerator L H eL ⊕ (Σ i : S, E i.1) :=
    fun p => p.2.map (fun x => f ⟨p.1, x⟩) (Sigma.mk (β := fun i : S => E i.1) p.1)
  have hΦ : Bijective Φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, x | a⟩ ⟨i', x' | a'⟩ h
      · cases f.injective (Sum.inl_injective h)
        rfl
      · cases h
      · cases h
      · cases Sum.inr_injective h
        rfl
    · rintro (z | ⟨i, a⟩)
      · exact ⟨⟨(f.symm z).1, .inl (f.symm z).2⟩, congrArg Sum.inl (f.apply_symm_apply z)⟩
      · exact ⟨⟨i, .inr a⟩, rfl⟩
  let back : ∀ i : S, (cappedBased L H i.1).Generator ⊕ (E i.1 ⊕ E i.1) →
      MatchedGenerator L (Glue.alphaDiagram A hx) eL := fun i a =>
    f₀ ⟨i, (u i.1).symm (e i.1 a)⟩
  have hsymm : ∀ (i : S) a, σ'.symm (Sum.map (fun x => f ⟨i, x⟩)
      (Sum.map (Sigma.mk (β := fun i : S => E i.1) i) (Sigma.mk (β := fun i : S => E i.1) i)) a) =
        back i a := by
    rintro i (x | a | a)
    · show f₀ (g.symm ((Equiv.sigmaSumDistrib _ _).symm (Sum.inl (f.symm (f ⟨i, x⟩))))) = _
      rw [f.symm_apply_apply]
      rfl
    · rfl
    · rfl
  have hlift : ∀ (i : S) a, σ'.symm (Sum.map id Sum.inl (Φ ⟨i, a⟩)) =
      back i (Sum.map id Sum.inl a) := by
    rintro i (x | a)
    · exact hsymm i (.inl x)
    · exact hsymm i (.inr (.inl a))
  -- the indices
  have hocc : ∀ {K : AnalyticBorderedDiagram W} (y : K.Generator) {i i' : Fin 2},
      i ∈ K.occupied y → i' ∈ K.occupied y → i = i' := fun {_} y {i i'} hi hi' =>
    Finset.card_le_one.1 (CurveArcs.card_occupied y).le i hi i' hi'
  have hi₀ : ∀ i a, (r₀ (back i a)).1 = i.1 := fun i a =>
    hocc _ (hr₀ _).1 ((rightIdem_eq_iff _ _).1 (hf₀ ⟨i, (u i.1).symm (e i.1 a)⟩).1)
  have hi₁ : ∀ p, (r₁ (f p)).1 = p.1.1 := fun p =>
    hocc _ (hr₁ _).1 ((rightIdem_eq_iff _ _).1 (hf p).1)
  have hi₂ : ∀ p, (r₂ (f p)).1 = p.1.1 := fun p =>
    hocc _ (hr₂ _).1 ((rightIdem_eq_iff _ _).1 (hf p).1)
  have hidx : ∀ {i i' : S}, ((i.1 : ℕ) : ZMod 2) + 1 = ((i'.1 : ℕ) : ZMod 2) + 1 → i = i' :=
    fun h => Subtype.ext ((show ∀ a b : Fin 2, ((a : ℕ) : ZMod 2) = (b : ℕ) → a = b by decide)
      _ _ (add_right_cancel h))
  -- the tuples
  have hx₀ : ∀ i a, (r₀ (back i a)).2 = (e i.1 a).1 := fun i a => by
    obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective (r₀ (back i a)).2
    obtain ⟨t', ht'⟩ := SymmetricProductSpace.mk_surjective (e i.1 a).1
    rw [← ht, ← ht']
    exact mk_eq_mk_of_range_right (H := Glue.alphaDiagram A hx) (back i a).1
      ((hr₀ (back i a)).2 t ht) ((hf₀ ⟨i, (u i.1).symm (e i.1 a)⟩).2 t' ht')
  have hx₂ : ∀ p, (r₂ (f p)).2 = p.2.1 := fun p => by
    obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective (r₂ (f p)).2
    obtain ⟨t', ht'⟩ := SymmetricProductSpace.mk_surjective p.2.1
    rw [← ht, ← ht']
    exact mk_eq_mk_of_range_right (f p).1 ((hr₂ (f p)).2 t ht) ((hf p).2 t' ht')
  have hsel : ∀ (b : Fin (L.genus + H.genus) → Circle → GluedSurface L H) i,
      circleSet (cappedSelect b i) ⊆ circleSet b := fun b i =>
    iUnion_subset fun k => subset_iUnion (fun q => range (b q)) _
  have hup : ∀ i, circleSet (cappedBased L H i).upper ⊆ circleSet (gluedBased L H).upper :=
    fun i => iUnion_subset fun k =>
      (congrArg range (upper_pieceUpper L H (.inr k))).symm.subset.trans
        (subset_iUnion (fun q => range ((gluedBased L H).upper q)) _)
  have hlow : ∀ i, circleSet (cappedBased L H i).lower ⊆ circleSet (gluedBased L H).lower :=
    fun i => cappedSelect_lower (L := L) (H := H) i ▸ hsel _ i
  have hmem : ∀ {d : ℕ} {b : Fin d → Circle → GluedSurface L H} {t : Fin d → GluedSurface L H},
      SymmetricProductSpace.mk t ∈ torus (range ∘ b) → ∀ k, t k ∈ circleSet b := by
    rintro d b t ⟨t', ht', he⟩ k
    obtain ⟨ν, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 he
    exact mem_iUnion.2 ⟨ν k, ht' (ν k)⟩
  have hnear : ∀ {z p}, z ∈ circleSet (bandCurve G (τ, 0)) ∩ circleSet (gluedBased L H).upper →
      p ∈ X → z ∈ U p → z = T p := by
    intro z p hz hp hzp
    obtain ⟨q, hq, rfl⟩ := hTbij.surjOn hz
    exact congrArg T (hUd.elim_set hq hp (T q) (hTU q hq) hzp)
  have hx₁ : ∀ p, (r₁ (f p)).2 = (σ p.1.1 p.2).1 := fun p => by
    obtain ⟨-, htor, t, ht, htU, hUt⟩ := hr₁ (f p)
    rw [hi₁ p] at htor
    obtain ⟨-, q, w, hq, hw', hnear'⟩ := hpart p.1.1 p.2
    have hqr : range q = right L H '' (f p).1.1 := (hf p).2 q hq.symm
    have hqX : ∀ k, q k ∈ X := fun k =>
      ⟨hlow _ (hmem (hq ▸ p.2.2.1) k), hup _ (hmem (hq ▸ p.2.2.2) k)⟩
    have hY : ∀ {v : Fin H.genus → GluedSurface L H},
        SymmetricProductSpace.mk v ∈ torus (range ∘ cappedSelect (bandCurve G (τ, 0)) p.1.1) ∩
          torus (range ∘ (cappedBased L H p.1.1).upper) →
        ∀ k, v k ∈ circleSet (bandCurve G (τ, 0)) ∩ circleSet (gluedBased L H).upper :=
      fun hv k => ⟨hsel _ _ (hmem hv.1 k), hup _ (hmem hv.2 k)⟩
    have hwT : w = T ∘ q := funext fun k =>
      hnear (hY (hw' ▸ (σ p.1.1 p.2).2) k) (hqX k) (hnear' k).1
    have htT : range t = T '' range q := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨k, rfl⟩
        obtain ⟨z, hz, hzU⟩ := htU k
        obtain ⟨l, rfl⟩ := hqr.superset hz
        exact ⟨q l, mem_range_self l, (hnear (hY (ht ▸ htor) k) (hqX l) hzU).symm⟩
      · rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
        obtain ⟨k, hk⟩ := hUt _ (hqr.subset (mem_range_self l))
        exact ⟨k, hnear (hY (ht ▸ htor) k) (hqX l) hk⟩
    obtain ⟨et, het⟩ := nonempty_torus_equiv
      (withCircles (h₁.capped_fst p.1.1) (isDiagramFamily_upper (cappedBased L H p.1.1))
        (h₁.capped_crosses p.1.1).2.1).lower_disjoint (cappedBased L H p.1.1).upper_disjoint
    exact congrArg Subtype.val (et.injective (a₁ := ⟨_, htor⟩) (a₂ := σ p.1.1 p.2) (Subtype.ext
      ((het ⟨_, htor⟩ t ht).trans ((htT.trans (by rw [hwT, range_comp])).trans
        (het (σ p.1.1 p.2) w hw'.symm).symm))))
  -- the steps
  let R : MatchedGenerator L H eL ⊕ (Σ i : S, E i.1) →
      MatchedGenerator L H eL ⊕ (Σ i : S, E i.1) → Prop := fun p q =>
    ∃ (i : S) (a b : (cappedBased L H i.1).Generator ⊕ E i.1),
      SlideStep (σ i.1) (e i.1) a b ∧ Φ ⟨i, a⟩ = p ∧ Φ ⟨i, b⟩ = q
  have hR : ∀ {p q}, Relation.TransGen R p q →
      ∃ (i : S) (a b : (cappedBased L H i.1).Generator ⊕ E i.1),
        Relation.TransGen (SlideStep (σ i.1) (e i.1)) a b ∧ Φ ⟨i, a⟩ = p ∧ Φ ⟨i, b⟩ = q := by
    intro p q h
    induction h with
    | single h =>
      obtain ⟨i, a, b, hab, ha, hb⟩ := h
      exact ⟨i, a, b, .single hab, ha, hb⟩
    | tail _ h ih =>
      obtain ⟨i, a, b, hab, ha, hb⟩ := ih
      obtain ⟨i', b', c, hbc, hb', hc⟩ := h
      cases hΦ.1 (hb.trans hb'.symm)
      exact ⟨i, a, c, hab.tail hbc, ha, hc⟩
  refine ⟨Σ i : S, E i.1, Fintype.ofFinite _, Classical.decEq _, σ', R, fun p hp => ?_,
    fun Δ T' hT' => ?_, fun Δ T' hT' => ?_, fun Dd => ?_⟩
  · obtain ⟨i, a, b, hab, ha, hb⟩ := hR hp
    cases hΦ.1 (ha.trans hb.symm)
    exact (hm i.1).acyclic a hab
  · choose O hO N hN hu using fun i => (hm i).exists_nhds_fst (Δ i) hT'
    refine ⟨⋂ i, O i, iInter_mem.2 hO, ⋂ i, N i, iInter_mem.2 hN,
      fun J hJ J' hJ' hJp K hK hfam F hF hFf => ?_⟩
    have hui := fun i => hu i J (mem_iInter.1 hJ i) J' (mem_iInter.1 hJ' i) (hJp i).1 (hJp i).2 K
      (mem_iInter.1 hK i) (hfam i)
    have hentry : ∀ (i : S) a x, F (back i a) (f ⟨i, x⟩) =
        ((rigidTriangles (S := (gluedBased L H).Surface)
          (range ∘ cappedSelect (bandCurve G (τ, 0)) i.1)
          (range ∘ cappedSelect (slidLower A hx) i.1) (range ∘ (cappedBased L H i.1).upper)
          (cappedBased L H i.1).w K
          (SymmetricProductSpace.mk (cappedSelect (fun k => G k (π, 0)) i.1))
          (e i.1 a).1 (σ i.1 x).1).ncard : ZMod 2) := fun i a x => by
      rw [hFf _ _ ((hi₀ i a).trans (hi₁ ⟨i, x⟩).symm), hi₀ i a, hx₀ i a, hx₁ ⟨i, x⟩]
    refine ⟨fun z => ?_, fun p z hpz hne => ?_⟩
    · obtain ⟨⟨i, x⟩, rfl⟩ := f.surjective z
      rw [show σ'.symm (.inl (f ⟨i, x⟩)) = back i (.inl x) from hsymm i (.inl x), hentry]
      exact (congrArg Nat.cast ((hui i.1).1 x)).trans Nat.cast_one
    · obtain ⟨⟨i, x⟩, rfl⟩ := f.surjective z
      obtain ⟨⟨i', a⟩, rfl⟩ := hΦ.2 p
      rw [hlift] at hne
      obtain rfl : i' = i := hidx ((hf₀ _).1.symm.trans
        ((not_imp_comm.1 (hF (back i' (Sum.map id Sum.inl a)) (f ⟨i, x⟩)) hne).trans
          (hf ⟨i, x⟩).1))
      rw [hentry] at hne
      exact ⟨i', a, .inl x, ((hui i'.1).2 a x fun h0 => hne (by
        exact (congrArg Nat.cast h0).trans Nat.cast_zero)).resolve_left fun h =>
          hpz (by rw [h]; rfl), rfl, rfl⟩
  · choose O hO N hN hu using fun i =>
      (hm i).exists_nhds_snd (cappedSelect_lower i) (Δ i) hT'
    refine ⟨⋂ i, O i, iInter_mem.2 hO, ⋂ i, N i, iInter_mem.2 hN,
      fun J hJ J' hJ' hJp K hK hfam F hF hFf => ?_⟩
    have hui := fun i => hu i J (mem_iInter.1 hJ i) J' (mem_iInter.1 hJ' i) (hJp i).1 (hJp i).2 K
      (mem_iInter.1 hK i) (hfam i)
    have hentry : ∀ (i : S) x x', F (f ⟨i, x⟩) (f ⟨i, x'⟩) =
        ((rigidTriangles (S := (gluedBased L H).Surface)
          (range ∘ cappedSelect (gluedBased L H).lower i.1)
          (range ∘ cappedSelect (bandCurve G (τ, 0)) i.1) (range ∘ (cappedBased L H i.1).upper)
          (cappedBased L H i.1).w K
          (SymmetricProductSpace.mk (cappedSelect (fun k => G k (0, 0)) i.1))
          (σ i.1 x).1 x'.1).ncard : ZMod 2) := fun i x x' => by
      rw [hFf _ _ ((hi₁ ⟨i, x⟩).trans (hi₂ ⟨i, x'⟩).symm), hi₁ ⟨i, x⟩, hx₁ ⟨i, x⟩,
        hx₂ ⟨i, x'⟩]
    refine ⟨fun z => ?_, fun z b hzb hne => ?_⟩
    · obtain ⟨⟨i, x⟩, rfl⟩ := f.surjective z
      rw [hentry]
      exact (congrArg Nat.cast ((hui i.1).1 x)).trans Nat.cast_one
    · obtain ⟨⟨i, x⟩, rfl⟩ := f.surjective z
      obtain ⟨⟨i', x'⟩, rfl⟩ := f.surjective b
      obtain rfl : i = i' := hidx ((hf ⟨i, x⟩).1.symm.trans
        ((not_imp_comm.1 (hF (f ⟨i, x⟩) (f ⟨i', x'⟩)) hne).trans (hf ⟨i', x'⟩).1))
      rw [hentry] at hne
      exact ⟨i, .inl x, .inl x', ((hui i.1).2 x x' fun h0 => hne (by
        exact (congrArg Nat.cast h0).trans Nat.cast_zero)).resolve_left fun h =>
          hzb (by rw [h]), rfl, rfl⟩
  · -- the discs of the slid piece
    have e₀ : ∀ i, (cappedBased L (Glue.alphaDiagram A hx) i).lower =
        cappedSelect (slidLower A hx) i :=
      fun i => (cappedSelect_lower (H := Glue.alphaDiagram A hx) i).symm
    have hs' : ∀ i, IsDiagramFamily (cappedBased L H i)
        (cappedBased L (Glue.alphaDiagram A hx) i).lower := fun i =>
      (e₀ i).symm ▸ h₁.capped_snd i
    have hsx : ∀ i, CurveFamily.Crosses (cappedBased L (Glue.alphaDiagram A hx) i).lower
        (cappedBased L H i).upper := fun i => (cappedBased L (Glue.alphaDiagram A hx) i).crosses
    choose D' hD'm hD'V hD'g using fun i => exists_data_congr (D := cappedBased L H i) (e₀ i)
      (hd := hs' i) (hd' := h₁.capped_snd i) (hx := hsx i)
      (hx' := (h₁.capped_crosses i).2.2.1) (Dd i)
    choose N hN hu using fun i => (hm i).exists_nhds_pair (D' i)
    refine ⟨⋂ i, N i, iInter_mem.2 hN, fun J hJ hJp dR hdR hdRf => ?_⟩
    have hui := fun i => hu i J (mem_iInter.1 hJ i) (isPath_of_eq (D := cappedBased L H i)
      (hd := hs' i) (hx := hsx i) (Dd i) (D' i) (hD'V i) (hD'g i) (hJp i))
    have hentry : ∀ (i : S) a b, dR (back i a) (back i b) =
        hatMatrix (withCircles (h₁.capped_snd i.1) (isDiagramFamily_upper (cappedBased L H i.1))
          (h₁.capped_crosses i.1).2.2.1) J (e i.1 a) (e i.1 b) := fun i a b => by
      rw [hdRf i.1 _ _ ((u i.1).symm (e i.1 a)) ((u i.1).symm (e i.1 b)) (hi₀ i a) (hi₀ i b)
        (hx₀ i a).symm (hx₀ i b).symm]
      exact (hatMatrix_congr (D := cappedBased L H i.1) (e₀ i.1) (hd := hs' i.1)
        (hd' := h₁.capped_snd i.1) (hx := hsx i.1) (hx' := (h₁.capped_crosses i.1).2.2.1) J
        ((u i.1).symm (e i.1 a)) ((u i.1).symm (e i.1 b)) (e i.1 a) (e i.1 b) rfl rfl).symm
    refine ⟨fun q => ?_, fun p q hpq hne => ?_⟩
    · obtain ⟨i, a⟩ := q
      rw [show σ'.symm (.inr (.inl ⟨i, a⟩)) = back i (.inr (.inl a)) from hsymm i (.inr (.inl a)),
        show σ'.symm (.inr (.inr ⟨i, a⟩)) = back i (.inr (.inr a)) from hsymm i (.inr (.inr a)), hentry]
      exact (hui i.1).1 a
    · obtain ⟨i, b⟩ := q
      obtain ⟨⟨i', a⟩, rfl⟩ := hΦ.2 p
      rw [hlift, show σ'.symm (.inr (.inr ⟨i, b⟩)) = back i (.inr (.inr b)) from hsymm i (.inr (.inr b))] at hne
      obtain rfl : i' = i := hidx ((hf₀ _).1.symm.trans
        ((not_imp_comm.1 (hdR (back i' (Sum.map id Sum.inl a)) (back i (.inr (.inr b)))) hne).trans
          (hf₀ _).1))
      rw [hentry] at hne
      exact ⟨i', a, .inr b, ((hui i'.1).2 a b hne).resolve_left fun h => hpq (by rw [h]; rfl),
        rfl, rfl⟩

end Setting

end FloerTheory.BorderedUniqueness.Lower

end
