/-
Lemmas only: a step back along a slide of lower circles from its two maps.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.BandTopCycle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Composite
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.StepData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Setting
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.SplitCounts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.GoodPathExists
import Canon.Lemmas.FloerTheory.SuturedTests.ShrunkData

/-!
# A step back along a slide

Going back from the slid piece to the piece is a step when both halves have maps through a middle
family, both ends have split counts, and near the complex structure the counts on the capped
pieces match: the partners have ones, the pairs die, and the other entries follow a relation
without a cycle.  The paths are chosen in the order of the definition of a step: the marks meet
every region of all diagrams in question, one right path is good at each family, and the split
paths share their cut-off.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.isStep_of_lowerMaps`: the step.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower
  isDiagramFamily_upper)
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)
open FloerTheory.BorderedUniqueness.Cap
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- Data with the same open set and metric have the same paths. -/
theorem isPath_of_eq {D : BasedDiagram} {c c' : Fin D.d → Circle → D.Surface}
    {hd : IsDiagramFamily D c} {hd' : IsDiagramFamily D c'}
    {hx : CurveFamily.Crosses c D.upper} {hx' : CurveFamily.Crosses c' D.upper}
    (E : AnalyticData (withCircles hd (isDiagramFamily_upper D) hx))
    (E' : AnalyticData (withCircles hd' (isDiagramFamily_upper D) hx'))
    (hV : E'.nearDiagonal = E.nearDiagonal) (hg : E'.metric = E.metric)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (h : E.IsPath J) : E'.IsPath J := by
  show IsNearlySymmetricPathFor SymmetricProductSpace.mk E'.nearDiagonal E'.metric J
  rw [hV, hg]
  exact h

/-- **A step back from two maps.** -/
theorem isStep_of_lowerMaps {A : AlphaCurves H 1} {hx : A.Crosses (BetaCurves.self H)}
    {m : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
    (h₁ : IsLowerTriple m (slidLower A hx)) (h₂ : IsLowerTriple (gluedBased L H).lower m)
    (θ₁ θ₂ : Fin (L.genus + H.genus) → GluedSurface L H)
    (hadm₀ : (gluedBased L (Glue.alphaDiagram A hx)).IsAdmissible ∧
      ∀ i, (cappedBased L (Glue.alphaDiagram A hx) i).IsAdmissible)
    (hadm₂ : (gluedBased L H).IsAdmissible)
    (hgood : ∀ D : (i : Fin 2) → AnalyticData (h₁.pieceTarget i),
      (∀ i, (D i).nearDiagonal = (D 0).nearDiagonal ∧ (D i).metric = (D 0).metric) →
      ∀ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
        ∃ J ∈ O, IsGoodPiece h₁.capped_fst (fun i => (h₁.capped_crosses i).2.1) D J)
    {ι : Type} [Fintype ι] [DecidableEq ι] {eL : ι → L.Generator} (dA : Matrix ι ι (ZMod 2))
    (hs₀ : HasSplitCounts L (Glue.alphaDiagram A hx) eL dA) (hs₂ : HasSplitCounts L H eL dA)
    (r₀ : MatchedGenerator L (Glue.alphaDiagram A hx) eL →
      Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus)
    (r₁ r₂ : MatchedGenerator L H eL → Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus)
    (hr₀ : ∀ y, (r₀ y).1 ∈ (Glue.alphaDiagram A hx).occupied y.1 ∧
      ∀ t, SymmetricProductSpace.mk t = (r₀ y).2 → range t = right L H '' y.1.1)
    (e₁ : {p : ι × MatchedGenerator L H eL // chosenIdem L eL p.1 = matchedIdem L H p.2} →
      h₁.target.Generator) (he₁ : Injective e₁)
    (hmap₁ : ∀ e₀ : {p : ι × MatchedGenerator L (Glue.alphaDiagram A hx) eL //
        chosenIdem L eL p.1 = matchedIdem L (Glue.alphaDiagram A hx) p.2} → h₁.source.Generator,
      (∀ p, IsGluedPair L (Glue.alphaDiagram A hx) (e₀ p) (eL p.1.1) p.1.2.1) →
      HasLowerMap h₁ θ₁ eL (matchedIdem L (Glue.alphaDiagram A hx)) (matchedIdem L H) r₀ r₁ e₀ e₁)
    (hmap₂ : ∀ e₂ : {p : ι × MatchedGenerator L H eL //
        chosenIdem L eL p.1 = matchedIdem L H p.2} → h₂.target.Generator,
      (∀ p, IsGluedPair L H (e₂ p) (eL p.1.1) p.1.2.1) →
      HasLowerMap h₂ θ₂ eL (matchedIdem L H) (matchedIdem L H) r₁ r₂ e₁ e₂)
    {E : Type} [Fintype E] [DecidableEq E]
    (σ : MatchedGenerator L (Glue.alphaDiagram A hx) eL ≃ MatchedGenerator L H eL ⊕ (E ⊕ E))
    (R : MatchedGenerator L H eL ⊕ E → MatchedGenerator L H eL ⊕ E → Prop)
    (acyclic : ∀ p, ¬ Relation.TransGen R p p)
    (hu₁ : ∀ (Δ : (i : Fin 2) → MultiAnalyticData (h₁.piece i)) (T : ℝ), 1 ≤ T →
      ∃ O ∈ nhds (X := EndomorphismFamily 𝓘(ℝ, Fin H.genus → ℂ)
          (SymmetricProductSpace (gluedBased L H).Surface H.genus))
          (fun _ => complexStructure (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
      ∃ N ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
      ∀ J ∈ N, ∀ J' ∈ N,
        (∀ i, ((Δ i).pairData 1 2 (by decide)).IsPath J ∧
          ((Δ i).pairData 1 2 (by decide)).IsPath J') →
        ∀ K ∈ O, (∀ i, IsTriangleFamily (S := (cappedBased L H i).Surface)
          (range ∘ cappedSelect m i) (range ∘ cappedSelect (slidLower A hx) i)
          (range ∘ (cappedBased L H i).upper) (Δ i).marked (Δ i).nearDiagonal (Δ i).metric
          (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus))
          J J' T K) →
        ∀ G, IsIdemCompatible (matchedIdem L (Glue.alphaDiagram A hx)) (matchedIdem L H) G →
          (∀ y y', (r₀ y).1 = (r₁ y').1 → G y y' =
            ((rigidTriangles (S := (gluedBased L H).Surface)
              (range ∘ cappedSelect m (r₀ y).1) (range ∘ cappedSelect (slidLower A hx) (r₀ y).1)
              (range ∘ (cappedBased L H (r₀ y).1).upper) (cappedBased L H (r₀ y).1).w K
              (SymmetricProductSpace.mk (cappedSelect θ₁ (r₀ y).1)) (r₀ y).2 (r₁ y').2).ncard :
                ZMod 2)) →
          (∀ z, G (σ.symm (.inl z)) z = 1) ∧
            ∀ p z, p ≠ .inl z → G (σ.symm (Sum.map id Sum.inl p)) z ≠ 0 → R p (.inl z))
    (hu₂ : ∀ (Δ : (i : Fin 2) → MultiAnalyticData (h₂.piece i)) (T : ℝ), 1 ≤ T →
      ∃ O ∈ nhds (X := EndomorphismFamily 𝓘(ℝ, Fin H.genus → ℂ)
          (SymmetricProductSpace (gluedBased L H).Surface H.genus))
          (fun _ => complexStructure (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
      ∃ N ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
      ∀ J ∈ N, ∀ J' ∈ N,
        (∀ i, ((Δ i).pairData 1 2 (by decide)).IsPath J ∧
          ((Δ i).pairData 1 2 (by decide)).IsPath J') →
        ∀ K ∈ O, (∀ i, IsTriangleFamily (S := (cappedBased L H i).Surface)
          (range ∘ cappedSelect (gluedBased L H).lower i) (range ∘ cappedSelect m i)
          (range ∘ (cappedBased L H i).upper) (Δ i).marked (Δ i).nearDiagonal (Δ i).metric
          (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus))
          J J' T K) →
        ∀ G, IsIdemCompatible (matchedIdem L H) (matchedIdem L H) G →
          (∀ y y', (r₁ y).1 = (r₂ y').1 → G y y' =
            ((rigidTriangles (S := (gluedBased L H).Surface)
              (range ∘ cappedSelect (gluedBased L H).lower (r₁ y).1)
              (range ∘ cappedSelect m (r₁ y).1)
              (range ∘ (cappedBased L H (r₁ y).1).upper) (cappedBased L H (r₁ y).1).w K
              (SymmetricProductSpace.mk (cappedSelect θ₂ (r₁ y).1)) (r₁ y).2 (r₂ y').2).ncard :
                ZMod 2)) →
          (∀ z, G z z = 1) ∧ ∀ z b, z ≠ b → G z b ≠ 0 → R (.inl z) (.inl b))
    (hu₀ : ∀ D : (i : Fin 2) → AnalyticData (cappedBased L (Glue.alphaDiagram A hx) i),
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
              dR (σ.symm (Sum.map id Sum.inl p)) (σ.symm (.inr (.inr i))) ≠ 0 → R p (.inr i)) :
    IsStep L (Glue.alphaDiagram A hx) H eL dA univ := by
  classical
  intro instS _ _ instT _ _ e he
  obtain ⟨e', he'⟩ := exists_gluedPairs L H eL
  refine ⟨e', he', fun X hX hXi => ?_⟩
  obtain ⟨Fs₀, hFs₀, hFs₀i, hwFs₀, hs₀⟩ := hs₀ e he
  obtain ⟨Fs₂, hFs₂, hFs₂i, hwFs₂, hs₂⟩ := hs₂ e' he'
  have hm₁ := hmap₁ e he
  have hm₂ := hmap₂ e' he'
  -- the curves
  obtain ⟨hui, huc, hb₂i, hb₂c⟩ := interior_circleSet_eq_empty (gluedBased L H)
  obtain ⟨-, -, hb₀i, hb₀c⟩ := interior_circleSet_eq_empty h₁.source
  obtain ⟨-, -, hb₁i, hb₁c⟩ := interior_circleSet_eq_empty h₁.target
  let C : Set (GluedSurface L H) := circleSet m ∪ circleSet (slidLower A hx) ∪
    circleSet (gluedBased L H).lower ∪ circleSet (gluedBased L H).upper
  have hCc : IsClosed C := ((hb₁c.union hb₀c).union hb₂c).union huc
  have hCi : interior C = ∅ := interior_union_eq_empty ((hb₁c.union hb₀c).union hb₂c)
    (interior_union_eq_empty (hb₁c.union hb₀c) (interior_union_eq_empty hb₁c hb₁i hb₀i) hb₂i) hui
  have hwC : gluedBasepoint L H ∉ C := fun h => by
    obtain ((h | h) | h) | h := h
    · exact h₁.target.w_notMem (0 : Fin 1) (.inl h)
    · exact h₁.source.w_notMem (0 : Fin 1) (.inl h)
    · exact (gluedBased L H).w_notMem (0 : Fin 1) (.inl h)
    · exact (gluedBased L H).w_notMem (0 : Fin 1) (.inr h)
  refine ⟨X ∪ (C ∪ (Fs₀ ∪ Fs₂)), hX.union (hCc.union (hFs₀.union hFs₂)),
    interior_union_eq_empty hX hXi (interior_union_eq_empty hCc hCi
      (interior_union_eq_empty hFs₀ hFs₀i hFs₂i)), fun Q₀ F₀ hQ₀ hF₀ hF₀i hw₀ hQF₀ hoff₀ => ?_⟩
  let F : Set (GluedSurface L H) := F₀ ∪ (C ∪ (Fs₀ ∪ Fs₂))
  have hFc : IsClosed F := hF₀.union (hCc.union (hFs₀.union hFs₂))
  have hFi : interior F = ∅ := interior_union_eq_empty hF₀ hF₀i
    (interior_union_eq_empty hCc hCi (interior_union_eq_empty hFs₀ hFs₀i hFs₂i))
  have hwF : gluedBasepoint L H ∉ F := fun h => h.elim hw₀ fun h => h.elim hwC fun h =>
    h.elim hwFs₀ hwFs₂
  let Y : Set (GluedSurface L H) := X ∪ F
  have hYc : IsClosed Y := hX.union hFc
  have hYi : interior Y = ∅ := interior_union_eq_empty hX hXi hFi
  -- the marks
  obtain ⟨Qa, hQa, hQaY, hm₁⟩ := hm₁ Y hYc hYi
  obtain ⟨Qb, hQb, hQbY, hm₂⟩ := hm₂ Y hYc hYi
  obtain ⟨Qc, hQc, hQcY, -, hs₀⟩ := hs₀ Y hYc hYi
  obtain ⟨Qd, hQd, hQdY, -, hs₂⟩ := hs₂ Y hYc hYi
  obtain ⟨M₀, hM₀, hM₀Y, -, hmeet₀⟩ := exists_diagramMarks h₁.source hYi
  obtain ⟨M₁, hM₁, hM₁Y, -, hmeet₁⟩ := exists_diagramMarks h₁.target hYi
  choose T₁ hT₁f hT₁Y hT₁off hT₁meet using fun i => exists_finite_marks (h₁.piece i) hYi
  choose T₂ hT₂f hT₂Y hT₂off hT₂meet using fun i => exists_finite_marks (h₂.piece i) hYi
  let Q : Set (GluedSurface L H) :=
    Q₀ ∪ (Qa ∪ (Qb ∪ (Qc ∪ (Qd ∪ (M₀ ∪ (M₁ ∪ ((⋃ i, T₁ i) ∪ ⋃ i, T₂ i)))))))
  have hQY : Disjoint Q Y := disjoint_left.2 fun z hz hzY => by
    obtain h | h | h | h | h | h | h | h | h := hz
    · exact disjoint_left.1 hQF₀ h
        (hzY.elim (fun hz => .inl (.inl hz)) fun hz => hz.elim .inr fun hz => .inl (.inr hz))
    · exact disjoint_left.1 hQaY h (.inl hzY)
    · exact disjoint_left.1 hQbY h (.inl hzY)
    · exact disjoint_left.1 hQcY h (.inl hzY)
    · exact disjoint_left.1 hQdY h (.inl hzY)
    · exact disjoint_left.1 hM₀Y h hzY
    · exact disjoint_left.1 hM₁Y h hzY
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hT₁Y i) hi hzY
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hT₂Y i) hi hzY
  refine ⟨Q, F, hQ₀.union (hQa.union (hQb.union (hQc.union (hQd.union (hM₀.union (hM₁.union
      ((finite_iUnion hT₁f).union (finite_iUnion hT₂f)))))))), hFc, hFi, hwF, hQY,
    fun z hz => ?_, fun M D hQM hMF hD => ?_⟩
  · have hzC : z ∉ C := fun h => disjoint_left.1 hQY hz (.inr (.inr (.inl h)))
    rintro (h | h)
    · exact hzC (.inl (.inr h))
    · exact hzC (.inr h)
  have hQM₀ : Q₀ ⊆ M := fun z hz => hQM (.inl hz)
  have hQaM : Qa ⊆ M := fun z hz => hQM (.inr (.inl hz))
  have hQbM : Qb ⊆ M := fun z hz => hQM (.inr (.inr (.inl hz)))
  have hQcM : Qc ⊆ M := fun z hz => hQM (.inr (.inr (.inr (.inl hz))))
  have hQdM : Qd ⊆ M := fun z hz => hQM (.inr (.inr (.inr (.inr (.inl hz)))))
  have hM₀M : M₀ ⊆ M := fun z hz => hQM (.inr (.inr (.inr (.inr (.inr (.inl hz))))))
  have hM₁M : M₁ ⊆ M := fun z hz => hQM (.inr (.inr (.inr (.inr (.inr (.inr (.inl hz)))))))
  have hT₁M : (⋃ i, T₁ i) ⊆ M := fun z hz =>
    hQM (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hz))))))))
  have hT₂M : (⋃ i, T₂ i) ⊆ M := fun z hz =>
    hQM (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hz))))))))
  -- data
  have hMC : Disjoint M C := hMF.mono_right (subset_union_left.trans subset_union_right)
  have hMf : M.Finite := hD 0 ▸ (D 0).isData.1
  have hwM : gluedBasepoint L H ∈ M := hD 0 ▸ (D 0).w_mem (0 : Fin 1)
  have e₂ : ∀ i, (cappedBased L H i).lower = cappedSelect (gluedBased L H).lower i :=
    fun i => (cappedSelect_lower i).symm
  choose D₂ hD₂m hD₂V hD₂g using fun i => exists_data_congr (D := cappedBased L H i) (e₂ i)
    (hd := isDiagramFamily_lower _) (hd' := h₂.capped_fst i) (hx := (cappedBased L H i).crosses)
    (hx' := (h₂.capped_crosses i).2.1) (D i)
  obtain ⟨Δ₁, Δ₂, D₀, Dm, Dm', hD₀, hDm, hDm', hΔ₁, hΔ₁', hΔ₂, hΔ₂'⟩ := exists_slideData h₁ h₂ D₂
    (fun i => (hD₂m i).trans (hD i))
    (hMC.mono_right (by
      rintro z (((h | h) | h) | h)
      exacts [.inl (.inl (.inr h)), .inl (.inl (.inl h)), .inl (.inr h), .inr h]))
    (fun i p hp => (hT₁meet i p hp).imp fun z hz => ⟨hT₁M (mem_iUnion.2 ⟨i, hz.1⟩), hz.2⟩)
    (fun i p hp => (hT₂meet i p hp).imp fun z hz => ⟨hT₂M (mem_iUnion.2 ⟨i, hz.1⟩), hz.2⟩)
  -- data of the capped pieces of the slid piece
  have e₀ : ∀ i, cappedSelect (slidLower A hx) i = (cappedBased L (Glue.alphaDiagram A hx) i).lower :=
    fun i => cappedSelect_lower (H := Glue.alphaDiagram A hx) i
  have hs : ∀ i, IsDiagramFamily (cappedBased L H i)
      (cappedBased L (Glue.alphaDiagram A hx) i).lower := fun i => e₀ i ▸ h₁.capped_snd i
  have hsx : ∀ i, CurveFamily.Crosses (cappedBased L (Glue.alphaDiagram A hx) i).lower
      (cappedBased L H i).upper := fun i => (cappedBased L (Glue.alphaDiagram A hx) i).crosses
  choose D₀' hD₀m hD₀V hD₀g using fun i => exists_data_congr (D := cappedBased L H i) (e₀ i)
    (hd := h₁.capped_snd i) (hd' := hs i) (hx := (h₁.capped_crosses i).2.2.1) (hx' := hsx i) (D₀ i)
  have hMs : Disjoint M (circleSet m ∪ circleSet (slidLower A hx) ∪
      circleSet (gluedBased L H).upper) :=
    hMC.mono_right (union_subset_union_left _ subset_union_left)
  have hMl : Disjoint M (circleSet (gluedBased L H).lower ∪ circleSet m ∪
      circleSet (gluedBased L H).upper) :=
    hMC.mono_right (union_subset_union_left _ (union_subset subset_union_right
      (subset_union_left.trans subset_union_left)))
  obtain ⟨Ta, hTa, hm₁⟩ := hm₁ M D₀ Dm Δ₁ hMf hQaM hMs (fun i => (hD₀ i).1) (fun i => (hDm i).1)
    hΔ₁ hΔ₁'.1 hΔ₁'.2.1 hΔ₁'.2.2
  obtain ⟨Tb, hTb, hm₂⟩ := hm₂ M Dm' D₂ Δ₂ hMf hQbM hMl (fun i => (hDm' i).1)
    (fun i => (hD₂m i).trans (hD i)) hΔ₂ hΔ₂'.1 hΔ₂'.2.1 hΔ₂'.2.2
  -- counts near the complex structure
  obtain ⟨Oa, hOa, Na, hNa, hua⟩ := hu₁ Δ₁ Ta hTa
  obtain ⟨Ob, hOb, Nb, hNb, hub⟩ := hu₂ Δ₂ Tb hTb
  obtain ⟨Np, hNp, hup⟩ := hu₀ D₀'
  obtain ⟨Na', hNa', hm₁⟩ := hm₁ Oa hOa
  obtain ⟨Nb', hNb', hm₂⟩ := hm₂ Ob hOb
  have hMFs : Disjoint M (Fs₀ ∪ Fs₂) := hMF.mono_right (subset_union_right.trans subset_union_right)
  obtain ⟨Ns₀, hNs₀, hs₀⟩ := hs₀ M D₀' hQcM (hMFs.mono_right subset_union_left)
    fun i => (hD₀m i).trans (hD₀ i).1
  obtain ⟨Ns₂, hNs₂, hs₂⟩ := hs₂ M D hQdM (hMFs.mono_right subset_union_right) hD
  refine ⟨M, D₀', hQM₀, hMF.mono_right subset_union_left, fun i => (hD₀m i).trans (hD₀ i).1,
    fun N₀ hN₀ => ⟨Nb' ∩ Nb ∩ Ns₂, inter_mem (inter_mem hNb' hNb) hNs₂,
      fun J₁ hJ₁ hgood₂ => ?_⟩⟩
  obtain ⟨⟨hJ₁b, hJ₁u⟩, hJ₁s⟩ := hJ₁
  obtain ⟨J₁₁, hJ₁₁, hgood₁⟩ := hgood Dm (fun i => (hDm i).2) _
    (inter_mem (inter_mem (inter_mem hNa' hNb') hNa) hNb)
  obtain ⟨⟨⟨hJ₁₁a, hJ₁₁b⟩, hJ₁₁u⟩, hJ₁₁u'⟩ := hJ₁₁
  obtain ⟨J₁₀, hJ₁₀, hgood₀⟩ := exists_isGoodRight hadm₀.2 D₀'
    (fun i => (hD₀V i).trans ((hD₀ i).2.1.trans (hD₀V 0).symm))
    (fun i => (hD₀g i).trans ((hD₀ i).2.2.trans (hD₀g 0).symm))
    (inter_mem (inter_mem (inter_mem (inter_mem hN₀ hNa') hNa) hNp) hNs₀)
  obtain ⟨⟨⟨⟨hJ₁₀n, hJ₁₀a⟩, hJ₁₀u⟩, hJ₁₀p⟩, hJ₁₀s⟩ := hJ₁₀
  refine ⟨J₁₀, ⟨mem_univ _, hJ₁₀n⟩, hgood₀, fun V₀ hV₀ hswV₀ => ?_⟩
  -- the right paths at the three families
  have hp₀ : ∀ i, (D₀ i).IsPath J₁₀ := fun i => isPath_of_eq (D := cappedBased L H i)
    (hd := hs i) (hx := hsx i) (D₀' i) (D₀ i) (hD₀V i).symm (hD₀g i).symm (hgood₀.2 i).1
  have hp₂ : ∀ i, (D₂ i).IsPath J₁ := fun i => isPath_of_eq (D := cappedBased L H i)
    (hd := isDiagramFamily_lower _) (hx := (cappedBased L H i).crosses) (D i) (D₂ i) (hD₂V i)
    (hD₂g i) (hgood₂.2 i).1
  have hp₁ : ∀ i, (Dm' i).IsPath J₁₁ := fun i => isPath_of_eq (D := cappedBased L H i)
    (Dm i) (Dm' i) ((hDm' i).2.1.trans (hDm i).2.1.symm) ((hDm' i).2.2.trans (hDm i).2.2.symm)
    (hgood₁.2 i).1
  have hg₀ : IsGoodPiece h₁.capped_snd (fun i => (h₁.capped_crosses i).2.2.1) D₀ J₁₀ :=
    ⟨hgood₀.1, fun i => ⟨hp₀ i, (isFreeRegular_congr (D := cappedBased L H i) (e₀ i)
      (hd := h₁.capped_snd i) (hd' := hs i) (hx := (h₁.capped_crosses i).2.2.1)
      (hx' := hsx i)).2 (hgood₀.2 i).2⟩⟩
  have hg₁ : IsGoodPiece h₂.capped_snd (fun i => (h₂.capped_crosses i).2.2.1) Dm' J₁₁ :=
    ⟨hgood₁.1, fun i => ⟨hp₁ i, (hgood₁.2 i).2⟩⟩
  have hg₂ : IsGoodPiece h₂.capped_fst (fun i => (h₂.capped_crosses i).2.1) D₂ J₁ :=
    ⟨hgood₂.1, fun i => ⟨hp₂ i, (isFreeRegular_congr (D := cappedBased L H i) (e₂ i)
      (hd := isDiagramFamily_lower _) (hd' := h₂.capped_fst i) (hx := (cappedBased L H i).crosses)
      (hx' := (h₂.capped_crosses i).2.1)).1 (hgood₂.2 i).2⟩⟩
  obtain ⟨KRa, hKRa, hfa, Va, hVa, hswa, hm₁⟩ := hm₁ J₁₀ J₁₁ hJ₁₀a hJ₁₁a hg₀ hgood₁
  obtain ⟨KRb, hKRb, hfb, Vb, hVb, hswb, hm₂⟩ := hm₂ J₁₁ J₁ hJ₁₁b hJ₁b hg₁ hg₂
  obtain ⟨Vc, hVc, hswc, hs₀⟩ := hs₀ J₁₀ hJ₁₀s hgood₀
  obtain ⟨Vd, hVd, hswd, hs₂⟩ := hs₂ J₁ hJ₁s hgood₂
  refine ⟨V₀ ∩ Va ∩ Vb ∩ Vc ∩ Vd, (((hV₀.inter hVa).inter hVb).inter hVc).inter hVd,
    subset_inter (subset_inter (subset_inter (subset_inter hswV₀ hswa) hswb) hswc) hswd,
    fun U P E₂ hU hUM hUV hEM hEP hsplit => ?_⟩
  -- one cut-off
  obtain ⟨-, -, hV'o, hV'd, hV'M, -, hg'⟩ := (D 0).isData
  obtain ⟨χ, V₁, hχ, hχI, hχ1, hV₁, hV₁d, hV₁C, hV₁M, hχ0, hP', hnhds⟩ :=
    exists_cutoff (isDiagramFamily_lower (gluedBased L H)) (gluedBased L H).crosses hV'd hg'
      (hgood₂.2 0).1 hgood₂.1 hU hUM E₂ hEM hEP hsplit
  obtain ⟨-, -, hV₀o, hV₀d, hV₀M, -, hg₀'⟩ := (D₀ 0).isData
  obtain ⟨-, -, hV₁o, hV₁d', hV₁M', -, hg₁'⟩ := (Dm 0).isData
  have hpts : ∀ {V : Set (SymmetricProductSpace (gluedBased L H).Surface H.genus)},
      SymmetricProductSpace.mk '' {p : Fin H.genus → (gluedBased L H).Surface | ∃ k, p k ∈ M} ⊆ V →
      ∀ y, (∃ p ∈ points y, p ∈ M) → y ∈ V := fun h y ⟨p, hp, hpM⟩ => by
    obtain ⟨t, rfl⟩ := SymmetricProductSpace.mk_surjective y
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hp
    exact h ⟨t, ⟨k, hpM⟩, rfl⟩
  have hoffM : ∀ {c : Fin (L.genus + H.genus) → Circle → GluedSurface L H},
      circleSet c ⊆ C → M ⊆ offCurves (range ∘ c) (range ∘ (gluedBased L H).upper) :=
    fun hc z hz => fun h => disjoint_left.1 hMC hz (h.elim (fun h => hc h) .inr)
  obtain ⟨E₀, hE₀M, hE₀P, hsplit₀⟩ := exists_familyData h₁.snd h₁.crosses_snd hV₀d hg₀'
    (hp₀ 0) hg₀.1 hMf hwM
    (hoffM fun z hz => .inl (.inl (.inr hz)))
    (fun p hp => (hmeet₀ p hp).imp fun z hz => ⟨hM₀M hz.1, hz.2⟩) hV₀o
    (hpts ((hD₀ 0).1 ▸ hV₀M)) hχ hχI hV₁ hV₁d hV₁C hV₁M hχ0 hχ1
  refine ⟨U, _, E₀, hU, hUM, fun x hx => (hUV hx).1.1.1.1, hE₀M, hE₀P, hsplit₀,
    fun O₀ hO₀ hPO₀ => ?_⟩
  obtain ⟨E₁, hE₁M, hE₁P, -⟩ := exists_familyData h₁.fst h₁.crosses_fst hV₁d' hg₁'
    (hgood₁.2 0).1 hgood₁.1 hMf hwM
    (hoffM fun z hz => .inl (.inl (.inl hz)))
    (fun p hp => (hmeet₁ p hp).imp fun z hz => ⟨hM₁M hz.1, hz.2⟩) hV₁o
    (hpts ((hDm 0).1 ▸ hV₁M')) hχ hχI hV₁ hV₁d hV₁C hV₁M hχ0 hχ1
  obtain ⟨OPa, hOPa, hPa, OPm, hOPm, hPm, hma⟩ :=
    hm₁ χ V₁ hχ hχI hV₁ hV₁d hV₁C hV₁M hχ0 (fun x hx => hχ1 x fun h => hx (hUV h).1.1.1.2)
      E₀ E₁ hE₀M hE₁M hE₀P hE₁P
  obtain ⟨OPm', hOPm', hPm', OPb, hOPb, hPb, hmb⟩ :=
    hm₂ χ V₁ hχ hχI hV₁ hV₁d hV₁C hV₁M hχ0 (fun x hx => hχ1 x fun h => hx (hUV h).1.1.2)
      E₁ E₂ hE₁M hEM hE₁P hP'
  obtain ⟨Osa, hOsa, hPsa, hsa⟩ := hs₀ U _ E₀ hU hUM (fun x hx => (hUV hx).1.2) hE₀M hE₀P
    hsplit₀
  obtain ⟨Osb, hOsb, hPsb, hsb⟩ := hs₂ U P E₂ hU hUM (fun x hx => (hUV hx).2) hEM hEP hsplit
  have hPb' : P ∈ OPb := mem_of_mem_nhds (hnhds ▸ hOPb.mem_nhds hPb)
  obtain ⟨J₀, hJ₀, hJ₀p, hJ₀r⟩ := FarFloer.Based.Isotopy.exists_mem_of_holdsForGenericPath E₀
    (holdsForGenericPath_isRegularBothWays E₀) hE₀P
    (((hO₀.inter hOPa).inter hOsa).mem_nhds ⟨⟨hPO₀, hPa⟩, hPsa⟩)
  obtain ⟨Jm, hJm, hJmp, hJmr⟩ := FarFloer.Based.Isotopy.exists_mem_of_holdsForGenericPath E₁
    (holdsForGenericPath_isRegularBothWays E₁) hE₁P
    ((hOPm.inter hOPm').mem_nhds ⟨hPm, hPm'⟩)
  refine ⟨OPb ∩ Osb, hOPb.inter hOsb, ⟨hPb', hPsb⟩, fun J hJ hJp hJr =>
    ⟨J₀, hJ₀.1.1, hJ₀p, hJ₀r, ?_⟩⟩
  have := h₁.target.finite_generator
  let _ := Fintype.ofFinite h₁.target.Generator
  let _ : Fintype h₁.source.Generator := instS
  let _ : Fintype h₂.target.Generator := instT
  obtain ⟨F₁, G, hG, hGf, hF₁, hF₁out, hF₁b⟩ := hma J₀ hJ₀.1.2 Jm hJm.1 hJ₀p hJmp hJ₀r hJmr
  obtain ⟨F₂, G', hG', hG'f, hF₂, hF₂out, hF₂b⟩ := hmb Jm hJm.2 J hJ.1 hJmp hJp hJmr hJr
  obtain ⟨dR₀, hR₀, hq₀, hdR₀⟩ := hsa J₀ hJ₀.2 hJ₀p hJ₀r
  obtain ⟨dR₂, hR₂, hq₂, -⟩ := hsb J hJ.2 hJp hJr
  -- the right paths serve the triples
  have hmono₁ : ∀ i {J'}, IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (D₀ 0).nearDiagonal (D₀ 0).metric J' ∨ IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (Dm 0).nearDiagonal (Dm 0).metric J' →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk (Δ₁ i).nearDiagonal (Δ₁ i).metric J' :=
    fun i J' h => by
      obtain ⟨Jd, hJd⟩ := (Δ₁ 0).exists_isNearlySymmetric
      rw [(hΔ₁ i).2.1, (hΔ₁ i).2.2]
      refine h.elim (fun h => ?_) fun h => ?_
      · rw [hΔ₁'.1]
        exact FarFloer.Sutured.isNearlySymmetricPathFor_mono (hJd 0 1).1.2.2.2.1
          (hΔ₁'.2.2.trans inter_subset_left) h
      · rw [hΔ₁'.2.1]
        exact FarFloer.Sutured.isNearlySymmetricPathFor_mono (hJd 0 1).1.2.2.2.1
          (hΔ₁'.2.2.trans inter_subset_right) h
  have hmono₂ : ∀ i {J'}, IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (Dm' 0).nearDiagonal (Dm' 0).metric J' ∨ IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (D₂ 0).nearDiagonal (D₂ 0).metric J' →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk (Δ₂ i).nearDiagonal (Δ₂ i).metric J' :=
    fun i J' h => by
      obtain ⟨Jd, hJd⟩ := (Δ₂ 0).exists_isNearlySymmetric
      rw [(hΔ₂ i).2.1, (hΔ₂ i).2.2]
      refine h.elim (fun h => ?_) fun h => ?_
      · rw [hΔ₂'.1]
        exact FarFloer.Sutured.isNearlySymmetricPathFor_mono (hJd 0 1).1.2.2.2.1
          (hΔ₂'.2.2.trans inter_subset_left) h
      · rw [hΔ₂'.2.1]
        exact FarFloer.Sutured.isNearlySymmetricPathFor_mono (hJd 0 1).1.2.2.2.1
          (hΔ₂'.2.2.trans inter_subset_right) h
  obtain ⟨hone, hr⟩ := hua J₁₀ hJ₁₀u J₁₁ hJ₁₁u
    (fun i => ⟨hmono₁ i (.inl (hp₀ 0)), hmono₁ i (.inr (hgood₁.2 0).1)⟩) KRa hKRa
    (fun i => by rw [(hΔ₁ i).1]; exact hfa i) G hG hGf
  obtain ⟨hone', hr'⟩ := hub J₁₁ hJ₁₁u' J₁ hJ₁u
    (fun i => ⟨hmono₂ i (.inl (hp₁ 0)), hmono₂ i (.inr (hp₂ 0))⟩) KRb hKRb
    (fun i => by rw [(hΔ₂ i).1]; exact hfb i) G' hG' hG'f
  obtain ⟨hdead₁, hdead⟩ := hup J₁₀ hJ₁₀p (fun i => (hgood₀.2 i).1) dR₀ hR₀
    fun i y y' z z' hy hy' hz hz' => hdR₀ i y y' z z' (hy ▸ (hr₀ y).1) (hy' ▸ (hr₀ y').1)
      (fun t ht => (hr₀ y).2 t (ht.trans hz)) fun t ht => (hr₀ y').2 t (ht.trans hz')
  exact hasStepMap_of_matched_death
    (hatMatrix_mul_self E₀ hadm₀.1 hJ₀p hJ₀r) (hatMatrix_mul_self E₂ hadm₂ hJp hJr) he₁ hR₂ hq₂
    hF₁ hF₂ hG hG' hF₁out hF₁b hF₂out hF₂b σ (Equiv.refl _) hone hone'
    (fun dR hR hq => by
      obtain rfl := eq_of_isSplitQuotient hR hR₀ hq hq₀ fun y => y.2
      exact hdead₁)
    hr hr'
    (fun dR hR hq => by
      obtain rfl := eq_of_isSplitQuotient hR hR₀ hq hq₀ fun y => y.2
      exact hdead)
    acyclic

end FloerTheory.BorderedUniqueness.Lower

end
