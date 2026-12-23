/-
Lemmas only: the map of one half of a slide of lower circles.
-/
import Canon.Lemmas.FloerApplications.Based.HS.SmallTranslateIso
import Canon.Lemmas.FloerApplications.Based.Isotopy.BandDomains
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.MarkedData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Proofs.LowerBlock
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.ChainMaps
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.LowerEntries
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.MapData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.PieceFamilies
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.SlideBlock
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.SwitchDiscs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.SwitchTriangles
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.TripleData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.Setting
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.WaveMiddle

/-!
# The map of a half slide

At places that hold band cores with test points outside them, the block of each numbered source
leaves, near split families, the triangles of its capped piece into the numbered targets and none
into the others.  Near regular paths the triangles through `θ` are a chain map, as the pair at the
first vertex has no differential.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_lowerMap`: the map.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open Manifold3 (circleSet)
open FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_upper)
open FloerTheory.BorderedUniqueness.Cap
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {b b' : Fin (L.genus + H.genus) → Circle → GluedSurface L H} {h : IsLowerTriple b b'}
  {θ : Fin (L.genus + H.genus) → GluedSurface L H} {A : Type} {eL : A → L.Generator}
  {Y Y' : Type} {t : Y → ZMod 2} {t' : Y' → ZMod 2}
  {r : Y → Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus}
  {r' : Y' → Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus}
  {e : {p : A × Y // chosenIdem L eL p.1 = t p.2} → h.source.Generator}
  {e' : {p : A × Y' // chosenIdem L eL p.1 = t' p.2} → h.target.Generator}
  {U₀ V₀ Kl Kr : Fin 2 → Set (GluedSurface L H)}

/-- A tuple of a torus has its points on the circles. -/
private theorem mem_of_mem_torus {d : ℕ} {c : Fin d → Circle → GluedSurface L H}
    {K : Set (GluedSurface L H)} (hc : circleSet c ⊆ K)
    {z : SymmetricProductSpace (GluedSurface L H) d} (hz : z ∈ torus (range ∘ c)) :
    ∀ p ∈ points z, p ∈ K := by
  obtain ⟨f, hf, rfl⟩ := hz
  intro p hp
  obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hp
  exact hc (mem_iUnion.2 ⟨k, hf k⟩)

/-- **Places with test points.**  The places shrink off finitely many points that meet every
region outside the closed sets, of the glued triple and of the capped pieces. -/
private theorem exists_placesMarks {U₀ V₀ : Fin 2 → Set (GluedSurface L H)}
    (hP : IsLowerPlaces h U₀ V₀ Kl Kr) {X : Set (GluedSurface L H)} (hX : IsClosed X)
    (hXi : interior X = ∅) :
    ∃ (U V Q₀ Q' : Fin 2 → Set (GluedSurface L H)),
      IsLowerPlaces h U V Kl Kr ∧
      (∀ i, U i = U₀ i \ insert (gluedBasepoint L H) (Q₀ i)) ∧
      (∀ i, (Q₀ i).Finite ∧ Disjoint (Q₀ i) (U i ∪ V i) ∧
        Disjoint (Q₀ i) (X ∪ (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper)) ∧
        ∀ q ∉ Kl i ∪ Kr i, q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
          ∃ z ∈ Q₀ i, z ∈ connectedComponentIn
            (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper)ᶜ q) ∧
      ∀ i, (Q' i).Finite ∧ Disjoint (Q' i) (V i) ∧
        Disjoint (Q' i) (X ∪ (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper)) ∧
        ∀ q ∉ Kr i, q ∉ circleSet (cappedSelect b i) ∪ circleSet (cappedSelect b' i) ∪
            circleSet (cappedBased L H i).upper →
          ∃ z ∈ Q' i, z ∈ connectedComponentIn (circleSet (cappedSelect b i) ∪
            circleSet (cappedSelect b' i) ∪ circleSet (cappedBased L H i).upper)ᶜ q := by
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  obtain ⟨hui, huc, hb'i, hb'c⟩ := interior_circleSet_eq_empty h.source
  obtain ⟨-, -, hbi, hbc⟩ := interior_circleSet_eq_empty h.target
  have hCi : interior (X ∪ (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper)) = ∅ :=
    interior_union_eq_empty hX hXi (interior_union_eq_empty (hbc.union hb'c)
      (interior_union_eq_empty hbc hbi hb'i) hui)
  have hd := interior_eq_empty_iff_dense_compl.1 hCi
  have hcf : ∀ {c : Fin (L.genus + H.genus) → Circle → GluedSurface L H},
      IsDiagramFamily (gluedBased L H) c → CurveFamily.IsCurveFamily (S := GluedSurface L H) c :=
    fun hc => Diag.isCurveFamily_of_isSmoothEmbedding hc.isSmoothEmbedding hc.disjoint
  have hcp : ∀ {i} {c : Fin H.genus → Circle → GluedSurface L H},
      IsDiagramFamily (cappedBased L H i) c → CurveFamily.IsCurveFamily (S := GluedSurface L H) c :=
    fun hc => Diag.isCurveFamily_of_isSmoothEmbedding hc.isSmoothEmbedding hc.disjoint
  choose Q₀ hQ₀f hQ₀d hQ₀m using fun i => exists_finite_meets_of_crosses (hcf h.fst) (hcf h.snd)
    h.crosses huc ((hP.isClosed_left i).union (hP.isClosed_right i)) (hP.upper_subset i) hd
  choose Q' hQ'f hQ'd hQ'm using fun i => exists_finite_meets_of_crosses (hcp (h.capped_fst i))
    (hcp (h.capped_snd i)) (h.capped_crosses i).1 (E := circleSet (cappedBased L H i).upper)
    (isClosed_iUnion_of_finite fun j =>
      (isCompact_range ((cappedBased L H i).isCurveFamily_upper.continuous j)).isClosed)
    (hP.isClosed_right i)
    ((iUnion_subset fun k => (isSplitPiece_cappedBased L H i).upper_subset k).trans
      (interior_mono (hP.rightCore_subset i))) hd
  refine ⟨fun i => U₀ i \ insert (gluedBasepoint L H) (Q₀ i),
    fun i => V₀ i \ insert (gluedBasepoint L H) (Q₀ i ∪ Q' i), Q₀, Q', ⟨?_, ?_, ?_, ?_,
      hP.isClosed_left, hP.isClosed_right, ?_, ?_, hP.leftCore_subset, hP.rightCore_subset,
      hP.upper_subset, hP.inter_subset, hP.capped_inter⟩, fun _ => rfl, fun i => ?_, fun i => ?_⟩
  · exact fun i => (hP.isOpen_left i).sdiff ((hQ₀f i).insert _).isClosed
  · exact fun i => (hP.isOpen_right i).sdiff (((hQ₀f i).union (hQ'f i)).insert _).isClosed
  · exact fun i => (hP.disjoint i).mono sdiff_subset sdiff_subset
  · rintro i (⟨-, h⟩ | ⟨-, h⟩) <;> exact h (mem_insert _ _)
  · refine fun i q hq => ⟨hP.left_subset i hq, ?_⟩
    rintro (rfl | hm)
    exacts [hP.basepoint i (.inl (hP.left_subset i hq)),
      disjoint_left.1 (hQ₀d i) hm (.inl (.inl (.inl hq)))]
  · refine fun i q hq => ⟨hP.right_subset i hq, ?_⟩
    rintro (rfl | hm | hm)
    exacts [hP.basepoint i (.inr (hP.right_subset i hq)),
      disjoint_left.1 (hQ₀d i) hm (.inl (.inl (.inr hq))),
      disjoint_left.1 (hQ'd i) hm (.inl (.inl hq))]
  · refine ⟨hQ₀f i, disjoint_left.2 fun z hz hm => ?_,
      (hQ₀d i).mono_right fun z hz => .inl (.inr hz), fun q hq hc => hQ₀m i q hc fun hi =>
        hq (interior_subset hi)⟩
    exact hm.elim (fun hm => hm.2 (mem_insert_of_mem _ hz))
      fun hm => hm.2 (mem_insert_of_mem _ (.inl hz))
  · exact ⟨hQ'f i, disjoint_left.2 fun z hz hm => hm.2 (mem_insert_of_mem _ (.inr hz)),
      (hQ'd i).mono_right fun z hz => .inl (.inr hz), fun q hq hc => hQ'm i q hc fun hi =>
        hq (interior_subset hi)⟩

/-- Near a point outside a closed set the regions of fewer curves meet the points that meet those
of all curves there. -/
private theorem exists_mem_component {C C' K : Set (GluedSurface L H)} (hC : interior C = ∅)
    (hC' : IsClosed C') (hsub : C' ⊆ C) (hK : IsClosed K) {m : ℕ} {w : Fin m → GluedSurface L H}
    (hmeet : ∀ q ∉ K, q ∉ C → ∃ o, w o ∈ connectedComponentIn Cᶜ q) {a : GluedSurface L H}
    (haK : a ∉ K) (hac : a ∉ C') : ∃ o, a ∈ connectedComponentIn C'ᶜ (w o) := by
  have : LocallyConnectedSpace (GluedSurface L H) :=
    ChartedSpace.locallyConnectedSpace ℂ (GluedSurface L H)
  have ho : IsOpen (connectedComponentIn C'ᶜ a ∩ Kᶜ) :=
    (hC'.isOpen_compl.connectedComponentIn).inter hK.isOpen_compl
  obtain ⟨q, hq, hqC⟩ : ∃ q ∈ connectedComponentIn C'ᶜ a ∩ Kᶜ, q ∉ C := by
    by_contra hne
    push Not at hne
    exact (hC ▸ interior_maximal hne ho ⟨mem_connectedComponentIn hac, haK⟩ : a ∈ (∅ : Set _))
  obtain ⟨o, ho⟩ := hmeet q hq.2 hqC
  have h1 : w o ∈ connectedComponentIn C'ᶜ a :=
    connectedComponentIn_eq hq.1 ▸ connectedComponentIn_mono q (compl_subset_compl.2 hsub) ho
  exact ⟨o, connectedComponentIn_eq h1 ▸ mem_connectedComponentIn hac⟩

/-- The selected circles of a piece and those left to it are among the glued ones. -/
private theorem circleSet_select_subset (c : Fin (L.genus + H.genus) → Circle → GluedSurface L H)
    (i : Fin 2) :
    circleSet (cappedSelect c i) ⊆ circleSet c ∧ circleSet (leftSelect c i) ⊆ circleSet c :=
  ⟨iUnion_subset fun _ => subset_iUnion (fun o => range (c o)) _,
    iUnion_subset fun _ => subset_iUnion (fun o => range (c o)) _⟩

/-- So are the upper circles of a piece and the left ones. -/
private theorem circleSet_upper_subset (i : Fin 2) :
    circleSet (cappedBased L H i).upper ⊆ circleSet (gluedBased L H).upper ∧
      circleSet (leftUpper L H) ⊆ circleSet (gluedBased L H).upper :=
  ⟨iUnion_subset fun k => (congrArg range (upper_pieceUpper L H (.inr k)).symm).subset.trans
      (subset_iUnion (fun o => range ((gluedBased L H).upper o)) _),
    iUnion_subset fun k => (congrArg range (upper_pieceUpper L H (.inl k)).symm).subset.trans
      (subset_iUnion (fun o => range ((gluedBased L H).upper o)) _)⟩

/-- **Discs at small switches** for the places and test points of a half. -/
private theorem exists_switchDiscs (hd : IsLowerMapData h θ eL t t' r r' e e' U₀ V₀ Kl Kr)
    {U V : Fin 2 → Set (GluedSurface L H)} (hP : IsLowerPlaces h U V Kl Kr) (i j : Fin 2)
    {m : ℕ} {w : Fin m → GluedSurface L H} (hbase : gluedBasepoint L H ∈ range w)
    (hwout : ∀ o, w o ∉ U i ∪ V i ∧
      w o ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper)
    (hwmeet : ∀ q ∉ Kl i ∪ Kr i,
      q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
      ∃ o, w o ∈ connectedComponentIn
        (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper)ᶜ q)
    {M : Set (GluedSurface L H)} (hM : M.Finite)
    (hMoff : Disjoint M (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper))
    {c : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
    (hcm : c ∈ ({b, b'} : Set (Fin (L.genus + H.genus) → Circle → GluedSurface L H)))
    (hc : IsDiagramFamily (gluedBased L H) c)
    (hcu : CurveFamily.Crosses c (gluedBased L H).upper)
    (hcap : IsDiagramFamily (cappedBased L H j) (cappedSelect c j))
    (hcapu : CurveFamily.Crosses (cappedSelect c j) (cappedBased L H j).upper)
    (hlc : IsDiagramFamily (leftBased L H j) (leftSelect c j))
    (hlu : CurveFamily.Crosses (leftSelect c j) (leftBased L H j).upper)
    (hadm : (withCircles hc (isDiagramFamily_upper (gluedBased L H)) hcu).IsAdmissible)
    (hadmR : (withCircles hcap (isDiagramFamily_upper (cappedBased L H j)) hcapu).IsAdmissible)
    (hadmL : (withCircles hlc (isDiagramFamily_upper (leftBased L H j)) hlu).IsAdmissible)
    (Dc : AnalyticData (withCircles hcap (isDiagramFamily_upper (cappedBased L H j)) hcapu))
    (hDc : Dc.marked = M) :
    ∃ N ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
    ∀ Jc : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface H.genus),
      Jc ∈ N → (∀ s ∈ Icc (0 : ℝ) 1, ∀ z, (∃ a ∈ points z, a ∉ rightCore L H) →
        ∀ v : Fin H.genus → ℂ, Jc s z v = Complex.I • v) → Dc.IsPath Jc →
      IsFreeRegular (withCircles hcap (isDiagramFamily_upper (cappedBased L H j)) hcapu) Jc →
    ∃ Vs, IsOpen Vs ∧ switchSet L H M ⊆ Vs ∧
    ∀ χ : SymmetricProductSpace (gluedBased L H).Surface L.genus → ℝ,
      ContMDiff 𝓘(ℝ, Fin L.genus → ℂ) 𝓘(ℝ, ℝ) ∞ χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
      (∀ x, (∃ p ∈ points x, p ∉ leftCore L H) → χ x = 0) → (∀ x ∉ Vs, χ x = 1) →
      IsSplitDiscs j c (U i) (V i) w (blockPath (S := GluedSurface L H) (isOpen_leftPart L H)
        (isOpen_rightPart L H) (disjoint_leftPart_rightPart L H) χ Jc) := by
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  obtain ⟨hui, huc, hb'i, hb'c⟩ := interior_circleSet_eq_empty h.source
  obtain ⟨-, -, hbi, hbc⟩ := interior_circleSet_eq_empty h.target
  obtain ⟨-, -, -, hcc⟩ := interior_circleSet_eq_empty
    (withCircles hc (isDiagramFamily_upper (gluedBased L H)) hcu)
  obtain ⟨Cl, -, hClc, -, hClbase⟩ := hd.left_base
  have hCi : interior (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper) = ∅ :=
    interior_union_eq_empty (hbc.union hb'c) (interior_union_eq_empty hbc hbi hb'i) hui
  have hcC : circleSet c ∪ circleSet (gluedBased L H).upper ⊆
      circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper := by
    refine union_subset_union_left _ ?_
    rcases hcm with rfl | rfl
    exacts [subset_union_left, subset_union_right]
  obtain ⟨N, hN, hsw⟩ := exists_switch_lowerDiscs j (hP.isOpen_left i) (hP.isOpen_right i)
    (hP.disjoint i) ((hP.leftCore_subset i).trans (hP.left_subset i))
    ((hP.rightCore_subset i).trans (hP.right_subset i)) hc hcu hcap hcapu hlc hlu hadm hadmR
    hadmL hbase (fun o => ⟨(hwout o).1, fun hm => (hwout o).2 (hcC hm)⟩)
    (fun q hq => by
      filter_upwards [((hP.isClosed_left i).union (hP.isClosed_right i)).isOpen_compl.mem_nhds
        fun hm => hq (hm.symm.imp (fun hm => hP.right_subset i hm)
          fun hm => hP.left_subset i hm)] with a ha hac
      exact exists_mem_component hCi (hcc.union huc) hcC
        ((hP.isClosed_left i).union (hP.isClosed_right i)) hwmeet ha hac)
    (fun q hq => by
      filter_upwards [hClbase c hcm j q fun hm => hq (.inl (hClc (interior_subset hm)))]
        with a ha hac
      obtain ⟨o, ho⟩ := hbase
      exact ⟨o, ho ▸ connectedComponentIn_eq (ha hac) ▸ mem_connectedComponentIn hac⟩)
    (add_comm H.genus L.genus)
    (fun g g' φ' hg hg' hfree u hu hne => hd.left_index c hcm j g g' φ' hg hg'
      (fun o n => by
        obtain ⟨o', ho'⟩ := hbase
        rw [← ho']
        exact hfree o' n) u hu hne)
    hM (hMoff.mono_right hcC) Dc hDc
  refine ⟨N, hN, fun Jc h₁ h₂ h₃ h₄ => ?_⟩
  obtain ⟨Vs, hVs, hsVs, hsw⟩ := hsw Jc h₁ h₂ h₃ h₄
  refine ⟨Vs, hVs, hsVs, fun χ hχ hχI hχC hχ1 => ?_⟩
  intro gR gL g g' φ' h₁ h₂ h₃ h₄ h₅ hg hg'
  exact hsw χ hχ hχI hχC hχ1 gR gL ⟨g, hg⟩ ⟨g', hg'⟩ φ' h₁ h₂ h₃ h₄ h₅

/-- The entries at a family `K`: from a source the piece counts over the same left generator and
on the same side, and none otherwise. -/
private abbrev HasEntries (h : IsLowerTriple b b') (θ : Fin (L.genus + H.genus) → GluedSurface L H)
    (r : Y → Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus)
    (r' : Y' → Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus)
    (e : {p : A × Y // chosenIdem L eL p.1 = t p.2} → h.source.Generator)
    (e' : {p : A × Y' // chosenIdem L eL p.1 = t' p.2} → h.target.Generator) [DecidableEq A]
    (p : {p : A × Y // chosenIdem L eL p.1 = t p.2})
    (KR : EndomorphismFamily 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus))
    (K : EndomorphismFamily 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)) : Prop :=
  ∀ q : {p : A × Y' // chosenIdem L eL p.1 = t' p.2},
    ((rigidTriangles (range ∘ h.glued.curve 0) (range ∘ h.glued.curve 1)
        (range ∘ h.glued.curve 2) h.glued.w K (SymmetricProductSpace.mk θ) (e p).1
        (e' q).1).ncard : ZMod 2) =
      if p.1.1 = q.1.1 then
        if (r p.1.2).1 = (r' q.1.2).1 then
          ((rigidTriangles (S := (gluedBased L H).Surface) (range ∘ cappedSelect b (r p.1.2).1)
            (range ∘ cappedSelect b' (r p.1.2).1)
            (range ∘ (cappedBased L H (r p.1.2).1).upper) (cappedBased L H (r p.1.2).1).w KR
            (SymmetricProductSpace.mk (cappedSelect θ (r p.1.2).1)) (r p.1.2).2
            (r' q.1.2).2).ncard : ZMod 2)
        else 0
      else 0

/-- Pairs in the places with one tuple have one left part. -/
private theorem pieceGlue_left_injective {U V : Set (GluedSurface L H)} (hUV : Disjoint U V)
    {R R' : SymmetricProductSpace (GluedSurface L H) H.genus}
    {Lt Lt' : SymmetricProductSpace (GluedSurface L H) L.genus}
    (hR : ∀ a ∈ points R, a ∈ V) (hR' : ∀ a ∈ points R', a ∈ V)
    (hL : ∀ a ∈ points Lt, a ∈ U) (hL' : ∀ a ∈ points Lt', a ∈ U)
    (he : pieceGlue R Lt = pieceGlue R' Lt') : Lt = Lt' := by
  classical
  have hp := ((points_castTuple _ _).symm.trans (congrArg points he)).trans (points_castTuple _ _)
  simp only [points_gluePair] at hp
  have hU : ∀ {M : Multiset (GluedSurface L H)}, (∀ a ∈ M, a ∈ U) →
      M.filter (· ∈ U) = M := fun h => Multiset.filter_eq_self.2 h
  have hV : ∀ {M : Multiset (GluedSurface L H)}, (∀ a ∈ M, a ∈ V) →
      M.filter (· ∈ U) = 0 := fun h => Multiset.filter_eq_nil.2 fun a ha hU =>
    disjoint_left.1 hUV hU (h a ha)
  have := congrArg (Multiset.filter (· ∈ U)) hp
  simp only [Multiset.filter_add, OpenPartialHomeomorph.refl_apply, Multiset.map_id,
    hV hR, hV hR', hU hL, hU hL', zero_add] at this
  exact SymmetricProductSpace.ext this

/-- **The entries from one source.**  Its block and test points leave near split families the
entries of the capped piece. -/
private theorem exists_sourceEntries [DecidableEq A]
    (hd : IsLowerMapData h θ eL t t' r r' e e' U₀ V₀ Kl Kr)
    {U V : Fin 2 → Set (GluedSurface L H)} (hP : IsLowerPlaces h U V Kl Kr)
    {Q₀ Q' : Fin 2 → Set (GluedSurface L H)}
    (hUdef : ∀ i, U i = U₀ i \ insert (gluedBasepoint L H) (Q₀ i))
    {X : Set (GluedSurface L H)} (hX : IsClosed X) (hXi : interior X = ∅)
    (hQ₀ : ∀ i, (Q₀ i).Finite ∧ Disjoint (Q₀ i) (U i ∪ V i) ∧
      Disjoint (Q₀ i) (X ∪ (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper)) ∧
      ∀ q ∉ Kl i ∪ Kr i, q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
        ∃ z ∈ Q₀ i, z ∈ connectedComponentIn
          (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper)ᶜ q)
    (hQ' : ∀ i, (Q' i).Finite ∧ Disjoint (Q' i) (V i) ∧
      Disjoint (Q' i) (X ∪ (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper)) ∧
      ∀ q ∉ Kr i, q ∉ circleSet (cappedSelect b i) ∪ circleSet (cappedSelect b' i) ∪
          circleSet (cappedBased L H i).upper →
        ∃ z ∈ Q' i, z ∈ connectedComponentIn (circleSet (cappedSelect b i) ∪
          circleSet (cappedSelect b' i) ∪ circleSet (cappedBased L H i).upper)ᶜ q)
    {m : Fin 2 → ℕ} (w : ∀ i, Fin (m i) → GluedSurface L H)
    (hw : ∀ i, range (w i) = insert (gluedBasepoint L H) (Q₀ i))
    (p : {p : A × Y // chosenIdem L eL p.1 = t p.2}) :
    ∃ Qp : Set (GluedSurface L H), Qp.Finite ∧
      Disjoint Qp (X ∪ (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper)) ∧
    ∀ M : Set (GluedSurface L H), M.Finite → Qp ⊆ M → Q₀ (r p.1.2).1 ⊆ M →
      Disjoint M (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper) →
    ∃ Ω : Set ℂ, IsCompact Ω ∧ Ω ⊆ closedBall 0 1 ∧
      Disjoint Ω {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ 0 ≤ z.im} ∧
    ∀ Wt : Set ℂ, IsOpen Wt → Ω ⊆ Wt →
    ∃ Vs : Set (SymmetricProductSpace (GluedSurface L H) L.genus), IsOpen Vs ∧
      switchSet L H M ⊆ Vs ∧
    ∀ (Δ : MultiAnalyticData (h.piece (r p.1.2).1))
      (J J' : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface H.genus)) (T : ℝ)
      (KR : EndomorphismFamily 𝓘(ℝ, Fin H.genus → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
      Δ.marked = M → (Δ.pairData 1 2 (by decide)).IsPath J →
      (Δ.pairData 1 2 (by decide)).IsPath J' →
      IsTriangleFamily (S := (cappedBased L H (r p.1.2).1).Surface)
        (range ∘ cappedSelect b (r p.1.2).1) (range ∘ cappedSelect b' (r p.1.2).1)
        (range ∘ (cappedBased L H (r p.1.2).1).upper) M Δ.nearDiagonal Δ.metric
        (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus))
        J J' T KR →
      (∀ z ∈ puncturedTriangle, ∀ y : SymmetricProductSpace (gluedBased L H).Surface H.genus,
        (∃ p ∈ points y, p ∉ rightCore L H) → ∀ u : Fin H.genus → ℂ,
          KR z y u = Complex.I • u) →
      (∀ z ∈ Wt ∩ puncturedTriangle,
        ∀ (y : SymmetricProductSpace (gluedBased L H).Surface H.genus) (u : Fin H.genus → ℂ),
          KR z y u = Complex.I • u) →
      HasRegularTriangles (S := (gluedBased L H).Surface) (range ∘ cappedSelect b (r p.1.2).1)
        (range ∘ cappedSelect b' (r p.1.2).1)
        (range ∘ (cappedBased L H (r p.1.2).1).upper) 4 KR →
    ∀ (χ : SymmetricProductSpace (gluedBased L H).Surface L.genus → ℝ)
      (V₁ : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus)),
      ContMDiff 𝓘(ℝ, Fin L.genus → ℂ) 𝓘(ℝ, ℝ) ∞ χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
      IsOpen V₁ →
      SymmetricProductSpace.mk '' {f : Fin L.genus → (gluedBased L H).Surface | ¬ Injective f} ⊆
        V₁ →
      (∀ x, (∃ a ∈ points x, a ∉ leftCore L H) → x ∈ V₁) →
      (∀ x, (∃ a ∈ points x, a ∈ M) → x ∈ V₁) →
      (∀ x ∈ V₁, χ x = 0) → (∀ x ∉ Vs, χ x = 1) →
    let P : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d) := fun k =>
      blockPath (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
        (disjoint_leftPart_rightPart L H) χ
        (![complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus), J, J'] k)
    let F₀ : EndomorphismFamily 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d) := fun z =>
      blockMap (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
        (disjoint_leftPart_rightPart L H) χ (KR z)
    ∀ Δg : MultiAnalyticData h.glued,
      (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δg.nearDiagonal Δg.metric (P k)) →
      IsTriangleFamily (range ∘ h.glued.curve 0) (range ∘ h.glued.curve 1)
        (range ∘ h.glued.curve 2) Δg.marked Δg.nearDiagonal Δg.metric (P 0) (P 1) (P 2) T F₀ →
      (∀ j, IsSplitDiscs j b' (U (r p.1.2).1) (V (r p.1.2).1) (w (r p.1.2).1) (P 1)) →
      (∀ j, IsSplitDiscs j b (U (r p.1.2).1) (V (r p.1.2).1) (w (r p.1.2).1) (P 2)) →
      IsSplitTriangles h (r p.1.2).1 (U (r p.1.2).1) (V (r p.1.2).1) (w (r p.1.2).1) F₀ →
    ∀ (Jn : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d))
      (F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)),
      (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δg.nearDiagonal Δg.metric
        (Jn n k)) →
      (∀ n, IsTriangleFamily (range ∘ h.glued.curve 0) (range ∘ h.glued.curve 1)
        (range ∘ h.glued.curve 2) Δg.marked Δg.nearDiagonal Δg.metric (Jn n 0) (Jn n 1) (Jn n 2)
          T (F n)) →
      Tendsto F atTop (𝓝 F₀) → (∀ k, Tendsto (fun n => Jn n k) atTop (𝓝 (P k))) →
      ∀ᶠ n in atTop, HasEntries h θ r r' e e' p KR (F n) := by
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  obtain ⟨yL, vL, ⟨σ, S, E, Φ, Ψ, φ, hregion, hdisjS, hSK, hother, hΨx, hΨy, hΨv, htests⟩, hep,
    htgt⟩ := hd.regions p
  set i := (r p.1.2).1 with hi
  set C : Set (GluedSurface L H) :=
    circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper with hCdef
  have hbase : gluedBasepoint L H ∈ range (w i) := (hw i).symm ▸ mem_insert _ _
  have hwC : gluedBasepoint L H ∉ C := fun hm => hm.elim (fun hm => hm.elim
    (fun hm => h.fst.w_notMem (0 : Fin 1) hm) fun hm => h.snd.w_notMem (0 : Fin 1) hm)
    fun hm => (gluedBased L H).w_notMem (0 : Fin 1) (.inr hm)
  have hwout : ∀ o, w i o ∉ U i ∪ V i ∧ w i o ∉ C := fun o => by
    rcases (hw i).subset (mem_range_self o) with he | hm
    · rw [he]
      exact ⟨hP.basepoint i, hwC⟩
    · exact ⟨disjoint_left.1 (hQ₀ i).2.1 hm, fun hc => disjoint_left.1 (hQ₀ i).2.2.1 hm (.inr hc)⟩
  have hwmeet : ∀ q ∉ Kl i ∪ Kr i, q ∉ C → ∃ o, w i o ∈ connectedComponentIn Cᶜ q :=
    fun q hq hc => by
      obtain ⟨z, hz, hzq⟩ := (hQ₀ i).2.2.2 q hq hc
      obtain ⟨o, rfl⟩ := (hw i).superset (mem_insert_of_mem _ hz)
      exact ⟨o, hzq⟩
  have hpieceC : circleSet (cappedSelect b i) ∪ circleSet (cappedSelect b' i) ∪
      circleSet (cappedBased L H i).upper ⊆ C :=
    union_subset_union (union_subset_union (circleSet_select_subset b i).1
      (circleSet_select_subset b' i).1) (circleSet_upper_subset i).1
  have hleftC : circleSet (leftSelect b i) ∪ circleSet (leftSelect b' i) ∪
      circleSet (leftUpper L H) ⊆ C :=
    union_subset_union (union_subset_union (circleSet_select_subset b i).2
      (circleSet_select_subset b' i).2) (circleSet_upper_subset i).2
  obtain ⟨hAf, hBf, hABf, hBCf, hACf, hsm, hbf, h3, hsA, hsB⟩ :=
    blockFamilies_spec (L := L) (H := H) i σ h.fst h.snd h.crosses h.crosses_fst h.crosses_snd
      h.inter
  have hsets : circleSet (Fin.append (cappedSelect b i) (leftSelect b i)) ∪
      circleSet (Fin.append (cappedSelect b' i) (leftSelect b' i)) ∪
        circleSet (upperCircle L H) = C := by
    rw [hsA, hsB]
    exact congrArg _ (circleSet_comp (upperCircle L H) (upperIndex L H)).symm
  obtain ⟨O, hOf, hOU₀, hOS, hOd, htest, hrigid⟩ := htests (X ∪ Q₀ i)
    (interior_union_eq_empty hX hXi (interior_eq_empty_iff_dense_compl.2
      (FloerAnalysis.Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ) (hQ₀ i).1)))
  have hOU : O ⊆ U i := fun z hz => by
    refine (hUdef i).superset ⟨hOU₀ hz, ?_⟩
    rintro (rfl | hm)
    · exact hd.places.basepoint i (.inl (hOU₀ hz))
    · exact disjoint_left.1 hOd hz (.inl (.inr hm))
  obtain ⟨Ψ', Q₁, Ωp, hQ₁f, hQ₁U, hQ₁d, hQ₁S, -, hΩpc, hΩpb, hΩpe, hblock⟩ :=
    Cap.exists_isTriangleBlock_lower i (hP.isOpen_left i) (hP.isOpen_right i) (hP.disjoint i)
      ((hP.leftCore_subset i).trans (hP.left_subset i))
      ((hP.rightCore_subset i).trans (hP.right_subset i)) (hP.basepoint i) σ hAf hBf hABf hBCf
      hACf hsm hbf h3 hregion hdisjS (fun l => (hSK l).trans (hP.left_subset i)) hother
      (hQ₀ i).1 (by
        rw [hsets]
        exact disjoint_union_right.2 ⟨(hQ₀ i).2.1, (hQ₀ i).2.2.1.mono_right subset_union_right⟩)
      (hQ' i).1 (disjoint_union_right.2 ⟨(hQ' i).2.1,
        (hQ' i).2.2.1.mono_right (hpieceC.trans subset_union_right)⟩)
      (fun q hq => by
        rw [hsets]
        filter_upwards [((hP.isClosed_left i).union (hP.isClosed_right i)).isOpen_compl.mem_nhds
          fun hm => hq (hm.symm.imp (fun hm => hP.right_subset i hm)
            fun hm => hP.left_subset i hm)] with a ha hac
        obtain ⟨z, hz, hza⟩ := (hQ₀ i).2.2.2 a ha hac
        exact ⟨z, hz, connectedComponentIn_eq hza ▸ mem_connectedComponentIn hac⟩)
      (fun q hq => by
        filter_upwards [(hP.isClosed_right i).isOpen_compl.mem_nhds
          fun hm => hq (hP.right_subset i hm)] with a ha hac
        obtain ⟨z, hz, hza⟩ := (hQ' i).2.2.2 a ha hac
        exact ⟨z, hz, connectedComponentIn_eq hza ▸ mem_connectedComponentIn hac⟩)
      hXi
  have hQ₁C : Disjoint Q₁ (X ∪ C) := hsets ▸ hQ₁d
  refine ⟨Q₁ ∪ O, hQ₁f.union hOf, disjoint_union_left.2 ⟨hQ₁C,
    hOd.mono_right (union_subset_union_left _ subset_union_left)⟩, fun M hM hQM hQ₀M hMoff => ?_⟩
  obtain ⟨Z, hZf, hZb, hblock⟩ := hblock O hOf hOU hOS
    (hsets.symm ▸ hOd.mono_right subset_union_right) M hM
    (union_subset (union_subset hQ₀M (subset_union_left.trans hQM)) (subset_union_right.trans hQM))
    (hMoff.mono_right hleftC)
  refine ⟨Z ∪ Ωp, hZf.isCompact.union hΩpc,
    union_subset (hZb.trans ball_subset_closedBall) hΩpb,
    disjoint_union_left.2 ⟨disjoint_left.2 fun z hz hm => (mem_ball_zero_iff.1 (hZb hz)).ne hm.1,
      disjoint_left.2 fun z hz hm => (hΩpe z hz hm.1 hm.2.1).not_ge hm.2.2⟩,
    fun Wt hWt hΩW => ?_⟩
  obtain ⟨Nsw, -, hNsw, hblock⟩ := hblock Wt hWt hΩW
  refine ⟨interior Nsw, isOpen_interior, hNsw, ?_⟩
  intro Δ J J' T KR hΔM hJp hJ'p hKR hKRK hKRW hKRreg χ V₁ hχ hχI hV₁o hV₁d hV₁C hV₁M hχ0 hχ1 P F₀
    Δg hPΔ hF₀ hdsnd hdfst htri Jn F hJn hF hFlim hJlim
  obtain ⟨-, -, hVo, hVd, -, -, hg⟩ := (Δ.pairData 1 2 (by decide)).isData
  obtain ⟨kb, wb, kR, wR, hwb, hwR, hblk⟩ := hblock hg hVo hVd
    (fun z hz => (hKR.2.1 z hz).1.2) hKRK hKRW hχ hχI hV₁o hV₁d hχ0 hV₁C hV₁M hχ1
  let PR : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (h.piece i).d → ℂ)
      (SymmetricProductSpace (h.piece i).Surface (h.piece i).d) :=
    ![complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus), J, J']
  have hPk : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (PR k) := fun k => by
    fin_cases k
    exacts [(Δ.pairData 1 2 (by decide)).toNearlySymmetricData.isPath_complexStructurePath,
      hJp, hJ'p]
  have hvert : ∀ l, ∀ z ∈ closedBall (0 : ℂ) 1, Ψ l z ∈ S l := fun l z hz =>
    (hregion l).region.inv_mapsTo hz
  rw [funext hΨx, funext hΨy, funext hΨv] at hblk
  have hyLt : SymmetricProductSpace.mk yL ∈
      torus (range ∘ leftSelect b' i) ∩ torus (range ∘ leftUpper L H) :=
    ⟨⟨yL, fun l => (hblk.thin.triangle l).vertices_mem.2.1.1, rfl⟩,
      torus_comp_perm (range ∘ leftUpper L H) σ ▸
        ⟨yL, fun l => (hblk.thin.triangle l).vertices_mem.2.1.2, rfl⟩⟩
  have hvLt : SymmetricProductSpace.mk vL ∈
      torus (range ∘ leftSelect b i) ∩ torus (range ∘ leftUpper L H) :=
    ⟨⟨vL, fun l => (hblk.thin.triangle l).vertices_mem.2.2.1, rfl⟩,
      torus_comp_perm (range ∘ leftUpper L H) σ ▸
        ⟨vL, fun l => (hblk.thin.triangle l).vertices_mem.2.2.2, rfl⟩⟩
  have hvU : ∀ a ∈ points (SymmetricProductSpace.mk vL), a ∈ U i := fun a ha => by
    obtain ⟨l, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 ha
    exact hP.left_subset i (hSK l (hΨv l ▸ hvert l _ (by simp)))
  have hRV : ∀ {R : SymmetricProductSpace (GluedSurface L H) H.genus},
      R ∈ torus (range ∘ (cappedBased L H i).upper) → ∀ a ∈ points R, a ∈ V i := fun hR a ha =>
    hP.right_subset i (hP.rightCore_subset i (interior_subset (mem_of_mem_torus
      (iUnion_subset fun k => (isSplitPiece_cappedBased L H i).upper_subset k) hR a ha)))
  filter_upwards [eventually_ncard_lowerTriangles_eq hd hP p hi.symm hyLt hvLt hep
    (fun l => hΨx l ▸ hvert l (-1) (by simp)) (fun l => hΨy l ▸ hvert l _ (by simp))
    (fun l => hΨv l ▸ hvert l _ (by simp)) hSK hbase hwout hwmeet
    (union_subset hQ₁U hOU) (fun l => disjoint_union_right.2 ⟨hQ₁S l, hOS l⟩)
    (disjoint_union_left.2 ⟨hQ₁C.mono_right subset_union_right,
      hOd.mono_right subset_union_right⟩)
    (fun v χ' ν h₁ h₂ h₃ h₄ q hq => htest v χ' ν h₁ h₂ h₃ h₄ q ((hUdef i).subset hq).1)
    hrigid (σ := σ) (Ψ := Ψ') (wb := wb)
    (by rw [hwb, hw, insert_union, union_assoc]) (wR := wR) (hwR ▸ mem_insert _ _)
    (fun o => by
      rcases hwR.subset (mem_range_self o) with he | hm
      · rw [he]
        exact ⟨fun hm => hP.basepoint i (.inr hm), fun hm => hwC (hpieceC hm)⟩
      · exact ⟨disjoint_left.1 (hQ' i).2.1 hm,
          fun hm' => disjoint_left.1 (hQ' i).2.2.1 hm (.inr (hpieceC hm'))⟩)
    hblk Δ (PR := PR) hPk (TR := T) (by rw [hΔM]; exact hKR) hKRreg Δg
    (blockPath_complexStructurePath (isOpen_leftPart L H) (isOpen_rightPart L H)
      (disjoint_leftPart_rightPart L H) χ) hPΔ hF₀
    (funext fun z => (castStructure_castStructure _ _).symm)
    hdsnd hdfst htri hJn hF hFlim hJlim] with n hn q
  obtain ⟨gL, hgL, hgLc, hgLe⟩ := hd.target_glue q
  obtain ⟨hyes, hno⟩ := hn q _ (r' q.1.2).2 gL (hd.target_mem q.1.2) hgL hgLc hgLe
  by_cases ha : p.1.1 = q.1.1
  · by_cases hs : (r p.1.2).1 = (r' q.1.2).1
    · have hmem := hd.target_mem q.1.2
      rw [← hs] at hmem
      rw [if_pos ha, if_pos hs, hyes ⟨hs.symm.trans hi.symm,
        pieceGlue_left_injective (hP.disjoint i) (hRV hmem.2) (hRV hmem.2)
          (fun a ha' => hP.left_subset i (hP.leftCore_subset i (interior_subset (hgLc a ha'))))
          hvU (hgLe.symm.trans (htgt q (hs.symm.trans hi.symm) ha.symm))⟩]
      rfl
    · rw [if_pos ha, if_neg hs, hno fun hm => hs (hi.symm.trans hm.1.symm), Nat.cast_zero]
  · rw [if_neg ha, hno, Nat.cast_zero]
    rintro ⟨hs, hgLv⟩
    refine ha ?_
    have hidem : chosenIdem L eL p.1.1 = t' q.1.2 :=
      p.2.trans (hd.idem _ _ (hi.symm.trans hs.symm))
    have heq := hd.injective (a₁ := ⟨(p.1.1, q.1.2), hidem⟩) (a₂ := q) (Subtype.ext
      ((htgt ⟨(p.1.1, q.1.2), hidem⟩ hs rfl).trans (by rw [hgLe, hgLv])))
    exact congrArg (fun a => a.1.1) heq

/-- **The map of a half.**  A half with the data of a map has one. -/
theorem exists_lowerMap [Finite A] [DecidableEq A] [Finite Y]
    (hd : IsLowerMapData h θ eL t t' r r' e e' U₀ V₀ Kl Kr) :
    HasLowerMap h θ eL t t' r r' e e' := by
  classical
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  intro X hX hXi
  obtain ⟨U, V, Q₀, Q', hP, hUdef, hQ₀, hQ'⟩ := exists_placesMarks hd.places hX hXi
  set C : Set (GluedSurface L H) :=
    circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper with hCdef
  obtain ⟨hui, huc, hb'i, hb'c⟩ := interior_circleSet_eq_empty h.source
  obtain ⟨-, -, hbi, hbc⟩ := interior_circleSet_eq_empty h.target
  have hCi : interior C = ∅ := interior_union_eq_empty (hbc.union hb'c)
    (interior_union_eq_empty hbc hbi hb'i) hui
  choose m w _ hw using fun i => ((hQ₀ i).1.insert (gluedBasepoint L H)).fin_param
  have hwC : gluedBasepoint L H ∉ C := fun hm => hm.elim (fun hm => hm.elim
    (fun hm => h.fst.w_notMem (0 : Fin 1) hm) fun hm => h.snd.w_notMem (0 : Fin 1) hm)
    fun hm => (gluedBased L H).w_notMem (0 : Fin 1) (.inr hm)
  have hbase : ∀ i, gluedBasepoint L H ∈ range (w i) := fun i => (hw i).symm ▸ mem_insert _ _
  have hwout : ∀ i o, w i o ∉ U i ∪ V i ∧ w i o ∉ C := fun i o => by
    rcases (hw i).subset (mem_range_self o) with he | hm
    · rw [he]
      exact ⟨hP.basepoint i, hwC⟩
    · exact ⟨disjoint_left.1 (hQ₀ i).2.1 hm, fun hc => disjoint_left.1 (hQ₀ i).2.2.1 hm (.inr hc)⟩
  have hwmeet : ∀ i, ∀ q ∉ Kl i ∪ Kr i, q ∉ C → ∃ o, w i o ∈ connectedComponentIn Cᶜ q :=
    fun i q hq hc => by
      obtain ⟨z, hz, hzq⟩ := (hQ₀ i).2.2.2 q hq hc
      obtain ⟨o, rfl⟩ := (hw i).superset (mem_insert_of_mem _ hz)
      exact ⟨o, hzq⟩
  choose Qp hQpf hQpd hsrc using
    exists_sourceEntries hd hP hUdef hX hXi hQ₀ hQ' w hw
  obtain ⟨Tg, hTgf, hTgY, -, hTgmeet⟩ :=
    exists_finite_marks h.glued (interior_union_eq_empty hX hXi hCi)
  obtain ⟨Ωt, hΩtc, hΩtb, hΩtd, htri⟩ := exists_switch_lowerTriangles hd
  refine ⟨(⋃ i, Q₀ i) ∪ ((⋃ p, Qp p) ∪ Tg), ?_, ?_, ?_⟩
  · exact (finite_iUnion fun i => (hQ₀ i).1).union ((finite_iUnion hQpf).union hTgf)
  · exact disjoint_union_left.2 ⟨disjoint_iUnion_left.2 fun i => (hQ₀ i).2.2.1,
      disjoint_union_left.2 ⟨disjoint_iUnion_left.2 hQpd, hTgY⟩⟩
  intro M D D' Δ hM hQM hMoff hDM hD'M hΔ hΔg hΔg' hΔV
  choose Ωs hΩsc hΩsb hΩse hsrc using fun p => hsrc p M hM
    (fun z hz => hQM (.inr (.inl (mem_iUnion.2 ⟨p, hz⟩))))
    (fun z hz => hQM (.inl (mem_iUnion.2 ⟨_, hz⟩))) hMoff
  obtain ⟨T, hT, hfamily⟩ := exists_lowerFamily h (Ω := Ωt ∪ ⋃ p, Ωs p)
    (hΩtc.union (isCompact_iUnion hΩsc))
    (disjoint_union_left.2 ⟨hΩtd, disjoint_iUnion_left.2 hΩse⟩) D D' Δ hΔ hΔg hΔg' hΔV
  refine ⟨T, hT, fun Of hOf' => ?_⟩
  obtain ⟨N₁, hN₁, hfamily⟩ := hfamily Of hOf'
  choose Ns hNs hdsnd using fun i j => exists_switchDiscs hd hP i j (hbase i) (hwout i) (hwmeet i)
    hM hMoff (c := b') (.inr rfl) h.snd h.crosses_snd (h.capped_snd j) (h.capped_crosses j).2.2.1
    (h.left_snd j) (h.left_crosses j).2.2.1 (hd.admissible.pair (i := 1) (j := 2) (by decide))
    ((hd.admissible_piece j).pair (i := 1) (j := 2) (by decide))
    ((hd.admissible_left j).pair (i := 1) (j := 2) (by decide))
    (D j) (hDM j)
  choose Nt hNt hdfst using fun i j => exists_switchDiscs hd hP i j (hbase i) (hwout i) (hwmeet i)
    hM hMoff (c := b) (.inl rfl) h.fst h.crosses_fst (h.capped_fst j) (h.capped_crosses j).2.1
    (h.left_fst j) (h.left_crosses j).2.1 (hd.admissible.pair (i := 0) (j := 2) (by decide))
    ((hd.admissible_piece j).pair (i := 0) (j := 2) (by decide))
    ((hd.admissible_left j).pair (i := 0) (j := 2) (by decide))
    (D' j) (hD'M j)
  refine ⟨N₁ ∩ ((⋂ i, ⋂ j, Ns i j) ∩ ⋂ i, ⋂ j, Nt i j), inter_mem hN₁ (inter_mem
    (iInter_mem.2 fun i => iInter_mem.2 (hNs i)) (iInter_mem.2 fun i => iInter_mem.2 (hNt i))),
    fun J J' hJ hJ' hgood hgood' => ?_⟩
  obtain ⟨hpath, KR, hKRO, hKR, hKRK, ⟨Wt, hWt, hΩW, hKRW⟩, hKRreg⟩ := hfamily J J' hJ.1 hJ'.1
    (hgood.2 0).1 (hgood'.2 0).1
    (by rintro P (rfl | rfl); exacts [hgood.1, hgood'.1])
  refine ⟨KR, hKRO, hKR, ?_⟩
  choose Vp hVp hsVp hsrc using fun p => hsrc p Wt hWt
    ((subset_iUnion Ωs p).trans (subset_union_right.trans hΩW))
  choose Va hVa hsVa hdsnd using fun i j => hdsnd i j J
    (mem_iInter.1 (mem_iInter.1 hJ.2.1 i) j) hgood.1 (hgood.2 j).1 (hgood.2 j).2
  choose Vb hVb hsVb hdfst using fun i j => hdfst i j J'
    (mem_iInter.1 (mem_iInter.1 hJ'.2.2 i) j) hgood'.1 (hgood'.2 j).1 (hgood'.2 j).2
  choose Vt hVt hsVt htri using fun i => htri hP i (hbase i) (hwout i) (hwmeet i) (D i) (D' i)
    (Δ i) J J' T KR hM hMoff (hgood.2 i).1 (hgood'.2 i).1 (hgood.2 i).2 (hgood'.2 i).2
    (hpath i).1 (hpath i).2 (by rw [(hΔ i).1]; exact hKR i) hKRK
    (fun z hz => hKRW z ⟨hΩW (.inl hz.1), hz.2⟩) (hKRreg i)
  refine ⟨(⋂ p, Vp p) ∩ ((⋂ i, ⋂ j, Va i j) ∩ ((⋂ i, ⋂ j, Vb i j) ∩ ⋂ i, Vt i)),
    (isOpen_iInter_of_finite hVp).inter
      ((isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (hVa i)).inter
        ((isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (hVb i)).inter
          (isOpen_iInter_of_finite hVt))),
    subset_inter (subset_iInter hsVp) (subset_inter (subset_iInter fun i => subset_iInter (hsVa i))
      (subset_inter (subset_iInter fun i => subset_iInter (hsVb i)) (subset_iInter hsVt))), ?_⟩
  intro χ V₁ hχ hχI hV₁o hV₁d hV₁C hV₁M hχ0 hχ1 P P' E E' hEM hE'M hEP hE'P
  have hχC : ∀ x, (∃ p ∈ points x, p ∉ leftCore L H) → χ x = 0 := fun x hx =>
    hχ0 x (hV₁C x hx)
  obtain ⟨-, -, hVo, hVd, hVM, -, hg⟩ := ((Δ 0).pairData 1 2 (by decide)).isData
  rw [show ((Δ 0).pairData 1 2 (by decide)).marked = M from (hΔ 0).1] at hVM
  have hwM : gluedBasepoint L H ∈ M := hDM 0 ▸ (D 0).w_mem (0 : Fin 1)
  obtain ⟨Δg, -, hΔgE, hΔgE', hQP, hF₀⟩ := exists_lowerTripleData h hM hwM hMoff
    (fun q hq => (hTgmeet q hq).imp fun z hz => ⟨hQM (.inr (.inr hz.1)), hz.2⟩)
    hVo hVd hVM hg
    (P := ![complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus), J, J'])
    (fun k => by
      fin_cases k
      exacts [((Δ 0).pairData 1 2 (by decide)).toNearlySymmetricData.isPath_complexStructurePath,
        (hpath 0).1, (hpath 0).2])
    (fun k s hs z hz v => by
      fin_cases k
      exacts [rfl, hgood.1 s hs z hz v, hgood'.1 s hs z hz v])
    (hKR 0) hKRK hχ hχI hV₁o hV₁d hV₁C hV₁M hχ0 E E' hEM hE'M
  let θg : h.glued.Generator 0 1 := ⟨SymmetricProductSpace.mk θ,
    ⟨θ, fun k => (hd.theta_mem k).1, rfl⟩, ⟨θ, fun k => (hd.theta_mem k).2, rfl⟩⟩
  have hfin₁ := (h.glued.pair 1 2 (by decide)).finite_generator
  have hfin₂ := (h.glued.pair 0 2 (by decide)).finite_generator
  let _ : Fintype (h.glued.Generator 1 2) := Fintype.ofFinite _
  let _ : Fintype (h.glued.Generator 0 2) := Fintype.ofFinite _
  obtain ⟨OP, hOP, hPOP, OP', hOP', hPOP', hmap⟩ := exists_open_firstVertexMaps Δg hd.admissible
    hQP hT hF₀ E E' hΔgE hΔgE' hEP hE'P θg (Φ := fun K => ∀ p, HasEntries h θ r r' e e' p KR K)
    (fun ON hON => by
      obtain ⟨K, hK, hKp, hKr, hK0⟩ :=
        (Δg.pairData 0 1 (by decide)).toNearlySymmetricData.exists_generic_near_complexStructure
          ((holdsForGenericPath_isRegularBothWays (Δg.pairData 0 1 (by decide))).and
            (hd.cycle (Δg.pairData 0 1 (by decide))))
          ((congrArg 𝓝 (blockPath_complexStructurePath (S := GluedSurface L H) (dR := H.genus)
            (isOpen_leftPart L H) (isOpen_rightPart L H) (disjoint_leftPart_rightPart L H) χ)).ge
            hON)
      refine ⟨K, hK, hKp, hKr, Finsupp.ext fun g => ?_⟩
      exact congrFun (congrFun hK0 θg) g)
    (fun Jn F hJn hF hFlim hJlim => eventually_all.2 fun p =>
      hsrc p (Δ _) J J' T KR (hΔ _).1 (hpath _).1 (hpath _).2 (hKR _) hKRK hKRW (hKRreg _) χ V₁
        hχ hχI hV₁o hV₁d hV₁C hV₁M hχ0 (fun x hx => hχ1 x fun hm => hx (mem_iInter.1 hm.1 p))
        Δg hQP hF₀
        (fun j => hdsnd _ j χ hχ hχI hχC fun x hx => hχ1 x fun hm =>
          hx (mem_iInter.1 (mem_iInter.1 hm.2.1 _) j))
        (fun j => hdfst _ j χ hχ hχI hχC fun x hx => hχ1 x fun hm =>
          hx (mem_iInter.1 (mem_iInter.1 hm.2.2.1 _) j))
        (htri _ χ hχ hχI hχC fun x hx => hχ1 x fun hm => hx (mem_iInter.1 hm.2.2.2 _))
        Jn F hJn hF hFlim hJlim)
  refine ⟨OP, hOP, hPOP, OP', hOP', hPOP', ?_⟩
  intro J₀ hJ₀ J₂ hJ₂ hJ₀p hJ₂p hr₀ hr₂ iS iT
  obtain ⟨Jk, F, hF, hΦ, hchain⟩ := hmap J₀ hJ₀ J₂ hJ₂ hJ₀p hJ₂p hr₀ hr₂
  let G : Matrix Y Y' (ZMod 2) := fun y y' =>
    if (r y).1 = (r' y').1 then
      ((rigidTriangles (S := (gluedBased L H).Surface) (range ∘ cappedSelect b (r y).1)
        (range ∘ cappedSelect b' (r y).1) (range ∘ (cappedBased L H (r y).1).upper)
        (cappedBased L H (r y).1).w KR (SymmetricProductSpace.mk (cappedSelect θ (r y).1))
        (r y).2 (r' y').2).ncard : ZMod 2)
    else 0
  refine ⟨Matrix.of fun y v => ((rigidTriangles (range ∘ h.glued.curve 0) (range ∘ h.glued.curve 1)
      (range ∘ h.glued.curve 2) h.glued.w F θg.1 y.1 v.1).ncard : ZMod 2), G,
    fun y y' hne => ?_, fun y y' hyy => ?_, ?_, fun x hx q => ?_, fun p q => ?_⟩
  · exact if_neg fun hyy => hne (hd.idem y y' hyy)
  · exact if_pos hyy
  · obtain rfl : iS = @Fintype.ofFinite _ hfin₁ := Subsingleton.elim _ _
    obtain rfl : iT = @Fintype.ofFinite _ hfin₂ := Subsingleton.elim _ _
    exact hchain
  · suffices hempty : rigidTriangles (range ∘ h.glued.curve 0) (range ∘ h.glued.curve 1)
        (range ∘ h.glued.curve 2) h.glued.w F θg.1 x.1 (e' q).1 = ∅ by
      exact (congrArg (fun s => ((Set.ncard s : ℕ) : ZMod 2)) hempty).trans (by simp)
    refine eq_empty_of_forall_notMem fun u ⟨ψ, hψ, _, hu⟩ => hx ?_
    obtain ⟨f, hf, hw0, hnn, -⟩ := HS.exists_nonneg_domain_of_mem_moduli Δg hF hψ hu
    exact (hd.threshold x q f hf (fun a ha => hnn a ⟨⟨trivial, fun hm => ha (.inl hm)⟩,
      fun hm => ha (.inr hm)⟩) (hw0 _ ⟨(0 : Fin 1), rfl⟩)).1
  · exact hΦ p q

end FloerTheory.BorderedUniqueness.Lower

end
