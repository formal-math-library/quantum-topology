/-
Lemmas only: data of the families of a half slide.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.Paths
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Map
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.Setting
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.StepPaths

/-!
# Data of a slide

The selected circles of glued lower families are the lower circles of the capped pieces, and
equal families give the same diagrams.  Data of the capped pieces of the target give data of two
capped triples and of the middle and source pieces, with decreasing open sets, and a right path
with a cut-off gives data of any family of the glued diagram with the scaled product as a path.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.cappedSelect_lower`: the selected circles.
* `FloerTheory.BorderedUniqueness.Lower.exists_slideData`: the data on the pieces.
* `FloerTheory.BorderedUniqueness.Lower.exists_cutoff`: the cut-off of a split path.
* `FloerTheory.BorderedUniqueness.Lower.exists_familyData`: data of a family.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower
  isDiagramFamily_upper)
open FloerTheory.BorderedUniqueness.Cap
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The circles selected from the glued lower circles are those of the capped piece. -/
theorem cappedSelect_lower (i : Fin 2) :
    cappedSelect (L := L) (H := H) (gluedBased L H).lower i = (cappedBased L H i).lower :=
  funext (lower_pieceLower L H i)

section Congr

variable {D : BasedDiagram} {c c' : Fin D.d → Circle → D.Surface} (e : c = c')
  {hd : IsDiagramFamily D c} {hd' : IsDiagramFamily D c'}
  {hx : CurveFamily.Crosses c D.upper} {hx' : CurveFamily.Crosses c' D.upper}

include e

/-- Equal families give the same diagram. -/
theorem withCircles_congr :
    withCircles hd (isDiagramFamily_upper D) hx = withCircles hd' (isDiagramFamily_upper D) hx' := by
  subst e
  rfl

/-- Equal families have the same data. -/
theorem exists_data_congr (A : AnalyticData (withCircles hd (isDiagramFamily_upper D) hx)) :
    ∃ A' : AnalyticData (withCircles hd' (isDiagramFamily_upper D) hx'),
      A'.marked = A.marked ∧ A'.nearDiagonal = A.nearDiagonal ∧ A'.metric = A.metric := by
  subst e
  exact ⟨A, rfl, rfl, rfl⟩

/-- Equal families have the same good paths. -/
theorem isFreeRegular_congr
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} :
    IsFreeRegular (withCircles hd (isDiagramFamily_upper D) hx) J ↔
      IsFreeRegular (withCircles hd' (isDiagramFamily_upper D) hx') J := by
  subst e
  rfl

/-- Equal families have the same hat matrices. -/
theorem hatMatrix_congr
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (z z' : (withCircles hd (isDiagramFamily_upper D) hx).Generator)
    (y y' : (withCircles hd' (isDiagramFamily_upper D) hx').Generator) (hy : y.1 = z.1)
    (hy' : y'.1 = z'.1) :
    hatMatrix (withCircles hd' (isDiagramFamily_upper D) hx') J y y' =
      hatMatrix (withCircles hd (isDiagramFamily_upper D) hx) J z z' := by
  subst e
  obtain rfl : y = z := Subtype.ext hy
  obtain rfl : y' = z' := Subtype.ext hy'
  rfl

end Congr

/-- **Data on the pieces** from data at the target: of both halves, of the middle and of the
source, with decreasing open sets. -/
theorem exists_slideData {b₀ b₁ b₂ : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
    (h₁ : IsLowerTriple b₁ b₀) (h₂ : IsLowerTriple b₂ b₁) {M : Set (GluedSurface L H)}
    (D : (i : Fin 2) → AnalyticData (h₂.pieceTarget i)) (hD : ∀ i, (D i).marked = M)
    (hoff : Disjoint M (circleSet b₀ ∪ circleSet b₁ ∪ circleSet b₂ ∪
      circleSet (gluedBased L H).upper))
    (hmeet₁ : ∀ i, ∀ p ∉ ⋃ j, ⋃ c, range ((h₁.piece i).curve j c),
      ∃ z ∈ M, z ∈ connectedComponentIn (⋃ j, ⋃ c, range ((h₁.piece i).curve j c))ᶜ p)
    (hmeet₂ : ∀ i, ∀ p ∉ ⋃ j, ⋃ c, range ((h₂.piece i).curve j c),
      ∃ z ∈ M, z ∈ connectedComponentIn (⋃ j, ⋃ c, range ((h₂.piece i).curve j c))ᶜ p) :
    ∃ (Δ₁ : (i : Fin 2) → MultiAnalyticData (h₁.piece i))
      (Δ₂ : (i : Fin 2) → MultiAnalyticData (h₂.piece i))
      (D₀ : (i : Fin 2) → AnalyticData (h₁.pieceSource i))
      (Dm : (i : Fin 2) → AnalyticData (h₁.pieceTarget i))
      (Dm' : (i : Fin 2) → AnalyticData (h₂.pieceSource i)),
      (∀ i, (D₀ i).marked = M ∧ (D₀ i).nearDiagonal = (D₀ 0).nearDiagonal ∧
        (D₀ i).metric = (D₀ 0).metric) ∧
      (∀ i, (Dm i).marked = M ∧ (Dm i).nearDiagonal = (Dm 0).nearDiagonal ∧
        (Dm i).metric = (Dm 0).metric) ∧
      (∀ i, (Dm' i).marked = M ∧ (Dm' i).nearDiagonal = (Dm 0).nearDiagonal ∧
        (Dm' i).metric = (Dm 0).metric) ∧
      (∀ i, (Δ₁ i).marked = M ∧ (Δ₁ i).nearDiagonal = (Δ₁ 0).nearDiagonal ∧
        (Δ₁ i).metric = (Δ₁ 0).metric) ∧
      ((Δ₁ 0).metric = (D₀ 0).metric ∧ (Δ₁ 0).metric = (Dm 0).metric ∧
        (Δ₁ 0).nearDiagonal ⊆ (D₀ 0).nearDiagonal ∩ (Dm 0).nearDiagonal) ∧
      (∀ i, (Δ₂ i).marked = M ∧ (Δ₂ i).nearDiagonal = (Δ₂ 0).nearDiagonal ∧
        (Δ₂ i).metric = (Δ₂ 0).metric) ∧
      ((Δ₂ 0).metric = (Dm' 0).metric ∧ (Δ₂ 0).metric = (D 0).metric ∧
        (Δ₂ 0).nearDiagonal ⊆ (Dm' 0).nearDiagonal ∩ (D 0).nearDiagonal) := by
  obtain ⟨hMf, -, hVo, hVd, hVM, -, hg⟩ := (D 0).isData
  obtain ⟨-, -, hV'o, hV'd, hV'M, -, -⟩ := (D 1).isData
  rw [hD 0] at hMf hVM
  rw [hD 1] at hV'M
  have hwM : gluedBasepoint L H ∈ M := hD 0 ▸ (D 0).w_mem (0 : Fin 1)
  -- marks are off the selected circles
  have hsel : ∀ {c : Fin (L.genus + H.genus) → Circle → GluedSurface L H} (i : Fin 2),
      circleSet (cappedSelect c i) ⊆ circleSet c := fun {c} i =>
    iUnion_subset fun k => subset_iUnion (fun q => range (c q)) _
  have hup : ∀ i, circleSet (cappedBased L H i).upper ⊆ circleSet (gluedBased L H).upper :=
    fun i => iUnion_subset fun k => (congrArg range (upper_pieceUpper L H (.inr k))).symm.subset.trans
      (subset_iUnion (fun q => range ((gluedBased L H).upper q)) _)
  have hoff' : ∀ {c c' : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
      (h : IsLowerTriple c c') (i : Fin 2), circleSet c ⊆ circleSet b₀ ∪ circleSet b₁ ∪ circleSet b₂ →
      circleSet c' ⊆ circleSet b₀ ∪ circleSet b₁ ∪ circleSet b₂ →
      Disjoint M (⋃ j, ⋃ k, range ((h.piece i).curve j k)) := fun {c c'} h i hc hc' =>
    disjoint_left.2 fun z hz hzc => by
      obtain ⟨j, k, hk⟩ := mem_iUnion₂.1 hzc
      refine disjoint_left.1 hoff hz ?_
      fin_cases j
      · exact Or.inl (hc (hsel i (mem_iUnion.2 ⟨k, hk⟩)))
      · exact Or.inl (hc' (hsel i (mem_iUnion.2 ⟨k, hk⟩)))
      · exact Or.inr (hup i (mem_iUnion.2 ⟨k, hk⟩))
  let O := (D 0).nearDiagonal ∩ (D 1).nearDiagonal
  -- data of one triple with the metric of `D`
  have hdata : ∀ {c c' : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
      (h : IsLowerTriple c c'), circleSet c ⊆ circleSet b₀ ∪ circleSet b₁ ∪ circleSet b₂ →
      circleSet c' ⊆ circleSet b₀ ∪ circleSet b₁ ∪ circleSet b₂ →
      (∀ i, ∀ p ∉ ⋃ j, ⋃ k, range ((h.piece i).curve j k),
        ∃ z ∈ M, z ∈ connectedComponentIn (⋃ j, ⋃ k, range ((h.piece i).curve j k))ᶜ p) →
      ∀ O' : Set (SymmetricProductSpace (gluedBased L H).Surface H.genus), IsOpen O' →
      SymmetricProductSpace.mk '' {p : Fin H.genus → (gluedBased L H).Surface | ¬ Injective p} ⊆ O' →
      SymmetricProductSpace.mk ''
        {p : Fin H.genus → (gluedBased L H).Surface | ∃ k, p k ∈ M} ⊆ O' →
      ∃ Δ : (i : Fin 2) → MultiAnalyticData (h.piece i),
        ∀ i, (Δ i).marked = M ∧ (Δ i).nearDiagonal = (Δ 0).nearDiagonal ∧
          (Δ i).metric = (D 0).metric ∧ (Δ i).nearDiagonal ⊆ O' := by
    intro c c' h hc hc' hmeet O' hO' hOd hOM
    choose Δ hΔm hΔg hΔO using fun i => exists_multiData_marked (h.piece i) hMf
      (by rintro _ ⟨_, rfl⟩; exact hwM) (hoff' h i hc hc') (hmeet i) (D 0).metric hg hO' hOd hOM
    let Vn : Fin 2 → Set (SymmetricProductSpace (gluedBased L H).Surface H.genus) := fun i =>
      (Δ i).nearDiagonal
    have hVo : IsOpen (⋂ i, Vn i) := isOpen_iInter_of_finite fun j => by
      obtain ⟨J, hJ⟩ := (Δ j).exists_isNearlySymmetric
      exact (hJ 0 1).1.2.2.1
    have hVd : SymmetricProductSpace.mk ''
        {p : Fin H.genus → (gluedBased L H).Surface | ¬ Injective p} ⊆ ⋂ i, Vn i :=
      subset_iInter fun j => by
        obtain ⟨J, hJ⟩ := (Δ j).exists_isNearlySymmetric
        exact (hJ 0 1).1.2.2.2.1
    have hVM : SymmetricProductSpace.mk ''
        {p : Fin H.genus → (gluedBased L H).Surface | ∃ k, p k ∈ M} ⊆ ⋂ i, Vn i :=
      subset_iInter fun j => by
        obtain ⟨J, hJ⟩ := (Δ j).exists_isNearlySymmetric
        exact hΔm j ▸ (hJ 0 1).1.2.2.2.2.1
    choose Δ' hm' hg' hV' using fun i => exists_multiData_shrink (Δ i) hVo hVd
      (hΔm i ▸ hVM) (iInter_subset _ i)
    exact ⟨Δ', fun i => ⟨(hm' i).trans (hΔm i), (hV' i).trans (hV' 0).symm,
      (hg' i).trans (hΔg i), (hV' i).trans_subset ((iInter_subset _ i).trans (hΔO i))⟩⟩
  obtain ⟨Δ₂, hΔ₂⟩ := hdata h₂ subset_union_right (subset_union_right.trans subset_union_left)
    hmeet₂ O (hVo.inter hV'o) (subset_inter hVd hV'd) (subset_inter hVM hV'M)
  obtain ⟨-, -, hWo, hWd, hWM, -, -⟩ := ((Δ₂ 0).pairData 0 1 (by decide)).isData
  have hWM' : SymmetricProductSpace.mk ''
      {p : Fin H.genus → (gluedBased L H).Surface | ∃ k, p k ∈ M} ⊆ (Δ₂ 0).nearDiagonal :=
    (hΔ₂ 0).1 ▸ hWM
  obtain ⟨Δ₁, hΔ₁⟩ := hdata h₁ (subset_union_right.trans subset_union_left)
    (subset_union_left.trans subset_union_left) hmeet₁ _ hWo hWd hWM'
  -- the pairs are the pieces of the ends
  refine ⟨Δ₁, Δ₂, fun i => (Δ₁ i).pairData 1 2 (by decide),
    fun i => { (Δ₂ i).pairData 1 2 (by decide) with }, fun i => (Δ₂ i).pairData 1 2 (by decide),
    fun i => ⟨(hΔ₁ i).1, (hΔ₁ i).2.1, (hΔ₁ i).2.2.1.trans (hΔ₁ 0).2.2.1.symm⟩,
    fun i => ⟨(hΔ₂ i).1, (hΔ₂ i).2.1, (hΔ₂ i).2.2.1.trans (hΔ₂ 0).2.2.1.symm⟩,
    fun i => ⟨(hΔ₂ i).1, (hΔ₂ i).2.1, (hΔ₂ i).2.2.1.trans (hΔ₂ 0).2.2.1.symm⟩,
    fun i => ⟨(hΔ₁ i).1, (hΔ₁ i).2.1, (hΔ₁ i).2.2.1.trans (hΔ₁ 0).2.2.1.symm⟩,
    ⟨rfl, (hΔ₁ 0).2.2.1.trans (hΔ₂ 0).2.2.1.symm,
      subset_inter subset_rfl (hΔ₁ 0).2.2.2⟩,
    fun i => ⟨(hΔ₂ i).1, (hΔ₂ i).2.1, (hΔ₂ i).2.2.1.trans (hΔ₂ 0).2.2.1.symm⟩,
    ⟨rfl, (hΔ₂ 0).2.2.1, subset_inter subset_rfl ((hΔ₂ 0).2.2.2.trans inter_subset_left)⟩⟩

section Paths

variable {M : Set (GluedSurface L H)} {c : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
  (hd : IsDiagramFamily (gluedBased L H) c)
  (hx : CurveFamily.Crosses c (gluedBased L H).upper)
  {V : Set (SymmetricProductSpace (gluedBased L H).Surface H.genus)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : (gluedBased L H).Surface => TangentSpace 𝓘(ℝ, ℂ) p}
  (hV : SymmetricProductSpace.mk ''
    {p : Fin H.genus → (gluedBased L H).Surface | ¬ Injective p} ⊆ V)
  (hg : ∀ (p : (gluedBased L H).Surface) (v w : ℂ),
    g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
  {J : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
    (SymmetricProductSpace (gluedBased L H).Surface H.genus)}
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
  (hJK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, (∃ p ∈ points z, p ∉ rightCore L H) →
    ∀ v : Fin H.genus → ℂ, J s z v = Complex.I • v)

include hd hx hV hg hJ hJK

/-- **The cut-off of a split path.** -/
theorem exists_cutoff
    {U : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus)} (hU : IsOpen U)
    (hUM : switchSet L H M ⊆ U)
    {P : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (E : AnalyticData (withCircles hd (isDiagramFamily_upper (gluedBased L H)) hx))
    (hEM : E.marked = M) (hP : E.IsPath P)
    (hsplit : IsScaledSplit (S := (gluedBased L H).Surface) (leftCore L H) (rightCore L H) J U P) :
    ∃ (χ : SymmetricProductSpace (gluedBased L H).Surface L.genus → ℝ)
      (V₁ : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus)),
      ContMDiff 𝓘(ℝ, Fin L.genus → ℂ) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∉ U, χ x = 1) ∧ IsOpen V₁ ∧
      SymmetricProductSpace.mk ''
        {p : Fin L.genus → (gluedBased L H).Surface | ¬ Injective p} ⊆ V₁ ∧
      (∀ x, (∃ p ∈ points x, p ∉ leftCore L H) → x ∈ V₁) ∧
      (∀ x, (∃ p ∈ points x, p ∈ M) → x ∈ V₁) ∧ (∀ x ∈ V₁, χ x = 0) ∧
      E.IsPath (blockPath (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
        (disjoint_leftPart_rightPart L H) χ J) ∧
      𝓝 (blockPath (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
        (disjoint_leftPart_rightPart L H) χ J) = 𝓝 P := by
  subst hEM
  have hsp := isSplitPiece_cappedBased L H 0
  obtain ⟨hCU, hKW⟩ := cores_subset_parts (L := L) (H := H)
  let E' : AnalyticData ((withCircles hd (isDiagramFamily_upper (gluedBased L H)) hx).recount
      (n := L.genus + H.genus) rfl) := { E with }
  exact exists_cutoff_of_isPath
    (D := withCircles hd (isDiagramFamily_upper (gluedBased L H)) hx) rfl E'
    (isOpen_leftPart L H) (isOpen_rightPart L H) (disjoint_leftPart_rightPart L H) hCU hKW
    hsp.isCompact_left.isClosed hV hg hJ hJK hU hP hsplit fun x hx => hUM <| by
      rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, hpM⟩
      · refine Or.inr fun hn => hp ?_
        rw [SymmetricProductSpace.points_mk, Multiset.coe_nodup, List.nodup_ofFn] at hn
        exact hn
      · exact Or.inl ⟨p, hp, hpM⟩

/-- **Data of a family** with the scaled product as a split path. -/
theorem exists_familyData (hM : M.Finite) (hwM : gluedBasepoint L H ∈ M)
    (hoff : M ⊆ offCurves (range ∘ c) (range ∘ (gluedBased L H).upper))
    (hmeet : MeetsEveryRegion (S := (gluedBased L H).Surface) (range ∘ c)
      (range ∘ (gluedBased L H).upper) M)
    (hVo : IsOpen V)
    (hVM : ∀ y : SymmetricProductSpace (gluedBased L H).Surface H.genus,
      (∃ p ∈ points y, p ∈ M) → y ∈ V)
    {χ : SymmetricProductSpace (gluedBased L H).Surface L.genus → ℝ}
    (hχ : ContMDiff 𝓘(ℝ, Fin L.genus → ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    {V₁ : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus)} (hV₁ : IsOpen V₁)
    (hV₁d : SymmetricProductSpace.mk ''
      {p : Fin L.genus → (gluedBased L H).Surface | ¬ Injective p} ⊆ V₁)
    (hV₁C : ∀ x, (∃ p ∈ points x, p ∉ leftCore L H) → x ∈ V₁)
    (hV₁M : ∀ x, (∃ p ∈ points x, p ∈ M) → x ∈ V₁) (hχ0 : ∀ x ∈ V₁, χ x = 0)
    {U : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus)}
    (hχ1 : ∀ x ∉ U, χ x = 1) :
    ∃ E : AnalyticData (withCircles hd (isDiagramFamily_upper (gluedBased L H)) hx),
      E.marked = M ∧
      E.IsPath (blockPath (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
        (disjoint_leftPart_rightPart L H) χ J) ∧
      (let P := blockPath (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
          (disjoint_leftPart_rightPart L H) χ J;
        IsScaledSplit (S := (gluedBased L H).Surface) (leftCore L H) (rightCore L H) J U P) := by
  obtain ⟨B, hB⟩ := exists_data_marked (withCircles hd (isDiagramFamily_upper (gluedBased L H)) hx)
    hM hoff (fun _ => hwM) hmeet
  subst hB
  let B' : AnalyticData ((withCircles hd (isDiagramFamily_upper (gluedBased L H)) hx).recount
      (n := L.genus + H.genus) rfl) := { B with }
  have hsp := isSplitPiece_cappedBased L H 0
  obtain ⟨hCU, hKW⟩ := cores_subset_parts (L := L) (H := H)
  obtain ⟨E', P, rfl, hm, hP, hs⟩ := exists_splitData
    (D := withCircles hd (isDiagramFamily_upper (gluedBased L H)) hx) rfl B'
    (isOpen_leftPart L H) (isOpen_rightPart L H) (disjoint_leftPart_rightPart L H)
    hsp.isCompact_left hCU hsp.isCompact hKW hg hVo hV hVM hJ hJK hχ hχI
    (fun x hx => hχ0 x (hV₁C x hx)) hχ1 hV₁ hV₁d hV₁M hχ0
  exact ⟨{ E' with }, hm, hP, hs⟩

end Paths

end FloerTheory.BorderedUniqueness.Lower

end
