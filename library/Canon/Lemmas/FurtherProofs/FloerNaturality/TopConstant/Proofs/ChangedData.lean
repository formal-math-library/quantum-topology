/-
Unital triples do not depend on the data of a multi-diagram.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.CommonPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.SegmentTriangles
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.ChangedPaths

/-!
# Unital triples and the data

On an admissible multi-diagram whose families are joined a triple that is unital for some data and
some regular paths at the vertices is so for all data and all regular paths. Two data have regular
paths in common, near the complex structure; for common paths the metrics of the data are joined by
a segment, along which a family of triangles remains a family of the data.

## Main definitions

* `FurtherProofs.FloerNaturality.segmentMultiData`: the data between two data.

## Main results

* `FurtherProofs.FloerNaturality.iff_of_isFamilyOver`: properties of a family and the data.
* `FurtherProofs.FloerNaturality.exists_isRegularPath_common`: common regular paths.
* `FurtherProofs.FloerNaturality.IsBlock.hasUnit_iff`: unital triples, the data and the paths.
* `FurtherProofs.FloerNaturality.IsBlock.hasUnit_face_iff`: unital triples of a face.
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Manifold
open FloerTheory.AbsoluteGrading (PointedDegree IsMoveDegree)
open scoped Manifold ENNReal TensorProduct

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N}

/-- The data between two data of a multi-diagram: the marked points and the open sets of both, and
the metric at the parameter `u` of the segment between the two metrics. -/
def segmentMultiData (Δ Δ' : MultiAnalyticData D) (u : Icc (0 : ℝ) 1) : MultiAnalyticData D where
  marked := Δ.marked ∪ Δ'.marked
  nearDiagonal := Δ.nearDiagonal ∪ Δ'.nearDiagonal
  metric := segmentMetric Δ.metric Δ'.metric u
  exists_isNearlySymmetric := by
    obtain ⟨J, hJ⟩ := Δ.exists_isNearlySymmetric
    obtain ⟨J', hJ'⟩ := Δ'.exists_isNearlySymmetric
    exact ⟨complexStructure (SymmetricProductSpace D.Surface D.d), fun i j =>
      ⟨isNearlySymmetricData_union (hJ i j).1 (hJ' i j).1 (isInvariantI_segmentMetric
        (hJ i j).1.2.2.2.2.2.2 (hJ' i j).1.2.2.2.2.2.2 u), isNearlySymmetricPathFor_union_segment
          Δ.isNearlySymmetricPathFor_complexStructurePath
          Δ'.isNearlySymmetricPathFor_complexStructurePath u⟩⟩
  meetsEveryRegion p hp := (Δ.meetsEveryRegion p hp).imp fun _ hz => ⟨Or.inl hz.1, hz.2⟩
  w_mem m := Or.inl (Δ.w_mem m)
  disjoint_closure i := by
    rw [closure_union]
    exact disjoint_union_left.2 ⟨Δ.disjoint_closure i, Δ'.disjoint_closure i⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ Δ' : MultiAnalyticData D} {i j l : Fin N}

/-- A regular path that is nearly symmetric for other data is regular for them. -/
theorem isRegularPath_of_isNearlySymmetricPathFor {hij : i ≠ j} {P : D.PathOn}
    (h : Δ.IsRegularPath 3 i j hij P)
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ'.nearDiagonal Δ'.metric P) :
    Δ'.IsRegularPath 3 i j hij P :=
  ⟨hP, fun _ x y u hu hne => h.regular h.path x y u hu hne, fun _ x y u hu hne =>
    h.regular_reverse (isNearlySymmetricPathFor_reverse Δ h.path) x y u hu hne⟩

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The data for three paths of a multi-diagram. -/
theorem isTriangleData (Δ : MultiAnalyticData D) (i j l : Fin N) {P Q R : D.PathOn}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    (hQ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Q)
    (hR : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric R) :
    IsTriangleData (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) P Q R Δ.marked
      Δ.nearDiagonal Δ.metric :=
  Δ.exists_isNearlySymmetric.elim fun _ hJ => ⟨(hJ i j).1, (hJ j l).1, hP, hQ, hR⟩

variable {P Q R : D.PathOn}

/-- **Properties of a family over a triangle and the data.**  A property that any two regular
families over the same data share is shared by the families over two data, for common regular
paths. -/
theorem iff_of_isFamilyOver {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {K K' : D.FamilyOn}
    {W : D.FamilyOn → Prop}
    (hW : ∀ (Δ : MultiAnalyticData D) (K K' : D.FamilyOn), Δ.IsRegularPath 3 i j hij P →
      Δ.IsRegularPath 3 j l hjl Q → Δ.IsRegularPath 3 i l hil R → IsFamilyOver Δ i j l P Q R K →
        IsFamilyOver Δ i j l P Q R K' → W K → W K')
    (hP : Δ.IsRegularPath 3 i j hij P) (hQ : Δ.IsRegularPath 3 j l hjl Q)
    (hR : Δ.IsRegularPath 3 i l hil R) (hP' : Δ'.IsRegularPath 3 i j hij P)
    (hQ' : Δ'.IsRegularPath 3 j l hjl Q) (hR' : Δ'.IsRegularPath 3 i l hil R)
    (hK : IsFamilyOver Δ i j l P Q R K) (hK' : IsFamilyOver Δ' i j l P Q R K') : W K ↔ W K' := by
  have hg := Δ.data_conditions.2.2.2
  have hg' := Δ'.data_conditions.2.2.2
  have h₁ := fun u => isRegularPath_of_isNearlySymmetricPathFor (Δ' := segmentMultiData Δ Δ' u) hP
    (isNearlySymmetricPathFor_union_segment hP.path hP'.path u)
  have h₂ := fun u => isRegularPath_of_isNearlySymmetricPathFor (Δ' := segmentMultiData Δ Δ' u) hQ
    (isNearlySymmetricPathFor_union_segment hQ.path hQ'.path u)
  have h₃ := fun u => isRegularPath_of_isNearlySymmetricPathFor (Δ' := segmentMultiData Δ Δ' u) hR
    (isNearlySymmetricPathFor_union_segment hR.path hR'.path u)
  have hends : ∀ {P : D.PathOn},
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ'.nearDiagonal Δ'.metric P →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk (Δ.nearDiagonal ∪ Δ'.nearDiagonal)
        Δ.metric P ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk (Δ.nearDiagonal ∪ Δ'.nearDiagonal)
        Δ'.metric P := fun h h' => by
    have h0 := isNearlySymmetricPathFor_union_segment h h' ⟨0, left_mem_Icc.2 zero_le_one⟩
    have h1 := isNearlySymmetricPathFor_union_segment h h' ⟨1, right_mem_Icc.2 zero_le_one⟩
    rw [segmentMetric_zero] at h0
    rw [segmentMetric_one] at h1
    exact ⟨h0, h1⟩
  let V : Icc (0 : ℝ) 1 → Prop → Prop := fun u b => ∃ K,
    IsFamilyOver (segmentMultiData Δ Δ' u) i j l P Q R K ∧ (W K ↔ b)
  have hex : ∀ u, ∃ K, IsFamilyOver (segmentMultiData Δ Δ' u) i j l P Q R K := fun u =>
    IsBlock.exists_isFamilyOver _ hij hjl hil (h₁ u) (h₂ u) (h₃ u)
  obtain ⟨K₀, hK₀⟩ := hex ⟨0, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨K₁, hK₁⟩ := hex ⟨1, right_mem_Icc.2 zero_le_one⟩
  have key : W K₀ = W K₁ := by
    refine eq_of_segment (P := V) (fun u => (hex u).elim fun K hK => ⟨_, K, hK, Iff.rfl⟩) ?_ ?_
      ⟨K₀, hK₀, Iff.rfl⟩ ⟨K₁, hK₁, Iff.rfl⟩
    · rintro u b b' ⟨K, hK, hb⟩ ⟨K', hK', hb'⟩
      exact propext (hb.symm.trans (Iff.trans ⟨hW _ K K' (h₁ u) (h₂ u) (h₃ u) hK hK',
        hW _ K' K (h₁ u) (h₂ u) (h₃ u) hK' hK⟩ hb'))
    · rintro u b ⟨K, ⟨hreg, T, hT, hK⟩, hb⟩
      obtain ⟨p₀, p₁⟩ := hends hP.path hP'.path
      obtain ⟨q₀, q₁⟩ := hends hQ.path hQ'.path
      obtain ⟨r₀, r₁⟩ := hends hR.path hR'.path
      exact (eventually_isTriangleFamily_segment hg hg' p₀ p₁ q₀ q₁ r₀ r₁ hK).mono fun u' hu' =>
        ⟨K, ⟨hreg, T, hT, hu'⟩, hb⟩
  obtain ⟨hreg₀, T₀, hT₀, hK₀⟩ := hK₀
  obtain ⟨hreg₁, T₁, hT₁, hK₁⟩ := hK₁
  change IsTriangleFamily _ _ _ (Δ.marked ∪ Δ'.marked) (Δ.nearDiagonal ∪ Δ'.nearDiagonal)
    (segmentMetric Δ.metric Δ'.metric _) P Q R T₀ K₀ at hK₀
  change IsTriangleFamily _ _ _ (Δ.marked ∪ Δ'.marked) (Δ.nearDiagonal ∪ Δ'.nearDiagonal)
    (segmentMetric Δ.metric Δ'.metric _) P Q R T₁ K₁ at hK₁
  rw [segmentMetric_zero] at hK₀
  rw [segmentMetric_one] at hK₁
  have hK₀' : IsFamilyOver Δ i j l P Q R K₀ := ⟨hreg₀, T₀, hT₀, isTriangleFamily_of_subset
    (isTriangleData Δ i j l hP.path hQ.path hR.path) subset_union_left hK₀⟩
  have hK₁' : IsFamilyOver Δ' i j l P Q R K₁ := ⟨hreg₁, T₁, hT₁, isTriangleFamily_of_subset
    (isTriangleData Δ' i j l hP'.path hQ'.path hR'.path) subset_union_right hK₁⟩
  exact Iff.trans ⟨hW Δ K K₀ hP hQ hR hK hK₀', hW Δ K₀ K hP hQ hR hK₀' hK⟩
    ((iff_of_eq key).trans ⟨hW Δ' K₁ K' hP' hQ' hR' hK₁' hK', hW Δ' K' K₁ hP' hQ' hR' hK' hK₁'⟩)

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

/-- **Unital triples do not depend on the data**, for common paths. -/
theorem hasUnit_iff_of_common {T : ∀ E : PointedDiagram, Submodule (ZMod 2) (E.Generator →₀ ZMod 2)}
    (h : IsBlock D) (hT : IsTopChoice T) (hP : Δ.IsRegularPath 3 i j hij P)
    (hQ : Δ.IsRegularPath 3 j l hjl Q) (hR : Δ.IsRegularPath 3 i l hil R)
    (hP' : Δ'.IsRegularPath 3 i j hij P) (hQ' : Δ'.IsRegularPath 3 j l hjl Q)
    (hR' : Δ'.IsRegularPath 3 i l hil R) :
    HasUnit T Δ hij hjl hil P Q R ↔ HasUnit T Δ' hij hjl hil P Q R := by
  obtain ⟨K, hK⟩ := IsBlock.exists_isFamilyOver Δ hij hjl hil hP hQ hR
  obtain ⟨K', hK'⟩ := IsBlock.exists_isFamilyOver Δ' hij hjl hil hP' hQ' hR'
  rw [← h.isUnitalFamily_iff_hasUnit hT Δ hij hjl hil hP hQ hR hK,
    ← h.isUnitalFamily_iff_hasUnit hT Δ' hij hjl hil hP' hQ' hR' hK']
  exact iff_of_isFamilyOver (W := IsUnitalFamily T hij hjl hil P Q R) (fun Δ K K' a b c hK hK' hu =>
    (h.isUnitalFamily_iff_hasUnit hT Δ hij hjl hil a b c hK').2 ⟨K, hK, hu⟩) hP hQ hR hP' hQ' hR' hK
      hK'

variable (Δ Δ') in
/-- Two data have a regular path in common. -/
theorem exists_isRegularPath_common (hij : i ≠ j) :
    ∃ P, Δ.IsRegularPath 3 i j hij P ∧ Δ'.IsRegularPath 3 i j hij P := by
  let B := segmentMultiData Δ Δ' ⟨0, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨P, ⟨hP, hP'⟩, -, hreg⟩ :=
    (B.pairData i j hij).toNearlySymmetricData.exists_generic_near_complexStructure
      (B.holdsForGenericPath_isRegularPath (p := 3) (by norm_num) ENNReal.ofNat_ne_top hij)
      ((eventually_isPath_of_subset (A := (Δ.pairData i j hij).toNearlySymmetricData)
        (B := (B.pairData i j hij).toNearlySymmetricData) subset_union_left
          (Δ.pairData i j hij).isPath_complexStructurePath).and
        (eventually_isPath_of_subset (A := (Δ'.pairData i j hij).toNearlySymmetricData)
          (B := (B.pairData i j hij).toNearlySymmetricData) subset_union_right
          (Δ'.pairData i j hij).isPath_complexStructurePath))
  exact ⟨P, isRegularPath_of_isNearlySymmetricPathFor hreg (hP hreg.path),
    isRegularPath_of_isNearlySymmetricPathFor hreg (hP' hreg.path)⟩

section Top

variable {δ : PointedDegree} (hδ : IsMoveDegree δ) (hδ' : HasProductDegree δ)
include hδ hδ'

/-- **Unital triples depend neither on the data nor on the paths** at the vertices. -/
theorem IsBlock.hasUnit_iff (h : IsBlock D) {P Q R P' Q' R' : D.PathOn}
    (hP : Δ.IsRegularPath 3 i j hij P) (hQ : Δ.IsRegularPath 3 j l hjl Q)
    (hR : Δ.IsRegularPath 3 i l hil R) (hP' : Δ'.IsRegularPath 3 i j hij P')
    (hQ' : Δ'.IsRegularPath 3 j l hjl Q') (hR' : Δ'.IsRegularPath 3 i l hil R') :
    HasUnit (topChains δ) Δ hij hjl hil P Q R ↔
      HasUnit (topChains δ) Δ' hij hjl hil P' Q' R' := by
  obtain ⟨A, hA, hA'⟩ := exists_isRegularPath_common Δ Δ' hij
  obtain ⟨B, hB, hB'⟩ := exists_isRegularPath_common Δ Δ' hjl
  obtain ⟨C, hC, hC'⟩ := exists_isRegularPath_common Δ Δ' hil
  have key := fun {Δ : MultiAnalyticData D} {P Q R P' Q' R' : D.PathOn}
      (hP : Δ.IsRegularPath 3 i j hij P) (hQ : Δ.IsRegularPath 3 j l hjl Q)
      (hR : Δ.IsRegularPath 3 i l hil R) =>
    hasUnit_of_isRegularPath (P' := P') (Q' := Q') (R' := R') h.k_eq h.isAdmissible hij hjl hil hP
      hQ hR hδ
  exact (⟨key hP hQ hR hA hB hC, key hA hB hC hP hQ hR⟩ : _ ↔ _).trans
    ((hasUnit_iff_of_common hij hjl hil h (isTopChoice_topChains hδ hδ') hA hB hC hA' hB' hC').trans
      ⟨key hA' hB' hC' hP' hQ' hR', key hP' hQ' hR' hA' hB' hC'⟩)

/-- **Unital triples of a face** are those of the multi-diagram, for all data and paths. -/
theorem IsBlock.hasUnit_face_iff {n : ℕ} (h : IsBlock D) {e : Fin n → Fin N} (he : Injective e)
    (hn : 2 ≤ n) {Δ' : MultiAnalyticData (D.face e he hn)} {a b c : Fin n} (hab : a ≠ b)
    (hbc : b ≠ c) (hac : a ≠ c) {P Q R P' Q' R' : D.PathOn}
    (hP : Δ.IsRegularPath 3 (e a) (e b) (he.ne hab) P)
    (hQ : Δ.IsRegularPath 3 (e b) (e c) (he.ne hbc) Q)
    (hR : Δ.IsRegularPath 3 (e a) (e c) (he.ne hac) R) (hP' : Δ'.IsRegularPath 3 a b hab P')
    (hQ' : Δ'.IsRegularPath 3 b c hbc Q') (hR' : Δ'.IsRegularPath 3 a c hac R') :
    HasUnit (topChains δ) Δ' hab hbc hac P' Q' R' ↔
      HasUnit (topChains δ) Δ (he.ne hab) (he.ne hbc) (he.ne hac) P Q R :=
  (h.face he hn).hasUnit_iff (Δ' := Δ.face e he hn) hab hbc hac hδ hδ' hP' hQ' hR'
    ((isRegularPath_face he hn hab).2 hP) ((isRegularPath_face he hn hbc).2 hQ)
    ((isRegularPath_face he hn hac).2 hR)

end Top

end FurtherProofs.FloerNaturality
