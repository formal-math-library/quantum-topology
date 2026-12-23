/-
What regular families over the triangle have in common does not depend on the data.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.ChangedData
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.Families

/-!
# Triangle maps for two data of a multi-diagram

For paths that are regular for two data of a multi-diagram, both data have regular families over the
triangle with these paths at the vertices.  A value that is the same for all regular families of one
datum is the same for the families of both.  In particular the homotopy classes of the triangle maps
with a top generator in a corner depend on the paths only.

## Main results

* `FurtherProofs.FloerNaturality.eq_of_isRegularFamily_common`: values of families for two data.
* `FurtherProofs.FloerNaturality.IsUpperMap.areHomotopicAt_common`: maps with a top generator.
* `FurtherProofs.FloerNaturality.IsSideSetting.upper_homotopic`,
  `FurtherProofs.FloerNaturality.IsSideSetting.lower_homotopic`: the triangle maps.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Manifold
open FurtherTheory.FloerNaturality.Associativity (rightProduct leftProduct)
open FloerAnalysis.FlavourLevels (restrictCoeff)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ Δ' : MultiAnalyticData D}
  {i j l : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {P Q R : D.PathOn}

/-- **Families for two data.**  If a value is the same for all regular families of the same data
with given regular paths at the vertices, then it is so for two data with these paths. -/
theorem eq_of_isRegularFamily_common {α : Type*} (F : D.FamilyOn → α)
    (hF : ∀ B : MultiAnalyticData D, B.IsRegularPath 3 i j hij P → B.IsRegularPath 3 j l hjl Q →
      B.IsRegularPath 3 i l hil R → ∀ K K', B.IsRegularFamily 3 (trianglePaths i l P Q R) i j l K →
        B.IsRegularFamily 3 (trianglePaths i l P Q R) i j l K' → F K = F K')
    (hP : Δ.IsRegularPath 3 i j hij P) (hQ : Δ.IsRegularPath 3 j l hjl Q)
    (hR : Δ.IsRegularPath 3 i l hil R) (hP' : Δ'.IsRegularPath 3 i j hij P)
    (hQ' : Δ'.IsRegularPath 3 j l hjl Q) (hR' : Δ'.IsRegularPath 3 i l hil R) {K K' : D.FamilyOn}
    (hK : Δ.IsRegularFamily 3 (trianglePaths i l P Q R) i j l K)
    (hK' : Δ'.IsRegularFamily 3 (trianglePaths i l P Q R) i j l K') : F K = F K' := by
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
  have e := fun (B : MultiAnalyticData D) (K : D.FamilyOn) =>
    show B.IsRegularFamily 3 (trianglePaths i l P Q R) i j l K ↔ HasRegularTriangles
        (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) 3 K ∧ ∃ T, 1 ≤ T ∧
          IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) B.marked
            B.nearDiagonal B.metric P Q R T K by
      rw [MultiAnalyticData.IsRegularFamily, trianglePaths_fst _ _ _ hjl,
        trianglePaths_snd _ _ _ hij, trianglePaths_top]
  let W : Icc (0 : ℝ) 1 → α → Prop := fun u b => ∃ K,
    (segmentMultiData Δ Δ' u).IsRegularFamily 3 (trianglePaths i l P Q R) i j l K ∧ F K = b
  have hex : ∀ u, ∃ K,
      (segmentMultiData Δ Δ' u).IsRegularFamily 3 (trianglePaths i l P Q R) i j l K := fun u =>
    exists_trianglePaths (h₁ u) (h₂ u) (h₃ u)
  obtain ⟨K₀, hK₀⟩ := hex ⟨0, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨K₁, hK₁⟩ := hex ⟨1, right_mem_Icc.2 zero_le_one⟩
  have key : F K₀ = F K₁ := by
    refine eq_of_segment (P := W) (fun u => (hex u).elim fun K hK => ⟨_, K, hK, rfl⟩) ?_ ?_
      ⟨K₀, hK₀, rfl⟩ ⟨K₁, hK₁, rfl⟩
    · rintro u b b' ⟨K, hK, hb⟩ ⟨K', hK', hb'⟩
      exact hb.symm.trans ((hF _ (h₁ u) (h₂ u) (h₃ u) K K' hK hK').trans hb')
    · rintro u b ⟨K, hK, hb⟩
      obtain ⟨hreg, S, hS, hK⟩ := (e _ _).1 hK
      obtain ⟨p₀, p₁⟩ := hends hP.path hP'.path
      obtain ⟨q₀, q₁⟩ := hends hQ.path hQ'.path
      obtain ⟨r₀, r₁⟩ := hends hR.path hR'.path
      exact (eventually_isTriangleFamily_segment hg hg' p₀ p₁ q₀ q₁ r₀ r₁ hK).mono fun u' hu' =>
        ⟨K, (e _ _).2 ⟨hreg, S, hS, hu'⟩, hb⟩
  obtain ⟨hreg₀, S₀, hS₀, hK₀⟩ := (e _ _).1 hK₀
  obtain ⟨hreg₁, S₁, hS₁, hK₁⟩ := (e _ _).1 hK₁
  change IsTriangleFamily _ _ _ (Δ.marked ∪ Δ'.marked) (Δ.nearDiagonal ∪ Δ'.nearDiagonal)
    (segmentMetric Δ.metric Δ'.metric _) P Q R S₀ K₀ at hK₀
  change IsTriangleFamily _ _ _ (Δ.marked ∪ Δ'.marked) (Δ.nearDiagonal ∪ Δ'.nearDiagonal)
    (segmentMetric Δ.metric Δ'.metric _) P Q R S₁ K₁ at hK₁
  rw [segmentMetric_zero] at hK₀
  rw [segmentMetric_one] at hK₁
  have hK₀' := (e Δ K₀).2 ⟨hreg₀, S₀, hS₀, isTriangleFamily_of_subset
    (isTriangleData Δ i j l hP.path hQ.path hR.path) subset_union_left hK₀⟩
  have hK₁' := (e Δ' K₁).2 ⟨hreg₁, S₁, hS₁, isTriangleFamily_of_subset
    (isTriangleData Δ' i j l hP'.path hQ'.path hR'.path) subset_union_right hK₁⟩
  exact (hF Δ hP hQ hR K K₀ hK hK₀').trans (key.trans (hF Δ' hP' hQ' hR' K₁ K' hK₁' hK'))

variable {m : Fin D.k} {f : Flavour}

/-- **Maps with a top generator at the second vertex do not depend on the data.** -/
theorem IsUpperMap.areHomotopicAt_common {S₁ : Set (D.Generator i j)} {S₃ : Set (D.Generator i l)}
    (H : IsProductSetting D m f .minus f S₁ (torsionGenerators D m j l) S₃)
    (htop : ∀ Q, Δ.IsRegularPath 3 j l hjl Q →
      ∃ θ, IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) Q θ)
    (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
    (hP' : Δ'.IsRegularPath 3 i j hij P) (hR' : Δ'.IsRegularPath 3 i l hil R)
    {φ φ' : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl P R φ) (hφ' : IsUpperMap Δ' m f hjl P R φ') :
    AreHomotopicAt m P R φ φ' := by
  obtain ⟨Q, hQ, hQ'⟩ := exists_isRegularPath_common Δ Δ' hjl
  obtain ⟨θ, hθ⟩ := htop Q hQ
  have hmap : ∀ {B : MultiAnalyticData D} {K}, B.IsRegularPath 3 j l hjl Q →
      B.IsRegularFamily 3 (trianglePaths i l P Q R) i j l K → IsUpperMap B m f hjl P R
        (levelMap (restrictCoeff (rightProduct m K θ) S₁ S₃) f.levels) := fun hQ hK => by
    have h := isUpperMap_rightProduct (m := m) (f := f) (S₁ := S₁) (S₃ := S₃) hij hjl hK
      (by rwa [trianglePaths_snd _ _ _ hij]) (by rwa [trianglePaths_snd _ _ _ hij])
    rwa [trianglePaths_fst _ _ _ hjl, trianglePaths_top] at h
  obtain ⟨K, hK⟩ := exists_trianglePaths hP hQ hR
  obtain ⟨K', hK'⟩ := exists_trianglePaths hP' hQ' hR'
  have key := eq_of_isRegularFamily_common (fun K => {ψ | AreHomotopicAt m P R
      (levelMap (restrictCoeff (rightProduct m K θ) S₁ S₃) f.levels) ψ})
    (fun B hP hQ hR K K' hK hK' => ext fun ψ => by
      have h := (hmap hQ hK).areHomotopicAt H hP hR (hmap hQ hK')
      exact ⟨h.symm.trans, h.trans⟩) hP hQ hR hP' hQ' hR' hK hK'
  have h := (hmap hQ hK).areHomotopicAt H hP hR hφ
  exact h.symm.trans ((Set.ext_iff.1 key _).2 ((hmap hQ' hK').areHomotopicAt H hP' hR' hφ'))

namespace IsSideSetting

variable {T T' : Set (Fin N)} {S : ∀ a b : Fin N, Set (D.Generator a b)}
  (H : IsSideSetting D m f T T' S)
include H

/-- **Maps of a change of the upper circles do not depend on the data.** -/
theorem upper_homotopic (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T')
    (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
    (hP' : Δ'.IsRegularPath 3 i j hij P) (hR' : Δ'.IsRegularPath 3 i l hil R)
    {φ φ' : (S i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl P R φ) (hφ' : IsUpperMap Δ' m f hjl P R φ') :
    AreHomotopicAt m P R φ φ' :=
  hφ.areHomotopicAt_common (H.product_upper Δ hi hj hl hjl)
    (fun _ hQ => H.upper.exists_isTopGenerator H.one hjl hj hl hQ) hP hR hP' hR' hφ'

/-- **Maps of a change of the lower circles do not depend on the data.** -/
theorem lower_homotopic (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T')
    (hQ : Δ.IsRegularPath 3 j l hjl Q) (hR : Δ.IsRegularPath 3 i l hil R)
    (hQ' : Δ'.IsRegularPath 3 j l hjl Q) (hR' : Δ'.IsRegularPath 3 i l hil R)
    {φ φ' : (S j l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f hij Q R φ) (hφ' : IsLowerMap Δ' m f hij Q R φ') :
    AreHomotopicAt m Q R φ φ' := by
  obtain ⟨P, hP, hP'⟩ := exists_isRegularPath_common Δ Δ' hij
  obtain ⟨θ, hθ⟩ := H.lower.exists_isTopGenerator H.one hij hi hj hP
  have hmap : ∀ {B : MultiAnalyticData D} {K}, B.IsRegularPath 3 i j hij P →
      B.IsRegularFamily 3 (trianglePaths i l P Q R) i j l K → IsLowerMap B m f hij Q R
        (levelMap (restrictCoeff (leftProduct m K θ) (S j l) (S i l)) f.levels) := fun hP hK => by
    have h := isLowerMap_leftProduct (m := m) (f := f) (S₂ := S j l) (S₃ := S i l) hij hjl hK
      (by rwa [trianglePaths_fst _ _ _ hjl]) (by rwa [trianglePaths_fst _ _ _ hjl])
    rwa [trianglePaths_snd _ _ _ hij, trianglePaths_top] at h
  obtain ⟨K, hK⟩ := exists_trianglePaths hP hQ hR
  obtain ⟨K', hK'⟩ := exists_trianglePaths hP' hQ' hR'
  have key := eq_of_isRegularFamily_common (fun K => {ψ | AreHomotopicAt m Q R
      (levelMap (restrictCoeff (leftProduct m K θ) (S j l) (S i l)) f.levels) ψ})
    (fun B hP hQ hR K K' hK hK' => ext fun ψ => by
      have h := (hmap hP hK).areHomotopicAt (H.product_lower B hi hj hl hij) hQ hR (hmap hP hK')
      exact ⟨h.symm.trans, h.trans⟩) hP hQ hR hP' hQ' hR' hK hK'
  have h := (hmap hP hK).areHomotopicAt (H.product_lower Δ hi hj hl hij) hQ hR hφ
  exact h.symm.trans ((Set.ext_iff.1 key _).2 ((hmap hP' hK').areHomotopicAt
    (H.product_lower Δ' hi hj hl hij) hQ' hR' hφ'))

end IsSideSetting

end FurtherProofs.FloerNaturality
