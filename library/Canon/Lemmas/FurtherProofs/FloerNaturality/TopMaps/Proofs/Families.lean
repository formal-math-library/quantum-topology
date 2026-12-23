/-
Regular families of triangles give the maps with a top generator in a corner.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.Proofs.TopExists
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.SideSetting

/-!
# The maps of regular families

The triangles of one regular family with a top generator in the corner give a map of a change of the
upper or lower circles, and such a map exists for all regular paths at the two other vertices.

## Main results

* `FurtherProofs.FloerNaturality.isUpperMap_rightProduct`,
  `FurtherProofs.FloerNaturality.isLowerMap_leftProduct`: the maps of regular families.
* `FurtherProofs.FloerNaturality.IsSide.exists_isUpperMap`,
  `FurtherProofs.FloerNaturality.IsSide.exists_isLowerMap`: existence.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (HasFlavour discs triangles rightProduct
  leftProduct)
open FloerTheory.TriangleEdges (cornerSum)
open FloerAnalysis.FlavourLevels (restrictCoeff ofBlock)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A chain of some generators in a corner. -/
theorem cornerSum_ofBlock {R A B V : Type*} [CommRing R] {c : A → B → V → ℤ → R} {S : Set B}
    (θ : S × ↥(Iic (0 : ℤ)) →₀ R) (x : A) (v : V) (n : ℤ) :
    cornerSum c (ofBlock S (Iic 0) θ) x v n = cornerSum (fun x (y : S) v => c x y v) θ x v n :=
  Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {m : Fin D.k} {f : Flavour} {a b i j l : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- A top generator is a chain of torsion generators. -/
theorem ofBlock_torsionPart (hab : a ≠ b) {Q : D.PathOn}
    {θ : D.Generator a b × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) Q θ) :
    ofBlock _ _ (torsionPart m θ) = θ :=
  (exists_isTopCycle_torsionPart hab hθ).1

/-- Regular paths at the vertices have a regular family over the triangle. -/
theorem exists_regularFamily {J : Fin N → Fin N → D.PathOn} (hP : Δ.IsRegularPath 3 i j hij (J i j))
    (hQ : Δ.IsRegularPath 3 j l hjl (J j l)) (hR : Δ.IsRegularPath 3 i l hil (J i l)) :
    ∃ K, Δ.IsRegularFamily 3 J i j l K := by
  obtain ⟨⟨K₀, hK₀⟩, G, -, hd, hG⟩ := holdsForGenericTriangleFamily_isRegularFamily (p := 3) hij hjl
    hil (by norm_num) ENNReal.ofNat_ne_top hP.path hQ.path hR.path 1 le_rfl
  obtain ⟨K, hK, -⟩ := hd.exists_mem_open isOpen_univ ⟨⟨K₀, hK₀⟩, mem_univ _⟩
  exact ⟨K.1, hG K hK⟩

/-- Three regular paths have a regular family over the triangle. -/
theorem exists_trianglePaths {P Q R : D.PathOn} (hP : Δ.IsRegularPath 3 i j hij P)
    (hQ : Δ.IsRegularPath 3 j l hjl Q) (hR : Δ.IsRegularPath 3 i l hil R) :
    ∃ K, Δ.IsRegularFamily 3 (trianglePaths i l P Q R) i j l K :=
  exists_regularFamily (hij := hij) (hjl := hjl) (hil := hil)
    (by rwa [trianglePaths_fst _ _ _ hjl]) (by rwa [trianglePaths_snd _ _ _ hij])
    (by rwa [trianglePaths_top])

section Maps

variable (hij hjl) {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn}
  (hK : Δ.IsRegularFamily 3 J i j l K)
  {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}

include hij hjl hK

/-- The numbers of triangles of a regular family. -/
theorem isTriangleCount_triangles : IsTriangleCount Δ 3 m
    (trianglePaths i l (J i j) (J j l) (J i l)) S₁ S₂ S₃ (triangles m K) := fun _ => ⟨K, by
  rwa [MultiAnalyticData.IsRegularFamily, trianglePaths_fst _ _ _ hjl, trianglePaths_snd _ _ _ hij,
    trianglePaths_top], fun _ _ _ _ _ _ _ _ => rfl⟩

section Upper

variable {θ : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
  (hθ : IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) (J j l) θ)
include hθ

omit hij hK [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The coefficients of a top generator at the second vertex. -/
theorem restrictCoeff_rightProduct (K : D.FamilyOn) : restrictCoeff (rightProduct m K θ) S₁ S₃ =
    cornerSum (fun (x : S₁) (y : torsionGenerators D m j l) (v : S₃) => triangles m K x.1 y.1 v.1)
      (torsionPart m θ) := funext₃ fun x v n => by
  have := cornerSum_ofBlock (c := triangles m K) (torsionPart m θ) x.1 v.1 n
  rwa [ofBlock_torsionPart hjl hθ] at this

/-- **A regular family** with a top generator at the second vertex. -/
theorem isUpperMap_rightProduct (hQ : Δ.IsRegularPath 3 j l hjl (J j l)) :
    IsUpperMap Δ m f hjl (J i j) (J i l)
      (levelMap (restrictCoeff (rightProduct m K θ) S₁ S₃) f.levels) :=
  ⟨J j l, θ, triangles m K, hQ, hθ, isTriangleCount_triangles hij hjl hK,
    congrArg (levelMap · f.levels) (restrictCoeff_rightProduct hjl hθ K)⟩

omit hij hjl in
/-- The coefficients of a top generator at the second vertex are of the flavour. -/
theorem hasFlavour_rightProduct
    (H : IsProductSetting D m f .minus f S₁ (torsionGenerators D m j l) S₃) :
    HasFlavour f (restrictCoeff (rightProduct m K θ) S₁ S₃) := by
  rw [restrictCoeff_rightProduct H.ne.2.1 hθ]
  exact ((isTriangleCount_triangles H.ne.1 H.ne.2.1 hK).hasProductFlavour H).cornerSum _

end Upper

section Lower

variable {θ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
  (hθ : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) (J i j) θ)
include hθ

omit hjl hK [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The coefficients of a top generator at the first vertex. -/
theorem restrictCoeff_leftProduct (K : D.FamilyOn) : restrictCoeff (leftProduct m K θ) S₂ S₃ =
    cornerSum (fun (y : S₂) (x : torsionGenerators D m i j) (v : S₃) => triangles m K x.1 y.1 v.1)
      (torsionPart m θ) := funext₃ fun y v n => by
  have := cornerSum_ofBlock (c := fun y x v => triangles m K x y v) (torsionPart m θ) y.1 v.1 n
  rwa [ofBlock_torsionPart hij hθ] at this

/-- **A regular family** with a top generator at the first vertex. -/
theorem isLowerMap_leftProduct (hP : Δ.IsRegularPath 3 i j hij (J i j)) :
    IsLowerMap Δ m f hij (J j l) (J i l)
      (levelMap (restrictCoeff (leftProduct m K θ) S₂ S₃) f.levels) :=
  ⟨J i j, θ, triangles m K, hP, hθ, isTriangleCount_triangles hij hjl hK,
    congrArg (levelMap · f.levels) (restrictCoeff_leftProduct hij hθ K)⟩

omit hij hjl in
/-- The coefficients of a top generator at the first vertex are of the flavour. -/
theorem hasFlavour_leftProduct
    (H : IsProductSetting D m .minus f f (torsionGenerators D m i j) S₂ S₃) :
    HasFlavour f (restrictCoeff (leftProduct m K θ) S₂ S₃) := by
  rw [restrictCoeff_leftProduct H.ne.1 hθ]
  exact ((isTriangleCount_triangles H.ne.1 H.ne.2.1 hK).hasProductFlavour H).swap.cornerSum _

end Lower

end Maps

/-- Data have a regular path. -/
theorem exists_regularPath (Δ : MultiAnalyticData D) (hab : a ≠ b) :
    ∃ P, Δ.IsRegularPath 3 a b hab P :=
  have ⟨P, _, _, hP⟩ := (Δ.pairData a b hab).exists_generic_near_complexStructure
    (Δ.holdsForGenericPath_isRegularPath (p := 3) (by norm_num) ENNReal.ofNat_ne_top hab)
    Filter.univ_mem
  ⟨P, hP⟩

/-- **Top generators** of related families exist at all regular paths. -/
theorem IsSide.exists_isTopGenerator {T : Set (Fin N)} (h : IsSide D m T) (hk : D.k = 1)
    (hab : a ≠ b) (ha : a ∈ T) (hb : b ∈ T) {P : D.PathOn} (hP : Δ.IsRegularPath 3 a b hab P) :
    ∃ θ, IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) P θ :=
  FurtherTheory.FloerNaturality.exists_isTopGenerator (P := D.pair a b hab) hk
    (h.isAdmissible_pair hab ha hb) m (h.joined a ha b hb) (A := Δ.pairData a b hab)
    ⟨hP.path, hP.isMinusRegular⟩

section Existence

variable {T T' : Set (Fin N)} {P Q R : D.PathOn}

/-- **Maps of a change of the upper circles exist** for all regular paths. -/
theorem IsSide.exists_isUpperMap (h : IsSide D m T) (hk : D.k = 1) (hj : j ∈ T) (hl : l ∈ T)
    (S₁ : Set (D.Generator i j)) (S₃ : Set (D.Generator i l)) (hP : Δ.IsRegularPath 3 i j hij P)
    (hR : Δ.IsRegularPath 3 i l hil R) :
    ∃ φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2),
      IsUpperMap Δ m f hjl P R φ := by
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ hjl
  obtain ⟨θ, hθ⟩ := h.exists_isTopGenerator hk hjl hj hl hQ
  obtain ⟨K, hK⟩ := exists_trianglePaths hP hQ hR
  have := isUpperMap_rightProduct (m := m) (f := f) (S₁ := S₁) (S₃ := S₃) hij hjl hK
    (by rwa [trianglePaths_snd _ _ _ hij]) (by rwa [trianglePaths_snd _ _ _ hij])
  rw [trianglePaths_fst _ _ _ hjl, trianglePaths_top] at this
  exact ⟨_, this⟩

/-- **Maps of a change of the lower circles exist** for all regular paths. -/
theorem IsSide.exists_isLowerMap (h : IsSide D m T) (hk : D.k = 1) (hi : i ∈ T) (hj : j ∈ T)
    (S₂ : Set (D.Generator j l)) (S₃ : Set (D.Generator i l)) (hQ : Δ.IsRegularPath 3 j l hjl Q)
    (hR : Δ.IsRegularPath 3 i l hil R) :
    ∃ φ : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2),
      IsLowerMap Δ m f hij Q R φ := by
  obtain ⟨P, hP⟩ := exists_regularPath Δ hij
  obtain ⟨θ, hθ⟩ := h.exists_isTopGenerator hk hij hi hj hP
  obtain ⟨K, hK⟩ := exists_trianglePaths hP hQ hR
  have := isLowerMap_leftProduct (m := m) (f := f) (S₂ := S₂) (S₃ := S₃) hij hjl hK
    (by rwa [trianglePaths_fst _ _ _ hjl]) (by rwa [trianglePaths_fst _ _ _ hjl])
  rw [trianglePaths_snd _ _ _ hij, trianglePaths_top] at this
  exact ⟨_, this⟩

variable {S : ∀ a b : Fin N, Set (D.Generator a b)} (H : IsSideSetting D m f T T' S)
include H

/-- Maps of a change of the upper circles of a setting. -/
theorem IsSideSetting.exists_isUpperMap (hj : j ∈ T') (hl : l ∈ T')
    (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R) :
    ∃ φ : (S i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2),
      IsUpperMap Δ m f hjl P R φ :=
  H.upper.exists_isUpperMap H.one hj hl _ _ hP hR

/-- Maps of a change of the lower circles of a setting. -/
theorem IsSideSetting.exists_isLowerMap (hi : i ∈ T) (hj : j ∈ T)
    (hQ : Δ.IsRegularPath 3 j l hjl Q) (hR : Δ.IsRegularPath 3 i l hil R) :
    ∃ φ : (S j l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2),
      IsLowerMap Δ m f hij Q R φ :=
  H.lower.exists_isLowerMap H.one hi hj _ _ hQ hR

end Existence

end FurtherProofs.FloerNaturality
