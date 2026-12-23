/-
Changes of circles to a small translate are homotopy equivalences.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerMaps.Proofs.SplicedMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.HomotopyInverses
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.TranslateGenerator
import Canon.Lemmas.FurtherProofs.LightFloer.HeegaardFloer.Invariance.SelfMatching

/-!
# Changes of circles to a small translate

When two upper families are small translates of each other, the triangles with a top generator in
their corner give homotopy equivalences at all regular paths: at some of them the map is bijective,
and the maps at other paths are composites of it with continuation maps.  The same holds for lower
families.

## Main definitions

* `FurtherProofs.FloerNaturality.HasInverseAt`: maps of the complexes of two paths with an inverse
  up to homotopy.

## Main results

* `FurtherProofs.FloerNaturality.hasInverseAt_upper_of_isWaveTranslate`: upper circles.
-/

open Set Function Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FloerAnalysis.FlavourLevels
open FurtherTheory.FloerNaturality.Associativity (triangles rightProduct)
open FloerAnalysis.Isotopy (topPoint)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {a b i j l : Fin N}

/-- A map between the complexes of two paths has an inverse up to homotopy. -/
abbrev HasInverseAt (m : Fin D.k) {f : Flavour} {S : Set (D.Generator a b)}
    {S' : Set (D.Generator i j)} (P P' : D.PathOn)
    (φ : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S' × f.levels →₀ ZMod 2)) : Prop :=
  HasHomotopyInverse (lowerLevel (ZMod 2) S f.levels) (pathDifferential m f S P)
    (lowerLevel (ZMod 2) S' f.levels) (pathDifferential m f S' P') φ

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} {m : Fin D.k} {f : Flavour} {hij : i ≠ j}
  {hjl : j ≠ l} {hil : i ≠ l} {G : Fin D.d → ℝ × ℝ → D.Surface} {v v' : ℝ × ℝ}
  (W : IsWaveTranslate D G v v' i j l) {θ : D.Generator j l}
  (hθ : θ.1 = SymmetricProductSpace.mk (topPoint G v v')) {S : Set (D.Generator i j)}
  {S' : Set (D.Generator i l)} (hSS : MatchesAlong θ S S')
include W hθ hSS

/-- **Bijective counts.**  For some regular paths and a regular family the triangles at the top of a
small translate count bijective maps in both directions. -/
theorem exists_bijective_of_isWaveTranslate (Δ : MultiAnalyticData D) (m : Fin D.k)
    (hjl : j ≠ l) (hil : i ≠ l) (hk : D.k = 1) (H : IsDiscSetting (D.pair i j hij) f S) :
    ∃ P Q R K, Δ.IsRegularPath 3 i j hij P ∧ Δ.IsRegularPath 3 j l hjl Q ∧
      Δ.IsRegularPath 3 i l hil R ∧ Δ.IsRegularFamily 3 (trianglePaths i l P Q R) i j l K ∧
      Bijective (levelMap (fun (x : S) (v : S') => triangles m K x.1 θ v.1) f.levels) ∧
      Bijective (levelMap (fun (v : S') (x : S) => triangles m K x.1 θ v.1) f.levels) ∧
      HasPartnerTriangles m K θ S S' := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨O, hO, hbij⟩ := W.exists_nhds_forall_bijective hij hjl hil hθ Δ hk m (F := f) H.closed hSS
    ((em ((-1 : ℤ) ∈ f.levels)).symm.imp
      (fun hf => ⟨bddBelow_levels_of_neg_one_notMem' hf, H.antichain⟩) H.strong)
  obtain ⟨P, hPO, -, hP⟩ := (Δ.pairData i j hij).exists_generic_near_complexStructure
    (Δ.holdsForGenericPath_isRegularPath hp hp' hij) hO
  obtain ⟨Q, hQO, -, hQ⟩ := (Δ.pairData j l hjl).exists_generic_near_complexStructure
    (Δ.holdsForGenericPath_isRegularPath hp hp' hjl) hO
  obtain ⟨R, hRO, -, hR⟩ := (Δ.pairData i l hil).exists_generic_near_complexStructure
    (Δ.holdsForGenericPath_isRegularPath hp hp' hil) hO
  obtain ⟨J, hJ⟩ : ∃ J, J = trianglePaths (D := D) i l P Q R := ⟨_, rfl⟩
  have e₁ : J i j = P := hJ ▸ trianglePaths_fst P Q R hjl
  have e₂ : J j l = Q := hJ ▸ trianglePaths_snd P Q R hij
  have e₃ : J i l = R := hJ ▸ trianglePaths_top P Q R
  rw [← e₁] at hPO hP
  rw [← e₂] at hQO hQ
  rw [← e₃] at hRO hR
  obtain ⟨K, -, hK, -, h⟩ := hbij J hPO hQO hRO hP hQ hR (count_top_eq_zero Δ hjl W hk hQ hθ m) _
    (holdsForGenericTriangleFamily_isRegularFamily hij hjl hil hp hp' hP.path hQ.path hR.path)
  exact ⟨P, Q, R, K, e₁ ▸ hP, e₂ ▸ hQ, e₃ ▸ hR, hJ ▸ hK, h⟩

/-- **Changes of the upper circles to a small translate** are homotopy equivalences. -/
theorem hasInverseAt_upper_of_isWaveTranslate
    (H : IsProductSetting D m f .minus f S (torsionGenerators D m j l) S') {P R : D.PathOn}
    (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
    {φ : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S' × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl P R φ) : HasInverseAt m P R φ := by
  obtain ⟨P₀, Q₀, R₀, K, hP₀, hQ₀, hR₀, hK, hb, -⟩ :=
    exists_bijective_of_isWaveTranslate W hθ hSS Δ m hjl hil H.one H.fst
  have htop := isTopGenerator_single_of_isWaveTranslate Δ hjl W H.one hQ₀ hθ m
  have h₀ := isUpperMap_rightProduct (m := m) (f := f) (S₁ := S) (S₃ := S') hij hjl hK
    (by rwa [trianglePaths_snd _ _ _ hij]) (by rwa [trianglePaths_snd _ _ _ hij])
  rw [trianglePaths_fst _ _ _ hjl, trianglePaths_top] at h₀
  have e : restrictCoeff (rightProduct m K (Finsupp.single (θ, ⟨0, mem_Iic.2 le_rfl⟩) 1)) S S' =
      fun (x : S) (v : S') => triangles m K x.1 θ v.1 := funext₃ fun x v n =>
    (Finsupp.sum_single_index (zero_mul _)).trans (by rw [one_mul, add_zero])
  rw [e] at h₀
  obtain ⟨A, hA⟩ := exists_joining S hP hP₀
  obtain ⟨C, hC⟩ := exists_joining S' hR₀ hR
  have h₁ := h₀.comp_comp_joining H hA hC
  have h₂ := h₁.areHomotopicAt H hP hR hφ
  exact (HasHomotopyInverse.of_bijective h₂.1
    ((H.top.isEquivariantChainMap_joiningMap (m := m) H.one hC).2.comp
      (hb.comp (H.fst.isEquivariantChainMap_joiningMap (m := m) H.one hA).2))).of_homotopic h₂

end FurtherProofs.FloerNaturality
