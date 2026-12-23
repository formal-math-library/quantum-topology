/-
The triangle maps of changes of circles on the conjugate surface.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.Continuation
import Canon.Lemmas.HeegaardFloer.Conjugation.TopGenerator
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.ReorderedMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.ConjugateTriangles

/-!
# Changes of circles on the conjugate surface

On the conjugate surface the two families of a pair are exchanged.  So the triangle maps of a change
of the upper circles are carried to those of a change of the lower circles, and conversely.

## Main results

* `FurtherProofs.FloerNaturality.isRegularPath_conj`: regular paths.
* `FurtherProofs.FloerNaturality.exists_isLowerMap_conj`,
  `FurtherProofs.FloerNaturality.exists_isUpperMap_conj`: the triangle maps.
-/

open Function Metric Set HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
open FurtherTheory.FloerNaturality
open FloerTheory.TriangleEdges (cornerSum)
open FloerAnalysis.Duality (reversePath)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N} {Δ : MultiAnalyticData M} {m : Fin M.k}

/-- Regular discs go to regular discs of the conjugate path. -/
theorem hasRegularDiscs_conj {p : ℝ≥0∞} [Fact (1 ≤ p)] {hij : i ≠ j} {P : M.PathOn}
    (h : Δ.HasRegularDiscs p i j hij P) :
    (conjMultiData Δ).HasRegularDiscs p j i hij.symm (conjStructures P :) := by
  intro hP' x' y' u' hu' ⟨z, z', hz⟩
  have H := isConjugateCurves_conjDiagram (M.pair i j hij)
  have hP : (Δ.pairData i j hij).IsPath P :=
    (isPath_conjStructures_iff (Δ.pairData i j hij)).1 hP'
  obtain ⟨x, rfl⟩ := (conjCorner M i j).surjective x'
  obtain ⟨y, rfl⟩ := (conjCorner M i j).surjective y'
  obtain ⟨u, rfl⟩ := (diskEquiv (symHomeomorph (toConj M.Surface) M.d)).surjective u'
  let e := symHomeomorph (toConj M.Surface) M.d
  have hT : ∀ k, e '' torus (range ∘ M.curve k) = torus (range ∘ (conjMulti M).curve k) :=
    fun k => (torus_toConj (M.curve k)).symm
  have hu : TR.IsDisc (Δ.pairData i j hij) ⟨P, hP⟩ x y u := by
    refine ⟨?_, (isHolomorphicDisk_conjDisk_iff
      (intertwinesConjugateFamily_conjFamily H.anti (fun s _ => P s) 0)).1 hu'.2⟩
    have h := isWhitneyDisk_conjDisk (X := SymmetricProductSpace (ConjSurface M.Surface) M.d)
      (X' := SymmetricProductSpace M.Surface M.d) (x' := x.1) (y' := y.1) (e.symm : C(_, _))
      (mapsTo_symm e (hT i)) (mapsTo_symm e (hT j)) (e.symm_apply_apply x.1)
      (e.symm_apply_apply y.1) hu'.1
    rwa [diskEquiv_apply, conjDisk_conjDisk] at h
  exact isRegularDisc_conjPath H.anti (mem_torus_lower_iff (M.pair i j hij))
    (mem_torus_upper_iff (M.pair i j hij))
    (h hP x y u hu ⟨reflect z, reflect z', fun e => hz (congrArg (symHomeomorph _ _) e)⟩)

/-- **Regular paths** go to regular paths. -/
theorem isRegularPath_conj {p : ℝ≥0∞} [Fact (1 ≤ p)] {hij : i ≠ j} {P : M.PathOn}
    (h : Δ.IsRegularPath p i j hij P) :
    (conjMultiData Δ).IsRegularPath p j i hij.symm (conjStructures P :) := by
  have h₁ := (isConjugateTriple_conj (M.curve i) (M.curve j) Δ.marked Δ.nearDiagonal
    Δ.metric).isNearlySymmetricPathFor_conjPath h.path
  have h₂ := hasRegularDiscs_conj h.regular
  have h₃ := hasRegularDiscs_conj h.regular_reverse
  exact ⟨h₁, h₂, h₃⟩

/-- Torsion generators go to torsion generators. -/
theorem image_conjCorner_torsionGenerators (m : Fin M.k) (hij : i ≠ j) :
    conjCorner M i j '' torsionGenerators M m i j = torsionGenerators (conjMulti M) m j i := by
  have H := isConjugateCurves_conjDiagram (M.pair i j hij)
  ext y
  obtain ⟨x, rfl⟩ := (conjCorner M i j).surjective y
  rw [(conjCorner M i j).injective.mem_set_image]
  exact (isTorsionGenerator_iff H (M.w m) x).symm

/-- **Top generators** go to top generators. -/
theorem isTopGenerator_conjCorner {p : ℝ≥0∞} [Fact (1 ≤ p)] {hij : i ≠ j} {P : M.PathOn}
    (hP : Δ.IsRegularPath p i j hij P) {θ : M.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ M.curve i) (range ∘ M.curve j) (M.w m) P θ) :
    IsTopGenerator (range ∘ (conjMulti M).curve j) (range ∘ (conjMulti M).curve i)
      ((conjMulti M).w m) (conjStructures P :) (relabel (ZMod 2) _ (conjCorner M i j) θ) := by
  have H := isConjugateCurves_conjDiagram (M.pair i j hij)
  have h := isTopGenerator_conj H (M.w m) hP.path.1 (isAlmostComplexPath_conjPath H.anti hP.path.1)
    (intertwinesConjugateFamily_conjFamily H.anti (fun s _ => P s) 0) hθ
  have e : H.chainMap (Iic 0) θ = relabel (ZMod 2) (Iic 0) (conjCorner M i j) θ :=
    Finsupp.equivMapDomain_eq_mapDomain (H.generatorEquiv.prodCongr (Equiv.refl _)) θ
  exact e ▸ h

section Products

/-- Products with a top generator, for equal coefficients. -/
theorem levelMap_cornerSum_conj [Fact (1 ≤ (3 : ℝ≥0∞))] {hij : i ≠ j} {P : M.PathOn}
    (hP : Δ.IsRegularPath 3 i j hij P) {θ : M.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ M.curve i) (range ∘ M.curve j) (M.w m) P θ)
    {A A' B B' : Type*} (e : A ≃ A') (e' : B ≃ B') {c₀ : A → M.Generator i j → B → ℤ → ZMod 2}
    {c' : A' → (conjMulti M).Generator j i → B' → ℤ → ZMod 2}
    (hc : ∀ x y v, c' (e x) (conjCorner M i j y) (e' v) = c₀ x y v) (L : Set ℤ) :
    levelMap (cornerSum (fun x (y : torsionGenerators (conjMulti M) m j i) v => c' x y v)
        (torsionPart (D := conjMulti M) m (relabel (ZMod 2) _ (conjCorner M i j) θ))) L ∘ₗ
          relabel (ZMod 2) L e =
      relabel (ZMod 2) L e' ∘ₗ levelMap (cornerSum
        (fun x (y : torsionGenerators M m i j) v => c₀ x y v) (torsionPart m θ)) L := by
  refine levelMap_comp_lmapDomain e e' (fun x v n => ?_) L
  have h₁ := cornerSum_ofBlock (c := c') (torsionPart (D := conjMulti M) m
    (relabel (ZMod 2) _ (conjCorner M i j) θ)) (e x) (e' v) n
  have h₂ := cornerSum_ofBlock (c := c₀) (torsionPart m θ) x v n
  rw [ofBlock_torsionPart hij.symm (isTopGenerator_conjCorner hP hθ)] at h₁
  rw [ofBlock_torsionPart hij hθ] at h₂
  exact h₁.symm.trans (((Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ =>
    add_mul _ _ _).trans (Finsupp.sum_congr fun y _ => congrArg (_ * ·)
      (congrFun (hc x y.1 v) _))).trans h₂)

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f f₁ f₂ : Flavour} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
  {P Q R : M.PathOn} {S₁ : Set (M.Generator i j)} {S₂ : Set (M.Generator j l)}
  {S₃ : Set (M.Generator i l)} (hR : Δ.IsRegularPath 3 i l hil R)
include hR

/-- **Changes of the upper circles** become changes of the lower circles. -/
theorem exists_isLowerMap_conj
    (H : IsProductSetting M m f₁ f₂ f S₁ (torsionGenerators M m j l) S₃)
    (hP : Δ.IsRegularPath 3 i j hij P)
    {φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl P R φ) :
    ∃ ψ : (conjCorner M i j '' S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
        (conjCorner M i l '' S₃ × f.levels →₀ ZMod 2),
      IsLowerMap (conjMultiData Δ) m f hjl.symm (conjStructures P :) (conjStructures R :) ψ ∧
        ψ ∘ₗ relabel (ZMod 2) f.levels ((conjCorner M i j).image S₁) =
          relabel (ZMod 2) f.levels ((conjCorner M i l).image S₃) ∘ₗ φ := by
  obtain ⟨Q, θ, c, hQ, hθ, hc, rfl⟩ := hφ
  have hc' := isTriangleCount_conj (J' := trianglePaths (D := conjMulti M) l i (conjStructures Q :)
    (conjStructures P :) (conjStructures R :)) hc (by norm_num) ENNReal.ofNat_ne_top H.one hij hjl
    hil (by rwa [trianglePaths_fst _ _ _ hjl]) (by rwa [trianglePaths_snd _ _ _ hij])
    (by rwa [trianglePaths_top])
    (by rw [trianglePaths_fst _ _ _ hij.symm, trianglePaths_snd _ _ _ hij])
    (by rw [trianglePaths_snd _ _ _ hjl.symm, trianglePaths_fst _ _ _ hjl])
    (by rw [trianglePaths_top, trianglePaths_top]) H.triangles H.fst.closed H.snd.closed
    H.top.closed
  rw [image_conjCorner_torsionGenerators m hjl] at hc'
  exact ⟨_, ⟨_, _, _, isRegularPath_conj hQ, isTopGenerator_conjCorner hQ hθ, hc', rfl⟩,
    levelMap_cornerSum_conj hQ hθ ((conjCorner M i j).image S₁) ((conjCorner M i l).image S₃)
      (c₀ := fun x y v => c x y v) (c' := fun x y v => c ((conjCorner M i j).symm x)
        ((conjCorner M j l).symm y) ((conjCorner M i l).symm v)) (fun _ _ _ =>
          congr (congr (congrArg c ((conjCorner M i j).symm_apply_apply _))
            ((conjCorner M j l).symm_apply_apply _)) ((conjCorner M i l).symm_apply_apply _)) _⟩

/-- **Changes of the lower circles** become changes of the upper circles. -/
theorem exists_isUpperMap_conj
    (H : IsProductSetting M m f₁ f₂ f (torsionGenerators M m i j) S₂ S₃)
    (hQ : Δ.IsRegularPath 3 j l hjl Q)
    {φ : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f hij Q R φ) :
    ∃ ψ : (conjCorner M j l '' S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
        (conjCorner M i l '' S₃ × f.levels →₀ ZMod 2),
      IsUpperMap (conjMultiData Δ) m f hij.symm (conjStructures Q :) (conjStructures R :) ψ ∧
        ψ ∘ₗ relabel (ZMod 2) f.levels ((conjCorner M j l).image S₂) =
          relabel (ZMod 2) f.levels ((conjCorner M i l).image S₃) ∘ₗ φ := by
  obtain ⟨P, θ, c, hP, hθ, hc, rfl⟩ := hφ
  have hc' := isTriangleCount_conj (J' := trianglePaths (D := conjMulti M) l i (conjStructures Q :)
    (conjStructures P :) (conjStructures R :)) hc (by norm_num) ENNReal.ofNat_ne_top H.one hij hjl
    hil (by rwa [trianglePaths_fst _ _ _ hjl]) (by rwa [trianglePaths_snd _ _ _ hij])
    (by rwa [trianglePaths_top])
    (by rw [trianglePaths_fst _ _ _ hij.symm, trianglePaths_snd _ _ _ hij])
    (by rw [trianglePaths_snd _ _ _ hjl.symm, trianglePaths_fst _ _ _ hjl])
    (by rw [trianglePaths_top, trianglePaths_top]) H.triangles H.fst.closed H.snd.closed
    H.top.closed
  rw [image_conjCorner_torsionGenerators m hij] at hc'
  exact ⟨_, ⟨_, _, _, isRegularPath_conj hP, isTopGenerator_conjCorner hP hθ, hc', rfl⟩,
    levelMap_cornerSum_conj hP hθ ((conjCorner M j l).image S₂) ((conjCorner M i l).image S₃)
      (c₀ := fun y x v => c x y v) (c' := fun y x v => c ((conjCorner M i j).symm x)
        ((conjCorner M j l).symm y) ((conjCorner M i l).symm v)) (fun _ _ _ =>
          congr (congr (congrArg c ((conjCorner M i j).symm_apply_apply _))
            ((conjCorner M j l).symm_apply_apply _)) ((conjCorner M i l).symm_apply_apply _)) _⟩

end Products

end FurtherProofs.FloerNaturality
