/-
Points of images and composites of graphs.
-/
import Canon.Lemmas.LanglandsSatake.GraphComposition.GraphPoints

/-!
# Images and composites of points of graphs

For a point of the scheme of graphs and a point of the Grassmannians, the image of the subspace
under the graph is again a point, and extending to any algebra commutes with taking it; the same
holds for the composite of two graphs, which is again a point of the scheme of graphs.

## Main results

* `LanglandsSatake.exists_isPointOf_relationImage`,
  `LanglandsSatake.extendSubmodule_relationImage_of_isPointOf`.
* `LanglandsSatake.exists_isPointOf_relationComp`,
  `LanglandsSatake.extendSubmodule_relationComp_of_isPointOf`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry LanglandsStatement Grassmannian

universe u

namespace LanglandsSatake

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  {ι κ ν : Type u} [Fintype ι] [Fintype κ] [Fintype ν]

/-- Localisations at one element determine an extended submodule. -/
theorem eq_of_forall_away {B : Type u} [CommRing B] [Algebra A B] {N N' : Submodule B (κ → B)}
    (h : ∀ p : PrimeSpectrum A, ∃ g ∉ p.asIdeal,
      extendSubmodule (Localization.Away (algebraMap A B g)) N =
        extendSubmodule (Localization.Away (algebraMap A B g)) N') : N = N' :=
  eq_of_forall_exists fun q => by
    obtain ⟨g, hg, e⟩ := h (PrimeSpectrum.comap (algebraMap A B) q)
    exact ⟨algebraMap A B g, hg, e⟩

/-- The algebra map between localisations induced by an algebra. -/
def awayMapHom (B : Type u) [CommRing B] [Algebra A B] (g : A) :
    Localization.Away g →ₐ[A] Localization.Away (algebraMap A B g) :=
  { IsLocalization.Away.lift g
      (g := (algebraMap B (Localization.Away (algebraMap A B g))).comp (algebraMap A B))
      (IsLocalization.Away.algebraMap_isUnit (algebraMap A B g)) with
    commutes' := fun a => (IsLocalization.Away.lift_eq g _ a).trans
      (IsScalarTower.algebraMap_apply A B _ a).symm }

section Image

variable {z : Spec (CommRingCat.of A) ⟶ (graphFactor k ι κ).left}
  {N : Submodule A (ι ⊕ κ → A)} (hN : IsPointOf (z ≫ (graphFactorι k ι κ).left) N)
  {w : Spec (CommRingCat.of A) ⟶ (latticeFactor k ι).left}
  {V : Submodule A (ι → A)} (hV : IsPointOf w V)
include hN hV

/-- Near every prime a graph and a subspace have a graph matrix and a right invertible matrix,
with numbers of rows that do not depend on the prime. -/
theorem exists_away_matrices [DecidableEq ι] :
    ∃ d e : ℕ, ∀ p : PrimeSpectrum A, ∃ g ∉ p.asIdeal,
      ∃ (G : GraphMatrix (Localization.Away g) ι κ (Fin d) (Fin (d - Fintype.card ι)))
        (L : Matrix (Fin e) ι (Localization.Away g)) (L' : Matrix ι (Fin e) (Localization.Away g)),
        L * L' = 1 ∧ extendSubmodule (Localization.Away g) N = LinearMap.ker G.matrix.mulVecLin ∧
          extendSubmodule (Localization.Away g) V = LinearMap.ker L.mulVecLin := by
  obtain ⟨d, φ, rfl, e⟩ := hN
  obtain ⟨d', ψ, rfl, -⟩ := hV
  refine ⟨d, d', fun p => ?_⟩
  have hmem : ∀ x, (φ.1 ≫ latticeFactorι k (ι ⊕ κ) d) x ∈ graphOpens k ι κ := fun x => by
    rw [← e]
    exact (Scheme.Opens.range_ι _).le ⟨z x, rfl⟩
  obtain ⟨g, hg, G, hG⟩ := exists_away_graphMatrix φ hmem p
  obtain ⟨g', hg', L, hL⟩ := (pointsEquiv k ι d' A ψ).2 p
  obtain ⟨J, hJ⟩ := hL.exists_isUnit_minor
  obtain ⟨S, hS⟩ := exists_rightInverse hJ
  obtain ⟨h, hh, ⟨α⟩, ⟨β⟩⟩ := exists_away_mul p hg hg'
  refine ⟨h, hh, G.map α.toRingHom, L.map β, S.map β, ?_, ?_, extendSubmodule_algHom β hS hL.eq_ker⟩
  · rw [← Matrix.map_mul, hS, Matrix.map_one _ (map_zero β) (map_one β)]
  · rw [GraphMatrix.map_matrix]
    exact extendSubmodule_algHom α G.matrix_mul_eq_one hG

/-- The image of a subspace under a graph is a point. -/
theorem exists_isPointOf_relationImage :
    ∃ z' : Spec (CommRingCat.of A) ⟶ (latticeFactor k κ).left,
      IsPointOf z' (relationImage N V) := by
  classical
  obtain ⟨d, e, h⟩ := exists_away_matrices hN hV
  refine exists_isPointOf_of_local (n := Fin e ⊕ Fin (d - Fintype.card ι)) fun p => ?_
  obtain ⟨g, hg, G, L, L', hL, hG, hV⟩ := h p
  obtain ⟨T, hT⟩ := G.exists_image_mul_eq_one hL
  exact ⟨g, hg, G.image L, T, hT,
    by rw [extendSubmodule_relationImage g, hG, hV, G.relationImage_ker]⟩

/-- Base change commutes with the image of a subspace under a graph. -/
theorem extendSubmodule_relationImage_of_isPointOf (B : Type u) [CommRing B] [Algebra A B] :
    extendSubmodule B (relationImage N V) =
      relationImage (extendSubmodule B N) (extendSubmodule B V) := by
  classical
  obtain ⟨d, e, h⟩ := exists_away_matrices hN hV
  refine eq_of_forall_away (A := A) fun p => ?_
  obtain ⟨g, hg, G, L, L', hL, hG, hV⟩ := h p
  obtain ⟨T, hT⟩ := G.exists_image_mul_eq_one hL
  let α := awayMapHom B g
  have himage : extendSubmodule (Localization.Away g) (relationImage N V) =
      LinearMap.ker (G.image L).mulVecLin := by
    rw [extendSubmodule_relationImage g, hG, hV, G.relationImage_ker]
  refine ⟨g, hg, ?_⟩
  rw [extendSubmodule_relationImage (algebraMap A B g), extendSubmodule_extendSubmodule,
    extendSubmodule_extendSubmodule, extendSubmodule_extendSubmodule,
    extendSubmodule_algHom α hT himage, extendSubmodule_algHom α G.matrix_mul_eq_one hG,
    extendSubmodule_algHom α hL hV]
  refine Eq.trans ?_ (Eq.trans (GraphMatrix.relationImage_ker (G.map α.toRingHom)
    (L.map α.toRingHom)).symm ?_)
  · rw [GraphMatrix.map_image]
    rfl
  · rw [GraphMatrix.map_matrix]
    rfl

end Image

section Comp

variable {z' : Spec (CommRingCat.of A) ⟶ (graphFactor k κ ν).left}
  {N' : Submodule A (κ ⊕ ν → A)} (hN' : IsPointOf (z' ≫ (graphFactorι k κ ν).left) N')
  {z : Spec (CommRingCat.of A) ⟶ (graphFactor k ι κ).left}
  {N : Submodule A (ι ⊕ κ → A)} (hN : IsPointOf (z ≫ (graphFactorι k ι κ).left) N)
include hN' hN

/-- Near every prime two composable graphs have graph matrices, with numbers of rows that do not
depend on the prime. -/
theorem exists_away_graphMatrices [DecidableEq ι] [DecidableEq κ] :
    ∃ d' d : ℕ, ∀ p : PrimeSpectrum A, ∃ g ∉ p.asIdeal,
      ∃ (G' : GraphMatrix (Localization.Away g) κ ν (Fin d') (Fin (d' - Fintype.card κ)))
        (G : GraphMatrix (Localization.Away g) ι κ (Fin d) (Fin (d - Fintype.card ι))),
        extendSubmodule (Localization.Away g) N' = LinearMap.ker G'.matrix.mulVecLin ∧
          extendSubmodule (Localization.Away g) N = LinearMap.ker G.matrix.mulVecLin := by
  obtain ⟨d', φ', rfl, e'⟩ := hN'
  obtain ⟨d, φ, rfl, e⟩ := hN
  refine ⟨d', d, fun p => ?_⟩
  have hmem' : ∀ x, (φ'.1 ≫ latticeFactorι k (κ ⊕ ν) d') x ∈ graphOpens k κ ν := fun x => by
    rw [← e']
    exact (Scheme.Opens.range_ι _).le ⟨z' x, rfl⟩
  have hmem : ∀ x, (φ.1 ≫ latticeFactorι k (ι ⊕ κ) d) x ∈ graphOpens k ι κ := fun x => by
    rw [← e]
    exact (Scheme.Opens.range_ι _).le ⟨z x, rfl⟩
  obtain ⟨g', hg', G', hG'⟩ := exists_away_graphMatrix φ' hmem' p
  obtain ⟨g, hg, G, hG⟩ := exists_away_graphMatrix φ hmem p
  obtain ⟨h, hh, ⟨α⟩, ⟨β⟩⟩ := exists_away_mul p hg' hg
  refine ⟨h, hh, G'.map α.toRingHom, G.map β.toRingHom, ?_, ?_⟩
  · rw [GraphMatrix.map_matrix]
    exact extendSubmodule_algHom α G'.matrix_mul_eq_one hG'
  · rw [GraphMatrix.map_matrix]
    exact extendSubmodule_algHom β G.matrix_mul_eq_one hG

/-- The composite of two graphs is a point of the scheme of graphs. -/
theorem exists_isPointOf_relationComp :
    ∃ w : Spec (CommRingCat.of A) ⟶ (graphFactor k ι ν).left,
      IsPointOf (w ≫ (graphFactorι k ι ν).left) (relationComp N' N) := by
  classical
  obtain ⟨d', d, h⟩ := exists_away_graphMatrices hN' hN
  have hloc : ∀ p : PrimeSpectrum A, ∃ g ∉ p.asIdeal,
      ∃ G : GraphMatrix (Localization.Away g) ι ν (Fin d ⊕ Fin (d' - Fintype.card κ))
        (Fin (d - Fintype.card ι) ⊕ Fin (d' - Fintype.card κ)),
        extendSubmodule (Localization.Away g) (relationComp N' N) =
          LinearMap.ker G.matrix.mulVecLin := fun p => by
    obtain ⟨g, hg, G', G, hG', hG⟩ := h p
    exact ⟨g, hg, G'.comp G,
      by rw [extendSubmodule_relationComp g, hG', hG, G'.relationComp_ker]⟩
  obtain ⟨z₀, hz₀⟩ := exists_isPointOf_of_local (k := k) fun p =>
    let ⟨g, hg, G, hG⟩ := hloc p
    ⟨g, hg, G.matrix, _, G.matrix_mul_eq_one, hG⟩
  have hrange : Set.range z₀ ⊆ Set.range (graphFactorι k ι ν).left := by
    rintro _ ⟨x, rfl⟩
    refine (Scheme.Opens.range_ι _).ge ?_
    obtain ⟨g, hg, G, hG⟩ := hloc x
    obtain ⟨q, hq⟩ := exists_comap_eq x hg
    have hpt := hz₀.map (Localization.Away g)
    rw [hG] at hpt
    have hm := IsPointOf.mem_graphOpens G hpt q
    rw [← hq]
    exact hm
  have := isOpenImmersion_graphFactorι k ι ν
  refine ⟨IsOpenImmersion.lift _ z₀ hrange, ?_⟩
  rw [IsOpenImmersion.lift_fac]
  exact hz₀

/-- Base change commutes with the composite of two graphs. -/
theorem extendSubmodule_relationComp_of_isPointOf (B : Type u) [CommRing B] [Algebra A B] :
    extendSubmodule B (relationComp N' N) =
      relationComp (extendSubmodule B N') (extendSubmodule B N) := by
  classical
  obtain ⟨d', d, h⟩ := exists_away_graphMatrices hN' hN
  refine eq_of_forall_away (A := A) fun p => ?_
  obtain ⟨g, hg, G', G, hG', hG⟩ := h p
  let α := awayMapHom B g
  have hcomp : extendSubmodule (Localization.Away g) (relationComp N' N) =
      LinearMap.ker (G'.comp G).matrix.mulVecLin := by
    rw [extendSubmodule_relationComp g, hG', hG, G'.relationComp_ker]
  refine ⟨g, hg, ?_⟩
  rw [extendSubmodule_relationComp (algebraMap A B g), extendSubmodule_extendSubmodule,
    extendSubmodule_extendSubmodule, extendSubmodule_extendSubmodule,
    extendSubmodule_algHom α (G'.comp G).matrix_mul_eq_one hcomp,
    extendSubmodule_algHom α G'.matrix_mul_eq_one hG',
    extendSubmodule_algHom α G.matrix_mul_eq_one hG]
  refine Eq.trans ?_ (Eq.trans (GraphMatrix.relationComp_ker (G'.map α.toRingHom)
    (G.map α.toRingHom)).symm ?_)
  · rw [GraphMatrix.map_comp_matrix]
    rfl
  · rw [GraphMatrix.map_matrix, GraphMatrix.map_matrix]
    rfl

end Comp

end LanglandsSatake
