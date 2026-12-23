import Canon.Lemmas.LanglandsSatake.Exact.PairSquares
import Canon.Lemmas.LanglandsSatake.Fibre.ParameterChange
import Canon.Lemmas.LanglandsSatake.Fibre.TranslationPoints

/-!
# The translation over the punctured parameters

A map of parameters carrying the involution and the parameter `s` to those of the target carries
one translation to the other. For the algebra with `s` inverted it is the open part of the family
where `s` is not zero, and the translation preserves that part: this is where the translation
exchanges the two roots.

## Main results

* `LanglandsSatake.parameterChange_productTranslation`: change of the parameters.
* `LanglandsSatake.isOpenImmersion_parameterChange_away`,
  `LanglandsSatake.opensRange_parameterChange_away`: the open part.
* `LanglandsSatake.preimage_productTranslation`: it is preserved.
* `LanglandsSatake.exists_involution_away`: the involution on the punctured parameters.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian

namespace LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ) {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

/-- Maps of parameters compose. -/
theorem baseMap_comp_baseMap {R'' : Type u} [CommRing R''] [Algebra k R''] (φ : R →ₐ[k] R')
    (ψ : R' →ₐ[k] R'') : baseMap k ψ ≫ baseMap k φ = baseMap k (ψ.comp φ) :=
  Over.OverMorphism.ext (Spec.map_comp _ _).symm

/-- Images under families of matrices commute with a change of the parameter. -/
theorem parameterChange_matrixImageHom (φ : R →ₐ[k] R') {ι κ : Type u} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {r : Type} [Fintype r] [DecidableEq r] (G : Matrix (ι ⊕ r) κ R)
    (hG : ∃ D : Matrix κ (ι ⊕ r) R, G * D = 1) (G' : Matrix (ι ⊕ r) κ R')
    (hG' : ∃ D : Matrix κ (ι ⊕ r) R', G' * D = 1) (h : G.map φ = G') :
    parameterChange φ _ ≫ matrixImageHom G hG =
      matrixImageHom G' hG' ≫ parameterChange φ _ := by
  refine Limits.prod.hom_ext ?_ ?_
  · simp only [matrixImageHom, parameterChange, Category.assoc, prod.lift_fst, prod.map_fst,
      Category.comp_id, prod.comp_lift_assoc, prod.map_snd_assoc,
      baseMap_matrixGraphHom φ G hG G' hG' h]
  · simp only [matrixImageHom, parameterChange, Category.assoc, prod.lift_snd, prod.map_snd,
      prod.lift_snd_assoc]

variable {σ : R →ₐ[k] R} {s : R} (hσ : σ.comp σ = AlgHom.id k R) (hs : σ s = -s)
  {σ' : R' →ₐ[k] R'} {s' : R'} (hσ' : σ'.comp σ' = AlgHom.id k R') (hs' : σ' s' = -s')
  (φ : R →ₐ[k] R')

/-- **The translation commutes with a change of the parameters.** -/
theorem parameterChange_productTranslation (hφ : φ.comp σ = σ'.comp φ) (hφs : φ s = s') :
    parameterChange φ (ρ.latticeAmbient N k) ≫ (productTranslation ρ N hσ hs).hom =
      (productTranslation ρ N hσ' hs').hom ≫ parameterChange φ (ρ.latticeAmbient N k) := by
  refine Limits.prod.hom_ext (latticeAmbient_hom_ext ρ fun j => ?_) ?_
  swap
  · rw [Category.assoc, productTranslation_snd, Category.assoc, parameterChange, prod.map_snd,
      prod.map_snd_assoc, ← Category.assoc (productTranslation ρ N hσ' hs').hom,
      productTranslation_snd, Category.assoc, baseMap_comp_baseMap, baseMap_comp_baseMap, hφ]
  have h₁ := congrArg (fun f => parameterChange φ (ρ.latticeAmbient N k) ≫ f ≫ prod.fst)
    (productTranslation_factor ρ N hσ hs j)
  have h₂ := congrArg (· ≫ prod.fst) (productTranslation_factor ρ N hσ' hs' j)
  simp only [Category.assoc, prod.map_fst, prod.lift_fst] at h₁ h₂
  simp only [Category.assoc, prod.map_fst_assoc, Category.id_comp, parameterChange] at h₁ ⊢
  rw [h₁, h₂, ← Category.assoc, prod.map_map, Category.id_comp, Category.comp_id,
    ← Category.id_comp (baseMap k φ), ← Category.comp_id (latticeProj ρ N j), ← prod.map_map,
    Category.assoc]
  refine congrArg (prod.map (latticeProj ρ N j) (𝟙 (baseOver k R')) ≫ ·) ?_
  rw [← Category.assoc]
  have h := parameterChange_matrixImageHom φ (slotTranslationGraph ρ N s j)
    (exists_rightInverse_squareRows (slotTranslation_rightInverse ρ N s j))
    (slotTranslationGraph ρ N s' j)
    (exists_rightInverse_squareRows (slotTranslation_rightInverse ρ N s' j)) (by
      rw [← hφs]
      let _ : Algebra R R' := φ.toRingHom.toAlgebra
      exact (squareRows_map (slotTranslation ρ N s j) (A := R')).trans
        (congrArg squareRows (slotTranslation_map ρ N φ.toRingHom s j)))
  rw [parameterChange] at h
  rw [h, Category.assoc, prod.map_fst, Category.comp_id]

section Away

variable [Algebra R R'] [IsScalarTower k R R'] (s : R) [hloc : IsLocalization.Away s R']

include hloc in

/-- The punctured parameters are an open part of the parameters. -/
theorem isOpenImmersion_parameterChange_away (X : Over (Spec (CommRingCat.of k))) :
    IsOpenImmersion (parameterChange (IsScalarTower.toAlgHom k R R') X).left :=
  haveI : IsOpenImmersion (baseMap k (IsScalarTower.toAlgHom k R R')).left :=
    IsOpenImmersion.of_isLocalization (S := R') s
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    ((isPullback_prod_map_id X (baseMap k (IsScalarTower.toAlgHom k R R'))).map
      (Over.forget _)).flip ‹_›

/-- **The open part is where `s` is invertible.** -/
theorem opensRange_parameterChange_away (X : Over (Spec (CommRingCat.of k)))
    [IsOpenImmersion (parameterChange (IsScalarTower.toAlgHom k R R') X).left] :
    (parameterChange (IsScalarTower.toAlgHom k R R') X).left.opensRange =
      (prod.snd : X ⨯ baseOver k R ⟶ baseOver k R).left ⁻¹ᵁ PrimeSpectrum.basicOpen s := by
  let b := (baseMap k (IsScalarTower.toAlgHom k R R')).left
  have : IsOpenImmersion b := IsOpenImmersion.of_isLocalization (S := R') s
  have hb : b.opensRange = PrimeSpectrum.basicOpen s :=
    TopologicalSpace.Opens.ext (PrimeSpectrum.localization_away_comap_range R' s)
  have hp : IsPullback (parameterChange (IsScalarTower.toAlgHom k R R') X).left _
      (prod.snd : X ⨯ baseOver k R ⟶ baseOver k R).left b :=
    (isPullback_prod_map_id X (baseMap k (IsScalarTower.toAlgHom k R R'))).map (Over.forget _)
  refine TopologicalSpace.Opens.ext ?_
  have h := congrArg (fun f : (X ⨯ baseOver k R').left ⟶ _ => Set.range f.base)
    hp.isoPullback_hom_fst
  simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp] at h
  have hs : Function.Surjective ⇑hp.isoPullback.hom :=
    (Scheme.Hom.homeomorph hp.isoPullback.hom).surjective
  rw [hs.range_eq, Set.image_univ, IsOpenImmersion.range_pullbackFst, hb] at h
  exact h.symm

include hσ in
omit hs in
/-- **The translation preserves the open part.** -/
theorem preimage_productTranslation (hs : σ s = -s) :
    (productTranslation ρ N hσ hs).hom.left ⁻¹ᵁ
        ((prod.snd : ρ.latticeAmbient N k ⨯ baseOver k R ⟶ _).left ⁻¹ᵁ PrimeSpectrum.basicOpen s) =
      (prod.snd : ρ.latticeAmbient N k ⨯ baseOver k R ⟶ _).left ⁻¹ᵁ PrimeSpectrum.basicOpen s := by
  refine TopologicalSpace.Opens.ext (Set.ext fun y => ?_)
  have h := congrArg (fun f : ρ.latticeAmbient N k ⨯ baseOver k R ⟶ baseOver k R =>
    f.left.base y) (productTranslation_snd ρ N hσ hs)
  simp only [Over.comp_left, Scheme.Hom.comp_base, TopCat.comp_app] at h
  have hx (x : PrimeSpectrum R) : σ s ∉ x.asIdeal ↔ s ∉ x.asIdeal := by rw [hs, neg_mem_iff]
  refine Iff.trans ?_ (hx ((prod.snd : ρ.latticeAmbient N k ⨯ baseOver k R ⟶ _).left.base y))
  exact iff_of_eq (congrArg (· ∈ (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum R))) h)

include hσ in
omit hs in
/-- The involution on the punctured parameters. -/
theorem exists_involution_away (hs : σ s = -s) :
    ∃ σ' : R' →ₐ[k] R', σ'.comp σ' = AlgHom.id k R' ∧
      σ' (algebraMap R R' s) = -algebraMap R R' s ∧
      (IsScalarTower.toAlgHom k R R').comp σ = σ'.comp (IsScalarTower.toAlgHom k R R') := by
  have hu : IsUnit ((IsScalarTower.toAlgHom k R R').comp σ s) := by
    simpa [hs] using IsLocalization.Away.algebraMap_isUnit (S := R') s
  let σ' : R' →ₐ[k] R' := IsLocalization.liftAlgHom (M := Submonoid.powers s)
    (f := (IsScalarTower.toAlgHom k R R').comp σ) fun y => by
      obtain ⟨n, hn⟩ := y.2
      rw [← hn, map_pow]
      exact hu.pow n
  have h (x : R) : σ' (algebraMap R R' x) = algebraMap R R' (σ x) :=
    IsLocalization.lift_eq _ x
  refine ⟨σ', IsLocalization.algHom_ext (Submonoid.powers s) (AlgHom.ext fun x => ?_), ?_,
    AlgHom.ext fun x => (h x).symm⟩
  · change σ' (σ' (algebraMap R R' x)) = algebraMap R R' x
    rw [h, h]
    exact congrArg (algebraMap R R') (DFunLike.congr_fun hσ x)
  · rw [h, hs, map_neg]

end Away

end LanglandsSatake

end
