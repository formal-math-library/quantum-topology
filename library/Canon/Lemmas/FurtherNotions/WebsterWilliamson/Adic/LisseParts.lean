import Canon.Lemmas.Supplements.WebsterWilliamson.FiniteAtlas
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.IntegralDescent
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.SpaceOpens
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.WeilComplexes
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.OpenConstancy
import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenPoints
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LocallyConstant
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.ZeroStalks

/-!
# Constructible complexes are lisse on an open part of every closed subvariety

Every irreducible closed subset of a variety has a nonempty open part where all cohomology sheaves
of a constructible complex are locally constant with finite stalks, in all schemes over the variety.

## Main definition

* `FurtherNotions.WebsterWilliamson.IsLisseOn`: the cohomology sheaves are locally constant on a part of
  the variety.

## Main results

* `WebsterWilliamson.IsConstantOver.of_isEtale`: a sheaf is constant, if it is so étale locally.
* `FurtherNotions.WebsterWilliamson.exists_isLisseOn`: the open part.
-/

open AlgebraicGeometry CategoryTheory DerivedCategory Limits Opposite TensorProduct
open WebsterWilliamson QuotientStack

noncomputable section

namespace WebsterWilliamson

open Weil

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [IsAlgClosure k F] {R : Type} [CommRing R]
  {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} {p : LisseEtale S F}

/-- A sheaf is constant over a subset, if it is so étale locally. -/
theorem IsConstantOver.of_isEtale {D : Set (PrimeSpectrum p.ring)}
    (h : ∀ x ∈ D, ∃ (q : LisseEtale S F) (f : q ⟶ p), LisseEtale.IsEtale f ∧
      x ∈ Set.range (spectrumMap f) ∧ IsConstantOver (spectrumMap f ⁻¹' D) K) :
    IsConstantOver D K := by
  intro P g hg hP
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨q, f, hf, ⟨T, hT⟩, hc⟩ := h _ hP
  obtain ⟨Q, a, b, e, -⟩ := P.exists_lift g hf T hT.symm
  have hD : spectrumMap (b ≫ f) Q.prime ∈ D := by rwa [← e, spectrumMap_prime]
  obtain ⟨_, Q₁, a₁, σ, -, h₁⟩ := hc.preimage b Q (𝟙 _) .id hD
  have e' (P' : GeometricPoint S F) (g' : P'.scheme ⟶ Q₁.scheme) :
      g' ≫ (a₁ ≫ a).1 ≫ g = (g' ≫ a₁.1 ≫ 𝟙 _) ≫ b ≫ f := by
    rw [← e, Category.comp_id]
    exact congrArg (g' ≫ ·) (Category.assoc a₁.1 a.1 g) |>.trans (Category.assoc _ _ _).symm
  have hmem {P' : GeometricPoint S F} {g' : P'.scheme ⟶ Q₁.scheme}
      (h : spectrumMap (g' ≫ (a₁ ≫ a).1 ≫ g) P'.prime ∈ D) :
      spectrumMap (g' ≫ a₁.1 ≫ 𝟙 _) P'.prime ∈ spectrumMap b ⁻¹' (spectrumMap f ⁻¹' D) := by
    rwa [e'] at h
  have h₂ := h₁ Q₁ (𝟙 _) (hmem (by rwa [Category.id_comp, spectrumMap_prime]))
  have h₃ : σ ≫ (valueTrans (𝟙 Q₁.scheme)).app K = σ ≫ germ K (𝟙 Q₁) :=
    congrArg (σ ≫ ·) ((congrArg (· ≫ germ K (𝟙 Q₁)) (K.obj.map_id _)).trans (Category.id_comp _))
  have : IsIso (σ ≫ germ K (a₁ ≫ a)) := isIso_comp_germ (a₁ ≫ a) (h₃ ▸ h₂)
  refine ⟨.of_surjective _ ((ConcreteCategory.isIso_iff_bijective _).1 this).2, Q₁, a₁ ≫ a,
    inv (σ ≫ germ K (a₁ ≫ a)) ≫ σ, by simp, fun P' g' hg' ↦ ?_⟩
  have := h₁ P' g' (hmem hg')
  rw [Category.assoc]
  infer_instance

/-- A sheaf is constant over a subset, if it is so on the parts of an open cover. -/
theorem IsConstantOver.of_isOpen {D : Set (PrimeSpectrum p.ring)}
    (h : ∀ x ∈ D, ∃ O, IsOpen O ∧ x ∈ O ∧ IsConstantOver (D ∩ O) K) : IsConstantOver D K :=
  .of_isEtale fun x hx ↦ by
    obtain ⟨O, hO, hxO, hc⟩ := h x hx
    obtain ⟨_, ⟨b, rfl⟩, hb, hb'⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hxO hO
    have : Algebra.Etale p.ring (Localization.Away b) := .of_isLocalizationAway b
    have hl := PrimeSpectrum.localization_away_comap_range (Localization.Away b) b
    exact ⟨_, p.ofEtaleMap (Localization.Away b), p.isEtale_ofEtaleMap _, hl.ge hb,
      (hc.preimage (p.ofEtaleMap (Localization.Away b))).mono fun T hT ↦ ⟨hT, hb' (hl.le ⟨T, rfl⟩)⟩⟩

end WebsterWilliamson

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

open Supplements.ModuleSystem in
/-- Every irreducible closed subset of a scheme over the stack has a nonempty open part where all
cohomology sheaves of a constructible complex are constant. -/
theorem exists_isConstantOver_homology [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E]
    (L : (Adic.constructibleComplex S F E).FullSubcategory) {p : LisseEtale S F}
    {Z : Set (PrimeSpectrum p.ring)} (hZ : IsClosed Z) (hZ' : IsIrreducible Z) :
    ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧ ∀ (j : ℤ) (m : ℕ),
      IsConstantOver (Z ∩ U) ((member S F E m).obj ((Plus.homologyFunctor _ j).obj L.obj)) := by
  let L' := (adicι S F E).mapDerivedPlus.obj L.obj
  have hL' := latticeComplex_mapDerivedPlus S F E L
  let i (j : ℤ) : (Plus.homologyFunctor _ j).obj L' ≅
    (adicι S F E).obj ((Plus.homologyFunctor _ j).obj L.obj) :=
      ((adicι S F E).mapDerivedPlusHomologyIso j).app L.obj
  obtain ⟨b, hb⟩ := exists_isLE hL'
  obtain ⟨a, ha⟩ : ∃ a, L'.IsGE a := by
    obtain ⟨a, ha⟩ := L'.property
    exact ⟨a, (L'.isGE_ι_obj_iff a).1 ha⟩
  have h (j : ℤ) := ObjectProperty.prop_of_iso (uniformSystem S F _) (i j)
    (cohomologyProperty_uniformSystem hL' j) p Z hZ hZ'
  choose U hU hU' hc using h
  refine ⟨⋂ j : Set.Icc a b, U j, isOpen_iInter_of_finite fun j ↦ hU j,
    nonempty_inter_iInter hZ' (fun j ↦ hU j) fun j ↦ hU' j, fun j m ↦ ?_⟩
  by_cases hj : j ∈ Set.Icc a b
  · exact (hc j (op m)).mono (Set.inter_subset_inter_right _
      (Set.iInter_subset (fun j : Set.Icc a b ↦ U j) ⟨j, hj⟩))
  · have hz : IsZero ((adicι S F E).obj ((Plus.homologyFunctor _ j).obj L.obj)) := by
      refine IsZero.of_iso ?_ (i j).symm
      obtain h | h := lt_or_ge j a
      · exact Plus.isZero_homology_of_isGE _ a j h
      · exact Plus.isZero_homology_of_isLE _ b j (not_le.1 fun h' : j ≤ b ↦ hj ⟨h, h'⟩)
    exact isConstantOver_of_isZero fun P _ _ ↦ (memberStalk P.toPoint (op m)).map_isZero hz

section

variable {X : Over (Spec (.of k))} (e : S.space ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj X)

/-- All cohomology sheaves of the complex `L` are locally constant with finite stalks on the part
`s` of the variety. -/
def IsLisseOn [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E]
    (L : (Adic.constructibleComplex S F E).FullSubcategory) (s : Set X.left) : Prop :=
  ∀ (j : ℤ) (m : ℕ) (p : LisseEtale S F), Weil.IsLocallyConstantOn
    ((Supplements.ModuleSystem.member S F E m).obj ((Plus.homologyFunctor _ j).obj L.obj))
      (schemePoint e p.point ⁻¹' s)

/-- The maps from schemes over the variety to the variety are compatible. -/
theorem schemePoint_spectrumMap [∀ (B : Type) [CommRing B] [Algebra k B], Subsingleton (S.Group B)]
    {p q : LisseEtale S F} (f : p ⟶ q) (T : PrimeSpectrum p.ring) :
    schemePoint e q.point (Weil.spectrumMap f T) = schemePoint e p.point T := by
  have h := f.translation_smul
  rw [Subsingleton.elim f.translation 1, one_smul] at h
  exact (schemePoint_mapPoint e f.algHom q.point T).symm.trans
    (congrArg (fun y : S.Points p.ring ↦ schemePoint e y T) h.symm)

/-- Near a point over an affine open subset `A` of the variety, a scheme over the variety has a map
to `A`. -/
theorem exists_hom_scheme [∀ (B : Type) [CommRing B] [Algebra k B], Subsingleton (S.Group B)]
    {A : CommAlgCat.{0} k} [Algebra.FiniteType k A] {j : (algSpec (.of k)).obj (op A) ⟶ X}
    [IsOpenImmersion j.left] (hy : IsSmooth (Supplements.WebsterWilliamson.schemePoint e j))
    {p : LisseEtale S F} {P : PrimeSpectrum p.ring}
    (hP : schemePoint e p.point P ∈ Set.range j.left) :
    ∃ (q : LisseEtale S F) (f : q ⟶ p), LisseEtale.IsEtale f ∧ P ∈ Set.range (Weil.spectrumMap f) ∧
      Nonempty (q ⟶ hy.scheme F) := by
  obtain ⟨y, hy'⟩ := (Supplements.WebsterWilliamson.schemePoint e (A := .of k p.ring)).surjective
    p.point
  have hyP (T : PrimeSpectrum p.ring) : schemePoint e p.point T = y.left T := by
    rw [← hy']
    exact congr(($(e.inv_hom_id_app (.of k p.ring)) y).left T)
  obtain ⟨_, ⟨b, rfl⟩, hb, hb'⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (a := P)
      (u := y.left ⁻¹' Set.range j.left) (Eq.subst (motive := (· ∈ Set.range j.left)) (hyP P) hP)
        (j.left.isOpenEmbedding.isOpen_range.preimage y.left.continuous)
  have : Algebra.Etale p.ring (Localization.Away b) := .of_isLocalizationAway b
  let l := IsScalarTower.toAlgHom k p.ring (Localization.Away b)
  have hl := PrimeSpectrum.localization_away_comap_range (Localization.Away b) b
  obtain ⟨g, hg⟩ := Supplements.WebsterWilliamson.exists_map_comp_eq (A := A)
    (B := .of k (Localization.Away b)) (j := j)
    (y := (algSpec (.of k)).map (CommAlgCat.ofHom l).op ≫ y) (by
      rintro _ ⟨z, rfl⟩
      exact hb' (hl.le ⟨z, rfl⟩))
  have h₁ : mapPoint g.hom (Supplements.WebsterWilliamson.schemePoint e j) =
      (p.ofEtale (Localization.Away b)).point :=
    (Supplements.WebsterWilliamson.mapPoint_schemePoint e g.hom j).trans
      ((congrArg (Supplements.WebsterWilliamson.schemePoint e) hg).trans
        ((Supplements.WebsterWilliamson.mapPoint_schemePoint e (A := .of k p.ring) l y).symm.trans
          (congrArg (mapPoint l) hy')))
  exact ⟨_, p.ofEtaleMap (Localization.Away b), p.isEtale_ofEtaleMap _, hl.ge hb,
    Supplements.WebsterWilliamson.nonempty_hom_scheme (F := F)
      (q := p.ofEtale (Localization.Away b)) (f := g.hom) hy h₁⟩

/-- A sheaf that is constant over a part `D` of an affine open subset `A` of the variety is constant
over the inverse image of `D` in every scheme over the variety. -/
theorem isConstantOver_preimage [∀ (B : Type) [CommRing B] [Algebra k B], Subsingleton (S.Group B)]
    {R : Type} [CommRing R] {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}
    {A : CommAlgCat.{0} k} [Algebra.FiniteType k A] {j : (algSpec (.of k)).obj (op A) ⟶ X}
    [IsOpenImmersion j.left] (hy : IsSmooth (Supplements.WebsterWilliamson.schemePoint e j))
    {D : Set X.left} (hD : D ⊆ Set.range j.left)
    (hK : IsConstantOver (p := hy.scheme F) (schemePoint e (hy.scheme F).point ⁻¹' D) K)
    (p : LisseEtale S F) : IsConstantOver (schemePoint e p.point ⁻¹' D) K := by
  refine IsConstantOver.of_isEtale fun P hP ↦ ?_
  obtain ⟨q, f, hf, hP', ⟨h⟩⟩ := exists_hom_scheme (F := F) e hy (hD hP)
  refine ⟨q, f, hf, hP', (hK.preimage h).mono fun T hT ↦ ?_⟩
  rw [Set.mem_preimage, Set.mem_preimage, schemePoint_spectrumMap] at hT ⊢
  exact hT

/-- **Every irreducible closed subset of the variety has a nonempty open part where the cohomology
sheaves of a constructible complex are locally constant.** -/
theorem exists_isLisseOn [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E]
    [∀ (B : Type) [CommRing B] [Algebra k B], Subsingleton (S.Group B)] [LocallyOfFiniteType X.hom]
    (L : (Adic.constructibleComplex S F E).FullSubcategory) {Z : Set X.left} (hZ : IsClosed Z)
    (hZ' : IsIrreducible Z) : ∃ W : Set X.left, IsOpen W ∧ (Z ∩ W).Nonempty ∧
      ∀ W' ⊆ W, IsOpen W' → IsLisseOn e L (Z ∩ W') := by
  obtain ⟨x, hx⟩ := hZ'.1
  obtain ⟨A, j, a, hj, rfl⟩ := exists_algSpec_isOpenImmersion x
  have h : LocallyOfFiniteType ((algSpec (.of k)).obj (op A)).hom := by
    rw [← Over.w j]
    infer_instance
  have : Algebra.FiniteType k A := RingHom.finiteType_algebraMap.1 (HasRingHomProperty.Spec_iff.1 h)
  have hy := Supplements.WebsterWilliamson.isSmooth_schemePoint e j
  let p := hy.scheme F
  have : IsNoetherianRing p.ring := Algebra.FiniteType.isNoetherianRing F (F ⊗[k] A)
  let f : A →+* p.ring := (Algebra.TensorProduct.includeRight : A →ₐ[k] F ⊗[k] A).toRingHom
  have hf : f.IsIntegral := by
    have h₁ : (algebraMap A (A ⊗[k] F)).IsIntegral := algebraMap_isIntegral_iff.2 inferInstance
    exact h₁.trans _ (Algebra.TensorProduct.comm k A F).toRingHom
      (RingHom.isIntegral_of_surjective _ (Algebra.TensorProduct.comm k A F).surjective)
  let Z₀ : Set (PrimeSpectrum A) := j.left ⁻¹' Z
  have hZ₀ : IsClosed Z₀ := hZ.preimage j.left.continuous
  have hZ₀' : IsIrreducible Z₀ := ⟨⟨a, hx⟩, hZ'.2.preimage j.left.isOpenEmbedding⟩
  obtain ⟨W₀, hW₀, hZW₀, hW⟩ := exists_isOpen_comap hf hZ₀ hZ₀'
    (q := fun D ↦ ∀ (i : ℤ) (m : ℕ), IsConstantOver D
      ((Supplements.ModuleSystem.member S F E m).obj ((Plus.homologyFunctor _ i).obj L.obj)))
    (fun C hC hC' ↦ exists_isConstantOver_homology L (p := p) hC hC')
    (fun D D' hD h i m ↦ (h i m).mono hD)
  have hc (i : ℤ) (m : ℕ) : IsConstantOver (PrimeSpectrum.comap f ⁻¹' (Z₀ ∩ W₀))
      ((Supplements.ModuleSystem.member S F E m).obj ((Plus.homologyFunctor _ i).obj L.obj)) :=
    .of_isOpen fun T hT ↦ (hW T hT).imp fun O hO ↦ ⟨hO.1, hO.2.1, hO.2.2 i m⟩
  have hp (T : PrimeSpectrum p.ring) : schemePoint e p.point T = j.left (PrimeSpectrum.comap f T) :=
    (schemePoint_mapPoint e _ _ T).trans
      congr(($(e.inv_hom_id_app A) j).left (PrimeSpectrum.comap f T))
  refine ⟨j.left '' W₀, j.left.isOpenEmbedding.isOpenMap _ hW₀, ?_, fun W' hW' hW'' i m q ↦ ?_⟩
  · obtain ⟨z, hz, hz'⟩ := hZW₀
    exact ⟨j.left z, hz, z, hz', rfl⟩
  · have hq : Continuous (schemePoint e q.point) :=
      (e.hom.app (.of k q.ring) q.point : _ ⟶ X).left.continuous
    refine IsConstantOver.isLocallyConstantOn (Z := schemePoint e q.point ⁻¹' Z)
      (hZ.preimage hq) (hW''.preimage hq) (isConstantOver_preimage e hy (D := Z ∩ W')
        (fun x hx ↦ Set.image_subset_range _ _ (hW' hx.2)) ((hc i m).mono fun T hT ↦ ?_) q)
    rw [Set.mem_preimage, hp] at hT
    obtain ⟨z, hz, hz'⟩ := hW' hT.2
    exact ⟨hT.1, j.left.isOpenEmbedding.injective hz' ▸ hz⟩

end

end FurtherNotions.WebsterWilliamson
