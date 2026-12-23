import Canon.Lemmas.Supplements.WebsterWilliamson.FiniteAtlas
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.SpaceOpens
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.AffineCovers
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartMaps

/-!
# The weights of a Weil sheaf on a variety

Finitely many affine open parts cover a variety. If the inverse images of a Weil sheaf on these are
mixed, then so is the sheaf.

## Main results

* `RefinedNotions.exists_isOpenImmersion`: affine open neighbourhoods.
* `RefinedNotions.hasPointwiseWeights_of_points`: the weights of the sheaf.
-/

open AlgebraicGeometry CategoryTheory Functor Opposite WebsterWilliamson Weil QuotientStack
open FurtherNotions.WebsterWilliamson

noncomputable section

namespace RefinedNotions

section

variable {k : Type} [Field k]

/-- Every point of a scheme of finite type has an affine open neighbourhood. -/
theorem exists_isOpenImmersion {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] (x : X.left) :
    ∃ (A : CommAlgCat.{0} k) (_ : Algebra.FiniteType k A) (j : (algSpec (.of k)).obj (op A) ⟶ X),
      IsOpenImmersion j.left ∧ x ∈ Set.range j.left := by
  let 𝒰 := X.left.affineCover
  obtain ⟨i, v, hv⟩ := 𝒰.exists_eq x
  let u : Over.mk (𝒰.f i ≫ X.hom) ⟶ X := Over.homMk (𝒰.f i)
  obtain ⟨⟨A⟩, ⟨a⟩⟩ := essImage_algSpec.2 (inferInstanceAs (IsAffine (𝒰.X i)) :
    IsAffine (Over.mk (𝒰.f i ≫ X.hom)).left)
  have : IsIso a.hom.left := inferInstanceAs (IsIso ((Over.forget _).map a.hom))
  have h : LocallyOfFiniteType ((algSpec (.of k)).obj (op A)).hom := by
    rw [← Over.w a.hom]
    exact inferInstanceAs (LocallyOfFiniteType (a.hom.left ≫ 𝒰.f i ≫ X.hom))
  refine ⟨A, RingHom.finiteType_algebraMap.1 (HasRingHomProperty.Spec_iff.1 h), a.hom ≫ u,
    inferInstanceAs (IsOpenImmersion (a.hom.left ≫ 𝒰.f i)), ?_⟩
  obtain ⟨w, rfl⟩ := a.hom.left.surjective v
  exact ⟨w, hv⟩

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k}
  [∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (S.Group A)] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {O : Type} [CommRing O] [IsDomain O] [CharZero O]
  {V : WeilSystem S F O} {B : Set ℤ}

/-- The restriction of a Weil sheaf on a variety to an affine open part has the weights of the
inverse image. -/
theorem hasPointwiseWeights_restriction_of_ofPoint {A : Type} [CommRing A] [Algebra k A]
    {x : S.Points A} (hx : IsSmooth x) {U : OpenPart S} (hU : x ∈ U.1 A)
    (h : ∀ {C : Type} [CommRing C] [Algebra k C] (y : S.Points C), y ∈ U.1 C →
      ∃! f : A →ₐ[k] C, mapPoint f x = y)
    (hV : HasPointwiseWeights ((Weil.inverseImage F (isSmooth_ofPoint hx) O).obj V) B) :
    HasPointwiseWeights ((Weil.restriction F U O).obj V) B := by
  have hφ : IsIsomorphism (ofPoint (S := openSubstack U) ⟨x, hU⟩) := by
    refine fun C _ _ ↦ ⟨⟨fun _ _ _ ↦ rfl, fun g ↦ ⟨⟨⟩, ?_⟩⟩, fun f g hfg ↦ ?_, fun y ↦ ?_⟩
    · exact Subsingleton.elim (α := S.Group C) _ _
    · exact (h _ (OpenPart.map f hU)).unique rfl congr(($hfg).1).symm
    · obtain ⟨f, hf, -⟩ := h (C := C) y.1 y.2
      exact ⟨f, Subtype.ext hf⟩
  have hθ : (inverseMap hφ).IsSmooth := (isIsomorphism_inverseMap hφ).isEquivalence.isSmooth
  refine (hasPointwiseWeights_inverseImage hθ hV).of_iso
    ((restrictionComp (isSmooth_ofPoint hx) hθ (fun {C} _ _ y ↦ ?_) (fun C _ _ g ↦ ?_) O).app V)
  · exact congrArg Subtype.val ((Equiv.ofBijective _ (hφ C).2).apply_symm_apply y)
  · exact Subsingleton.elim (α := S.Group C) _ _

/-- **The weights of a Weil sheaf on a variety.** If the inverse images of a Weil sheaf on the affine
open parts of a variety are mixed with weights in `B`, then so is the sheaf. -/
theorem hasPointwiseWeights_of_points [S.IsAlgebraic] (hB : B.Nonempty)
    (hV : ∀ (A : Type) [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (x : S.Points A)
      (hx : IsSmooth x), HasPointwiseWeights
        ((Weil.inverseImage F (isSmooth_ofPoint hx) O).obj V) B) : HasPointwiseWeights V B := by
  obtain ⟨X, _, _, -, ⟨e⟩⟩ := IsAlgebraic.exists_space (S := S)
  have : CompactSpace (Spec (.of k)) := inferInstance
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  choose A hA j hj hx using exists_isOpenImmersion (X := X)
  choose U hU using fun x ↦ exists_complement_eq e
    (j x).left.isOpenEmbedding.isOpen_range.isClosed_compl
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ Set.range (j x).left)
    fun x ↦ (j x).left.isOpenEmbedding.isOpen_range.mem_nhds (hx x)
  have key (x : X.left) {L : Type} [Field L] [Algebra k L] {y : S.Points L} :
      y ∈ (U x).1 L ↔ schemePoint e y ⊥ ∈ Set.range (j x).left := by
    rw [← not_iff_not, ← mem_complement_iff e, hU]
    rfl
  refine hasPointwiseWeights_of_openCover hB (t.toList.map U) (fun T hT ↦ ?_) fun P hP ↦ ?_
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hT
    have := hA x
    have := hj x
    let z : S.Points (A x) := Supplements.WebsterWilliamson.schemePoint e (j x)
    have hz (p : PrimeSpectrum (A x)) : schemePoint e z p = (j x).left p :=
      congr(($((e.app (A x)).toEquiv.apply_symm_apply (j x))).left p)
    have hz' : IsSmooth z := Supplements.WebsterWilliamson.isSmooth_schemePoint e (j x)
    refine hasPointwiseWeights_restriction_of_ofPoint hz'
      (OpenPart.mem_of_forall_field fun L _ _ f ↦ (key x).2 ?_) (fun {C} _ _ y hy ↦ ?_)
        (hV (A x) _ hz')
    · rw [schemePoint_mapPoint, hz]
      exact ⟨_, rfl⟩
    · let y' : (algSpec (.of k)).obj (op (.of k C)) ⟶ X := e.hom.app (.of k C) y
      have hy' : Set.range y'.left ⊆ Set.range (j x).left := by
        rintro _ ⟨(p : PrimeSpectrum C), rfl⟩
        have := p.2
        obtain ⟨L, _, _, g, hg⟩ := exists_ker_eq k p.asIdeal
        have := (key x).1 (OpenPart.map g hy)
        rwa [schemePoint_mapPoint, show PrimeSpectrum.comap g.toRingHom ⊥ = p from
          PrimeSpectrum.ext hg] at this
      obtain ⟨f, hf⟩ := Supplements.WebsterWilliamson.exists_map_comp_eq hy'
      have h (g : A x →ₐ[k] C) : mapPoint g z = y ↔
          (algSpec (.of k)).map (CommAlgCat.ofHom g).op ≫ j x = y' := by
        rw [Supplements.WebsterWilliamson.mapPoint_schemePoint]
        exact (Equiv.eq_symm_apply _).symm
      exact ⟨f.hom, (h _).2 hf, fun g hg ↦ congrArg (·.hom)
        (Supplements.WebsterWilliamson.eq_of_map_comp_eq (((h g).1 hg).trans hf.symm))⟩
  · obtain ⟨x, hx, h⟩ := Set.mem_iUnion₂.1 (ht.ge (Set.mem_univ (schemePoint e P.point ⊥)))
    exact absurd ((key x).2 h) (hP _ (List.mem_map_of_mem (Finset.mem_toList.2 hx)))

end RefinedNotions
