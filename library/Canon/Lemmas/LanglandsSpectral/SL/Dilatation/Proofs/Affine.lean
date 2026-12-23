import Canon.Lemmas.DerivedGeometry.MappingPrestack.OpenGluing
import Canon.Lemmas.DerivedGeometry.AffineMorphism.LeftFibration
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationPairs
import Canon.Lemmas.InfinityCat.LeftAdjointImageTransfer
import Canon.Lemmas.LanglandsSpectral.SL.Dilatation.Proofs.DilatationFamily
import Canon.Lemmas.LanglandsSpectral.SL.Dilatation.RestrictionInvariance

/-!
# Restriction to the Koszul algebra of a cycle is affine

For a corepresented left fibration `W` over the slice under a semifree algebra `R`, restriction of
sections to the slice under the Koszul algebra of a cycle of `R` is an affine morphism: above a
family the dilatation is universal.

## Main results

* `LanglandsSpectral.Dilatation.exists_isStronglyInitial_pullback_family`
* `LanglandsSpectral.isAffineMorphism_precomp_oddCell`: the theorem.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite Simplicial
  SimplicialCategory DerivedGeometry DerivedGeometry.CellExtension CommDGAlgCat
  CoherentNerve InfinityCat InfinityCat.KanExtensions InfinityCat.mappingFibration
  SSet.ArrowRetraction
open LanglandsSpectral.MappingFamilies

noncomputable section

namespace LanglandsSpectral.Dilatation

/-- Restriction of the ends along an identity is the identity. -/
theorem mappingFibration_precomp_id {S : SSet.{u}} (N W : Over S) :
    mappingFibration.precomp (𝟙 N) W = 𝟙 _ := by
  refine hom_ext_adjunctMap ?_
  have h := adjunctMap_precomp (𝟙 N) (𝟙 (mappingFibration N W))
  rw [Category.id_comp] at h
  rw [h]
  refine (congrArg (· ≫ adjunctMap _) ?_).trans (Category.id_comp _)
  refine triples_ext ?_ ?_ ?_
  · rw [endMap_point, Category.id_comp]
  · rw [endMap_arrow, Category.id_comp]
  · rw [endMap_end, Category.id_comp, Over.id_left, Category.comp_id]

variable {k : Type u} [CommRing k]

/-- Restriction along an identity of semifree algebras is the identity. -/
theorem restrictSlice_homOfMap_id (X : (semifreeAlgebras k).Obj) :
    restrictSlice (homOfMap (X := X) (Y := X) (𝟙 X.1)) = 𝟙 (underSlice X) := by
  have := mono_restrictSlice_of_surjective (A := X) (B := X) (𝟙 X.1) fun a => ⟨a, rfl⟩
  rw [← cancel_mono (restrictSlice (homOfMap (X := X) (Y := X) (𝟙 X.1))), Category.id_comp]
  exact restrictSlice_homOfMap_comp (X := X) (Y := X) (Z := X) (Category.id_comp _)

variable [Algebra ℚ k] {R : (semifreeAlgebras k).Obj} {g : zeroCycles R.1}
  {W : Over (underSlice R)}

/-- The slices under a semifree algebra form a quasicategory. -/
theorem quasicategory_underSlice (X : (semifreeAlgebras k).Obj) :
    SSet.Quasicategory (underSlice X) := by
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have hl := altSlice.leftFibrations_forget (SSet.const (vertexOf X) :
    (Δ[0] : SSet.{u + 1}) ⟶ SimplicialNerve (semifreeAlgebras k).Obj)
  have := hl.innerFibration
  exact SSet.quasicategory_of_innerFibration (altSlice.forget _)

/-- **The extensions of a family have a strongly initial one**, the dilatation. -/
theorem exists_isStronglyInitial_pullback_family {A : (semifreeAlgebras k).Obj} (ι : R.1 ⟶ A.1)
    (hV : SSet.leftFibrations (sliceOver ι).hom) {gA : zeroCycles A.1}
    (hι : zeroCyclesMap ι g = gA) {E : CellExtension R.1} (hW : SSet.leftFibrations W.hom)
    (ε : sliceOver (X := semifreeTotal E) E.incl ⟶ W)
    (hε : IsStronglyInitial (ε.left.app _ (sliceVertex (𝟙 (semifreeTotal E)))))
    {β : E.total ⟶ (oneCell gA.2.1 gA.2.2).total}
    (hβ : E.incl ≫ β = (ι ≫ discIncl gA) ≫ toKoszul gA)
    (σ : sliceOver ι ⟶ mappingFibration (koszulOver g) W)
    (hσ : koszulPairs ι hι ≫ familyEval σ =
      restrictSlice (homOfMap (X := semifreeTotal E) (Y := koszulCellObj A gA) β) ≫ ε.left) :
    ∃ c : (pullback (mappingFibration.precomp (quotientEnd g) W).left σ.left) _⦋0⦌,
      IsStronglyInitial c := by
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have := quasicategory_underSlice R
  have := mono_quotientEnd g
  obtain ⟨ψ, hψ₁, hψ₂⟩ := exists_extensionMap (A := A) (g := gA) hβ
  have := isIso_discPairs (X := semifreeTotal (extension hβ)) (ι ≫ (extension hβ).incl)
    (zeroCyclesMap_comp_eq hι)
  obtain ⟨φ, hφ⟩ : ∃ φ : pullback (sliceOver (X := semifreeTotal (extension hβ))
        (ι ≫ (extension hβ).incl)).hom (discOver g).hom ⟶ W.left,
      discPairs (X := semifreeTotal (extension hβ)) (ι ≫ (extension hβ).incl)
          (zeroCyclesMap_comp_eq hι) ≫ φ =
        restrictSlice (homOfMap (X := semifreeTotal E) (Y := extensionDisc gA (extension hβ))
          (fromCells (isSplitQuotient_toKoszul gA) E hβ ≫ ψ)) ≫ ε.left :=
    ⟨_, IsIso.hom_inv_id_assoc _ _⟩
  have h₁ := extensionFamily_hom ι hι ε hβ hψ₁ hφ
  have h₂ := extensionFamily_pairsEnd ι hι ε hβ hψ₁ hφ hσ
  refine exists_isStronglyInitial_pullback_precomp (quotientEnd g) σ hW hV
    (sliceOverMap (Y := semifreeTotal (extension hβ)) ι (extension hβ).incl)
    (leftFibrations_restrictSlice_incl (R := A) (extension hβ))
    (isStronglyInitial_sliceVertex_id (semifreeTotal (extension hβ))) φ h₁ h₂ fun v => ?_
  obtain ⟨E', e, he⟩ := exists_cellModel (R := A) v
  have hwe := isWeakEquivalence_extensionMap (A := A) (X := semifreeTotal E')
    (gX := zeroCyclesMap E'.incl gA) ι hι E'.incl rfl ε hβ hψ₁ hφ hσ hW hε hψ₂ h₁ h₂
  refine ⟨sliceOver (X := semifreeTotal E') (ι ≫ E'.incl),
    sliceOverMap (Y := semifreeTotal E') ι E'.incl, sliceVertex (𝟙 (semifreeTotal E')), ?_, ?_,
    ⟨e.ofEq ?_ rfl, isInvertibleEdge_ofEq he _ _⟩, hwe⟩
  · change SSet.leftFibrations (restrictSlice _)
    rw [← restrictSlice_homOfMap_comp (X := R) (Y := A) (Z := semifreeTotal E') rfl]
    exact MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
      (leftFibrations_restrictSlice_incl (R := A) E') hV
  · rw [← SSet.yonedaEquiv_symm_zero]
    exact (isStronglyInitial_sliceVertex_id (semifreeTotal E')).leftAnodyne
  · exact ((restrictSlice_sliceVertex _ _).trans (congrArg sliceVertex (Category.comp_id _))).symm

/-- Restriction from the disc to the Koszul algebra is affine. -/
theorem isAffineMorphism_precomp_quotientEnd (hW : SSet.leftFibrations W.hom) {w : W.left _⦋0⦌}
    (hw : IsStronglyInitial w) :
    IsAffineMorphism (mappingFibration.precomp (quotientEnd g) W).left := by
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  have := quasicategory_underSlice R
  have := mono_quotientEnd g
  have hM := mappingFibration.leftFibrations_hom (N := koszulOver g) hW
  have := hM.innerFibration
  have : SSet.Quasicategory (mappingFibration (koszulOver g) W).left :=
    SSet.quasicategory_of_innerFibration (mappingFibration (koszulOver g) W).hom
  obtain ⟨E, ε, hε⟩ := exists_sliceModel hW hw
  refine isAffineMorphism_iff_forall_underObjects.2 fun y => ?_
  obtain ⟨E₀, σ, e, he⟩ := exists_map_sliceOver hM y
  let A : (semifreeAlgebras k).Obj := semifreeTotal E₀
  let ι : R.1 ⟶ A.1 := E₀.incl
  let gA : zeroCycles A.1 := zeroCyclesMap ι g
  let v : R.1 ⟶ (oneCell gA.2.1 gA.2.2).total := (ι ≫ discIncl gA) ≫ toKoszul gA
  let χ := koszulPairs (g := g) (X := A) (gX := gA) ι rfl
  have : IsIso χ := isIso_koszulPairs (g := g) (X := A) (gX := gA) ι rfl
  have hv : χ ≫ pullback.snd _ _ ≫ (koszulOver g).hom =
      restrictSlice (homOfMap (X := R) (Y := koszulCellObj A gA) v) := by
    rw [← Category.assoc, show χ ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ _]
    refine restrictSlice_homOfMap_comp (X := R) (Y := koszulCellObj R g) (Z := koszulCellObj A gA)
      ?_
    exact (incl_oneCellMap ι g.2.1 g.2.2 gA.2.1 gA.2.2 _).trans
      ((congrArg (ι ≫ ·) (discIncl_toKoszul gA).symm).trans (Category.assoc _ _ _).symm)
  have hξ : (χ ≫ familyEval σ) ≫ W.hom =
      restrictSlice (homOfMap (X := R) (Y := koszulCellObj A gA) v) := by
    rw [Category.assoc, familyEval_hom, hv]
  obtain ⟨β, H, hβ, h₀, h₁, hH⟩ :=
    exists_restrictSlice_homotopic (K := koszulCellObj A gA) hW ε hε _ hξ
  let ξ' := restrictSlice (homOfMap (X := semifreeTotal E) (Y := koszulCellObj A gA) β) ≫ ε.left
  have hξ' : (inv χ ≫ ξ') ≫ W.hom =
      pullback.snd (sliceOver (X := A) ι).hom (koszulOver g).hom ≫ (koszulOver g).hom := by
    rw [Category.assoc, IsIso.inv_comp_eq, hv]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w ε)).trans ?_)
    exact restrictSlice_homOfMap_comp (X := R) (Y := semifreeTotal E) (Z := koszulCellObj A gA) hβ
  have hV : SSet.leftFibrations (sliceOver (X := A) ι).hom := leftFibrations_restrictSlice_incl E₀
  obtain ⟨σ', hσ'⟩ := exists_uncurry_eq hV (Over.homMk (inv χ ≫ ξ') hξ' :
    Over.mk (pullback.snd (sliceOver (X := A) ι).hom (koszulOver g).hom ≫ (koszulOver g).hom) ⟶ W)
  have hF : familyEval σ' = inv χ ≫ ξ' := congrArg CommaMorphism.left hσ'
  obtain ⟨e', he'⟩ := exists_invertibleEdge_of_familyEval hV hW σ' σ ((inv χ ▷ Δ[1]) ≫ H)
    (by rw [SSet.ι₀_comp_assoc, h₀, hF]) (by rw [SSet.ι₁_comp_assoc, h₁, IsIso.inv_hom_id_assoc])
    (by rw [Category.assoc, hH, whiskerRight_fst_assoc, ← hv, IsIso.inv_hom_id_assoc])
    (sliceVertex (𝟙 A))
  obtain ⟨d, hd⟩ := exists_invertible_composite_edge he' he
  refine exists_isStronglyInitial_underObjects_of_pullback (leftFibrations_precomp _ hW) hM
    (σ := σ'.left) (by rw [Over.w σ']; exact hV) (isStronglyInitial_sliceVertex_id A) ?_ d hd
  exact exists_isStronglyInitial_pullback_family (A := A) ι hV rfl hW ε hε hβ σ'
    (by rw [hF]; exact IsIso.hom_inv_id_assoc χ ξ')

/-- Restriction to the disc is affine. -/
theorem isAffineMorphism_precomp_discOver (hW : SSet.leftFibrations W.hom) :
    IsAffineMorphism (mappingFibration.precomp
      (Over.homMk (discOver g).hom (Category.comp_id _) : discOver g ⟶ Over.mk (𝟙 _)) W).left := by
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  have := quasicategory_underSlice R
  have := quasicategory_underSlice (discObj R g)
  have hN : SSet.leftFibrations (discOver g).hom := by
    have h := leftFibrations_restrictSlice_incl (R := semifreeTotal (variableCell R.1)) (discCell g)
    have := MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ h
      (leftFibrations_restrictSlice_incl (R := R) (variableCell R.1))
    rwa [restrictSlice_homOfMap_comp (X := R) (Y := semifreeTotal (variableCell R.1))
      (Z := discObj R g) rfl] at this
  have hb : IsStronglyInitial ((discOver g).hom.app _ (sliceVertex (𝟙 (discObj R g)))) := by
    obtain ⟨e, he⟩ := exists_edge_sliceVertex
      (homOfMap (X := discObj R g) (Y := R) (collapse g))
    have hi : IsInvertibleEdge e := by
      have hl := altSlice.leftFibrations_forget (SSet.const (vertexOf (discObj R g)) :
        (Δ[0] : SSet.{u + 1}) ⟶ SimplicialNerve (semifreeAlgebras k).Obj)
      refine (isInvertibleEdge_iff_edge e).2 (hl.isInvertibleEdge_of_map ?_)
      rw [he]
      exact (isInvertibleEdge_iff_edge _).1 ((isHomologyBijective_of_surjective (collapse g)
        (surjective_collapse g) (collapse_exists_primitive g)).isInvertibleEdge_algebraEdge
          (R := discObj R g) (S := R))
    obtain ⟨I⟩ := hi.nonempty_invStruct
    have J : (e.map (discOver g).hom).InvStruct := I.map _
    refine IsStronglyInitial.of_invStruct ?_ (e := J.inv) ⟨_, J.invHomId, J.homInvId⟩
    change IsStronglyInitial ((restrictSlice _).app _ _)
    rw [restrictSlice_sliceVertex, homOfMap_comp_eq (X := R) (Y := discObj R g) (Z := R)
      (discIncl_collapse g), homOfMap_id]
    exact isStronglyInitial_sliceVertex_id R
  have ht := trivialFibrations_of_isStronglyInitial hN
    (isStronglyInitial_sliceVertex_id (discObj R g)) hb
  let t : discOver g ⟶ Over.mk (𝟙 (underSlice R)) :=
    Over.homMk (discOver g).hom (Category.comp_id _)
  have hr : restrictSlice (homOfMap (X := discObj R g) (Y := R) (collapse g)) ≫
      (discOver g).hom = 𝟙 _ :=
    (restrictSlice_homOfMap_comp (X := R) (Y := discObj R g) (Z := R)
      (discIncl_collapse g)).trans (restrictSlice_homOfMap_id R)
  let r : Over.mk (𝟙 (underSlice R)) ⟶ discOver g := Over.homMk _ hr
  have hrt : r ≫ t = 𝟙 _ := Over.OverMorphism.ext hr
  have hp := rlp_precomp_of_retraction r t hrt ht hW
  have hσ : (mappingFibration.precomp t W).left ≫ (mappingFibration.precomp r W).left = 𝟙 _ := by
    rw [← Over.comp_left, ← precomp_comp', hrt, mappingFibration_precomp_id, Over.id_left]
  have h₁ := mappingFibration.leftFibrations_hom (N := discOver g) hW
  have h₂ := mappingFibration.leftFibrations_hom (N := Over.mk (𝟙 (underSlice R))) hW
  have := h₁.innerFibration
  have := h₂.innerFibration
  have : SSet.Quasicategory (mappingFibration (discOver g) W).left :=
    SSet.quasicategory_of_innerFibration (mappingFibration (discOver g) W).hom
  have : SSet.Quasicategory (mappingFibration (Over.mk (𝟙 (underSlice R))) W).left :=
    SSet.quasicategory_of_innerFibration (mappingFibration (Over.mk (𝟙 (underSlice R))) W).hom
  exact isAffineMorphism_of_section hp hσ

end Dilatation

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R A : (semifreeAlgebras k).Obj}

open Dilatation in
/-- **Restriction to an odd cell is affine.**  For a corepresented left fibration `W` over the
slice under `R` and an odd cell `A` of `R` on a cycle, restriction of sections to the slice under
`A` is affine. -/
theorem isAffineMorphism_precomp_oddCell {g : zeroCycles R.1} {i : R.1 ⟶ A.1}
    {e : A.1.obj.carrier} (he : IsOddCell i.hom g.1 e) {W : Over (underSlice R)}
    (hW : SSet.leftFibrations W.hom) {w : W.left _⦋0⦌} (hw : IsStronglyInitial w) :
    IsAffineMorphism (mappingFibration.precomp (Over.homMk (U := Over.mk
      (restrictSlice (homOfMap i))) (V := Over.mk (𝟙 _)) (restrictSlice (homOfMap i))
        (Category.comp_id _)) W).left := by
  have := quasicategory_underSlice R
  have hqc : ∀ N : Over (underSlice R), SSet.Quasicategory (mappingFibration N W).left :=
    fun N =>
      have := (mappingFibration.leftFibrations_hom (N := N) hW).innerFibration
      SSet.quasicategory_of_innerFibration (mappingFibration N W).hom
  let κ : (koszulCellObj R g).1 ≅ A.1 := oneCellIso he
  have hκ := incl_oneCellIso he
  let γ : Over.mk (restrictSlice (homOfMap i)) ⟶ koszulOver g :=
    Over.homMk (restrictSlice (homOfMap (X := koszulCellObj R g) (Y := A) κ.hom))
      (restrictSlice_homOfMap_comp (X := R) (Y := koszulCellObj R g) hκ)
  let γ' : koszulOver g ⟶ Over.mk (restrictSlice (homOfMap i)) :=
    Over.homMk (restrictSlice (homOfMap (X := A) (Y := koszulCellObj R g) κ.inv))
      (restrictSlice_homOfMap_comp (X := R) (Y := A) ((Iso.comp_inv_eq κ).2 hκ.symm))
  have h₁ : γ ≫ γ' = 𝟙 _ := Over.OverMorphism.ext
    ((restrictSlice_homOfMap_comp (X := A) (Y := koszulCellObj R g) (Z := A) κ.inv_hom_id).trans
      (restrictSlice_homOfMap_id A))
  have h₂ : γ' ≫ γ = 𝟙 _ := Over.OverMorphism.ext
    ((restrictSlice_homOfMap_comp (X := koszulCellObj R g) (Y := A) (Z := koszulCellObj R g)
      κ.hom_inv_id).trans (restrictSlice_homOfMap_id _))
  have hγ : IsIso (mappingFibration.precomp γ W).left :=
    ⟨(mappingFibration.precomp γ' W).left,
      by rw [← Over.comp_left, ← precomp_comp', h₂, mappingFibration_precomp_id, Over.id_left],
      by rw [← Over.comp_left, ← precomp_comp', h₁, mappingFibration_precomp_id, Over.id_left]⟩
  have e : (Over.homMk (U := Over.mk (restrictSlice (homOfMap i))) (V := Over.mk (𝟙 _))
      (restrictSlice (homOfMap i)) (Category.comp_id _)) = γ ≫ quotientEnd g ≫
        (Over.homMk (discOver g).hom (Category.comp_id _) : discOver g ⟶ Over.mk (𝟙 _)) :=
    Over.OverMorphism.ext ((congrArg (_ ≫ ·) (Over.w (quotientEnd g))).trans (Over.w γ)).symm
  rw [e, precomp_comp', precomp_comp', Over.comp_left, Over.comp_left]
  exact ((isAffineMorphism_precomp_discOver hW).comp
    (isAffineMorphism_precomp_quotientEnd hW hw)).comp
      (isAffineMorphism_of_iso (asIso (mappingFibration.precomp γ W).left))

end LanglandsSpectral
