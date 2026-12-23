import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.InfinityCat.UnitTransformation
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.PresentableLimits.OverObjects
import Canon.Lemmas.InfinityCat.Proofs.RightAdjointGeneratorComparison
import Canon.Lemmas.InfinityCat.Stable.ExactAdjoint
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Canon.Lemmas.LanglandsStatement.CorepresentedFunctors
import Canon.Lemmas.LanglandsStatement.RightAdjointOn
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.CorepresentedLinear
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.HalfTwistedAction
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.TensorLinear
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.TensorTransformation
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.TwistedCohomologyField
import Canon.Lemmas.LanglandsStatement.Whittaker.TwistedCohomologyExists

/-!
# Corepresenting a coefficient by a universal arrow

Let `f : Y ⟶ Z` be a map to the crystals on the gerbe of square roots, `Q` pullback along `f` of
half-twisted sheaves, and `c` right adjoint on the values of `Q` to `V ↦ π^* V ⊗ y`.  If a
compact half-twisted `A` receives a universal arrow from `y` to `Q`, then `c` is corepresented
by `A`: the arrow extends to a transformation from `π^* V ⊗ y` to `Q (π^* V ⊗ A)`, universal at
the ground ring, so the right adjoint of `V ↦ π^* V ⊗ A` is `c`.

See more: Gaitsgory and others, *Proof of the geometric Langlands conjecture I*, Section 1.3.

## Main results

* `LanglandsStatement.isCompactlyCorepresented_of_isUniversalArrow`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.Adjunction

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- A right adjoint between stable quasicategories preserves pushouts and zero objects. -/
theorem preservesPushouts_and_zero_of_stable (adj : InfinityCat.Adjunction F G)
    (hC : IsStableCategory C.obj) (hD : IsStableCategory D.obj)
    (hspan : HasColimitsOfShape (squareSpan.{u} : SSet.{u}) D.obj) :
    PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) G.hom ∧
      ∀ d, IsZeroVertex D.obj d → IsZeroVertex C.obj (G.hom.app _ d) := by
  have := hC.quasicategory
  have := hD.quasicategory
  obtain ⟨z, hz⟩ := hD.exists_zero
  obtain ⟨z', hz'⟩ := hC.exists_zero
  refine ⟨fun h x hh => ?_, fun d hd =>
    isZeroVertex_of_isStronglyInitial hC.exists_zero (adj.isStronglyInitial_app_of_zero hd hz')⟩
  exact (isRightExact_iff_isColimitCocone G.hom).1 (adj.isRightExact_of_pullback_iff_pushout hz hz'
    (isPullbackSquare_iff_isPushoutSquare_of_stable hC)
    (isPullbackSquare_iff_isPushoutSquare_of_stable hD) hspan) _ h x hh

end InfinityCat.Adjunction

namespace InfinityCat

/-- A universal arrow, moved along isomorphisms at both ends, still induces bijections of
morphisms of homotopy categories. -/
theorem IsUniversalArrow.exists_bijective_of_iso {H Y : SSet.QCat.{u}} {Q : H ⟶ Y}
    {y y' : Y.obj _⦋0⦌} {a a' : H.obj _⦋0⦌} {e : Edge y (Q.hom.app _ a)}
    (he : IsUniversalArrow Q.hom e) (f : Edge y' y)
    (hf : IsIso (HomotopyCategory.homMk f.toTruncated)) (i : Edge a' a)
    (hi : IsIso (HomotopyCategory.homMk i.toTruncated)) :
    ∃ φ : HomotopyCategory.mk (V := (truncation 2).obj Y.obj) y' ⟶
        (HoCat.functor Q).obj (HomotopyCategory.mk a'),
      ∀ d : H.obj _⦋0⦌, Function.Bijective fun g : HomotopyCategory.mk a' ⟶
        HomotopyCategory.mk (V := (truncation 2).obj H.obj) d => φ ≫ (HoCat.functor Q).map g := by
  have := H.property
  have := Y.property
  let j := asIso (HomotopyCategory.homMk i.toTruncated)
  let q := asIso (HomotopyCategory.homMk f.toTruncated)
  refine ⟨q.hom ≫ HomotopyCategory.homMk e.toTruncated ≫ (HoCat.functor Q).map j.inv, fun d => ?_⟩
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp
    ((q.symm.homFromEquiv).bijective.comp
      ((IsUniversalArrow.bijective_homMk he d).comp (j.symm.homCongr (Iso.refl _)).symm.bijective))
  simp [q, j]
  erw [Category.assoc]
  rfl

end InfinityCat

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- Tensoring a sheaf with pullbacks of complexes preserves small colimits, the sheaves forming
a presentably symmetric monoidal infinity-category. -/
theorem preservesSmallColimits_of_isTensorWith_pullback [Quasicategory (DGAlgebra k)]
    {Y : Prestack k} (hY : (Prestack.qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k)
      Y).IsPresentablySymmetricMonoidal.{u})
    {y : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {Ψ : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ Prestack.QCoh Y}
    (hT : IsTensorWith y (Prestack.underlyingPullback (Prestack.toPoint Y)) Ψ) :
    SSet.PreservesSmallColimits.{u} Ψ := by
  let C := Prestack.qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) Y
  have := (Prestack.isStableCategory_qcoh Y).quasicategory
  have := (Prestack.isStableCategory_qcoh (Prestack.point k)).quasicategory
  obtain ⟨_, hP⟩ := hY.1
  have hcoc : ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n)),
      HasColimitsOfShape K (Prestack.QCoh Y : SSet.{u + 1}) := fun K hK p => by
    exact hasColimitsOfShape_of_isCocomplete hP.1 hK p
  obtain ⟨T, hT'⟩ := C.exists_isTensorProduct_of_isPresentable
  have e := (hT.areNaturallyEquivalent_lift C.isSymmetricMonoidal hT').symm
  refine preservesSmallColimits_of_areNaturallyEquivalent hcoc
    (PresentableObj.preservesSmallColimits_comp
      (Prestack.preservesSmallColimits_underlyingPullback_field (Prestack.toPoint Y))
      ((hY.2 T hT').1 y)) ?_
  simpa only [← Category.assoc, comp_lift, Category.comp_id, comp_const] using e

variable {X : ClassicalPrestack k} {L : StackLine X}

omit [CharZero k] in
/-- Maps of prestacks commute with the maps to the point. -/
theorem comp_toPoint_eq {Y Z : Prestack k} (f : Y ⟶ Z) :
    f ≫ Prestack.toPoint Z = Prestack.toPoint Y :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w f.hom))

/-- Tensoring a half-twisted crystal with pullbacks of complexes lands in half-twisted
crystals. -/
theorem exists_isTensorWith_halfTwisted [Quasicategory (DGAlgebra k)]
    (hC : (Prestack.qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k)
      (squareRootGerbe L).deRham).IsPresentablySymmetricMonoidal.{u})
    (A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) :
    ∃ Ψ : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ halfTwisted L,
      IsTensorWith A.1
        (Prestack.underlyingPullback (Prestack.toPoint (squareRootGerbe L).deRham))
        (Ψ ≫ (halfTwisted L).ι) := by
  let Z := (squareRootGerbe L).deRham
  let C := Prestack.qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) Z
  have := (Prestack.isStableCategory_qcoh Z).quasicategory
  obtain ⟨U, hU⟩ := exists_isTensorWith C.isSymmetricMonoidal A.1
    (Prestack.underlyingPullback (Prestack.toPoint Z))
  obtain ⟨T, hT⟩ := C.exists_isTensorProduct_of_isPresentable
  obtain ⟨h, h₀, h₁, hh⟩ := (hU.areNaturallyEquivalent_lift C.isSymmetricMonoidal hT).symm
  have hmem : ∀ v, U.app _ v ∈ (halfTwisted L).obj (op ⦋0⦌) := fun v => by
    refine mem_halfTwisted_of_invertibleEdge (MapEdge.component h h₀ h₁ v)
      (isInvertibleEdge_of_edge_eq
        (f := Edge.mk' (yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h))) rfl (hh v)) ?_
    have e : (lift (Prestack.underlyingPullback (Prestack.toPoint Z)) (SSet.const A.1) ≫ T).app
        (op ⦋0⦌) v = T.app _ ((Prestack.underlyingPullback (Prestack.toPoint Z)).app _ v, A.1) :=
      congrArg (T.app (op ⦋0⦌)) (Prod.ext rfl (SSet.const_app_vertex A.1 v))
    rw [e]
    exact mem_halfTwisted_tensor (fun _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ =>
      mem_halfTwisted_of_isPullbackSquare L h₁ h₂ h₃ h₄) hT (hC.2 T hT) v A.2
  refine ⟨Subcomplex.lift U (range_le_fullSubcomplex (P := {G | ∀ e ∈ negLoops L,
    Prestack.IsNegatedBy Z G e}) U fun v => (vertex_mem_fullSubcomplex_iff _).1 (hmem v)), ?_⟩
  exact (Subcomplex.lift_ι U _).symm ▸ hU

/-- **A universal arrow from the untwisted sheaf to a compact half-twisted crystal corepresents
the coefficient.** -/
theorem isCompactlyCorepresented_of_isUniversalArrow [Quasicategory (DGAlgebra k)]
    (hC : (Prestack.qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k)
      (squareRootGerbe L).deRham).IsPresentablySymmetricMonoidal.{u})
    {Y : Prestack k} (hY : (Prestack.qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k)
      Y).IsPresentablySymmetricMonoidal.{u})
    (f : Y ⟶ (squareRootGerbe L).deRham)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    {y : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {Ψ : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ Prestack.QCoh Y}
    (hT : IsTensorWith y (Prestack.underlyingPullback (Prestack.toPoint Y)) Ψ)
    (hR : IsRightAdjointOn Ψ ((halfTwisted L).ι ≫ Prestack.underlyingPullback f) c)
    {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    (hA : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} A)
    {e : Edge y (((halfTwisted L).ι ≫ Prestack.underlyingPullback f).app _ A)}
    (he : IsUniversalArrow ((halfTwisted L).ι ≫ Prestack.underlyingPullback f) e) :
    IsCompactlyCorepresented c := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  let Z := (squareRootGerbe L).deRham
  have hst := isStableCategory_halfTwisted L
  have hstY := Prestack.isStableCategory_qcoh Y
  have hstP := Prestack.isStableCategory_qcoh (Prestack.point k)
  have := hst.quasicategory
  have := hstY.quasicategory
  have := hstP.quasicategory
  have := (Prestack.isStableCategory_qcoh Z).quasicategory
  obtain ⟨ΨA, hA'⟩ := exists_isTensorWith_halfTwisted hC A
  let P : SSet.QCat.{u + 1} :=
    ⟨(Prestack.QCoh (Prestack.point k) : SSet.{u + 1}), hstP.quasicategory⟩
  let H : SSet.QCat.{u + 1} := ⟨(halfTwisted L : SSet.{u + 1}), hst.quasicategory⟩
  let YQ : SSet.QCat.{u + 1} := ⟨(Prestack.QCoh Y : SSet.{u + 1}), hstY.quasicategory⟩
  let F₁ : P ⟶ H := ObjectProperty.homMk ΨA
  let F₂ : P ⟶ YQ := ObjectProperty.homMk Ψ
  let Q : H ⟶ YQ := ObjectProperty.homMk ((halfTwisted L).ι ≫ Prestack.underlyingPullback f)
  -- the right adjoints
  have hP := Prestack.isPresentable_qcoh_point (k := k) inferInstance
  obtain ⟨_, hpH⟩ := exists_isPresentable_halfTwisted L hC.1
  obtain ⟨_, hpY⟩ := hY.1
  obtain ⟨G₁, ⟨adj₁⟩⟩ := exists_adjunction_of_overObjects F₁ fun d =>
    exists_isStronglyFinal_overObjects hP (hasSmallFillers_of_locallySmall hpH.2.1) ΨA
      ((preservesSmallColimits_iff _).1 (preservesSmallColimits_of_isTensorWith hC A hA')) d
  obtain ⟨G₂, ⟨adj₂⟩⟩ := exists_adjunction_of_overObjects F₂ fun d =>
    exists_isStronglyFinal_overObjects hP (hasSmallFillers_of_locallySmall hpY.2.1) Ψ
      ((preservesSmallColimits_iff _).1 (preservesSmallColimits_of_isTensorWith_pullback hY hT)) d
  have hcH : SSet.IsCocomplete.{u} H.obj := isCocomplete_halfTwisted L
  have hcY : SSet.IsCocomplete.{u} YQ.obj := Prestack.isCocomplete_qcoh Y
  obtain ⟨hG₁, hG₁₀⟩ := adj₁.preservesPushouts_and_zero_of_stable hstP hst
    (hasColimitsOfShape_of_isCocomplete hcH fun _ => inferInstance)
  obtain ⟨hG₂, hG₂₀⟩ := adj₂.preservesPushouts_and_zero_of_stable hstP hstY
    (hasColimitsOfShape_of_isCocomplete hcY fun _ => inferInstance)
  have hQ : SSet.PreservesSmallColimits.{u} Q.hom :=
    PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_halfTwisted_ι L)
      (Prestack.preservesSmallColimits_underlyingPullback_field f)
  -- the transformation
  have hA'' : IsTensorWith (Q.hom.app _ A) (Prestack.underlyingPullback (Prestack.toPoint Y))
      (F₁ ≫ Q).hom := by
    have h := hA'.pullback hq f
    rwa [← Prestack.underlyingPullback_comp, comp_toPoint_eq, Category.assoc] at h
  let o := Prestack.structureSheaf (Prestack.point k)
  have ho : IsUnitVertex (Prestack.qcohProj Y)
      ((Prestack.underlyingPullback (Prestack.toPoint Y)).app _ o).1 := by
    rw [show (Prestack.underlyingPullback (Prestack.toPoint Y)).app _ o = Prestack.structureSheaf Y
      from Subtype.ext (Prestack.pullback_structureSheaf (Prestack.toPoint Y))]
    exact Prestack.isUnitVertex_structureSheaf Y
  obtain ⟨e₂, he₂⟩ := exists_invertibleEdge_of_isTensorWith hT
  obtain ⟨e₁, he₁⟩ := exists_invertibleEdge_of_isTensorWith hA'
  obtain ⟨i₁, hi₁⟩ := exists_isIso_homMk_halfTwisted (a := ΨA.app _ o) (b := A) e₁ he₁
  obtain ⟨φ, hφ⟩ := IsUniversalArrow.exists_bijective_of_iso (Q := Q) he
    (y' := F₂.hom.app _ o) e₂ ((isInvertibleEdge_iff_isIso_class e₂).1 he₂) i₁ hi₁
  obtain ⟨θ, θ₀, θ₁, hθ⟩ := IsTensorWith.exists_transformation (P := P) (F := F₂) (G := F₁ ≫ Q)
    (Prestack.isSymmetricMonoidal_qcohProj hq Y) hT hA'' ho φ
  have hQ₂ : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u + 1}) (Q.hom ≫ G₂.hom) := fun h x hh => by
    rw [← Category.assoc]
    exact hG₂ _ _ ((preservesSmallColimits_iff _).1 hQ _ (fun _ => inferInstance) h x hh)
  have key := adj₁.areNaturallyEquivalent_of_bijective_on_generator.{u} adj₂ hstP hst
    (hasColimitsOfShape_of_isCocomplete hcH fun _ => inferInstance) hG₁ hG₁₀ hQ₂
    (fun d hd => hG₂₀ _ (isZeroVertex_app_of_preservesSmallColimits hQ hstY.exists_zero hd))
    θ θ₀ θ₁ Prestack.isCompactGenerator_structureSheaf_point fun d => by
      rw [hθ]
      exact hφ d
  have hc := (isRightAdjointOn_iff adj₂ Q.hom c).1 hR
  refine ⟨A, ΨA, hA, hA', (isRightAdjointOn_iff adj₁ (𝟙 _) c).2 ?_⟩
  have : Quasicategory P.obj := P.property
  simpa only [Category.id_comp] using hc.trans key.symm

end LanglandsStatement

end
