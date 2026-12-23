import Canon.Lemmas.DerivedGeometry.Cells.PolynomialExtension
import Canon.Lemmas.DerivedGeometry.DGModule.TensorPolynomial
import Canon.Lemmas.DerivedGeometry.DGModule.UnitScalars
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityCat.RightAdjointValueRetract
import Canon.Lemmas.LanglandsTheory.RankOne.PointValueUnit
import Canon.Lemmas.LanglandsStatement.TwistedCohomologyLaws
import Canon.Lemmas.FurtherNotions.PointModules.BaseChange

/-!
# Values of the twisted cohomology

A right adjoint `Γ` of pullback from the point computes the twisted cohomology: it is the shift
of `Γ(Q F ⊗ x)`.  On an affine prestack `Γ` is restriction of scalars to the ground ring, so the
structure sheaf has the algebra as its cohomology, which on the affine line is not the ground
ring.  In general maps from a complex `V` to `Γ(Z, s)` are maps from the pullback of `V` to `s`.

## Main results

* `LanglandsStatement.isTwistedCohomology_iff_of_isLeftAdjoint`: through a right adjoint.
* `LanglandsStatement.exists_isLeftAdjoint_toPoint_spec`: the right adjoint on affine prestacks.
* `LanglandsStatement.exists_isRestrictionOfScalars_isTwistedCohomology_iff`: the cohomology there.
* `LanglandsStatement.IsTwistedCohomology.nonempty_representableBy`: maps to the cohomology.
* `LanglandsStatement.exists_isTwistedCohomology_structureSheaf_spec`: `H⁰(Spec R, O)` is `H₀(R)`.
* `LanglandsStatement.not_isTwistedCohomology_line`: the affine line.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace LanglandsStatement

open DerivedGeometry LanglandsTheory.RankOne

/-- An equivalence reflects natural equivalence. -/
theorem areNaturallyEquivalent_of_comp {A X Y : SSet.{u}} {E : X ⟶ Y}
    (hE : InfinityCat.IsEquivalence E) {f g : A ⟶ X}
    (h : AreNaturallyEquivalent (f ≫ E) (g ≫ E)) : AreNaturallyEquivalent f g := by
  obtain ⟨hX, -, G, hG, -⟩ := hE
  have e (f : A ⟶ X) : AreNaturallyEquivalent f ((f ≫ E) ≫ G) := by
    simpa only [Category.comp_id, Category.assoc] using hG.comp_left f
  exact (e f).trans ((h.comp_right G).trans (e g).symm)

variable {k : Type u} [CommRing k] [Algebra ℚ k]

section Adjoint

variable {X : SSet.{u + 1}} {Z : Prestack k} {Q : X ⟶ Prestack.QCoh Z}
  {c : X ⟶ Prestack.QCoh (Prestack.point k)}
  {Γ : (Prestack.QCoh Z : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}

/-- Right adjoints on the values of a functor, through a right adjoint. -/
theorem isRightAdjointOn_toPoint_iff
    (hΓ : InfinityCat.IsLeftAdjoint (Prestack.underlyingPullback (Prestack.toPoint Z)) Γ)
    {T : X ⟶ Prestack.QCoh Z} :
    IsRightAdjointOn (Prestack.underlyingPullback (Prestack.toPoint Z)) T c ↔
      AreNaturallyEquivalent c (T ≫ Γ) := by
  have hZ := quasicategory_sheaves Z
  have hp := quasicategory_sheaves (Prestack.point k)
  let F : (⟨_, hp⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hZ⟩ :=
    InducedCategory.homMk (Prestack.underlyingPullback (Prestack.toPoint Z))
  let G : (⟨_, hZ⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hp⟩ := InducedCategory.homMk Γ
  obtain ⟨adj⟩ := InfinityCat.IsLeftAdjoint.nonempty_adjunction (F := F) (G := G) hΓ
  exact isRightAdjointOn_iff adj T c

/-- **The twisted cohomology through a right adjoint** `Γ` of pullback from the point: a shift of
`Γ(Q F ⊗ x)`. -/
theorem isTwistedCohomology_iff_of_isLeftAdjoint
    (hΓ : InfinityCat.IsLeftAdjoint (Prestack.underlyingPullback (Prestack.toPoint Z)) Γ)
    {x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} {n : ℤ} :
    IsTwistedCohomology Q x n c ↔ ∃ T c₀, IsTensorWith x Q T ∧
      AreNaturallyEquivalent c₀ (T ≫ Γ) ∧
        IsShift ((ihom X).obj (Prestack.QCoh (Prestack.point k) : SSet.{u + 1})) n
          (homVertexEquiv _ _ c₀) (homVertexEquiv _ _ c) := by
  simp only [isTwistedCohomology_iff, isRightAdjointOn_toPoint_iff hΓ]

/-- **Cohomology of a sheaf through a right adjoint**: `Γ(Z, Q F)` is `Γ` of `Q F`. -/
theorem isTwistedCohomology_structureSheaf_iff_of_isLeftAdjoint
    (hΓ : InfinityCat.IsLeftAdjoint (Prestack.underlyingPullback (Prestack.toPoint Z)) Γ) :
    IsTwistedCohomology Q (Prestack.structureSheaf Z) 0 c ↔ AreNaturallyEquivalent c (Q ≫ Γ) := by
  have := quasicategory_sheaves Z
  have := quasicategory_sheaves (Prestack.point k)
  rw [isTwistedCohomology_iff_of_isLeftAdjoint hΓ]
  refine ⟨fun ⟨T, c₀, hT, h₀, hc⟩ => ?_, fun h => ⟨Q, c, isTensorWith_structureSheaf_right Q, h,
    ⟨Iso.refl _⟩⟩⟩
  have hTQ : AreNaturallyEquivalent T Q :=
    hT.unit (isSymmetricMonoidal_sheaves Z) (Prestack.isUnitVertex_structureSheaf Z)
  exact (areNaturallyEquivalent_iff_vertexIso.2 hc).symm.trans (h₀.trans (hTQ.comp_right Γ))

end Adjoint

section Affine

/-- The value at the ground point, as a module over the ground ring. -/
theorem pointValue_groundPoint :
    Prestack.pointValue (rfl : (Prestack.dgPoints.algebra (Prestack.point k)).app _
        (Prestack.groundPoint k) = algebraVertex (groundSemifree k)) =
      Prestack.underlyingEvaluation _ (Prestack.groundPoint k) := by
  refine (cancel_mono (moduleCategoryIncl (groundSemifree k))).1
    ((Prestack.pointValue_incl _).trans ?_)
  refine Eq.trans ?_ ((Subcomplex.lift_ι_assoc _ _ _).trans (Category.assoc _ _ _)).symm
  ext d z
  rfl

/-- **Sheaves on the point are complexes of modules over the ground ring.** -/
theorem isEquivalence_underlyingEvaluation_groundPoint :
    InfinityCat.IsEquivalence
      (Prestack.underlyingEvaluation (Prestack.point k) (Prestack.groundPoint k)) :=
  pointValue_groundPoint (k := k) ▸ isEquivalence_pointValue_groundPoint

variable (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- Pullback of sheaves from the point to an affine prestack is base change of modules. -/
theorem exists_areNaturallyEquivalent_toPoint_spec :
    ∃ φ : (groundSemifree k).1 ⟶ R.1, AreNaturallyEquivalent
      (Prestack.underlyingPullback (Prestack.toPoint _) ≫
        Prestack.underlyingEvaluation _ (Prestack.Spec.dgIdentityPoint (algebraVertex R)))
      (Prestack.underlyingEvaluation _ (Prestack.groundPoint k) ≫ moduleCategoryBaseChange φ) := by
  have := quasicategory_dgAlgebra k
  let Y := Prestack.Spec ((toAnimated k).app _ (algebraVertex R))
  let z := (Prestack.dgPointsMap (Prestack.toPoint Y)).app _
    (Prestack.Spec.dgIdentityPoint (algebraVertex R))
  have hz : (Prestack.dgPoints.algebra (Prestack.point k)).app _ z = algebraVertex R := rfl
  have h₀ : IsStronglyInitial (Prestack.groundPoint k) :=
    (Prestack.isStronglyInitial_dgPoint_iff (Prestack.point k) Prestack.trivialFibrations_point
      (Prestack.groundPoint k)).1 (isStronglyInitial_groundSemifree k)
  obtain ⟨e⟩ := h₀.nonempty_edge z
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq (R := groundSemifree k) (S := R)
    (SSet.Edge.mk ((Prestack.dgPoints.algebra _).app _ e.edge)
      (e.map (Prestack.dgPoints.algebra _)).src_eq (e.map (Prestack.dgPoints.algebra _)).tgt_eq)
  have h := Prestack.areNaturallyEquivalent_pointValue φ rfl hz e hφ.symm
  rw [← Prestack.underlyingPullback_comp_pointValue (Prestack.toPoint Y)
    (FurtherNotions.PointModules.algebra_dgIdentityPoint _) rfl hz] at h
  exact ⟨φ, (congrArg₂ (fun a b => AreNaturallyEquivalent
    (Prestack.underlyingPullback (Prestack.toPoint Y) ≫ a) (b ≫ moduleCategoryBaseChange φ))
      (FurtherNotions.PointModules.pointValue_dgIdentityPoint R) pointValue_groundPoint).mp h⟩

/-- **Global sections on an affine prestack are restriction of scalars** to the ground ring. -/
theorem exists_isLeftAdjoint_toPoint_spec :
    ∃ (φ : (groundSemifree k).1 ⟶ R.1) (G : moduleCategory R ⟶ moduleCategory (groundSemifree k))
      (Γ : (Prestack.QCoh (Prestack.Spec ((toAnimated k).app _ (algebraVertex R))) :
        SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)),
      DerivedGeometry.IsRestrictionOfScalars φ G ∧
        InfinityCat.IsLeftAdjoint (Prestack.underlyingPullback (Prestack.toPoint _)) Γ ∧
        AreNaturallyEquivalent (Γ ≫ Prestack.underlyingEvaluation _ (Prestack.groundPoint k))
          (Prestack.underlyingEvaluation _ (Prestack.Spec.dgIdentityPoint (algebraVertex R)) ≫
            G) := by
  obtain ⟨φ, h⟩ := exists_areNaturallyEquivalent_toPoint_spec R
  obtain ⟨F, F₁, G, hF, hFm, hF₁, hG, hR, hS, ⟨adj⟩⟩ := exists_transport_restriction φ
  obtain ⟨-, -, hev⟩ :=
    SatakeTheory.AnimatedEquivalence.isEquivalence_evaluation_dgIdentityPoint (algebraVertex R)
  have h₁ : F₁ = InfinityCat.underlyingMap F hFm.1 :=
    (cancel_mono (underlying (modProj (algebraVertex R))).ι).1
      (hF₁.trans (InfinityCat.underlyingMap_ι F hFm.1).symm)
  have := hev.2.1
  have e := h.trans ((areNaturallyEquivalent_underlyingMap_baseChange φ hF hFm).symm.comp_left
    (Prestack.underlyingEvaluation _ (Prestack.groundPoint k)))
  rw [← h₁] at e
  obtain ⟨Γ, hΓ, hΓ'⟩ := FurtherNotions.PointModules.exists_isLeftAdjoint_of_square
    isEquivalence_underlyingEvaluation_groundPoint hev adj e
  exact ⟨φ, G, Γ, hG, hΓ, hΓ'⟩

/-- **Cohomology on an affine prestack is restriction of scalars**: a functor is
`F ↦ Γ(Spec R, Q F)` exactly when its value is the module of `Q F` over `R`, read over the ground
ring. -/
theorem exists_isRestrictionOfScalars_isTwistedCohomology_iff :
    ∃ (φ : (groundSemifree k).1 ⟶ R.1) (G : moduleCategory R ⟶ moduleCategory (groundSemifree k)),
      DerivedGeometry.IsRestrictionOfScalars φ G ∧ ∀ {X : SSet.{u + 1}}
        (Q : X ⟶ Prestack.QCoh (Prestack.Spec ((toAnimated k).app _ (algebraVertex R))))
        (c : X ⟶ Prestack.QCoh (Prestack.point k)),
        IsTwistedCohomology Q (Prestack.structureSheaf _) 0 c ↔
          AreNaturallyEquivalent (c ≫ Prestack.underlyingEvaluation _ (Prestack.groundPoint k))
            (Q ≫ Prestack.underlyingEvaluation _ (Prestack.Spec.dgIdentityPoint (algebraVertex R)) ≫
              G) := by
  obtain ⟨φ, G, Γ, hG, hΓ, e⟩ := exists_isLeftAdjoint_toPoint_spec R
  have hE := isEquivalence_underlyingEvaluation_groundPoint (k := k)
  have := hE.2.1
  refine ⟨φ, G, hG, fun {X} Q c => ?_⟩
  have e' := e.comp_left Q
  rw [isTwistedCohomology_structureSheaf_iff_of_isLeftAdjoint hΓ]
  refine ⟨fun h => ?_, fun h => areNaturallyEquivalent_of_comp hE ?_⟩
  · have h' := h.comp_right (Prestack.underlyingEvaluation _ (Prestack.groundPoint k))
    rw [Category.assoc] at h'
    exact h'.trans e'
  · rw [Category.assoc]
    exact h.trans e'.symm

end Affine

section Sections

variable {Z : Prestack k} {s : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {c : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌}

/-- **Maps to the cohomology of a sheaf** are maps to the sheaf from what is pulled back from the
point. -/
theorem IsTwistedCohomology.nonempty_representableBy
    (h : IsTwistedCohomology (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ _)
      (Prestack.structureSheaf Z) 0 (SSet.const c)) :
    Nonempty (((hoFunctor.map (Prestack.underlyingPullback (Prestack.toPoint Z))).toFunctor.op ⋙
      yoneda.obj (hoObj s)).RepresentableBy (hoObj c)) := by
  have := quasicategory_sheaves Z
  have := quasicategory_sheaves (Prestack.point k)
  obtain ⟨T, c₀, hT, ⟨ε, -, -, hε⟩, hc⟩ := isTwistedCohomology_iff.1 h
  obtain ⟨v, hv, hb, -⟩ := hε (stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨r⟩ := IsRightAdjointValueAt.nonempty_representableBy ⟨v, hv, hb⟩
  obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent
    (hT.unit (isSymmetricMonoidal_sheaves Z) (Prestack.isUnitVertex_structureSheaf Z))
    (stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨j⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent
    (areNaturallyEquivalent_iff_vertexIso.2 hc) (stdSimplex.obj₀Equiv.symm 0)
  rw [InfinityCat.const_app_zero] at i j
  exact ⟨(r.ofIso (Functor.isoWhiskerLeft _ (yoneda.mapIso i))).ofIsoObj j.symm⟩

/-- **Classes of degree zero** in the cohomology of a sheaf are maps from the structure sheaf. -/
theorem IsTwistedCohomology.nonempty_equiv
    (h : IsTwistedCohomology (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ _)
      (Prestack.structureSheaf Z) 0 (SSet.const c)) :
    Nonempty ((hoObj (Prestack.structureSheaf (Prestack.point k)) ⟶ hoObj c) ≃
      (hoObj (Prestack.structureSheaf Z) ⟶ hoObj s)) := by
  obtain ⟨r⟩ := h.nonempty_representableBy
  have e : (Prestack.underlyingPullback (Prestack.toPoint Z)).app _
      (Prestack.structureSheaf (Prestack.point k)) = Prestack.structureSheaf Z :=
    Subtype.ext (Prestack.pullback_structureSheaf (Prestack.toPoint Z))
  exact ⟨r.homEquiv.trans (eqToIso (congrArg hoObj e)).homFromEquiv⟩

/-- **The cohomology of an affine prestack in degree zero** is that of its algebra. -/
theorem IsTwistedCohomology.nonempty_equiv_zeroHomology
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (h : IsTwistedCohomology (SSet.const (Prestack.structureSheaf
        (Prestack.Spec ((toAnimated k).app _ (algebraVertex R)))) : (Δ[0] : SSet.{u + 1}) ⟶ _)
      (Prestack.structureSheaf _) 0 (SSet.const c)) :
    Nonempty ((hoObj (Prestack.structureSheaf (Prestack.point k)) ⟶ hoObj c) ≃
      R.1.zeroHomology) := by
  obtain ⟨e⟩ := h.nonempty_equiv
  obtain ⟨-, -, hev⟩ :=
    SatakeTheory.AnimatedEquivalence.isEquivalence_evaluation_dgIdentityPoint (algebraVertex R)
  have hR := FurtherNotions.PointModules.algebra_dgIdentityPoint (algebraVertex R)
  rw [← FurtherNotions.PointModules.pointValue_dgIdentityPoint] at hev
  let V := (hoFunctor.map (Prestack.pointValue hR)).toFunctor
  have : V.IsEquivalence := InfinityCat.isEquivalence_hoFunctor_map hev
  let i : V.obj (hoObj (Prestack.structureSheaf _)) ≅ hoObj (unitObject R) :=
    eqToIso (congrArg hoObj (pointValue_app_structureSheaf hR))
  exact ⟨e.trans (((Functor.FullyFaithful.ofFullyFaithful V).homEquiv.trans (i.homCongr i)).trans
    (Equiv.ofBijective _ bijective_scalarEnd_unitObject).symm)⟩

/-- **The structure sheaf of an affine prestack has cohomology**, with the classes of its algebra
in degree zero. -/
theorem exists_isTwistedCohomology_structureSheaf_spec
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ c, IsTwistedCohomology (SSet.const (Prestack.structureSheaf
          (Prestack.Spec ((toAnimated k).app _ (algebraVertex R)))) : (Δ[0] : SSet.{u + 1}) ⟶ _)
        (Prestack.structureSheaf _) 0 (SSet.const c) ∧
      Nonempty ((hoObj (Prestack.structureSheaf (Prestack.point k)) ⟶ hoObj c) ≃
        R.1.zeroHomology) := by
  have := quasicategory_sheaves (Prestack.point k)
  obtain ⟨-, -, Γ, -, hΓ, -⟩ := exists_isLeftAdjoint_toPoint_spec R
  have h := (isTwistedCohomology_structureSheaf_iff_of_isLeftAdjoint hΓ).2
    (areNaturallyEquivalent_refl ((SSet.const (Prestack.structureSheaf _) :
      (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ Γ))
  rw [const_comp] at h
  exact ⟨_, h, h.nonempty_equiv_zeroHomology⟩

end Sections

section Line

/-- If a functor has a right adjoint at `P a` with value `a`, and endomorphisms of `P a` commute,
then they are images of endomorphisms of `a`. -/
theorem exists_map_eq_of_representableBy {A B : Type*} [Category.{u} A] [Category.{u} B]
    {P : A ⥤ B} {a : A} (r : (P.op ⋙ yoneda.obj (P.obj a)).RepresentableBy a)
    (hcomm : ∀ f g : P.obj a ⟶ P.obj a, f ≫ g = g ≫ f) (h : P.obj a ⟶ P.obj a) :
    ∃ g : a ⟶ a, P.map g = h := by
  have key (g : a ⟶ a) : r.homEquiv g = P.map g ≫ r.homEquiv (𝟙 a) := r.homEquiv_eq g
  obtain ⟨g₁, h₁⟩ := r.homEquiv.surjective (𝟙 (P.obj a))
  obtain ⟨g, hg⟩ := r.homEquiv.surjective (h ≫ r.homEquiv (𝟙 a))
  rw [key] at h₁ hg
  rw [hcomm] at h₁
  exact ⟨g, by simpa only [Category.assoc, h₁, Category.comp_id] using congrArg (· ≫ P.map g₁) hg⟩

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The endomorphisms of a free module on one generator are the scalars. -/
theorem bijective_scalarEnd_of_iso {X : hoFunctor.obj (moduleCategory R)}
    (i : X ≅ hoObj (unitObject R)) :
    Function.Bijective fun t : R.1.zeroHomology => scalarEnd t X := by
  convert (i.symm.homCongr i.symm).bijective.comp (bijective_scalarEnd_unitObject (R := R)) using 1
  funext t
  simp [Iso.homCongr_apply, ← scalarEnd_naturality]

/-- If the cohomology of the structure sheaf of an affine prestack is that of the point, then the
classes of degree zero of its algebra are scalars. -/
theorem surjective_algebraMap_of_isTwistedCohomology_structureSheaf
    (h : IsTwistedCohomology (SSet.const (Prestack.structureSheaf
        (Prestack.Spec ((toAnimated k).app _ (algebraVertex R)))) : (Δ[0] : SSet.{u + 1}) ⟶ _)
      (Prestack.structureSheaf _) 0 (SSet.const (Prestack.structureSheaf (Prestack.point k)))) :
    Function.Surjective (algebraMap k R.1.zeroHomology) := by
  let Y := Prestack.Spec ((toAnimated k).app _ (algebraVertex R))
  have := quasicategory_sheaves (Prestack.point k)
  have := quasicategory_moduleCategory R
  obtain ⟨φ, hφ⟩ := exists_areNaturallyEquivalent_toPoint_spec R
  obtain ⟨-, -, hev⟩ :=
    SatakeTheory.AnimatedEquivalence.isEquivalence_evaluation_dgIdentityPoint (algebraVertex R)
  have := hev.2.1
  have hR := FurtherNotions.PointModules.algebra_dgIdentityPoint (algebraVertex R)
  rw [← FurtherNotions.PointModules.pointValue_dgIdentityPoint] at hev hφ
  rw [← pointValue_groundPoint] at hφ
  have e : (Prestack.underlyingPullback (Prestack.toPoint Y)).app _
      (Prestack.structureSheaf (Prestack.point k)) = Prestack.structureSheaf Y :=
    Subtype.ext (Prestack.pullback_structureSheaf (Prestack.toPoint Y))
  obtain ⟨r₀⟩ := h.nonempty_representableBy
  let P := (hoFunctor.map (Prestack.underlyingPullback (Prestack.toPoint Y))).toFunctor
  let V := (hoFunctor.map (Prestack.pointValue hR)).toFunctor
  let V₀ := (hoFunctor.map (Prestack.pointValue (rfl :
    (Prestack.dgPoints.algebra (Prestack.point k)).app _ (Prestack.groundPoint k) =
      algebraVertex (groundSemifree k)))).toFunctor
  let Φ := (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor
  have : V.IsEquivalence := InfinityCat.isEquivalence_hoFunctor_map hev
  obtain ⟨E⟩ := hφ.nonempty_iso_hoFunctor
  let E' : P ⋙ V ≅ V₀ ⋙ Φ := (eqToIso (congrArg Cat.Hom.toFunctor
    (hoFunctor.map_comp _ _))).symm ≪≫ E ≪≫
      eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _))
  let a := hoObj (Prestack.structureSheaf (Prestack.point k))
  have r : (P.op ⋙ yoneda.obj (P.obj a)).RepresentableBy a :=
    r₀.ofIso (Functor.isoWhiskerLeft _ (yoneda.mapIso (eqToIso (congrArg hoObj e.symm))))
  let i : V.obj (P.obj a) ≅ hoObj (unitObject R) :=
    eqToIso (congrArg hoObj ((congrArg ((Prestack.pointValue hR).app _) e).trans
      (pointValue_app_structureSheaf hR)))
  let i₀ : V₀.obj a ≅ hoObj (unitObject (groundSemifree k)) :=
    eqToIso (congrArg hoObj (pointValue_app_structureSheaf rfl))
  have hi := bijective_scalarEnd_of_iso i
  intro t
  obtain ⟨g, hg⟩ := exists_map_eq_of_representableBy r (fun f g => V.map_injective (by
    obtain ⟨t, ht⟩ := hi.2 (V.map f)
    rw [V.map_comp, V.map_comp, ← ht]
    exact (scalarEnd_naturality t (V.map g)).symm)) (V.preimage (scalarEnd t _))
  obtain ⟨c, hc⟩ := (bijective_scalarEnd_of_iso i₀).2 (V₀.map g)
  obtain ⟨c, rfl⟩ := (bijective_algebraMap_zeroHomology_scalars (k := k)).2 c
  refine ⟨c, hi.1 ?_⟩
  have h₁ : V.map (P.map g) = scalarEnd t _ := by rw [hg, V.map_preimage]
  have h₂ : Φ.map (V₀.map g) = scalarEnd (algebraMap k R.1.zeroHomology c) _ := by
    rw [← hc, ← (CommDGAlgCat.zeroHomologyMap φ).commutes c]
    exact map_baseChange_scalarEnd φ _ _
  have h₃ : E'.hom.app a ≫ Φ.map (V₀.map g) ≫ E'.inv.app a = V.map (P.map g) :=
    NatIso.naturality_1 E'.symm g
  rw [h₁, h₂] at h₃
  refine Eq.trans ?_ h₃
  exact ((Category.id_comp _).symm.trans
    (congrArg (· ≫ scalarEnd _ _) (E'.hom_inv_id_app a)).symm).trans ((Category.assoc _ _ _).trans
      (congrArg (E'.hom.app a ≫ ·) (scalarEnd_naturality _ (E'.inv.app a))))

/-- **The cohomology of the structure sheaf of the affine line is not that of the point.** -/
theorem not_isTwistedCohomology_line [Nontrivial k] :
    ¬ IsTwistedCohomology (SSet.const (Prestack.structureSheaf (Prestack.Spec ((toAnimated k).app _
        (algebraVertex (polynomialDGAlgebra k 1))))) : (Δ[0] : SSet.{u + 1}) ⟶ _)
      (Prestack.structureSheaf _) 0 (SSet.const (Prestack.structureSheaf (Prestack.point k))) :=
    fun h => by
  obtain ⟨c, hc⟩ := surjective_algebraMap_of_isTwistedCohomology_structureSheaf h
    ((CommDGAlgCat.zeroHomologyOfAlgebraEquiv k (MvPolynomial (Fin 1) k)).symm (MvPolynomial.X 0))
  have h : MvPolynomial.C c = (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) := by
    rw [← MvPolynomial.algebraMap_eq, ← (CommDGAlgCat.zeroHomologyOfAlgebraEquiv k
      (MvPolynomial (Fin 1) k)).commutes c]
    exact (AlgEquiv.eq_symm_apply _).1 hc
  have h0 := congrArg MvPolynomial.constantCoeff h
  rw [MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_X] at h0
  rw [h0, map_zero] at h
  exact MvPolynomial.X_ne_zero 0 h.symm

end Line

end LanglandsStatement

end
