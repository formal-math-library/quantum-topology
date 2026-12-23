import Canon.InfinityCat.TensoredMappingObject
import Canon.InfinityFoundations.Spectra
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.TwistedArrow.Symmetry
import Canon.Lemmas.InfinityCat.ZeroSpectrum
import Canon.Lemmas.SatakeTheory.IndCompletion.TwistedArrowFibre
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# The maps into a mapping object

The maps from `N` to the mapping object of `x` and `y` form the space of maps from `a (N, x)` to
`y`.  For the unit `S` these are the maps from `x` to `y`, so the mapping spectrum of `x` and `y`
has the space of maps from `x` to `y` as its underlying space.

See more: Gaitsgory–Rozenblyum, Chapter 1, Section 3.6.

## Main results

* `InfinityCat.exists_isHomotopyEquivalence_mapSpace_op`: maps in the opposite infinity-category.
* `InfinityCat.exists_isHomotopyEquivalence_mapSpace_of_isInvertibleEdge`: maps out of isomorphic
  objects.
* `InfinityCat.IsMappingObject.exists_isHomotopyEquivalence_mapSpace`
* `InfinityCat.IsMappingObject.exists_isHomotopyEquivalence_omegaInfinity`: the mapping spectrum.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- Kan complexes are homotopy equivalent if both are to a third simplicial set. -/
theorem exists_isHomotopyEquivalence_trans {A B D : SSet.{u}} [KanComplex A] [KanComplex D]
    (h : ∃ φ : A ⟶ B, InfinityFoundations.IsHomotopyEquivalence φ)
    (h' : ∃ φ : B ⟶ D, InfinityFoundations.IsHomotopyEquivalence φ) :
    ∃ φ : A ⟶ D, InfinityFoundations.IsHomotopyEquivalence φ := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ ≫ ψ, isHomotopyEquivalence_of_isWeakEquivalence
    ((IsHomotopyEquivalence.isWeakEquivalence hφ).comp
      (IsHomotopyEquivalence.isWeakEquivalence hψ))⟩

section MapSpace

variable {C : SSet.{u}} [Quasicategory C]

/-- The maps from `x` to `y` are the maps from `y` to `x` in the opposite infinity-category. -/
theorem exists_isHomotopyEquivalence_mapSpace_op (x y : C _⦋0⦌) :
    ∃ φ : C.mapSpace x y ⟶ C.op.mapSpace (opObjEquiv.symm y) (opObjEquiv.symm x),
      InfinityFoundations.IsHomotopyEquivalence φ := by
  have := JoyalHorn.quasicategory_op (S := C)
  have := underObjects.kanComplex_mapSpace x y
  have := underObjects.kanComplex_mapSpace (C := C.op) (opObjEquiv.symm y) (opObjEquiv.symm x)
  have h := IsPullback.of_hasPullback C.twistedDiagonal
    (lift (SSet.const (opObjEquiv.symm x)) (SSet.const y) : Δ[0] ⟶ C.op ⊗ C)
  refine exists_isHomotopyEquivalence_trans (SatakeTheory.exists_isHomotopyEquivalence_mapSpace h) ?_
  let e : C.op ⊗ C ≅ C.op.op ⊗ C.op :=
    β_ _ _ ≪≫ ((opFunctorCompOpFunctorIso.app C).symm ⊗ᵢ Iso.refl _)
  have he : C.twistedDiagonal ≫ e.hom = (TwistedArrow.flipIso C).inv ≫ C.op.twistedDiagonal := by
    rw [Iso.eq_inv_comp]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · have := TwistedArrow.flipIso_hom_target C
      simp [e, reassoc_of% this]
    · have := TwistedArrow.flipIso_hom_source C
      simp [e, this]
  obtain ⟨φ, ψ, h₁, h₂⟩ := SatakeTheory.exists_isHomotopyEquivalence_mapSpace (A := C.op)
    (a := opObjEquiv.symm y) (b := opObjEquiv.symm x) (h.of_iso (Iso.refl _)
      (TwistedArrow.flipIso C).symm (Iso.refl _) e (Category.id_comp _).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm) he (by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [e]))
  exact ⟨ψ, φ, h₂, h₁⟩

/-- Isomorphic objects have homotopy equivalent spaces of maps out of them. -/
theorem exists_isHomotopyEquivalence_mapSpace_of_isInvertibleEdge {x x' : C _⦋0⦌} {e : Edge x x'}
    (he : IsInvertibleEdge e) (y : C _⦋0⦌) :
    ∃ φ : C.mapSpace x y ⟶ C.mapSpace x' y, InfinityFoundations.IsHomotopyEquivalence φ := by
  have hU := underObjects.leftFibrations_base (𝟙 C)
  have := underObjects.quasicategory (𝟙 C) x
  obtain ⟨i, hi, hix⟩ := underObjects.isStronglyInitial_id x
  obtain ⟨g, hg, hge⟩ := (hU x).exists_lift_edge i e.edge (e.src_eq.trans hix.symm)
  obtain ⟨I⟩ := (hU x).isInvertibleEdge_of_map (e := g) (by
    rw [hge]
    exact (isInvertibleEdge_iff_edge _).1 he)
  obtain ⟨j, hj, hjx⟩ := underObjects.isStronglyInitial_id x'
  have hi' := (hg ▸ hi).of_invStruct I
  obtain ⟨f, hf, hfj⟩ := (hU x').exists_map_of_isStronglyInitial (underObjects.base (𝟙 C) x) hi' j
    (hjx.trans (e.tgt_eq.symm.trans ((congrArg (C.δ 0) hge).symm.trans
      (δ_naturality_apply _ 0 g).symm)))
  have h := SatakeTheory.isPullback_mapSpaceToUnder x y
  have h' := SatakeTheory.isPullback_mapSpaceToUnder x' y
  exact ⟨h'.lift (SatakeTheory.mapSpaceToUnder x y ≫ f) (pullback.snd _ _)
    (by rw [Category.assoc, hf, h.w]), SatakeTheory.isHomotopyEquivalence_of_isPullback (hU x) (hU x')
      hi' hf (hfj ▸ hj) h h' (h'.lift_fst _ _ _)⟩

end MapSpace

namespace IsMappingObject

section Spaces

variable {U C : SSet.{u}} [Quasicategory U] [Quasicategory C] {a : U ⊗ C ⟶ C} {x y : C _⦋0⦌}
  {M : U _⦋0⦌} {ev : Edge (a.app (op ⦋0⦌) (M, x)) y}

/-- **The maps from `N` to a mapping object** are the maps from `a (N, x)` to `y`. -/
theorem exists_isHomotopyEquivalence_mapSpace (h : IsMappingObject a x ev) (N : U _⦋0⦌) :
    ∃ φ : U.mapSpace N M ⟶ C.mapSpace (a.app (op ⦋0⦌) (N, x)) y,
      InfinityFoundations.IsHomotopyEquivalence φ := by
  have := JoyalHorn.quasicategory_op (S := C)
  have := underObjects.kanComplex_mapSpace N M
  have := underObjects.kanComplex_mapSpace (a.app (op ⦋0⦌) (N, x)) y
  have := underObjects.kanComplex_mapSpace (C := C.op) (opObjEquiv.symm y)
    (opObjEquiv.symm (a.app (op ⦋0⦌) (N, x)))
  have h₁ : ∃ φ : U.op.mapSpace (opObjEquiv.symm M) (opObjEquiv.symm N) ⟶
      C.op.mapSpace (opObjEquiv.symm y) (opObjEquiv.symm (a.app (op ⦋0⦌) (N, x))),
        InfinityFoundations.IsHomotopyEquivalence φ := by
    obtain ⟨φ, -, hφ⟩ := h (opObjEquiv.symm N)
    rw [← tensorWith_app a x N]
    exact ⟨φ, hφ⟩
  obtain ⟨ψ, ψ', h₂, h₃⟩ :=
    exists_isHomotopyEquivalence_mapSpace_op (a.app (op ⦋0⦌) (N, x)) y
  exact exists_isHomotopyEquivalence_trans (exists_isHomotopyEquivalence_trans
    (exists_isHomotopyEquivalence_mapSpace_op N M) h₁) ⟨ψ', ψ, h₃, h₂⟩

/-- **The maps from the unit to a mapping object** are the maps from `x` to `y`. -/
theorem exists_isHomotopyEquivalence_of_isUnitConstraint {S : U _⦋0⦌} {η : C ⊗ Δ[1] ⟶ C}
    (hη : IsUnitConstraint S a η) (h : IsMappingObject a x ev) :
    ∃ φ : U.mapSpace S M ⟶ C.mapSpace x y, InfinityFoundations.IsHomotopyEquivalence φ := by
  have := underObjects.kanComplex_mapSpace S M
  have := underObjects.kanComplex_mapSpace x y
  have hx : (lift (SSet.const S) (𝟙 C) ≫ a).app _ x = a.app _ (S, x) :=
    congrArg (fun s => a.app _ (s, x)) (const_app_zero S x)
  exact exists_isHomotopyEquivalence_trans (h.exists_isHomotopyEquivalence_mapSpace S)
    (exists_isHomotopyEquivalence_mapSpace_of_isInvertibleEdge (isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ η)))
      (f' := (MapEdge.component η hη.1 hη.2.1 x).ofEq hx rfl) rfl (hη.2.2 x)) y)

end Spaces

open InfinityFoundations in
/-- **The mapping spectrum.**  For spectra and the sphere spectrum the space `Ω^∞ M` underlying the
mapping object `M` is the space of maps from `x` to `y`. -/
theorem exists_isHomotopyEquivalence_omegaInfinity {C : SSet.{w + 1}} [Quasicategory C]
    {L : infinityCategoryOfSpaces.{w} ⟶ spectra.{w}} (hL : IsLeftAdjoint L omegaInfinity.{w})
    {a : spectra.{w} ⊗ C ⟶ C} {η : C ⊗ Δ[1] ⟶ C}
    (hη : IsUnitConstraint (L.app _ kanComplexNerve.point) a η) {x y : C _⦋0⦌}
    {M : spectra.{w} _⦋0⦌} {ev : Edge (a.app (op ⦋0⦌) (M, x)) y} (h : IsMappingObject a x ev) :
    ∃ φ : infinityCategoryOfSpaces.{w}.mapSpace kanComplexNerve.point (omegaInfinity.app _ M) ⟶
      C.mapSpace x y, InfinityFoundations.IsHomotopyEquivalence φ := by
  obtain ⟨u, -, -, hu⟩ := hL
  obtain ⟨e, -, he⟩ := hu kanComplexNerve.point
  obtain ⟨φ, -, ψ, h₁, h₂⟩ := he M
  have := quasicategory_infinityCategoryOfSpaces.{w}
  have := quasicategory_spectra.{w}
  have := underObjects.kanComplex_mapSpace x y
  have := underObjects.kanComplex_mapSpace (C := infinityCategoryOfSpaces.{w})
    kanComplexNerve.point (omegaInfinity.app _ M)
  exact exists_isHomotopyEquivalence_trans ⟨ψ, φ, h₂, h₁⟩
    (h.exists_isHomotopyEquivalence_of_isUnitConstraint hη)

end IsMappingObject

end InfinityCat
