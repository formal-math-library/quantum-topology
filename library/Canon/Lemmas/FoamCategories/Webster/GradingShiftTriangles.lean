import Canon.FoamCategories.Webster.DerivedCategory
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived

/-!
# The shift of the grading on the derived categories

The shift `M ↦ M{a}` of the grading of modules is exact. Applied termwise it keeps
quasi-isomorphisms and cones, so it gives a functor of `𝒱^λ` that is exact and graded and that is
the left derived functor of the shift on modules.

## Main results

* `FoamCat.Webster.isLeftDerived_derivedGradingShift`: it is the left derived functor.
* `FoamCat.Webster.isExactGraded_gradingShiftAll`: it is exact and graded.
-/

universe u v

open CategoryTheory Limits

namespace FoamCat.Webster

open KLR KLR.CupCap QuantumGroup

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I)

/-- The shift of the grading lowers degrees by a bounded amount. -/
theorem isDegreeBounded_gradingShift (a : ℤ) :
    IsDegreeBounded C Q D (gradingShift C Q D ls ν a) :=
  ⟨-a, fun _ j h => h (j - a) (by omega)⟩

/-- The shift of the grading applied to each term of a complex. -/
noncomputable abbrev gradingShiftComplex (a : ℤ) : Cplx C Q D ls ν ⥤ Cplx C Q D ls ν :=
  termwise (gradingShift C Q D ls ν a) (isDegreeBounded_gradingShift C Q D ls ν a)

/-- It keeps quasi-isomorphisms: the underlying complexes do not change. -/
theorem scaledQuasiIso_gradingShiftComplex (a : ℤ) {K L : Cplx C Q D ls ν} (f : K ⟶ L)
    (hf : scaledQuasiIso C Q D ls ν f) :
    scaledQuasiIso C Q D ls ν ((gradingShiftComplex C Q D ls ν a).map f) :=
  hf

/-- The shift of the grading on a block of `𝒱^λ`. -/
noncomputable def derivedGradingShift (a : ℤ) :
    ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls ν :=
  Localization.Construction.lift
    (gradingShiftComplex C Q D ls ν a ⋙ (scaledQuasiIso C Q D ls ν).Q)
    fun _ _ f hf => Localization.inverts (scaledQuasiIso C Q D ls ν).Q _ _
      (scaledQuasiIso_gradingShiftComplex C Q D ls ν a f hf)

/-- It is the left derived functor of the shift of the grading of modules. -/
theorem isLeftDerived_derivedGradingShift (a : ℤ) :
    IsLeftDerived (gradingShift C Q D ls ν a) (isDegreeBounded_gradingShift C Q D ls ν a)
      (derivedGradingShift C Q D ls ν a) := by
  let e : (scaledQuasiIso C Q D ls ν).Q ⋙ derivedGradingShift C Q D ls ν a ≅
      gradingShiftComplex C Q D ls ν a ⋙ (scaledQuasiIso C Q D ls ν).Q :=
    eqToIso (Localization.Construction.fac _ _)
  exact ⟨e.hom, Functor.isLeftDerivedFunctor_of_inverts _ _ e⟩

/-- The shift of the grading on `𝒱^λ`, block by block. -/
noncomputable def gradingShiftAll (a : ℤ) : Cat C Q D ls ⥤ Cat C Q D ls :=
  Functor.pi fun ν => derivedGradingShift C Q D ls ν a

/-- Shifts of the grading in either order give the same module. -/
noncomputable def gradingShiftSwap (a b : ℤ) :
    gradingShift C Q D ls ν b ⋙ gradingShift C Q D ls ν a ≅
      gradingShift C Q D ls ν a ⋙ gradingShift C Q D ls ν b :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _
    { hom := ⟨LinearMap.id, fun n x hx => by
        show x ∈ M.obj.deg (n - b - a)
        rw [sub_right_comm]
        exact hx⟩
      inv := ⟨LinearMap.id, fun n x hx => by
        show x ∈ M.obj.deg (n - a - b)
        rw [sub_right_comm]
        exact hx⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ => rfl

/-- The shift of the grading commutes with the shifts of complexes in `C↑`. -/
noncomputable def shiftComplexSwap (a b t : ℤ) :
    shiftComplex C Q D ls ν b t ⋙ gradingShiftComplex C Q D ls ν a ≅
      gradingShiftComplex C Q D ls ν a ⋙ shiftComplex C Q D ls ν b t :=
  NatIso.ofComponents (fun K => ObjectProperty.isoMk _
    (HomologicalComplex.Hom.isoOfComponents
      (fun i => (gradingShiftSwap C Q D ls ν a (-b)).app (K.obj.X (i + t)))
      fun _ _ _ => rfl)) fun _ => rfl

/-- The shift of the grading commutes with the shifts on a block of `𝒱^λ`. -/
noncomputable def derivedShiftSwap (a b t : ℤ) :
    shift C Q D ls ν b t ⋙ derivedGradingShift C Q D ls ν a ≅
      derivedGradingShift C Q D ls ν a ⋙ shift C Q D ls ν b t :=
  (Localization.whiskeringLeftFunctor' (scaledQuasiIso C Q D ls ν).Q
    (scaledQuasiIso C Q D ls ν) (ScaledDerivedCategory C Q D ls ν)).preimageIso
      (NatIso.ofComponents (fun K => (scaledQuasiIso C Q D ls ν).Q.mapIso
        ((shiftComplexSwap C Q D ls ν a b t).app K)) fun {K L} f => by
        refine (((scaledQuasiIso C Q D ls ν).Q.map_comp _ _).symm.trans ?_).trans
          ((scaledQuasiIso C Q D ls ν).Q.map_comp _ _)
        exact congrArg _ ((shiftComplexSwap C Q D ls ν a b t).hom.naturality f))

/-- On a complex it is the shifts in either order. -/
theorem derivedShiftSwap_hom_app (a b t : ℤ) (K : Cplx C Q D ls ν) :
    (derivedShiftSwap C Q D ls ν a b t).hom.app ((scaledQuasiIso C Q D ls ν).Q.obj K) =
      (scaledQuasiIso C Q D ls ν).Q.map ((shiftComplexSwap C Q D ls ν a b t).hom.app K) :=
  congr_app (Functor.map_preimage (Localization.whiskeringLeftFunctor'
    (scaledQuasiIso C Q D ls ν).Q (scaledQuasiIso C Q D ls ν)
      (ScaledDerivedCategory C Q D ls ν)) _) K

/-- The shift of the grading commutes with the shifts on `𝒱^λ`. -/
noncomputable def gradingShiftAllSwap (a b t : ℤ) :
    shiftAll C Q D ls b t ⋙ gradingShiftAll C Q D ls a ≅
      gradingShiftAll C Q D ls a ⋙ shiftAll C Q D ls b t :=
  NatIso.ofComponents (fun X => Pi.isoMk fun ν => (derivedShiftSwap C Q D ls ν a b t).app (X ν))
    fun f => funext fun ν => (derivedShiftSwap C Q D ls ν a b t).hom.naturality (f ν)

variable {ls ν}

/-- The cone of a map with shifted gradings is the shifted cone. -/
noncomputable def gradingShiftConeIso (a : ℤ) {K L : Cplx C Q D ls ν} (f : K ⟶ L) :
    (gradingShiftComplex C Q D ls ν a).obj (cone C Q D f) ≅
      cone C Q D ((gradingShiftComplex C Q D ls ν a).map f) :=
  ObjectProperty.isoMk _
    (CochainComplex.mappingCone.mapHomologicalComplexIso f.hom (gradingShift C Q D ls ν a))

/-- It respects the inclusions of the targets. -/
theorem map_coneInr (a : ℤ) {K L : Cplx C Q D ls ν} (f : K ⟶ L) :
    (gradingShiftComplex C Q D ls ν a).map (coneInr C Q D f) ≫
      (gradingShiftConeIso C Q D a f).hom =
        coneInr C Q D ((gradingShiftComplex C Q D ls ν a).map f) :=
  ObjectProperty.hom_ext _
    (CochainComplex.mappingCone.map_inr f.hom (gradingShift C Q D ls ν a))

/-- It respects the projections onto the shifted sources. -/
theorem map_coneToShift (a : ℤ) {K L : Cplx C Q D ls ν} (f : K ⟶ L) :
    (gradingShiftComplex C Q D ls ν a).map (coneToShift C Q D f) ≫
        (shiftComplexSwap C Q D ls ν a 0 1).hom.app K =
      (gradingShiftConeIso C Q D a f).hom ≫
        coneToShift C Q D ((gradingShiftComplex C Q D ls ν a).map f) := by
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun i =>
    ObjectProperty.hom_ext _ (Subtype.ext (LinearMap.ext fun x => ?_)))
  exact congrArg (fun p => (p.f i).hom.1 x)
    (CochainComplex.mappingCone.map_δ f.hom (gradingShift C Q D ls ν a))

variable (ls)

/-- The image of a commutative square, composed with a further map. -/
private theorem map_square {A B : Type*} [Category A] [Category B] (F : A ⥤ B) {W X Y Z : A}
    {p : W ⟶ X} {q : X ⟶ Z} {r : W ⟶ Y} {s : Y ⟶ Z} (h : p ≫ q = r ≫ s) {T : B}
    {g : F.obj Z ⟶ T} {d : F.obj Y ⟶ T} (hd : F.map s ≫ g = d) :
    F.map p ≫ F.map q ≫ g = F.map r ≫ d := by
  rw [← hd, ← Category.assoc, ← F.map_comp, h, F.map_comp, Category.assoc]

/-- The image of a commutative square, composed with a square of a natural map. -/
private theorem map_square_swap {A B : Type*} [Category A] [Category B] (F : A ⥤ B) {W X Y Z : A}
    {p : W ⟶ X} {q : X ⟶ Z} {r : W ⟶ Y} {s : Y ⟶ Z} (h : p ≫ q = r ≫ s) {S T M : B}
    {e : F.obj X ⟶ S} {e' : F.obj Z ⟶ T} {q' : S ⟶ T} (he : e ≫ q' = F.map q ≫ e')
    {i : F.obj Y ⟶ M} {c : M ⟶ T} (hs : F.map s ≫ e' = i ≫ c) :
    (F.map p ≫ e) ≫ q' = (F.map r ≫ i) ≫ c := by
  rw [Category.assoc, he, map_square F h hs, Category.assoc]

/-- The shift of the grading is exact and graded. -/
theorem isExactGraded_gradingShiftAll (a : ℤ) :
    IsExactGraded C Q D (gradingShiftAll C Q D ls a) := by
  refine ⟨⟨gradingShiftAllSwap C Q D ls a 0 1, fun X Y Z u v w h => ?_⟩,
    fun b => ⟨gradingShiftAllSwap C Q D ls a b 0⟩⟩
  obtain ⟨K, L, f, eX, eY, eZ, h⟩ := h
  let G := fun ν => gradingShiftComplex C Q D ls ν a
  let R := fun ν => derivedGradingShift C Q D ls ν a
  refine ⟨fun ν => (G ν).obj (K ν), fun ν => (G ν).obj (L ν), fun ν => (G ν).map (f ν),
    Pi.isoMk fun ν => (R ν).mapIso (Pi.isoApp eX ν),
    Pi.isoMk fun ν => (R ν).mapIso (Pi.isoApp eY ν),
    Pi.isoMk fun ν => (R ν).mapIso (Pi.isoApp eZ ν) ≪≫
      (scaledQuasiIso C Q D ls ν).Q.mapIso (gradingShiftConeIso C Q D a (f ν)), fun ν => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h ν
  let W := scaledQuasiIso C Q D ls ν
  have k2 : W.Q.map ((G ν).map (coneInr C Q D (f ν))) ≫
      W.Q.map (gradingShiftConeIso C Q D a (f ν)).hom =
        W.Q.map (coneInr C Q D ((G ν).map (f ν))) :=
    (W.Q.map_comp _ _).symm.trans (congrArg W.Q.map (map_coneInr C Q D a (f ν)))
  have k3 : W.Q.map ((G ν).map (coneToShift C Q D (f ν))) ≫
      W.Q.map ((shiftComplexSwap C Q D ls ν a 0 1).hom.app (K ν)) =
        W.Q.map (gradingShiftConeIso C Q D a (f ν)).hom ≫
          W.Q.map (coneToShift C Q D ((G ν).map (f ν))) :=
    ((W.Q.map_comp _ _).symm.trans (congrArg W.Q.map (map_coneToShift C Q D a (f ν)))).trans
      (W.Q.map_comp _ _)
  refine ⟨?_, ?_, ?_⟩
  · show (R ν).map (u ν) ≫ (R ν).map (eY.hom ν) = (R ν).map (eX.hom ν) ≫ (R ν).map (W.Q.map (f ν))
    rw [← Functor.map_comp, h1, Functor.map_comp]
  · exact map_square (R ν) h2 k2
  · refine map_square_swap (R ν) h3 ((derivedShiftSwap C Q D ls ν a 0 1).hom.naturality (eX.hom ν)).symm ?_
    rw [derivedShiftSwap_hom_app]
    exact k3

end FoamCat.Webster
