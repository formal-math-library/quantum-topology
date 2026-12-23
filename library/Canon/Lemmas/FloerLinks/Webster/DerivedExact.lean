/-
Left derived functors on C↑ are exact and graded.
-/
import Canon.Lemmas.FloerLinks.Homology.ConeResolution
import Canon.Lemmas.FloerLinks.Webster.BlockExact
import Canon.Lemmas.FloerLinks.Webster.DerivedShift

/-!
# Left derived functors on `C↑` are exact and graded

Termwise application of an additive functor keeps cones and the triangles of cones. Resolving the
source and the target of a map by complexes of projectives, the left derived functor sends exact
triangles to exact triangles. If the functor of modules commutes with the shifts of the grading,
the derived functor is exact and graded.

## Main results

* `FloerLinks.Webster.exists_projective_cone`: an exact triangle is that of a map of complexes
  of projectives.
* `FloerLinks.Webster.isBlockExactGraded_of_isLeftDerived`: exactness of derived functors.
-/

universe u v

open CategoryTheory Limits

namespace FloerLinks.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}

section Cone

variable (F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν') [F.Additive] (hF : IsDegreeBounded C Q D F)

/-- Termwise application keeps cones. -/
noncomputable def termwiseConeIso {K L : Cplx C Q D ls ν} (f : K ⟶ L) :
    (termwise F hF).obj (cone C Q D f) ≅ cone C Q D ((termwise F hF).map f) :=
  ObjectProperty.isoMk _ (CochainComplex.mappingCone.mapHomologicalComplexIso f.hom F)

/-- It keeps the inclusion into the cone. -/
theorem termwise_map_coneInr {K L : Cplx C Q D ls ν} (f : K ⟶ L) :
    (termwise F hF).map (coneInr C Q D f) ≫ (termwiseConeIso C Q D F hF f).hom =
      coneInr C Q D ((termwise F hF).map f) :=
  ObjectProperty.hom_ext _ (CochainComplex.mappingCone.map_inr f.hom F)

/-- It keeps the projection of the cone to the shifted source. -/
theorem termwise_map_coneToShift {K L : Cplx C Q D ls ν} (f : K ⟶ L) :
    (termwise F hF).map (coneToShift C Q D f) ≫
        (termwiseShiftIso C Q D F hF 0 1 (zeroShiftPast C Q D F)).hom.app K =
      (termwiseConeIso C Q D F hF f).hom ≫ coneToShift C Q D ((termwise F hF).map f) := by
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => ?_)
  have h := HomologicalComplex.congr_hom (CochainComplex.mappingCone.map_δ f.hom F) n
  have h' : F.map ((CochainComplex.mappingCone.triangle f.hom).mor₃.f n) =
      (CochainComplex.mappingCone.mapHomologicalComplexIso f.hom F).hom.f n ≫
        (CochainComplex.mappingCone.triangle ((F.mapHomologicalComplex _).map f.hom)).mor₃.f n :=
    (Category.comp_id _).symm.trans h
  show F.map ((CochainComplex.mappingCone.triangle f.hom).mor₃.f n ≫
        (gradingShiftZeroIso C Q D ls ν).hom.app (K.obj.X (n + 1))) ≫
      (zeroShiftPast C Q D F).hom.app (K.obj.X (n + 1)) =
    (CochainComplex.mappingCone.mapHomologicalComplexIso f.hom F).hom.f n ≫
      (CochainComplex.mappingCone.triangle ((F.mapHomologicalComplex _).map f.hom)).mor₃.f n ≫
        (gradingShiftZeroIso C Q D ls' ν').hom.app (F.obj (K.obj.X (n + 1)))
  refine Eq.trans ?_ ((congrArg (· ≫ _) h').trans (Category.assoc _ _ _))
  refine (congrArg (· ≫ _) (F.map_comp _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  simp [zeroShiftPast]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (((F.map_comp _ _).symm.trans (congrArg F.map ((gradingShiftZeroIso C Q D ls ν).hom_inv_id_app
      (K.obj.X (n + 1))))).trans (F.map_id _))).trans (Category.id_comp _))

end Cone

variable {C Q D} in
/-- A triangle of a map is that of a map of complexes of projectives. -/
theorem exists_projective_cone (h : HasUpperResolutions C Q D ls ν) {K L : Cplx C Q D ls ν}
    (f : K ⟶ L) :
    ∃ (P R : Cplx C Q D ls ν) (g : P ⟶ R), IsProjectiveCplx P ∧ IsProjectiveCplx R ∧
      IsProjectiveCplx (cone C Q D g) ∧
      ∃ (eK : (scaledQuasiIso C Q D ls ν).Q.obj P ≅ (scaledQuasiIso C Q D ls ν).Q.obj K)
        (eL : (scaledQuasiIso C Q D ls ν).Q.obj R ≅ (scaledQuasiIso C Q D ls ν).Q.obj L)
        (eC : (scaledQuasiIso C Q D ls ν).Q.obj (cone C Q D g) ≅
          (scaledQuasiIso C Q D ls ν).Q.obj (cone C Q D f)),
        (scaledQuasiIso C Q D ls ν).Q.map g ≫ eL.hom =
            eK.hom ≫ (scaledQuasiIso C Q D ls ν).Q.map f ∧
          (scaledQuasiIso C Q D ls ν).Q.map (coneInr C Q D g) ≫ eC.hom =
            eL.hom ≫ (scaledQuasiIso C Q D ls ν).Q.map (coneInr C Q D f) ∧
          (scaledQuasiIso C Q D ls ν).Q.map (coneToShift C Q D g) ≫
              (shift C Q D ls ν 0 1).map eK.hom =
            eC.hom ≫ (scaledQuasiIso C Q D ls ν).Q.map (coneToShift C Q D f) := by
  let W := scaledQuasiIso C Q D ls ν
  obtain ⟨P, εK, hP, hεK⟩ := exists_resolution_cplx C Q D ls ν h K
  obtain ⟨R, εL, hR, hεL⟩ := exists_resolution_cplx C Q D ls ν h L
  have := hP.isKProjective
  obtain ⟨g, ⟨H⟩⟩ := FloerLinks.exists_lift_up_to_homotopy εL.hom (εK.hom ≫ f.hom)
  let g' : P ⟶ R := ObjectProperty.homMk g
  let m : cone C Q D g' ⟶ cone C Q D f :=
    ObjectProperty.homMk (CochainComplex.mappingCone.mapOfHomotopy H)
  have hm : QuasiIso m.hom := FloerLinks.quasiIso_mapOfHomotopy H
  have iso : ∀ {X Y : Cplx C Q D ls ν} (φ : X ⟶ Y), QuasiIso φ.hom → IsIso (W.Q.map φ) :=
    fun φ hφ => Localization.inverts _ W _ ((scaledQuasiIso_iff C Q D ls ν φ).2 hφ)
  have := iso εK hεK
  have := iso εL hεL
  have := iso m hm
  have hC : IsProjectiveCplx (cone C Q D g') :=
    FloerLinks.projective_mappingCone_X g hP hR
  refine ⟨P, R, g', hP, hR, hC, asIso (W.Q.map εK), asIso (W.Q.map εL), asIso (W.Q.map m),
    ?_, ?_, ?_⟩
  · exact ((W.Q.map_comp _ _).symm.trans
      (Q_map_eq_of_homotopy C Q D ls ν (g' ≫ εL) (εK ≫ f) H)).trans (W.Q.map_comp _ _)
  · refine ((W.Q.map_comp _ _).symm.trans (congrArg W.Q.map ?_)).trans (W.Q.map_comp _ _)
    exact ObjectProperty.hom_ext _ (CochainComplex.mappingCone.triangleMapOfHomotopy_comm₂ H)
  · refine ((W.Q.map_comp _ ((shiftComplex C Q D ls ν 0 1).map εK)).symm.trans
      (congrArg W.Q.map ?_)).trans (W.Q.map_comp _ _)
    refine ObjectProperty.hom_ext _ ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((NatTrans.mapHomologicalComplex (toGradingShiftZero C Q D) (ComplexShape.up ℤ)).naturality
        ((shiftFunctor _ (1 : ℤ)).map εK.hom)).symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _)
      (CochainComplex.mappingCone.triangleMapOfHomotopy_comm₃ H).symm) ?_)
    exact Category.assoc _ _ _

/-- Two squares with invertible sides compose into one. -/
theorem square_trans {E : Type*} [Category E] {X₁ X₂ K₁ K₂ P₁ P₂ : E} {u : X₁ ⟶ X₂}
    {q : K₁ ⟶ K₂} {p : P₁ ⟶ P₂} {x₁ : X₁ ≅ K₁} {x₂ : X₂ ≅ K₂} {e₁ : P₁ ≅ K₁} {e₂ : P₂ ≅ K₂}
    (h : u ≫ x₂.hom = x₁.hom ≫ q) (k : p ≫ e₂.hom = e₁.hom ≫ q) :
    u ≫ x₂.hom ≫ e₂.inv = (x₁.hom ≫ e₁.inv) ≫ p := by
  rw [← cancel_mono e₂.hom]
  simp [h, k]

variable {C Q D} in
/-- A left derived functor is exact, and graded when the functor of modules commutes with the
shifts of the grading. -/
theorem isBlockExactGraded_of_isLeftDerived (h : HasUpperResolutions C Q D ls ν)
    {F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν'} [F.Additive] {hF : IsDegreeBounded C Q D F}
    (hσ : ∀ a : ℤ, Nonempty
      (gradingShift C Q D ls ν (-a) ⋙ F ≅ F ⋙ gradingShift C Q D ls' ν' (-a)))
    {Φ : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (hΦ : IsLeftDerived F hF Φ) : IsBlockExactGraded C Q D Φ := by
  obtain ⟨α, hα⟩ := hΦ
  let W := scaledQuasiIso C Q D ls ν
  let W' := scaledQuasiIso C Q D ls' ν'
  refine ⟨?_, fun a => ⟨(exists_derivedShiftIso C Q D h α a 0
    (termwiseShiftIso C Q D F hF a 0 (hσ a).some)).choose⟩⟩
  obtain ⟨γ, hγ⟩ := exists_derivedShiftIso C Q D h α 0 1
    (termwiseShiftIso C Q D F hF 0 1 (zeroShiftPast C Q D F))
  refine ⟨γ, fun X Y Z u v w hT => ?_⟩
  obtain ⟨K, L, f, eX, eY, eZ, h1, h2, h3⟩ := hT
  obtain ⟨P, R, g, hP, hR, hC, eK, eL, eC, k1, k2, k3⟩ := exists_projective_cone h f
  have := isIso_counit_app h α P hP
  have := isIso_counit_app h α R hR
  have := isIso_counit_app h α _ hC
  let aC : Φ.obj (W.Q.obj (cone C Q D g)) ≅ W'.Q.obj (cone C Q D ((termwise F hF).map g)) :=
    asIso (α.app (cone C Q D g)) ≪≫ W'.Q.mapIso (termwiseConeIso C Q D F hF g)
  let S := shift C Q D ls ν 0 1
  let S' := shift C Q D ls' ν' 0 1
  -- the triangle of `g`
  have std : IsBlockTriangle C Q D (Φ.map (W.Q.map g)) (Φ.map (W.Q.map (coneInr C Q D g)))
      (Φ.map (W.Q.map (coneToShift C Q D g)) ≫ γ.hom.app (W.Q.obj P)) := by
    refine ⟨_, _, (termwise F hF).map g, asIso (α.app P), asIso (α.app R), aC, ?_, ?_, ?_⟩
    · exact α.naturality g
    · refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (α.naturality (coneInr C Q D g))).trans ?_)
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      exact (W'.Q.map_comp _ _).symm.trans (congrArg W'.Q.map (termwise_map_coneInr C Q D F hF g))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hγ P)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (α.naturality (coneToShift C Q D g))).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
      exact ((W'.Q.map_comp _ _).symm.trans
        (congrArg W'.Q.map (termwise_map_coneToShift C Q D F hF g))).trans (W'.Q.map_comp _ _)
  -- compare the given triangle with it
  let a := eX ≪≫ eK.symm
  let b := eY ≪≫ eL.symm
  let c := eZ ≪≫ eC.symm
  have hu : u ≫ b.hom = a.hom ≫ W.Q.map g := square_trans h1 k1
  have hv : v ≫ c.hom = b.hom ≫ W.Q.map (coneInr C Q D g) := square_trans h2 k2
  have hw : w ≫ S.map a.hom = c.hom ≫ W.Q.map (coneToShift C Q D g) :=
    (congrArg (w ≫ ·) (S.map_comp _ _)).trans
      (square_trans (x₂ := S.mapIso eX) (e₂ := S.mapIso eK) (x₁ := eZ) (e₁ := eC) h3 k3)
  refine isBlockTriangle_of_iso C Q D (Φ.mapIso a) (Φ.mapIso b) (Φ.mapIso c) ?_ ?_ ?_ std
  · exact ((Φ.map_comp _ _).symm.trans (congrArg Φ.map hu)).trans (Φ.map_comp _ _)
  · exact ((Φ.map_comp _ _).symm.trans (congrArg Φ.map hv)).trans (Φ.map_comp _ _)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (γ.hom.naturality a.hom).symm).trans ?_)
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (((Φ.map_comp _ _).symm.trans (congrArg Φ.map hw)).trans (Φ.map_comp _ _)))).trans
        (Category.assoc _ _ _)

end FloerLinks.Webster
