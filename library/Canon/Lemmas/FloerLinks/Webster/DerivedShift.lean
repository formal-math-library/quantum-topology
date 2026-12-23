/-
Left derived functors on C↑ commute with the shifts.
-/
import Canon.Lemmas.FloerLinks.Webster.DerivedExists

/-!
# Left derived functors on `C↑` commute with the shifts

An isomorphism that moves a shift of the grading past an additive functor `F` of modules moves
the shifts of complexes past its termwise application, hence past the left derived functor,
compatibly with the counit.

## Main definitions

* `FloerLinks.Webster.termwiseShiftIso`: the isomorphism on complexes.
* `FloerLinks.Webster.gradingShiftZeroIso`: the shift of the grading by `-0` is the identity.

## Main results

* `FloerLinks.Webster.projective_gradingShift_obj`: shifted projectives are projective.
* `FloerLinks.Webster.exists_derivedShiftIso`: the isomorphism for the derived functor.
-/

universe u v

open CategoryTheory Limits

namespace FloerLinks.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I) {ls' : Fin l' → I → ℕ} {ν' : Multiset I}

/-- A module is itself with the grading shifted by `-0`. -/
noncomputable def gradingShiftZeroIso :
    𝟭 (Mod C Q D ls ν) ≅ gradingShift C Q D ls ν (-0) :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _
    { hom := ((toGradingShiftZero C Q D).app M).hom
      inv := ⟨LinearMap.id, fun n x (hx : x ∈ M.obj.deg (n - -0)) => by
        rw [neg_zero, sub_zero] at hx
        exact hx⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ => rfl

/-- The shifts by `a` and by `-a` are inverse. -/
noncomputable def gradingShiftNegIso (a b : ℤ) (h : a + b = 0) :
    gradingShift C Q D ls ν a ⋙ gradingShift C Q D ls ν b ≅ 𝟭 (Mod C Q D ls ν) :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _
    { hom := ⟨LinearMap.id, fun n x (hx : x ∈ M.obj.deg (n - b - a)) => by
        rw [show n - b - a = n by omega] at hx
        exact hx⟩
      inv := ⟨LinearMap.id, fun n x hx => by
        show x ∈ M.obj.deg (n - b - a)
        rw [show n - b - a = n by omega]
        exact hx⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ => rfl

/-- The shift of the grading keeps projectives. -/
theorem projective_gradingShift_obj (a : ℤ) (P : Mod C Q D ls ν) (hP : Projective P) :
    Projective ((gradingShift C Q D ls ν a).obj P) :=
  ((CategoryTheory.Equivalence.mk (gradingShift C Q D ls ν a) (gradingShift C Q D ls ν (-a))
    (gradingShiftNegIso C Q D ls ν a (-a) (by omega)).symm
    (gradingShiftNegIso C Q D ls ν (-a) a (by omega))).map_projective_iff P).2 hP

variable {C Q D ls ν} in
/-- The shifts keep complexes of projectives. -/
theorem IsProjectiveCplx.shiftComplex {R : Cplx C Q D ls ν} (h : IsProjectiveCplx R) (a t : ℤ) :
    IsProjectiveCplx ((FoamCat.Webster.shiftComplex C Q D ls ν a t).obj R) :=
  fun i => projective_gradingShift_obj C Q D ls ν (-a) _ (h (i + t))

variable {ls ν}
variable (F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν') [F.Additive] (hF : IsDegreeBounded C Q D F)

/-- An isomorphism moving a shift of the grading past `F` moves a shift of complexes past the
termwise application of `F`. -/
noncomputable def termwiseShiftIso (a t : ℤ)
    (σ : gradingShift C Q D ls ν (-a) ⋙ F ≅ F ⋙ gradingShift C Q D ls' ν' (-a)) :
    shiftComplex C Q D ls ν a t ⋙ termwise F hF ≅
      termwise F hF ⋙ shiftComplex C Q D ls' ν' a t :=
  NatIso.ofComponents (fun K => ObjectProperty.isoMk _
    (HomologicalComplex.Hom.isoOfComponents (fun i => σ.app (K.obj.X (i + t)))
      fun i j _ => by
        have h := σ.hom.naturality (t.negOnePow • K.obj.d (i + t) (j + t))
        dsimp at h ⊢
        rw [Functor.map_units_smul F] at h
        exact h.symm))
    fun {K L} f => ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun i =>
      σ.hom.naturality (f.hom.f (i + t)))

/-- For the shifts by `0` the isomorphism is that of `gradingShiftZeroIso`. -/
noncomputable def zeroShiftPast :
    gradingShift C Q D ls ν (-0) ⋙ F ≅ F ⋙ gradingShift C Q D ls' ν' (-0) :=
  Functor.isoWhiskerRight (gradingShiftZeroIso C Q D ls ν).symm F ≪≫ F.leftUnitor ≪≫
    F.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft F (gradingShiftZeroIso C Q D ls' ν')

/-- A natural transformation into a homotopy invariant functor on `C↑` that is invertible at the
complexes of projectives exhibits a left derived functor. -/
theorem isLeftDerivedFunctor_of_isIso_at_projective {E : Type*} [Category E]
    (h : HasUpperResolutions C Q D ls ν) {G : Cplx C Q D ls ν ⥤ E}
    (hG : ∀ {K L : Cplx C Q D ls ν} (f g : K ⟶ L), Homotopy f.hom g.hom → G.map f = G.map g)
    {Φ : ScaledDerivedCategory C Q D ls ν ⥤ E} (α : (scaledQuasiIso C Q D ls ν).Q ⋙ Φ ⟶ G)
    (hα : ∀ R, IsProjectiveCplx R → IsIso (α.app R)) :
    Φ.IsLeftDerivedFunctor α (scaledQuasiIso C Q D ls ν) := by
  refine FloerLinks.isLeftDerivedFunctor_of_isIso_at_kProjective
    (fun f => scaledQuasiIso_iff C Q D ls ν f) (Q_map_eq_of_homotopy C Q D ls ν)
    (exists_kProjective_resolution C Q D ls ν h) α fun R hR => ?_
  obtain ⟨R₀, ε, hR₀, hε⟩ := exists_resolution_cplx C Q D ls ν h R
  have := hR₀.isKProjective
  have : IsIso ((scaledQuasiIso C Q D ls ν).Q.map ε) :=
    Localization.inverts _ (scaledQuasiIso C Q D ls ν) _ ((scaledQuasiIso_iff C Q D ls ν ε).2 hε)
  obtain ⟨e, he⟩ := (CochainComplex.IsKProjective.quasiIso_iff ε.hom).1 hε
  have : IsIso (G.map ε) := by
    refine ⟨G.map (ObjectProperty.homMk e.inv : R ⟶ R₀), ?_, ?_⟩
    · exact ((G.map_comp _ _).symm.trans (hG _ (𝟙 _)
        ((Homotopy.ofEq (by simp [he])).trans e.homotopyHomInvId))).trans (G.map_id _)
    · exact ((G.map_comp _ _).symm.trans (hG _ (𝟙 _)
        ((Homotopy.ofEq (by simp [he])).trans e.homotopyInvHomId))).trans (G.map_id _)
  have := hα R₀ hR₀
  have : IsIso (((scaledQuasiIso C Q D ls ν).Q ⋙ Φ).map ε) :=
    Functor.map_isIso Φ ((scaledQuasiIso C Q D ls ν).Q.map ε)
  have : IsIso (α.app R₀ ≫ G.map ε) := IsIso.comp_isIso
  exact IsIso.of_isIso_fac_left (α.naturality ε)

variable {F hF} in
/-- The left derived functor commutes with a shift that commutes with the termwise application,
compatibly with its counit. -/
theorem exists_derivedShiftIso (h : HasUpperResolutions C Q D ls ν)
    {Φ : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (α : (scaledQuasiIso C Q D ls ν).Q ⋙ Φ ⟶ termwise F hF ⋙ (scaledQuasiIso C Q D ls' ν').Q)
    [Φ.IsLeftDerivedFunctor α (scaledQuasiIso C Q D ls ν)] (a t : ℤ)
    (e : shiftComplex C Q D ls ν a t ⋙ termwise F hF ≅
      termwise F hF ⋙ shiftComplex C Q D ls' ν' a t) :
    ∃ γ : shift C Q D ls ν a t ⋙ Φ ≅ Φ ⋙ shift C Q D ls' ν' a t, ∀ K : Cplx C Q D ls ν,
      γ.hom.app ((scaledQuasiIso C Q D ls ν).Q.obj K) ≫
          (shift C Q D ls' ν' a t).map (α.app K) =
        α.app ((shiftComplex C Q D ls ν a t).obj K) ≫
          (scaledQuasiIso C Q D ls' ν').Q.map (e.hom.app K) := by
  let W := scaledQuasiIso C Q D ls ν
  let W' := scaledQuasiIso C Q D ls' ν'
  let G := termwise F hF ⋙ shiftComplex C Q D ls' ν' a t ⋙ W'.Q
  have hG : ∀ {K L : Cplx C Q D ls ν} (f g : K ⟶ L),
      Homotopy f.hom g.hom → G.map f = G.map g := fun f g hfg =>
    congrArg (shift C Q D ls' ν' a t).map (termwise_Q_map_eq_of_homotopy C Q D F hF f g hfg)
  let β₁ : W.Q ⋙ shift C Q D ls ν a t ⋙ Φ ⟶ G :=
    { app := fun K => α.app ((shiftComplex C Q D ls ν a t).obj K) ≫ W'.Q.map (e.hom.app K)
      naturality := fun K L f => by
        have h1 := α.naturality ((shiftComplex C Q D ls ν a t).map f)
        have h2 := congrArg W'.Q.map (e.hom.naturality f)
        rw [W'.Q.map_comp, W'.Q.map_comp] at h2
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans ?_)
        exact (Category.assoc _ _ _).symm }
  let β₂ : W.Q ⋙ Φ ⋙ shift C Q D ls' ν' a t ⟶ G :=
    { app := fun K => (shift C Q D ls' ν' a t).map (α.app K)
      naturality := fun K L f => (((shift C Q D ls' ν' a t).map_comp _ _).symm.trans
        (congrArg (shift C Q D ls' ν' a t).map (α.naturality f))).trans
          ((shift C Q D ls' ν' a t).map_comp _ _) }
  have h₁ : (shift C Q D ls ν a t ⋙ Φ).IsLeftDerivedFunctor β₁ W :=
    isLeftDerivedFunctor_of_isIso_at_projective C Q D h hG β₁ fun R hR => by
      have hi := isIso_counit_app h α ((shiftComplex C Q D ls ν a t).obj R) (hR.shiftComplex a t)
      have : IsIso (W'.Q.map (e.hom.app R)) := inferInstance
      exact IsIso.comp_isIso' hi this
  have h₂ : (Φ ⋙ shift C Q D ls' ν' a t).IsLeftDerivedFunctor β₂ W :=
    isLeftDerivedFunctor_of_isIso_at_projective C Q D h hG β₂ fun R hR => by
      have := isIso_counit_app h α R hR
      exact Functor.map_isIso (shift C Q D ls' ν' a t) (α.app R)
  have hu := ((Φ ⋙ shift C Q D ls' ν' a t).isLeftDerivedFunctor_iff_isIso_leftDerivedLift β₂ W
    _ β₁).1 h₁
  exact ⟨asIso ((Φ ⋙ shift C Q D ls' ν' a t).leftDerivedLift β₂ W _ β₁),
    fun K => (Φ ⋙ shift C Q D ls' ν' a t).leftDerived_fac_app β₂ W _ β₁ K⟩

end FloerLinks.Webster
