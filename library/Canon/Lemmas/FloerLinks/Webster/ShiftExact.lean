/-
The shifts and the zero functor of a block are exact and graded.
-/
import Canon.Lemmas.FloerLinks.Webster.BlockExact
import Canon.Lemmas.FoamCategories.Webster.GradingShiftTriangles
import Canon.Lemmas.FoamCategories.Webster.ZeroObjects

/-!
# The shifts of a block are exact and graded

The shift `(a)[t]` commutes with `[1]` by the interchange of the two shifts with the sign
`(-1) ^ t`, and with this isomorphism it keeps exact triangles. The constant functor at a zero
object is exact and graded too.

## Main results

* `FloerLinks.Webster.isBlockExactGraded_shift`
* `FloerLinks.Webster.isBlockExactGraded_of_isZero`
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

section General

open CochainComplex

variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasBinaryBiproducts 𝒞]
  {K L : CochainComplex 𝒞 ℤ} (φ : K ⟶ L) (t : ℤ)

/-- The third map of a shifted cone triangle, with the sign. -/
theorem shift_mor₃ :
    (mappingCone.triangle φ).mor₃⟦t⟧' ≫
        (t.negOnePow • (shiftFunctorComm (CochainComplex 𝒞 ℤ) (1 : ℤ) t).hom.app K) =
      (mappingCone.shiftIso φ t).hom ≫ (mappingCone.triangle (φ⟦t⟧' )).mor₃ := by
  have h : (t.negOnePow • ((mappingCone.triangle φ).mor₃⟦t⟧' ≫
      (shiftFunctorComm (CochainComplex 𝒞 ℤ) (1 : ℤ) t).hom.app K)) ≫
        (𝟙 (K⟦t⟧))⟦(1 : ℤ)⟧' =
      (mappingCone.shiftIso φ t).hom ≫ (mappingCone.triangle (φ⟦t⟧' )).mor₃ :=
    (mappingCone.shiftTriangleIso φ t).hom.comm₃
  rw [CategoryTheory.Functor.map_id] at h
  erw [Category.comp_id] at h
  exact (Linear.comp_units_smul _ _ _).trans h

/-- The third map of a shifted cone triangle after an additive functor on the terms and between
identifications `τ` of complexes. -/
theorem map_shift_mor₃ (G : 𝒞 ⥤ 𝒞) [G.Additive]
    {R : CochainComplex 𝒞 ℤ ⥤ CochainComplex 𝒞 ℤ} (τ : 𝟭 (CochainComplex 𝒞 ℤ) ≅ R) :
    (G.mapHomologicalComplex _).map (((mappingCone.triangle φ).mor₃ ≫
          τ.hom.app (K⟦(1 : ℤ)⟧))⟦t⟧' ) ≫
        (G.mapHomologicalComplex _).map ((τ.inv.app (K⟦(1 : ℤ)⟧))⟦t⟧' ) ≫
        (G.mapHomologicalComplex _).map
          (t.negOnePow • (shiftFunctorComm (CochainComplex 𝒞 ℤ) (1 : ℤ) t).hom.app K) ≫
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso (1 : ℤ)).hom.app (K⟦t⟧) ≫
        τ.hom.app (((G.mapHomologicalComplex _).obj (K⟦t⟧))⟦(1 : ℤ)⟧) =
      ((G.mapHomologicalComplex _).map (mappingCone.shiftIso φ t).hom ≫
          (mappingCone.mapHomologicalComplexIso (φ⟦t⟧' ) G).hom) ≫
        (mappingCone.triangle ((G.mapHomologicalComplex _).map (φ⟦t⟧' ))).mor₃ ≫
          τ.hom.app (((G.mapHomologicalComplex _).obj (K⟦t⟧))⟦(1 : ℤ)⟧) := by
  have hm := mappingCone.map_δ (φ⟦t⟧' ) G
  have e : (G.mapHomologicalComplex _).map (((mappingCone.triangle φ).mor₃ ≫
        τ.hom.app (K⟦(1 : ℤ)⟧))⟦t⟧' ) ≫
      (G.mapHomologicalComplex _).map ((τ.inv.app (K⟦(1 : ℤ)⟧))⟦t⟧' ) =
      (G.mapHomologicalComplex _).map ((mappingCone.triangle φ).mor₃⟦t⟧' ) := by
    refine (Functor.map_comp _ _ _).symm.trans (congrArg _ ?_)
    refine (Functor.map_comp _ _ _).symm.trans (congrArg _ ?_)
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (τ.hom_inv_id_app _)).trans (Category.comp_id _))
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    ((Functor.map_comp _ _ _).symm.trans (congrArg _ (shift_mor₃ φ t))))).trans ?_
  refine ((congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _)).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hm).trans (Category.assoc _ _ _))

end General

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}

/-- A module with its grading shifted by `-0`. -/
def unshiftZero : 𝟭 (Mod C Q D ls ν) ≅ gradingShift C Q D ls ν (-0) :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _
    { hom := ⟨LinearMap.id, fun n x hx => by
        show x ∈ M.obj.deg (n - -0)
        rw [neg_zero, sub_zero]
        exact hx⟩
      inv := ⟨LinearMap.id, fun n x hx => by
        have hx' : x ∈ M.obj.deg (n - -0) := hx
        rw [neg_zero, sub_zero] at hx'
        exact hx'⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ => rfl

/-- It is the map used in the cone triangle. -/
theorem unshiftZero_hom : (unshiftZero C Q D (ls := ls) (ν := ν)).hom = toGradingShiftZero C Q D :=
  rfl

variable (a t : ℤ)

/-- The interchange of `[1]` and `[t]`, with the sign `(-1) ^ t`. -/
def signedComm :
    shiftFunctor (CochainComplex (Mod C Q D ls ν) ℤ) (1 : ℤ) ⋙ shiftFunctor _ t ≅
      shiftFunctor (CochainComplex (Mod C Q D ls ν) ℤ) t ⋙ shiftFunctor _ (1 : ℤ) :=
  NatIso.ofComponents
    (fun X => t.negOnePow • (shiftFunctorComm (CochainComplex (Mod C Q D ls ν) ℤ) 1 t).app X)
    fun {X Y} g => by
      have h := (shiftFunctorComm (CochainComplex (Mod C Q D ls ν) ℤ) (1 : ℤ) t).hom.naturality g
      simp only [Functor.comp_obj, Functor.comp_map] at h
      simp [Units.smul_def, h]

/-- The shift `(a)` of the grading applied to each term. -/
abbrev regrade : CochainComplex (Mod C Q D ls ν) ℤ ⥤ CochainComplex (Mod C Q D ls ν) ℤ :=
  (gradingShift C Q D ls ν (-a)).mapHomologicalComplex (ComplexShape.up ℤ)

/-- A complex with every grading shifted by `-0`. -/
def regradeZero : 𝟭 (CochainComplex (Mod C Q D ls ν) ℤ) ≅ regrade C Q D 0 :=
  (Functor.mapHomologicalComplexIdIso _ _).symm ≪≫
    NatIso.mapHomologicalComplex (unshiftZero C Q D) _

/-- The shifts `(a)[t]` and `[1]` of complexes interchanged, with the sign `(-1) ^ t`. -/
def complexSwap :
    (shiftFunctor (CochainComplex (Mod C Q D ls ν) ℤ) (1 : ℤ) ⋙ regrade C Q D 0) ⋙
        (shiftFunctor _ t ⋙ regrade C Q D a) ≅
      (shiftFunctor (CochainComplex (Mod C Q D ls ν) ℤ) t ⋙ regrade C Q D a) ⋙
        (shiftFunctor _ (1 : ℤ) ⋙ regrade C Q D 0) :=
  Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft _ (regradeZero C Q D).symm ≪≫ Functor.rightUnitor _) _ ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (signedComm C Q D t) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((regrade C Q D a).commShiftIso (1 : ℤ)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerLeft _ ((Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft _ (regradeZero C Q D)) ≪≫ Iso.refl _

/-- The interchange read at a complex. -/
theorem complexSwap_app (X : CochainComplex (Mod C Q D ls ν) ℤ) :
    (complexSwap C Q D a t).hom.app X =
      (regrade C Q D a).map (((regradeZero C Q D).inv.app (X⟦(1 : ℤ)⟧))⟦t⟧' ) ≫
        (regrade C Q D a).map ((signedComm C Q D t).hom.app X) ≫
        ((regrade C Q D a).commShiftIso (1 : ℤ)).hom.app (X⟦t⟧) ≫
        (regradeZero C Q D).hom.app (((regrade C Q D a).obj (X⟦t⟧))⟦(1 : ℤ)⟧) := by
  simp [complexSwap]

/-- The shift `(a)[t]` and `[1]` interchanged, with the sign `(-1) ^ t`. -/
def shiftOneSwap : shiftComplex C Q D ls ν 0 1 ⋙ shiftComplex C Q D ls ν a t ≅
    shiftComplex C Q D ls ν a t ⋙ shiftComplex C Q D ls ν 0 1 :=
  NatIso.ofComponents (fun K => ObjectProperty.isoMk _ ((complexSwap C Q D a t).app K.obj))
    fun f => ObjectProperty.hom_ext _ ((complexSwap C Q D a t).hom.naturality f.hom)

/-- The shifted cone is the cone of the shifted map. -/
def shiftConeIso {K L : Cplx C Q D ls ν} (f : K ⟶ L) :
    (shiftComplex C Q D ls ν a t).obj (cone C Q D f) ≅
      cone C Q D ((shiftComplex C Q D ls ν a t).map f) :=
  ObjectProperty.isoMk _
    (((gradingShift C Q D ls ν (-a)).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
        (CochainComplex.mappingCone.shiftIso f.hom t) ≪≫
      CochainComplex.mappingCone.mapHomologicalComplexIso (f.hom⟦t⟧' ) (gradingShift C Q D ls ν (-a)))

/-- It respects the inclusions of the targets. -/
theorem shift_coneInr {K L : Cplx C Q D ls ν} (f : K ⟶ L) :
    (shiftComplex C Q D ls ν a t).map (coneInr C Q D f) ≫ (shiftConeIso C Q D a t f).hom =
      coneInr C Q D ((shiftComplex C Q D ls ν a t).map f) := by
  refine ObjectProperty.hom_ext _ ?_
  have h : (CochainComplex.mappingCone.inr f.hom)⟦t⟧' ≫
      (CochainComplex.mappingCone.shiftIso f.hom t).hom =
        CochainComplex.mappingCone.inr (f.hom⟦t⟧' ) := by
    rw [← Iso.eq_comp_inv]
    simp [CochainComplex.mappingCone.shiftIso]
  show (regrade C Q D a).map ((CochainComplex.mappingCone.inr f.hom)⟦t⟧' ) ≫
      (regrade C Q D a).map (CochainComplex.mappingCone.shiftIso f.hom t).hom ≫
      (CochainComplex.mappingCone.mapHomologicalComplexIso _ _).hom = _
  rw [← Category.assoc, ← Functor.map_comp, h]
  exact CochainComplex.mappingCone.map_inr _ _

/-- It respects the projections onto the shifted sources, up to the interchange. -/
theorem shift_coneToShift {K L : Cplx C Q D ls ν} (f : K ⟶ L) :
    (shiftComplex C Q D ls ν a t).map (coneToShift C Q D f) ≫
        (shiftOneSwap C Q D a t).hom.app K =
      (shiftConeIso C Q D a t f).hom ≫
        coneToShift C Q D ((shiftComplex C Q D ls ν a t).map f) := by
  refine ObjectProperty.hom_ext _ ?_
  refine Eq.trans ?_ (map_shift_mor₃ f.hom t (gradingShift C Q D ls ν (-a)) (regradeZero C Q D))
  refine congrArg (_ ≫ ·) ?_
  exact (complexSwap_app C Q D a t K.obj)

/-- The interchange of `(a)[t]` and `[1]` on a block of `𝒱^λ`. -/
def derivedShiftOneSwap : shift C Q D ls ν 0 1 ⋙ shift C Q D ls ν a t ≅
    shift C Q D ls ν a t ⋙ shift C Q D ls ν 0 1 :=
  (Localization.whiskeringLeftFunctor' (scaledQuasiIso C Q D ls ν).Q
    (scaledQuasiIso C Q D ls ν) (ScaledDerivedCategory C Q D ls ν)).preimageIso
      (NatIso.ofComponents (fun K => (scaledQuasiIso C Q D ls ν).Q.mapIso
        ((shiftOneSwap C Q D a t).app K)) fun {K L} f => by
        refine (((scaledQuasiIso C Q D ls ν).Q.map_comp _ _).symm.trans ?_).trans
          ((scaledQuasiIso C Q D ls ν).Q.map_comp _ _)
        exact congrArg _ ((shiftOneSwap C Q D a t).hom.naturality f))

/-- On a complex it is the interchange of complexes. -/
theorem derivedShiftOneSwap_hom_app (K : Cplx C Q D ls ν) :
    (derivedShiftOneSwap C Q D a t).hom.app ((scaledQuasiIso C Q D ls ν).Q.obj K) =
      (scaledQuasiIso C Q D ls ν).Q.map ((shiftOneSwap C Q D a t).hom.app K) :=
  congr_app (Functor.map_preimage (Localization.whiskeringLeftFunctor'
    (scaledQuasiIso C Q D ls ν).Q (scaledQuasiIso C Q D ls ν)
      (ScaledDerivedCategory C Q D ls ν)) _) K

/-- The shift `(b)` on a block is the shift of the grading. -/
def shiftZeroIso (b : ℤ) :
    shift C Q D ls ν b 0 ≅ derivedGradingShift C Q D ls ν (-b) :=
  (Localization.whiskeringLeftFunctor' (scaledQuasiIso C Q D ls ν).Q
    (scaledQuasiIso C Q D ls ν) (ScaledDerivedCategory C Q D ls ν)).preimageIso
      (NatIso.ofComponents (fun K => (scaledQuasiIso C Q D ls ν).Q.mapIso
        (ObjectProperty.isoMk _ ((regrade C Q D b).mapIso
          ((shiftFunctorZero (CochainComplex (Mod C Q D ls ν) ℤ) ℤ).app K.obj)))) fun {K L} f => by
        refine (((scaledQuasiIso C Q D ls ν).Q.map_comp _ _).symm.trans ?_).trans
          ((scaledQuasiIso C Q D ls ν).Q.map_comp _ _)
        refine congrArg _ (ObjectProperty.hom_ext _ ?_)
        exact ((regrade C Q D b).map_comp _ _).symm.trans ((congrArg _
          ((shiftFunctorZero (CochainComplex (Mod C Q D ls ν) ℤ) ℤ).hom.naturality f.hom)).trans
            ((regrade C Q D b).map_comp _ _)))

/-- The shift `(a)[t]` of a block is exact and graded. -/
theorem isBlockExactGraded_shift :
    IsBlockExactGraded C Q D (shift C Q D ls ν a t) := by
  refine ⟨⟨derivedShiftOneSwap C Q D a t, fun X Y Z u v w h => ?_⟩, fun b => ⟨?_⟩⟩
  · obtain ⟨K, L, f, eX, eY, eZ, h1, h2, h3⟩ := h
    let S := shift C Q D ls ν a t
    let W := scaledQuasiIso C Q D ls ν
    refine ⟨(shiftComplex C Q D ls ν a t).obj K, (shiftComplex C Q D ls ν a t).obj L,
      (shiftComplex C Q D ls ν a t).map f, S.mapIso eX, S.mapIso eY,
      S.mapIso eZ ≪≫ W.Q.mapIso (shiftConeIso C Q D a t f), ?_, ?_, ?_⟩
    · exact (S.map_comp _ _).symm.trans ((congrArg S.map h1).trans (S.map_comp _ _))
    · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        ((S.map_comp _ _).symm.trans ((congrArg S.map h2).trans (S.map_comp _ _))))).trans ?_
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      exact (W.Q.map_comp _ _).symm.trans (congrArg W.Q.map (shift_coneInr C Q D a t f))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        ((derivedShiftOneSwap C Q D a t).hom.naturality eX.hom).symm).trans ?_)
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        ((S.map_comp _ _).symm.trans ((congrArg S.map h3).trans (S.map_comp _ _))))).trans ?_
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)).trans (Category.assoc _ _ _).symm
      rw [derivedShiftOneSwap_hom_app]
      exact (W.Q.map_comp _ _).symm.trans ((congrArg W.Q.map
        (shift_coneToShift C Q D a t f)).trans (W.Q.map_comp _ _))
  · exact Functor.isoWhiskerRight (shiftZeroIso C Q D b) _ ≪≫
      (derivedShiftSwap C Q D ls ν (-b) a t).symm ≪≫
      Functor.isoWhiskerLeft _ (shiftZeroIso C Q D b).symm

/-- The cone of a map between complexes with trivial terms has trivial terms. -/
theorem subsingleton_cone {K L : Cplx C Q D ls ν} (f : K ⟶ L)
    (hK : ∀ i, Subsingleton (K.obj.X i).obj.carrier)
    (hL : ∀ i, Subsingleton (L.obj.X i).obj.carrier) (i : ℤ) :
    Subsingleton ((cone C Q D f).obj.X i).obj.carrier := by
  refine ⟨fun x y => ?_⟩
  have hid : 𝟙 ((CochainComplex.mappingCone f.hom).X i) = 0 := by
    have h1 : ((CochainComplex.mappingCone.fst f.hom).1.v i (i + 1) rfl) = 0 :=
      ObjectProperty.hom_ext _ (Subtype.ext (LinearMap.ext fun _ => (hK (i + 1)).elim _ _))
    have h2 : ((CochainComplex.mappingCone.snd f.hom).v i i (add_zero i)) = 0 :=
      ObjectProperty.hom_ext _ (Subtype.ext (LinearMap.ext fun _ => (hL i).elim _ _))
    rw [← CochainComplex.mappingCone.id_X f.hom i (i + 1) rfl, h1, h2, zero_comp, zero_comp,
      add_zero]
  have h0 : ∀ z : ((cone C Q D f).obj.X i).obj.carrier, z = 0 := fun z =>
    congrArg (fun p => p.hom.1 z) hid
  rw [h0 x, h0 y]

/-- A functor between blocks all of whose values are zero is exact and graded. -/
theorem isBlockExactGraded_of_isZero
    (Φ : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν')
    (h : ∀ X, IsZero (Φ.obj X)) : IsBlockExactGraded C Q D Φ := by
  have h' : ∀ a t X, IsZero ((Φ ⋙ shift C Q D ls' ν' a t).obj X) := fun a t X =>
    isZero_shift C Q D ls' ν' a t (h X)
  refine ⟨⟨NatIso.ofComponents (fun X => (h _).iso (h' 0 1 X))
    fun _ => (h _).eq_of_src _ _, fun X Y Z u v w _ => ?_⟩,
    fun a => ⟨NatIso.ofComponents (fun X => (h _).iso (h' a 0 X))
      fun _ => (h _).eq_of_src _ _⟩⟩
  have hz := subsingleton_zeroCplx C Q D ls' ν'
  have hc := isZero_of_subsingleton C Q D ls' ν' _
    (subsingleton_cone C Q D (0 : zeroCplx C Q D ls' ν' ⟶ zeroCplx C Q D ls' ν') hz hz)
  exact ⟨zeroCplx C Q D ls' ν', zeroCplx C Q D ls' ν', 0,
    (h X).iso (isZero_zeroCplx C Q D ls' ν'), (h Y).iso (isZero_zeroCplx C Q D ls' ν'),
    (h Z).iso hc, (h X).eq_of_src _ _, (h Y).eq_of_src _ _, (h Z).eq_of_src _ _⟩

end FloerLinks.Webster
