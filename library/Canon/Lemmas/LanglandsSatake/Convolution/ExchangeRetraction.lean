import Canon.Lemmas.ClassicalLanglands.SixOperations.SmoothRelativeShift
import Canon.Lemmas.LanglandsSatake.Convolution.LiftExact
import Canon.Lemmas.LanglandsSatake.Convolution.LowestBound
import Canon.Lemmas.LanglandsSatake.Convolution.SupportFunctorSections
import Canon.Lemmas.LanglandsSatake.DirectImageSmoothLowest
import Canon.Lemmas.LanglandsSatake.InverseImage.SmoothPullbackSingle

/-!
# A retraction from an exchange

Let `L A` be the cohomology in degree `-d` of `RΓ_E q^! A`, the only one for `A` in a class `Q` on
which `L` is fully faithful.  If `RΓ_E q^! q_*` is `f_* f^!` there for a map `f` smooth of relative
dimension `d` along which modules descend, then `H^{-d} q_*` undoes `L` on `Q`, naturally.

## Main results

* `LanglandsSatake.nonempty_retraction_of_exchange`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.ProperComparison

namespace LanglandsSatake

section Conjugate

variable {A HB HZ HW DB DZ DW : Type*} [Category* A] [Category* HB] [Category* HZ] [Category* HW]
  [Category* DB] [Category* DZ] [Category* DW] {G₀ : A ⥤ HB} {pl : HB ⥤ HZ} {S : HZ ⥤ HZ}
  {ps : HZ ⥤ HB} {pl' : HZ ⥤ HW} {ps' : HW ⥤ HZ} {ιB : HB ⥤ DB} {ιZ : HZ ⥤ DZ} {ιW : HW ⥤ DW}
  {dq : DZ ⥤ DB} {sq : DB ⥤ DZ} {Γ : DZ ⥤ DZ} {sf : DZ ⥤ DW} {df : DW ⥤ DZ} {K : A ⥤ DZ}

/-- An exchange between functors read on the ambient categories. -/
def exchangeConjugateIso (ex : pl ⋙ S ⋙ ps ⋙ pl ⋙ S ≅ pl ⋙ S ⋙ pl' ⋙ ps')
    (h₁ : ps ⋙ ιB ≅ ιZ ⋙ dq) (h₂ : pl ⋙ ιZ ≅ ιB ⋙ sq) (h₃ : pl' ⋙ ιW ≅ ιZ ⋙ sf)
    (h₄ : ps' ⋙ ιZ ≅ ιW ⋙ df) (eS : S ⋙ ιZ ≅ ιZ ⋙ Γ) (eK : (G₀ ⋙ pl ⋙ S) ⋙ ιZ ≅ K) :
    K ⋙ dq ⋙ sq ⋙ Γ ≅ K ⋙ sf ⋙ df :=
  let a : K ⋙ dq ≅ (G₀ ⋙ pl ⋙ S ⋙ ps) ⋙ ιB :=
    Functor.isoWhiskerRight eK.symm dq ≪≫ (Functor.isoWhiskerLeft (G₀ ⋙ pl ⋙ S) h₁).symm
  let b : K ⋙ dq ⋙ sq ⋙ Γ ≅ (G₀ ⋙ pl ⋙ S ⋙ ps ⋙ pl ⋙ S) ⋙ ιZ :=
    Functor.isoWhiskerRight a (sq ⋙ Γ) ≪≫
      Functor.isoWhiskerLeft (G₀ ⋙ pl ⋙ S ⋙ ps) (Functor.isoWhiskerRight h₂.symm Γ) ≪≫
      (Functor.isoWhiskerLeft (G₀ ⋙ pl ⋙ S ⋙ ps ⋙ pl) eS).symm
  let c : (G₀ ⋙ pl ⋙ S ⋙ pl' ⋙ ps') ⋙ ιZ ≅ K ⋙ sf ⋙ df :=
    Functor.isoWhiskerLeft (G₀ ⋙ pl ⋙ S ⋙ pl') h₄ ≪≫
      Functor.isoWhiskerLeft (G₀ ⋙ pl ⋙ S) (Functor.isoWhiskerRight h₃ df) ≪≫
      Functor.isoWhiskerRight eK (sf ⋙ df)
  b ≪≫ Functor.isoWhiskerRight (Functor.isoWhiskerLeft G₀ ex) ιZ ≪≫ c

/-- A lift followed by two functors read on the ambient categories. -/
def liftConjugateIso {F : A ⥤ DB} (h₀ : G₀ ⋙ ιB ≅ F) (h₂ : pl ⋙ ιZ ≅ ιB ⋙ sq)
    (eS : S ⋙ ιZ ≅ ιZ ⋙ Γ) (eB : F ⋙ sq ⋙ Γ ≅ K) : (G₀ ⋙ pl ⋙ S) ⋙ ιZ ≅ K :=
  Functor.isoWhiskerLeft (G₀ ⋙ pl) eS ≪≫
    Functor.isoWhiskerLeft G₀ (Functor.isoWhiskerRight h₂ Γ) ≪≫
    Functor.isoWhiskerRight h₀ (sq ⋙ Γ) ≪≫ eB

/-- The image of the lowest degree, read through an exchange and a descent. -/
def lowestConjugateIso {ι : A ⥤ HB} {L : HB ⥤ HZ} {Φ : A ⥤ A} {s₁ : HZ ⥤ DZ} {Hm : DB ⥤ HB}
    {s₀ : HB ⥤ DB} {He H₃ : DZ ⥤ HZ} {t t₂ : HW ⥤ DW} {T : HZ ⥤ HW}
    (hΦ : Φ ⋙ ι ≅ (ι ⋙ L ⋙ s₁ ⋙ dq) ⋙ Hm)
    {G : DB ⥤ DZ} (eG : G ≅ sq ⋙ Γ)
    (l : (ι ⋙ L ⋙ s₁ ⋙ dq) ⋙ Hm ⋙ s₀ ⋙ G ⋙ He ≅ (ι ⋙ L ⋙ s₁ ⋙ dq) ⋙ G ⋙ H₃)
    (e : ((ι ⋙ L) ⋙ s₁) ⋙ dq ⋙ sq ⋙ Γ ≅ (ι ⋙ L) ⋙ (T ⋙ t₂) ⋙ df)
    (ej : t₂ ⋙ df ⋙ H₃ ≅ t ⋙ df ⋙ He) {C : Type*} [Category* C] {lC : A ⥤ C} {ιC : C ⥤ HZ}
    (hC : lC ⋙ ιC ≅ ι ⋙ L) (eD : ιC ⋙ T ⋙ t ⋙ df ⋙ He ≅ ιC) :
    Φ ⋙ ι ⋙ s₀ ⋙ sq ⋙ Γ ⋙ He ≅ ι ⋙ L :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight hΦ (s₀ ⋙ sq ⋙ Γ ⋙ He) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (ι ⋙ L ⋙ s₁ ⋙ dq)
      (Functor.isoWhiskerLeft (Hm ⋙ s₀) (Functor.isoWhiskerRight eG He).symm) ≪≫
    l ≪≫ Functor.isoWhiskerLeft (ι ⋙ L ⋙ s₁ ⋙ dq) (Functor.isoWhiskerRight eG H₃) ≪≫
    Functor.isoWhiskerRight e H₃ ≪≫ Functor.isoWhiskerLeft ((ι ⋙ L) ⋙ T) ej ≪≫
    Functor.isoWhiskerRight hC.symm (T ⋙ t ⋙ df ⋙ He) ≪≫ Functor.isoWhiskerLeft lC eD ≪≫ hC

/-- An endofunctor isomorphic to the identity, read in the ambient category in another degree. -/
def retractionConjugateIso {ι : A ⥤ HB} {L : HB ⥤ HZ} {Φ : A ⥤ A} {s s₁ : HZ ⥤ DZ}
    {He Hm : DB ⥤ HB} (hΦ : Φ ⋙ ι ≅ (ι ⋙ L ⋙ s₁ ⋙ dq) ⋙ Hm) (eI : Φ ≅ 𝟭 A)
    (eq : s₁ ⋙ dq ⋙ Hm ≅ s ⋙ dq ⋙ He) : ι ⋙ L ⋙ s ⋙ dq ⋙ He ≅ ι :=
  Functor.isoWhiskerLeft ι (Functor.isoWhiskerLeft L eq.symm) ≪≫ hΦ.symm ≪≫
    Functor.isoWhiskerRight eI ι ≪≫ Functor.leftUnitor ι

end Conjugate

/-- A composite concentrated in one degree is its cohomology there. -/
theorem nonempty_comp_iso_homology_single {J A B C : Type*} [Category* J] [Category* A]
    [Category* B] [Category* C] [Abelian C] [HasDerivedCategory C] {ι : J ⥤ A} {F : A ⥤ B}
    {G₁ : B ⥤ DerivedCategory C} {G₂ : DerivedCategory C ⥤ DerivedCategory C} (n : ℤ)
    (h : ∀ j i, i ≠ n → IsZero ((homologyFunctor C i).obj (G₂.obj (G₁.obj (F.obj (ι.obj j)))))) :
    Nonempty ((ι ⋙ F) ⋙ G₁ ⋙ G₂ ≅
      (ι ⋙ F ⋙ G₁ ⋙ G₂ ⋙ homologyFunctor C n) ⋙ singleFunctor C n) :=
  nonempty_iso_homology_comp_singleFunctor _ n h

attribute [local instance] DerivedCategory.kInjectiveDerivedCommShift

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {Z B W : SmoothVariety k}

omit [IsAlgClosed k] in
/-- Along a map smooth of relative dimension `d` the extraordinary inverse image of a module in
degree `n` is its inverse image in degree `n - d`, naturally. -/
theorem nonempty_singleFunctor_shriekPullback_iso (f : W ⟶ Z) (d : ℕ)
    [SmoothOfRelativeDimension d (toSchemeHom f)] (n m : ℤ) (h : m + d = n) :
    Nonempty (singleFunctor _ n ⋙ shriekPullback f.hom ≅
      (transferBimodule f.hom).sheafTensorOnSheaves ⋙
        singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf W.obj)) m) := by
  have := W.property.1
  have := W.property.2.2
  have := Z.property.1
  have : SmoothOfRelativeDimension d f.hom.left := ‹SmoothOfRelativeDimension d (toSchemeHom f)›
  have : Smooth f.hom.left := SmoothOfRelativeDimension.smooth d _
  exact ⟨Functor.isoWhiskerLeft _ (shriekPullbackSmoothIso f.hom d) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedInverseImageSingleIso f.hom n) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((singleFunctors _).shiftIso (d : ℤ) m n (by omega))⟩

variable (E : Closeds Z.obj.left.toTopCat) (D : Z.obj.left.Opens) (hD : D = E.compl) (d : ℕ)
  (q : Z ⟶ B) (f : W ⟶ Z) [SmoothOfRelativeDimension d (toSchemeHom f)]
  (Q : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf B.obj)))
  [Q.IsClosedUnderIsomorphisms] (hzero : ∀ A, IsZero A → Q A)
  (hQ : ∀ A, Q A → haveI := B.property.1; IsHolonomicDModule A)

/-- The lift of `B`-modules: the cohomology in degree `-d` of their sections with support. -/
abbrev sectionsLift :
    SheafOfModules.{u} (differentialOperatorSheaf B.obj) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Z.obj) :=
  singleFunctor _ 0 ⋙ shriekPullback q.hom ⋙
    derivedSupportedSections E (differentialOperatorSheaf Z.obj) ⋙ homologyFunctor _ (-(d : ℤ))

/-- The sections with support of the inverse image, as a functor of complexes. -/
abbrev supportedShriekPullback :
    DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf B.obj)) ⥤
      DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z.obj)) :=
  haveI := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Z.obj)
  shriekPullback q.hom ⋙ kInjectiveDerived (supportedSections E (differentialOperatorSheaf Z.obj))

include hQ hD in
omit [Q.IsClosedUnderIsomorphisms] in
set_option maxHeartbeats 400000 in
/-- The exchange on the lifts, with the direct image in the class. -/
theorem exists_exchange_liftIso
    (hdeg : ∀ A, Q A → ∀ i, i ≠ -(d : ℤ) → IsZero ((homologyFunctor _ i).obj
      ((derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj
        ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj A)))))
    (hex : Nonempty (P.holPull q ⋙ supportFunctor I.operations D ⋙ P.holPush q ⋙ P.holPull q ⋙
        supportFunctor I.operations D ≅
      P.holPull q ⋙ supportFunctor I.operations D ⋙ P.holPull f ⋙ P.holPush f)) :
    Nonempty (((Q.ι ⋙ sectionsLift E d q) ⋙ singleFunctor _ (-(d : ℤ))) ⋙ directImage q.hom ⋙
        shriekPullback q.hom ⋙ derivedSupportedSections E (differentialOperatorSheaf Z.obj) ≅
      (Q.ι ⋙ sectionsLift E d q) ⋙ ((transferBimodule f.hom).sheafTensorOnSheaves ⋙
        singleFunctor _ (-(2 * d : ℤ))) ⋙ directImage f.hom) ∧
    ∀ A : Q.FullSubcategory, IsHolonomicDModule ((sectionsLift E d q).obj A.obj) ∧
      ∃ K : Hol.{w} Z, I.operations.vanishesOn Z D K ∧
        Nonempty (K.obj ≅ (singleFunctor _ (-(d : ℤ))).obj ((sectionsLift E d q).obj A.obj)) := by
  have := B.property.1
  have := Z.property.1
  have := W.property.1
  obtain ⟨eS⟩ := nonempty_supportFunctor_iso I E D hD
  obtain ⟨ex⟩ := hex
  obtain ⟨ef⟩ := nonempty_singleFunctor_shriekPullback_iso f d (-(d : ℤ)) (-(2 * d : ℤ)) (by omega)
  let G₀ : Q.FullSubcategory ⥤ Hol.{w} B := (holonomicComplexes B.obj).lift
    (Q.ι ⋙ singleFunctor _ 0) fun A => holonomicComplexes_single B.obj (hQ A.obj A.property)
  let L' := Q.ι ⋙ sectionsLift E d q
  -- the lift is the supported part of the inverse image, in its degree
  obtain ⟨eB⟩ : Nonempty ((Q.ι ⋙ singleFunctor _ 0) ⋙ shriekPullback q.hom ⋙
        derivedSupportedSections E (differentialOperatorSheaf Z.obj) ≅
      L' ⋙ singleFunctor _ (-(d : ℤ))) :=
    nonempty_comp_iso_homology_single _ fun A => hdeg A.obj A.property
  let ιB := (holonomicComplexes B.obj).ι
  let ιZ := (holonomicComplexes Z.obj).ι
  let ιW := (holonomicComplexes W.obj).ι
  have h₁ : P.holPush q ⋙ ιB ≅ ιZ ⋙ directImage q.hom := ObjectProperty.liftCompιIso _ _ _
  have h₂ : P.holPull q ⋙ ιZ ≅ ιB ⋙ shriekPullback q.hom := ObjectProperty.liftCompιIso _ _ _
  have h₃ : P.holPull f ⋙ ιW ≅ ιZ ⋙ shriekPullback f.hom := ObjectProperty.liftCompιIso _ _ _
  have h₄ : P.holPush f ⋙ ιZ ≅ ιW ⋙ directImage f.hom := ObjectProperty.liftCompιIso _ _ _
  have h₀ : G₀ ⋙ ιB ≅ Q.ι ⋙ singleFunctor _ 0 :=
    ObjectProperty.liftCompιIso (holonomicComplexes B.obj) (Q.ι ⋙ singleFunctor _ 0) _
  let eK : (G₀ ⋙ P.holPull q ⋙ supportFunctor I.operations D) ⋙ (holonomicComplexes Z.obj).ι ≅
      L' ⋙ singleFunctor _ (-(d : ℤ)) :=
    liftConjugateIso (ιB := ιB) (ιZ := ιZ) (K := L' ⋙ singleFunctor _ (-(d : ℤ))) h₀ h₂ eS eB
  let e := exchangeConjugateIso (G₀ := G₀) ex h₁ h₂ h₃ h₄ eS eK
  exact ⟨⟨e ≪≫ Functor.associator L' (singleFunctor _ _) _ ≪≫
    Functor.isoWhiskerLeft L' ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ef (directImage f.hom))⟩, fun A =>
    ⟨(holSupportedSections E ((P.holPull q).obj (G₀.obj A))).property.2 (-(d : ℤ)),
      (G₀ ⋙ P.holPull q ⋙ supportFunctor I.operations D).obj A,
      (isSupportPart_supportι I.operations D _).vanishesOn, ⟨eK.app A⟩⟩⟩

include hzero in
/-- Below degree `-2d` the direct image of a lift vanishes, as its lift does below `-3d`. -/
theorem isGE_directImage_sectionsLift
    (hdeg : ∀ A, Q A → ∀ i, i ≠ -(d : ℤ) → IsZero ((homologyFunctor _ i).obj
      ((derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj
        ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj A)))))
    (hrefl : ∀ A, Q A → IsZero ((sectionsLift E d q).obj A) → IsZero A)
    {X : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf B.obj))} {a b : ℤ}
    [X.IsGE a] [X.IsLE b] (hX : ∀ i, Q ((homologyFunctor _ i).obj X))
    (T : SheafOfModules.{u} (differentialOperatorSheaf W.obj))
    (e : (supportedShriekPullback E q).obj X ≅
      (directImage f.hom).obj ((singleFunctor _ (-(2 * d : ℤ))).obj T)) :
    X.IsGE (-(2 * d : ℤ)) := by
  have := B.property.1
  have := Z.property.1
  have := W.property.1
  have := W.property.2.2
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Z.obj)
  refine isGE_of_isGE_obj (supportedShriekPullback E q) Q (e := -(d : ℤ))
    (fun A hA => (isGE_iff _ _).2 fun i hi => hdeg A hA i hi.ne) hzero hrefl X (a := a) (b := b)
    hX _ ((isGE_iff _ _).2 fun i hi => ?_)
  obtain ⟨ei⟩ := nonempty_single_homology_iso (directImage f.hom) (-(2 * d : ℤ)) i (i + 2 * d)
    (by omega)
  have := isGE_directImage_single f.hom d T
  exact (isZero_of_isGE ((directImage f.hom).obj ((singleFunctor _ 0).obj T))
    (-(d : ℤ)) (i + 2 * d) (by omega)).of_iso ((homologyFunctor _ i).mapIso e ≪≫ ei.app T)

include hzero hQ hD in
/-- **The retraction.** -/
theorem nonempty_retraction_of_exchange
    (hdeg : ∀ A, Q A → ∀ i, i ≠ -(d : ℤ) → IsZero ((homologyFunctor _ i).obj
      ((derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj
        ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj A)))))
    (hfull : ∀ {A A'}, Q A → Q A' →
      Function.Bijective fun g : A ⟶ A' => (sectionsLift E d q).map g)
    (hpush : ∀ (K : Hol.{w} Z), I.operations.vanishesOn Z D K → ∀ i,
      Q ((homologyFunctor _ i).obj ((directImage q.hom).obj K.obj)))
    (hex : Nonempty (P.holPull q ⋙ supportFunctor I.operations D ⋙ P.holPush q ⋙ P.holPull q ⋙
        supportFunctor I.operations D ≅
      P.holPull q ⋙ supportFunctor I.operations D ⋙ P.holPull f ⋙ P.holPush f))
    (hdesc : Nonempty ((isQuasicoherentDModule Z.obj).ι ⋙
        (transferBimodule f.hom).sheafTensorOnSheaves ⋙ singleFunctor _ 0 ⋙ directImage f.hom ⋙
          homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf Z.obj)) (-(d : ℤ)) ≅
      (isQuasicoherentDModule Z.obj).ι)) :
    Nonempty (Q.ι ⋙ sectionsLift E d q ⋙ singleFunctor _ 0 ⋙ directImage q.hom ⋙
        homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf B.obj)) (-(d : ℤ)) ≅
      Q.ι) := by
  have := B.property.1
  have := Z.property.1
  have := W.property.1
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Z.obj)
  obtain ⟨⟨e⟩, hL⟩ := exists_exchange_liftIso I E D hD d q f Q hQ hdeg hex
  obtain ⟨eD⟩ := hdesc
  let L' := Q.ι ⋙ sectionsLift E d q
  let Ψ := Q.ι ⋙ sectionsLift E d q ⋙ singleFunctor _ (-(d : ℤ)) ⋙ directImage q.hom
  let T := Q.ι ⋙ sectionsLift E d q ⋙ (transferBimodule f.hom).sheafTensorOnSheaves
  have hrefl : ∀ A, Q A → IsZero ((sectionsLift E d q).obj A) → IsZero A := fun A hA h =>
    (IsZero.iff_id_eq_zero _).2 ((hfull hA hA).1 (h.eq_of_src _ _))
  -- the cohomology of the direct image lies in the class, in degrees at least `-2d`
  have hΨ : ∀ A i, Q ((homologyFunctor _ i).obj (Ψ.obj A)) := fun A i => by
    obtain ⟨-, K, hK, ⟨eK⟩⟩ := hL A
    exact Q.prop_of_iso ((homologyFunctor _ i).mapIso ((directImage q.hom).mapIso eK))
      (hpush K hK i)
  have hbdd : ∀ A, ∃ a b, (Ψ.obj A).IsGE a ∧ (Ψ.obj A).IsLE b := fun A => by
    obtain ⟨-, K, -, ⟨eK⟩⟩ := hL A
    obtain ⟨⟨⟨a, ha⟩, b, hb⟩, -⟩ := ((P.holPush q).obj K).property
    exact ⟨a, b,
      @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
        ((directImage q.hom).mapIso eK) a ha,
      @Triangulated.TStructure.isLE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
        ((directImage q.hom).mapIso eK) b hb⟩
  have hlow : ∀ A, (Ψ.obj A).IsGE (-(2 * d : ℤ)) := fun A => by
    obtain ⟨a, b, ha, hb⟩ := hbdd A
    exact isGE_directImage_sectionsLift E d q f Q hzero hdeg hrefl (a := a) (b := b) (hΨ A)
      (T.obj A) (e.app A)
  -- the lowest degree
  obtain ⟨l⟩ := nonempty_lowest_image_iso_of_degree (supportedShriekPullback E q) Q (-(d : ℤ))
    (fun A hA => (isGE_iff _ _).2 fun i hi => hdeg A hA i hi.ne) hzero Ψ (-(2 * d : ℤ))
    hlow (fun A => (hbdd A).elim fun _ h => h.imp fun _ h => h.2) fun A i _ => hΨ A i
  rw [show (-(2 * d : ℤ)) + -(d : ℤ) = -(3 * d : ℤ) by ring] at l
  obtain ⟨ej⟩ := nonempty_single_homology_iso (directImage f.hom) (-(2 * d : ℤ)) (-(3 * d : ℤ))
    (-(d : ℤ)) (by omega)
  let lQC : Q.FullSubcategory ⥤ (isQuasicoherentDModule Z.obj).FullSubcategory :=
    (isQuasicoherentDModule Z.obj).lift L' fun A => (hL A).1.1.1
  let Φ : Q.FullSubcategory ⥤ Q.FullSubcategory :=
    Q.lift (Ψ ⋙ homologyFunctor _ (-(2 * d : ℤ))) fun A => hΨ A _
  have hΦ : Φ ⋙ Q.ι ≅ Ψ ⋙ homologyFunctor _ (-(2 * d : ℤ)) := ObjectProperty.liftCompιIso _ _ _
  let eΦ : Φ ⋙ L' ≅ L' := lowestConjugateIso (sq := shriekPullback q.hom)
    (Γ := derivedSupportedSections E (differentialOperatorSheaf Z.obj))
    (T := (transferBimodule f.hom).sheafTensorOnSheaves) hΦ (Iso.refl _) l e ej
    (ObjectProperty.liftCompιIso _ L' _ : lQC ⋙ (isQuasicoherentDModule Z.obj).ι ≅ L') eD
  have hff : ∀ A A' : Q.FullSubcategory,
      Function.Bijective fun g : A ⟶ A' => L'.map g := fun A A' =>
    (hfull A.property A'.property).comp InducedCategory.homEquiv.bijective
  have : L'.Faithful := ⟨fun {A A'} _ _ h => (hff A A').1 h⟩
  have : L'.Full := ⟨fun {A A'} g => (hff A A').2 g⟩
  let eId : Φ ≅ 𝟭 _ := Functor.fullyFaithfulCancelRight L' (eΦ ≪≫ (Functor.leftUnitor L').symm)
  obtain ⟨eq⟩ := nonempty_single_homology_iso (directImage q.hom) (-(d : ℤ)) (-(2 * d : ℤ))
    (-(d : ℤ)) (by omega)
  exact ⟨retractionConjugateIso hΦ eId eq⟩

end LanglandsSatake

end
