import Canon.Lemmas.LanglandsSatake.Convolution.SectionPentagon
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothAssociatorSystem
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothPentagon
import Canon.Lemmas.LanglandsSatake.Fibre.SmoothSystemInstances

/-!
# The pentagon of the classes of D-modules on smooth spaces

In an external system on smooth spaces with natural, generating pairings of sections an
associativity that carries `m ⊠ (n ⊠ l)` to `(m ⊠ n) ⊠ l` satisfies the pentagon in the category
of graded classes, as soon as it does on spaces. This applies to the associativity of external
products of D-modules.

## Main results

* `LanglandsSatake.AssociatorSystem.pentagon_of_pairing`
* `LanglandsSatake.pentagon_smoothAssociatorSystem`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Limits Opposite DerivedGeometry
  ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt smooth_hom_prod

set_option backward.isDefEq.respectTransparency false

section Nested

variable {k : Type u} [Field k] [CharZero k] {O A B C D Y₁ Y₂ Y₃ : Over (Spec (CommRingCat.of k))}
  [Smooth Y₁.hom] {pC : Y₃ ⟶ C} {pD : Y₃ ⟶ D} {pB : Y₂ ⟶ B} {q₂ : Y₂ ⟶ Y₃} {pA : Y₁ ⟶ A}
  {q₁ : Y₁ ⟶ Y₂} {MA : SheafOfModules.{u} (differentialOperatorSheaf A)}
  {MB : SheafOfModules.{u} (differentialOperatorSheaf B)}
  {MC : SheafOfModules.{u} (differentialOperatorSheaf C)}
  {MD : SheafOfModules.{u} (differentialOperatorSheaf D)}
  {E₁ : SheafOfModules.{u} (differentialOperatorSheaf Y₁)}
  {E₂ : SheafOfModules.{u} (differentialOperatorSheaf Y₂)}
  {E₃ : SheafOfModules.{u} (differentialOperatorSheaf Y₃)}
  {L : SheafOfModules.{u} (differentialOperatorSheaf O)}

/-- Maps out of an inverse image agree if they carry every product of four sections alike, when
these products generate. -/
theorem Carries.hom_ext_nested {f : O ⟶ Y₁} {φ₃ : DModulePairing pC pD MC MD E₃}
    {φ₂ : DModulePairing pB q₂ MB E₃ E₂} {φ₁ : DModulePairing pA q₁ MA E₂ E₁}
    (h₃ : IsGeneratedBy E₃ (pairingSections φ₃ Set.univ Set.univ))
    (h₂ : IsGeneratedBy E₂ (pairingSections φ₂ Set.univ Set.univ))
    (h₁ : IsGeneratedBy E₁ (pairingSections φ₁ Set.univ Set.univ))
    {α β : (modulePullback f).obj E₁ ⟶ L}
    (h : ∀ (U : A.left.Opens) (a : DSections MA U) (V : B.left.Opens) (b : DSections MB V)
      (W : C.left.Opens) (c : DSections MC W) (T : D.left.Opens) (d : DSections MD T),
      ∃ (V' : O.left.Opens) (s : DSections L V'),
        Carries f α (φ₁.app U _ a (φ₂.app V _ b (φ₃.app W T c d))) s ∧
          Carries f β (φ₁.app U _ a (φ₂.app V _ b (φ₃.app W T c d))) s) :
    α = β := by
  refine Carries.hom_ext (IsGeneratedBy.pairing φ₁ (isGeneratedBy_univ MA)
    (IsGeneratedBy.pairing φ₂ (isGeneratedBy_univ MB) h₃ h₂) h₁) ?_
  rintro _ ⟨⟨U, a⟩, -, _, ⟨⟨V, b⟩, -, _, ⟨⟨W, c⟩, -, ⟨T, d⟩, -, rfl⟩, rfl⟩, rfl⟩
  exact h U a V b W c T d

end Nested

namespace AssociatorSystem

variable {k : Type u} [Field k] [CharZero k] {E : ExternalSystem (smoothPullbackSystem k)}
  {fstV : ∀ P Q : SmoothSpace k, ((E.tensor.obj P).obj Q).toOver ⟶ P.toOver}
  {sndV : ∀ P Q : SmoothSpace k, ((E.tensor.obj P).obj Q).toOver ⟶ Q.toOver}
  (hfst : ∀ {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W),
    fstV P Q ≫ f.map = (E.tmap f g).map ≫ fstV U W)
  (hsnd : ∀ {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W),
    sndV P Q ≫ g.map = (E.tmap f g).map ≫ sndV U W)
  (pair : ∀ (P Q : SmoothSpace k) (A : P.Modules) (B : Q.Modules),
    DModulePairing (fstV P Q) (sndV P Q) A B (((E.ext P Q).obj A).obj B))
  (hnat : ∀ {P Q : SmoothSpace k} {A A' : P.Modules} {B B' : Q.Modules} (a : A ⟶ A') (b : B ⟶ B')
    (U : P.toOver.left.Opens) (W : Q.toOver.left.Opens) (x : DSections A U) (y : DSections B W),
    (E.emap a b).val.app (op _) ((pair P Q A B).app U W x y) =
      (pair P Q A' B').app U W (a.val.app (op U) x) (b.val.app (op W) y))
  (hgen : ∀ (P Q : SmoothSpace k) (A : P.Modules) (B : Q.Modules),
    IsGeneratedBy (((E.ext P Q).obj A).obj B) (pairingSections (pair P Q A B) Set.univ Set.univ))
  (hθ : ∀ {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W) (A : U.Modules) (B : W.Modules),
    IsPairingPullback (E.tmap f g).map (pair U W A B)
      (pair P Q ((modulePullback f.map).obj A) ((modulePullback g.map).obj B))
      (fun _ => transferUnitOn f.map A le_rfl) (fun _ => transferUnitOn g.map B le_rfl)
      (E.theta f g A B))
  (N : AssociatorSystem E)
  (hV₁ : ∀ P Q R, fstV ((E.tensor.obj P).obj Q) R ≫ fstV P Q =
    (N.assocV P Q R).map ≫ fstV P ((E.tensor.obj Q).obj R))
  (hV₂ : ∀ P Q R, fstV ((E.tensor.obj P).obj Q) R ≫ sndV P Q =
    (N.assocV P Q R).map ≫ sndV P ((E.tensor.obj Q).obj R) ≫ fstV Q R)
  (hV₃ : ∀ P Q R, sndV ((E.tensor.obj P).obj Q) R =
    (N.assocV P Q R).map ≫ sndV P ((E.tensor.obj Q).obj R) ≫ sndV Q R)
  (hM : ∀ {P Q R : SmoothSpace k} (A : P.Modules) (B : Q.Modules) (C : R.Modules),
    IsPairingAssociator (N.assocV P Q R).map (pair P Q A B) (pair _ R _ C) (pair Q R B C)
      (pair P _ A _) (N.assocM A B C))

-- the check of unused section variables alone would take three minutes on this proof
set_option linter.unusedSectionVars false in
include hfst hsnd hnat hgen hθ hV₁ hV₂ hV₃ hM in
/-- **The pentagon of classes from pairings of sections.** -/
theorem pentagon_of_pairing
    (hV : ∀ P Q R S : SmoothSpace k,
      (E.tmap (N.assocV P Q R) (𝟙 S) ≫ N.assocV P _ S) ≫ E.tmap (𝟙 P) (N.assocV Q R S) =
        N.assocV _ R S ≫ N.assocV P Q _)
    (X Y Z T : (smoothPullbackSystem k).Classes) :
    E.prodHom (𝟙 X) (N.assoc Y Z T) ≫ N.assoc X (E.prodObj Y Z) T ≫
        E.prodHom (N.assoc X Y Z) (𝟙 T) =
      N.assoc X Y (E.prodObj Z T) ≫ N.assoc (E.prodObj X Y) Z T :=
  N.pentagon_of_sections (Opn := fun P => P.toOver.left.Opens)
    (Sec := fun {_} A U => DSections A U)
    (fun f _ _ α _ s _ s' => Carries (SmoothSpace.Hom.map f) α s s')
    (box := fun P Q U U' => (fstV P Q).left ⁻¹ᵁ U ⊓ (sndV P Q).left ⁻¹ᵁ U')
    (fun {P Q A B U U'} m n => (pair P Q A B).app U U' m n)
    (fun {P A _} m => carries_idMap P A m)
    (fun {_ _ _} ν μ {A _ _ _ _ _ _ _ _ _ _} hβ hα =>
      Carries.comp (isPullbackComposition_compMap k ν μ rfl A) hβ hα)
    (fun {_ _ _ _} f g {A B _ _ ρ σ _ _ _ _ _ _ _ _} hm hn => by
      have h := Carries.pairing (hθ f g A B) (hfst f g) (hsnd f g)
        (fun U' W' x y => hnat ρ σ U' W' x y) hm hn
      exact h)
    (fun {P Q R A B C _} m {_} n {_} l => by
      have h := Carries.associator (hM A B C) (hV₁ P Q R) (hV₂ P Q R) (hV₃ P Q R) m n l
      exact h)
    (fun {_ P Q R S} F {A B C D _ α β} h =>
      Carries.hom_ext_nested (f := SmoothSpace.Hom.map F) (α := α) (β := β) (hgen R S C D)
        (hgen Q _ B _) (hgen P _ A _) h)
    hV X Y Z T

end AssociatorSystem

/-- **The associativity of external products of D-modules satisfies the pentagon.** -/
theorem pentagon_smoothAssociatorSystem {k : Type u} [Field k] [CharZero k]
    (X Y Z T : (smoothPullbackSystem k).Classes) :
    (smoothExternalSystem k).prodHom (𝟙 X) ((smoothAssociatorSystem k).assoc Y Z T) ≫
        (smoothAssociatorSystem k).assoc X ((smoothExternalSystem k).prodObj Y Z) T ≫
          (smoothExternalSystem k).prodHom ((smoothAssociatorSystem k).assoc X Y Z) (𝟙 T) =
      (smoothAssociatorSystem k).assoc X Y ((smoothExternalSystem k).prodObj Z T) ≫
        (smoothAssociatorSystem k).assoc ((smoothExternalSystem k).prodObj X Y) Z T :=
  AssociatorSystem.pentagon_of_pairing (E := smoothExternalSystem k)
    (fstV := fun _ _ => prod.fst) (sndV := fun _ _ => prod.snd)
    (fun f g => SmoothSpace.tensorMap_fst f g) (fun f g => SmoothSpace.tensorMap_snd f g)
    (fun P Q A B => externalPairing P.toOver Q.toOver A B) emap_externalPairing
    (fun P Q A B => isGeneratedBy_externalPairing P.toOver Q.toOver A B)
    (fun f g A B => isPairingPullback_theta f g A B) (smoothAssociatorSystem k)
    (fun _ _ _ => associator_fst rfl) (fun _ _ _ => associator_snd_fst rfl)
    (fun _ _ _ => associator_snd_snd rfl) isPairingAssociator_smoothAssocM
    (fun P Q R S => SmoothSpace.pentagon_assocV smoothAssociatorSystem_assocV P Q R S) X Y Z T

end LanglandsSatake

end
