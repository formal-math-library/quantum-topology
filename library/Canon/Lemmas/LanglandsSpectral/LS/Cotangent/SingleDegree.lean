import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.FormalFamilies
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SuspendedConstant
import Mathlib.Algebra.Homology.Embedding.Extend

/-!
# Modules in one degree

The complexes of a module in degree minus one, zero or one, and their comparison with constant and
suspended simplicial modules: the last two are normalised chains, the first deloops to the
constant module.

## Main definitions

* `LanglandsSpectral.negOneComplexes`, `LanglandsSpectral.zeroComplexes`,
  `LanglandsSpectral.oneComplexes`.
* `LanglandsSpectral.zeroNormalisedIso`, `LanglandsSpectral.oneNormalisedIso`,
  `LanglandsSpectral.negOneDeloopedIso`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite DerivedGeometry

namespace LanglandsSpectral

variable {R : Type u} [CommRing R]

/-- A functor whose values live in one degree, where it is the identity, is the single complex. -/
def singleIsoOfVanishing {ι : Type} [DecidableEq ι] {c : ComplexShape ι} (i : ι) (hi : ¬ c.Rel i i)
    (T : ModuleCat.{u} R ⥤ HomologicalComplex (ModuleCat.{u} R) c)
    (hz : ∀ A n, n ≠ i → IsZero ((T.obj A).X n))
    (e : T ⋙ HomologicalComplex.eval _ c i ≅ 𝟭 _) :
    T ≅ HomologicalComplex.single (ModuleCat.{u} R) c i :=
  let η : ∀ A, (T.obj A).X i ⟶ A := fun A => e.hom.app A
  have hη : ∀ A, IsIso (η A) := fun A => inferInstanceAs (IsIso (e.hom.app A))
  let φ : ∀ A, T.obj A ⟶ (HomologicalComplex.single (ModuleCat.{u} R) c i).obj A := fun A =>
    HomologicalComplex.mkHomToSingle (η A) fun j hji =>
      (hz A j fun hj => hi (hj ▸ hji)).eq_of_src _ _
  NatIso.ofComponents
    (fun A =>
      have : ∀ n, IsIso ((φ A).f n) := fun n => by
        by_cases hn : n = i
        · subst hn
          rw [show (φ A).f n = η A ≫ (HomologicalComplex.singleObjXSelf c n A).inv from
            HomologicalComplex.mkHomToSingle_f _ _]
          have := hη A
          infer_instance
        · exact ⟨0, (hz A n hn).eq_of_src _ _,
            (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).eq_of_src _ _⟩
      have := HomologicalComplex.Hom.isIso_of_components (φ A)
      asIso (φ A))
    fun {A A'} f => HomologicalComplex.to_single_hom_ext (by
      have h : (T.map f).f i ≫ η A' = η A ≫ f := e.hom.naturality f
      simp only [φ, asIso_hom, HomologicalComplex.comp_f, HomologicalComplex.mkHomToSingle_f,
        HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]
      rw [reassoc_of% h])

/-- The sequence of one module in degree zero. -/
abbrev zeroSequence (A : ModuleCat.{u} R) : ℕ → ModuleCat.{u} R := fun n =>
  match n with
  | 0 => A
  | _ + 1 => ModuleCat.of R PUnit.{u + 1}

/-- A module in degree minus one, as a complex. -/
def negOneComplexes : ModuleCat.{u} R ⥤ ChainComplex (ModuleCat.{u} R) ℤ where
  obj A := zeroDiffComplex (negOneFamily A)
  map f := formalMap fun n => match n with
    | Int.ofNat _ => 𝟙 _
    | Int.negSucc 0 => f
    | Int.negSucc (_ + 1) => 𝟙 _
  map_id _ := HomologicalComplex.hom_ext _ _ fun n => match n with
    | Int.ofNat _ => rfl
    | Int.negSucc 0 => rfl
    | Int.negSucc (_ + 1) => rfl
  map_comp _ _ := HomologicalComplex.hom_ext _ _ fun n => match n with
    | Int.ofNat _ => rfl
    | Int.negSucc 0 => rfl
    | Int.negSucc (_ + 1) => rfl

/-- A module in degree zero, as a complex. -/
def zeroComplexes : ModuleCat.{u} R ⥤ ChainComplex (ModuleCat.{u} R) ℤ where
  obj A := zeroDiffComplex (connectiveFamily (zeroSequence A))
  map f := formalMap fun n => match n with
    | Int.ofNat 0 => f
    | Int.ofNat (_ + 1) => 𝟙 _
    | Int.negSucc _ => 𝟙 _
  map_id _ := HomologicalComplex.hom_ext _ _ fun n => match n with
    | Int.ofNat 0 => rfl
    | Int.ofNat (_ + 1) => rfl
    | Int.negSucc _ => rfl
  map_comp _ _ := HomologicalComplex.hom_ext _ _ fun n => match n with
    | Int.ofNat 0 => rfl
    | Int.ofNat (_ + 1) => rfl
    | Int.negSucc _ => rfl

/-- A module in degree one, as a complex. -/
def oneComplexes : ModuleCat.{u} R ⥤ ChainComplex (ModuleCat.{u} R) ℤ where
  obj A := zeroDiffComplex (connectiveFamily (prependFamily (zeroSequence A)))
  map f := formalMap fun n => match n with
    | Int.ofNat 0 => 𝟙 _
    | Int.ofNat 1 => f
    | Int.ofNat (_ + 2) => 𝟙 _
    | Int.negSucc _ => 𝟙 _
  map_id _ := HomologicalComplex.hom_ext _ _ fun n => match n with
    | Int.ofNat 0 => rfl
    | Int.ofNat 1 => rfl
    | Int.ofNat (_ + 2) => rfl
    | Int.negSucc _ => rfl
  map_comp _ _ := HomologicalComplex.hom_ext _ _ fun n => match n with
    | Int.ofNat 0 => rfl
    | Int.ofNat 1 => rfl
    | Int.ofNat (_ + 2) => rfl
    | Int.negSucc _ => rfl

/-- A module in degree zero is the single complex. -/
def zeroSingleIso : zeroComplexes (R := R) ≅
    HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℤ) 0 :=
  singleIsoOfVanishing 0 (by simp) zeroComplexes
    (fun _ n hn => match n, hn with
      | Int.ofNat 0, hn => (hn rfl).elim
      | Int.ofNat (_ + 1), _ => ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit.{u + 1})
      | Int.negSucc _, _ => ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit.{u + 1}))
    (NatIso.ofComponents (fun A => Iso.refl A)
      fun f => (Category.comp_id f).trans (Category.id_comp f).symm)

/-- A module in degree one is the single complex. -/
def oneSingleIso : oneComplexes (R := R) ≅
    HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℤ) 1 :=
  singleIsoOfVanishing 1 (by simp) oneComplexes
    (fun _ n hn => match n, hn with
      | Int.ofNat 1, hn => (hn rfl).elim
      | Int.ofNat 0, _ => ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit.{u + 1})
      | Int.ofNat (_ + 2), _ => ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit.{u + 1})
      | Int.negSucc _, _ => ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit.{u + 1}))
    (NatIso.ofComponents (fun A => Iso.refl A)
      fun f => (Category.comp_id f).trans (Category.id_comp f).symm)

/-- A single complex in natural degrees, extended to all degrees. -/
def extendSingleFunctorIso (i : ℕ) :
    HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℕ) i ⋙
        natDegrees.extendFunctor (ModuleCat.{u} R) ≅
      HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℤ) (i : ℤ) :=
  singleIsoOfVanishing (i : ℤ) (by simp) _
    (fun A n hn => (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) (i : ℤ) A n
      hn).of_iso ((HomologicalComplex.eval _ _ n).mapIso
        (HomologicalComplex.extendSingleIso natDegrees A i (i : ℤ) rfl)))
    (NatIso.ofComponents (fun A => HomologicalComplex.extendXIso _ natDegrees rfl ≪≫
        HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) i A)
      fun {A B} f => by
        have h := HomologicalComplex.extendMap_f ((HomologicalComplex.single (ModuleCat.{u} R)
          (ComplexShape.down ℕ) i).map f) natDegrees (rfl : natDegrees.f i = (i : ℤ))
        simp only [Functor.comp_map, Functor.id_map, ComplexShape.Embedding.extendFunctor_map]
        refine (congrArg (· ≫ _) h).trans ?_
        rw [HomologicalComplex.single_map_f_self]
        have key : ∀ {P Q P' Q' : ModuleCat.{u} R} (e : P ≅ P') (a : P' ≅ A) (e' : Q ≅ Q')
            (b : Q' ≅ B), (e.hom ≫ (a.hom ≫ f ≫ b.inv) ≫ e'.inv) ≫ (e' ≪≫ b).hom =
              (e ≪≫ a).hom ≫ f := fun e a e' b => by simp
        exact key _ _ _ _)

/-- The delooping of a module in degree minus one is the module in degree zero. -/
def negOneDeloopedSingleIso : negOneComplexes (R := R) ⋙ deloopedChains ≅
    HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℕ) 0 :=
  singleIsoOfVanishing 0 (by simp) _
    (fun _ n hn => match n, hn with
      | 0, hn => (hn rfl).elim
      | _ + 1, _ => ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit.{u + 1}))
    (NatIso.ofComponents
      (fun A => (LinearEquiv.ofTop (lowCycles (negOneComplexes.obj A))
        (LinearMap.ker_zero)).toModuleIso)
      fun _ => rfl)

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

/-- The normalised chains of constant modules are the single complexes. -/
def constantMooreIso : Functor.const SimplexCategoryᵒᵖ ⋙
      AlgebraicTopology.normalizedMooreComplex (ModuleCat.{u} K) ≅
    HomologicalComplex.single (ModuleCat.{u} K) (ComplexShape.down ℕ) 0 :=
  singleIsoOfVanishing 0 (by simp) _
    (fun V n hn => match n, hn with
      | 0, hn => (hn rfl).elim
      | n + 1, _ => isZero_normalisedMoore_const V n)
    (NatIso.ofComponents (fun V => @asIso _ _ _ _ (⊤ : Subobject V).arrow Subobject.isIso_top_arrow)
      fun {V W} f => Subobject.factorThru_arrow (⊤ : Subobject W) _ (Subobject.top_factors _))

variable (K) in
/-- **A module in degree zero is the normalised chains of the constant module.** -/
def zeroNormalisedIso : zeroComplexes (R := K) ≅
    Functor.const SimplexCategoryᵒᵖ ⋙ normalisedChains K :=
  zeroSingleIso ≪≫ (extendSingleFunctorIso 0).symm ≪≫
    (Functor.isoWhiskerRight constantMooreIso (natDegrees.extendFunctor _)).symm

variable (K) in
/-- **A module in degree one is the normalised chains of the suspended module.** -/
def oneNormalisedIso : oneComplexes (R := K) ≅ suspendedModules K ⋙ normalisedChains K :=
  oneSingleIso ≪≫ (extendSingleFunctorIso 1).symm ≪≫
    (Functor.isoWhiskerLeft (HomologicalComplex.single _ _ 1) (Functor.isoWhiskerRight
      (CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)).counitIso
        (natDegrees.extendFunctor _))).symm

variable (K) in
/-- **A module in degree minus one deloops to the constant module.** -/
def negOneDeloopedIso : negOneComplexes (R := K) ⋙ deloopedModules K ≅
    Functor.const SimplexCategoryᵒᵖ :=
  Functor.isoWhiskerRight (negOneDeloopedSingleIso ≪≫ constantMooreIso.symm)
      (CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)).inverse ≪≫
    Functor.isoWhiskerLeft (Functor.const SimplexCategoryᵒᵖ)
      (CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)).unitIso.symm

end LanglandsSpectral

end
