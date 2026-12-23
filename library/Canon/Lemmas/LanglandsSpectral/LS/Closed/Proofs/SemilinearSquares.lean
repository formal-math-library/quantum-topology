import Canon.Lemmas.LanglandsSpectral.LS.Closed.SemilinearModules
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SuspendedConstant

/-!
# Semilinear maps of the squares of paths of constant modules

A semilinear map of modules along a map of algebras `T ⟶ K` gives a map of the squares of paths
of the constant modules, hence one of their square-zero extensions over the map of algebras,
which is the map of square-zero extensions at the apex and the suspension at the end.

## Main results

* `LanglandsSpectral.exists_semilinearSquares`
-/

universe u

open CategoryTheory Limits Simplicial Opposite DerivedGeometry
open AlgebraicTopology.NormalizedMooreComplex (objX)
open scoped ZeroObject

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {T K : CommAlgCat.{u} k} {γ : T ⟶ K}

/-- A semilinear map, as a linear map into restricted scalars. -/
def semilinearHom {V V' : Type u} [AddCommGroup V] [Module T V] [AddCommGroup V'] [Module K V']
    (f : V →ₛₗ[γ.hom.toRingHom] V') :
    ModuleCat.of T V ⟶ (scalarsAlong γ).obj (ModuleCat.of K V') :=
  ModuleCat.ofHom (Y := (scalarsAlong γ).obj (ModuleCat.of K V'))
    { toFun := f, map_add' := f.map_add, map_smul' := f.map_smulₛₗ }

/-- The start of the paths of a constant module at the vertices. -/
theorem squaresStart_const_zero (V : ModuleCat.{u} K) :
    ((squaresStart K).app ((Functor.const _).obj V)).app (op ⦋0⦌) =
      (deloopedConstOne V).inv ≫
        dkGenerator (pathChains.obj ((normalisedChains K).obj ((Functor.const _).obj V))) 0 := by
  let X : SimplicialObject (ModuleCat.{u} K) := (Functor.const _).obj V
  let e := CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)
  have : IsIso (objX X 0).arrow :=
    inferInstanceAs (IsIso (⊤ : Subobject (X _⦋0⦌)).arrow)
  refine (cancel_epi (objX X 0).arrow).1 ?_
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (e.inverse.map ((pathStart (K := K)).app X)).app (op ⦋0⦌))
      (dkGenerator_normalizedMooreComplex X 0).symm)).trans ?_
  refine (dkGenerator_naturality ((pathStart (K := K)).app X) 0).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ dkGenerator _ 0) ?_
  change (chainsIso X 0).inv = _
  have h : (⊤ : Subobject V).arrow ≫ (Subobject.underlyingIso (𝟙 V)).inv = 𝟙 _ := by
    rw [← Subobject.underlyingIso_top_hom]
    exact Iso.hom_inv_id _
  exact ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (chainsIso X 0).inv) h).trans (Category.id_comp _))).symm

/-- **The maps of the squares of a semilinear map.** -/
theorem exists_moduleSquaresMap {V : ModuleCat.{u} T} {V' : ModuleCat.{u} K}
    (f : V ⟶ (scalarsAlong γ).obj V') :
    ∃ (α : ∀ c, ((moduleSquares T).flip.obj ((Functor.const _).obj V)).obj c ⟶
        ((moduleSquares K).flip.obj ((Functor.const _).obj V')).obj c ⋙ scalarsAlong γ),
      (∀ {c c'} (g : c ⟶ c'),
        ((moduleSquares T).flip.obj ((Functor.const _).obj V)).map g ≫ α c' =
          α c ≫ Functor.whiskerRight
            (((moduleSquares K).flip.obj ((Functor.const _).obj V')).map g) (scalarsAlong γ)) ∧
      (∀ d, (α WithInitial.star).app d = f) ∧
      ∃ β : (suspendedModules T).obj V ⟶ (suspendedModules K).obj V' ⋙ scalarsAlong γ,
        suspendedGenerator V ≫ β.app _ = f ≫ (scalarsAlong γ).map (suspendedGenerator V') ∧
        α (WithInitial.of WalkingCospan.one) ≫
            Functor.whiskerRight ((deloopedConstIso K).hom.app V') (scalarsAlong γ) =
          (deloopedConstIso T).hom.app V ≫ β := by
  let X : SimplicialObject (ModuleCat.{u} T) := (Functor.const _).obj V
  let X' : SimplicialObject (ModuleCat.{u} K) := (Functor.const _).obj V'
  let E := (normalisedChains T).obj X
  let E' := (normalisedChains K).obj X'
  let g₀ : E.X ((0 : ℕ) : ℤ) ⟶ (scalarsAlong γ).obj (E'.X ((0 : ℕ) : ℤ)) :=
    (deloopedConstOne V).hom ≫ f ≫ (scalarsAlong γ).map (deloopedConstOne V').inv
  let ψ : ∀ n, (deloopedChains.obj E).X n ⟶
      (scalarsAlong γ).obj ((deloopedChains.obj E').X n) := fun n =>
    match n with
    | 0 => 0
    | 1 => g₀
    | _ + 2 => 0
  let χ : ∀ n, (pathChains.obj E).X n ⟶ (scalarsAlong γ).obj ((pathChains.obj E').X n) := fun n =>
    match n with
    | 0 => g₀
    | 1 => ModuleCat.ofHom (LinearMap.snd T (E.X ((1 : ℕ) : ℤ)) (E.X ((0 : ℕ) : ℤ))) ≫ g₀ ≫
        (scalarsAlong γ).map (ModuleCat.ofHom (LinearMap.inr K (E'.X ((1 : ℕ) : ℤ)) _))
    | _ + 2 => 0
  have h₁ : ∀ n, IsZero (E.X ((n + 1 : ℕ) : ℤ)) := fun n =>
    (isZero_normalisedMoore_const V n).of_iso (chainsIso _ (n + 1))
  have hP : ∀ n, IsZero ((pathChains.obj E).X (n + 2)) := fun n => by
    have := ModuleCat.subsingleton_of_isZero (h₁ (n + 1))
    have := ModuleCat.subsingleton_of_isZero (h₁ n)
    exact ModuleCat.isZero_of_subsingleton
      (ModuleCat.of T (E.X ((n + 2 : ℕ) : ℤ) × E.X ((n + 1 : ℕ) : ℤ)))
  have hψ : ∀ n, ψ (n + 1) ≫ (scalarsAlong γ).map ((deloopedChains.obj E').d (n + 1) n) =
      (deloopedChains.obj E).d (n + 1) n ≫ ψ n := fun n => by
    cases n with
    | zero =>
      exact (Functor.map_isZero (scalarsAlong γ)
        (isZero_deloopedConst V' 0 (by simp))).eq_of_tgt _ _
    | succ n => exact (isZero_deloopedConst V (n + 2) (by simp)).eq_of_src _ _
  have hχ : ∀ n, χ (n + 1) ≫ (scalarsAlong γ).map ((pathChains.obj E').d (n + 1) n) =
      (pathChains.obj E).d (n + 1) n ≫ χ n := fun n => by
    cases n with
    | zero =>
      have e : (pathChains.obj E).d 1 0 = pathD E 0 := deloopPathObj_d E 0
      have e' : (pathChains.obj E').d 1 0 = pathD E' 0 := deloopPathObj_d E' 0
      rw [e, e']
      refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
      obtain ⟨x, y⟩ := (z : E.X ((1 : ℕ) : ℤ) × E.X ((0 : ℕ) : ℤ))
      have := ModuleCat.subsingleton_of_isZero (h₁ 0)
      obtain rfl : x = 0 := Subsingleton.elim _ _
      let y' : E'.X ((0 : ℕ) : ℤ) := g₀.hom y
      change (E'.d _ _).hom 0 + y' = g₀.hom ((E.d _ _).hom 0 + y)
      refine ((congrArg (· + y') (map_zero _)).trans (zero_add y')).trans ?_
      exact (congrArg g₀.hom ((congrArg (· + y) (map_zero _)).trans (zero_add y))).symm
    | succ n => exact (hP n).eq_of_src _ _
  obtain ⟨α₁, hα₁⟩ := exists_semilinearLift ψ hψ
  obtain ⟨αl, hαl⟩ := exists_semilinearLift χ hχ
  let α : ∀ c, ((moduleSquares T).flip.obj X).obj c ⟶
      ((moduleSquares K).flip.obj X').obj c ⋙ scalarsAlong γ := fun c =>
    match c with
    | WithInitial.star => { app := fun _ => f, naturality := fun _ _ _ => by simp; rfl }
    | WithInitial.of WalkingCospan.left => αl
    | WithInitial.of WalkingCospan.right => 0
    | WithInitial.of WalkingCospan.one => α₁
  have hzT : IsZero ((0 : SimplicialObject (ModuleCat.{u} T) ⥤
      SimplicialObject (ModuleCat.{u} T)).obj X) :=
    (Functor.isZero_iff _).1 (isZero_zero _) X
  have hstart : (squaresStart T).app X ≫ αl =
      α WithInitial.star ≫ Functor.whiskerRight ((squaresStart K).app X') (scalarsAlong γ) := by
    have h₀ : ((squaresStart T).app X).app (op ⦋0⦌) ≫ αl.app (op ⦋0⦌) =
        f ≫ (scalarsAlong γ).map (((squaresStart K).app X').app (op ⦋0⦌)) := by
      refine (congrArg (· ≫ αl.app _) (squaresStart_const_zero V)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hαl 0)).trans ?_))
      refine Eq.trans ?_
        (congrArg (f ≫ (scalarsAlong γ).map ·) (squaresStart_const_zero V')).symm
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (Iso.inv_hom_id_assoc (deloopedConstOne V) _))).trans ?_
      exact (Category.assoc _ _ _).trans
        (congrArg (f ≫ ·) ((scalarsAlong γ).map_comp _ _).symm)
    refine NatTrans.ext (funext fun d => ?_)
    let σ : op ⦋0⦌ ⟶ d := (SimplexCategory.const d.unop ⦋0⦌ 0).op
    have key : ∀ {U : SimplicialObject (ModuleCat.{u} T)} (m : X ⟶ U),
        m.app d = m.app (op ⦋0⦌) ≫ U.map σ := fun m =>
      (Category.id_comp (m.app d)).symm.trans (m.naturality σ)
    exact (key ((squaresStart T).app X ≫ αl)).trans ((congrArg (· ≫ _) h₀).trans
      (key (α WithInitial.star ≫
        Functor.whiskerRight ((squaresStart K).app X') (scalarsAlong γ))).symm)
  have hend : (CategoryTheory.Abelian.DoldKan.equivalence
        (A := ModuleCat.{u} T)).inverse.map (pathEnd.app E) ≫ α₁ =
      αl ≫ Functor.whiskerRight ((CategoryTheory.Abelian.DoldKan.equivalence
        (A := ModuleCat.{u} K)).inverse.map (pathEnd.app E')) (scalarsAlong γ) :=
    semilinearLift_comm hαl hα₁ fun n => by
      rcases n with _ | _ | n
      · exact (Functor.map_isZero (scalarsAlong γ)
          (isZero_deloopedConst V' 0 (by simp))).eq_of_tgt _ _
      · exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
      · exact (hP n).eq_of_src _ _
  have hzero : ∀ (M N : SimplicialObject (ModuleCat.{u} K)),
      (0 : M ⋙ scalarsAlong γ ⟶ N ⋙ scalarsAlong γ) =
        Functor.whiskerRight (0 : M ⟶ N) (scalarsAlong γ) := fun M N =>
    NatTrans.ext (funext fun d => ((scalarsAlong γ).map_zero (M.obj d) (N.obj d)).symm)
  refine ⟨α, ?_, fun _ => rfl, ?_⟩
  · rintro (c | _) (c' | _) g
    · change c ⟶ c' at g
      rcases g with _ | (_ | _)
      · exact ((congrArg (· ≫ α _) (((moduleSquares T).flip.obj X).map_id _)).trans
          (Category.id_comp _)).trans ((Category.comp_id _).symm.trans (congrArg (α _ ≫ ·)
            ((congrArg (Functor.whiskerRight · (scalarsAlong γ))
              (((moduleSquares K).flip.obj X').map_id _)).trans (Functor.whiskerRight_id' _)).symm))
      · exact hend
      · exact hzT.eq_of_src _ _
    · exact g.elim
    · rcases c' with _ | (_ | _)
      · exact zero_comp.trans
          (comp_zero.symm.trans (congrArg (α WithInitial.star ≫ ·) (hzero _ _)))
      · exact hstart
      · exact zero_comp.trans
          (comp_zero.symm.trans (congrArg (α WithInitial.star ≫ ·) (hzero _ _)))
    · exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans
        (congrArg (α _ ≫ ·) (Functor.whiskerRight_id' _).symm))
  · let S := HomologicalComplex.single (ModuleCat.{u} T) (ComplexShape.down ℕ) 1
    let S' := HomologicalComplex.single (ModuleCat.{u} K) (ComplexShape.down ℕ) 1
    let ω : ∀ n, (S.obj V).X n ⟶ (scalarsAlong γ).obj ((S'.obj V').X n) := fun n =>
      match n with
      | 0 => 0
      | 1 => (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 1 V).hom ≫ f ≫
          (scalarsAlong γ).map
            (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 1 V').inv
      | _ + 2 => 0
    obtain ⟨β, hβ⟩ := exists_semilinearLift (E := S.obj V) (E' := S'.obj V') (γ := γ) ω
      (fun n => by
        rw [HomologicalComplex.single_obj_d, HomologicalComplex.single_obj_d, Functor.map_zero,
          comp_zero, zero_comp])
    refine ⟨β, ?_, ?_⟩
    · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hβ 1))).trans ?_
      change (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 1 V).inv ≫
        ((HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 1 V).hom ≫ f ≫ _) ≫ _ = _
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp]
      rfl
    · refine (semilinearLift_comm hα₁ hβ fun n => ?_).symm
      rcases n with _ | _ | n
      · exact (isZero_deloopedConst V 0 (by simp)).eq_of_src _ _
      · have hV : (deloopedConstHom.app V).f 1 = (deloopedConstOne V).hom ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 1 V).inv := by
          rw [deloopedConstHom, HomologicalComplex.mkHomToSingle_f]
        have hV' : (deloopedConstHom.app V').f 1 = (deloopedConstOne V').hom ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 1 V').inv := by
          rw [deloopedConstHom, HomologicalComplex.mkHomToSingle_f]
        refine (congrArg (· ≫ ω 1) hV).trans (Eq.trans ?_
          (congrArg (fun m => ψ 1 ≫ (scalarsAlong γ).map m) hV').symm)
        refine (Category.assoc _ _ _).trans ((congrArg ((deloopedConstOne V).hom ≫ ·)
          (Iso.inv_hom_id_assoc _ _)).trans ?_)
        refine Eq.trans ?_ (congrArg (_ ≫ ·) ((scalarsAlong γ).map_comp _ _)).symm
        refine Eq.trans ?_
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
        exact congrArg ((deloopedConstOne V).hom ≫ f ≫ ·)
          (((scalarsAlong γ).mapIso (deloopedConstOne V')).inv_hom_id_assoc _).symm
      · exact (isZero_deloopedConst V (n + 2) (by simp)).eq_of_src _ _

attribute [local instance] rightModule isCentralScalar_rightModule squareZeroAlgebra

/-- **A semilinear map gives a map of the squares of square-zero extensions**, over the map of
algebras, `(t, x) ↦ (γ t, f x)` at the apex and the suspension of `f` at the end. -/
theorem exists_semilinearSquares {V : ModuleCat.{u} T} {V' : ModuleCat.{u} K}
    (f : V ⟶ (scalarsAlong γ).obj V') :
    ∃ φ : (moduleSquares T).flip.obj ((Functor.const _).obj V) ⋙
          (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (squareZeroOfModule T) ⟶
        (moduleSquares K).flip.obj ((Functor.const _).obj V') ⋙
          (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (squareZeroOfModule K),
      (∀ c, φ.app c ≫ (simplicialAugmentation K).app _ =
        (simplicialAugmentation T).app _ ≫ (Functor.const _).map γ) ∧
      (∀ d (x : TrivSqZeroExt T V),
        ((φ.app WithInitial.star).app d).hom x = (γ.hom x.fst, f.hom x.snd)) ∧
      ∃ β : (suspendedModules T).obj V ⟶ (suspendedModules K).obj V' ⋙ scalarsAlong γ,
        suspendedGenerator V ≫ β.app _ = f ≫ (scalarsAlong γ).map (suspendedGenerator V') ∧
        φ.app (WithInitial.of WalkingCospan.one) ≫
            Functor.whiskerRight ((deloopedConstIso K).hom.app V') (squareZeroOfModule K) =
          Functor.whiskerRight ((deloopedConstIso T).hom.app V) (squareZeroOfModule T) ≫
            semilinearExtensions β := by
  obtain ⟨α, hα, hstar, β, hβ, hend⟩ := exists_moduleSquaresMap f
  refine ⟨{ app := fun c => semilinearExtensions (α c)
            naturality := fun c c' g => semilinearExtensions_comm (hα g) },
    fun c => semilinearExtensions_augmentation (α c), fun d x => ?_, β, hβ,
    (semilinearExtensions_comm hend.symm).symm⟩
  exact congrArg (fun m => (γ.hom x.fst, m.hom x.snd)) (hstar d)

end LanglandsSpectral

end
