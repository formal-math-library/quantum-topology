import Canon.Lemmas.LanglandsStatement.Whittaker.CompactFree
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# Bijectivity of an exact functor on maps out of a projective

Let `G` be an exact functor of abelian categories, `P` a projective and
`0 ⟶ P' ⟶ P' ⟶ G P ⟶ 0` a presentation by a projective. If for every object `M` precomposition
with `P' ⟶ P'` is surjective on maps into `G M` and its kernel consists of the maps induced by
those `P ⟶ M`, then the derived functor of `G` is bijective on maps from `P` into any complex,
bounded or not.

## Main results

* `DerivedCategory.existsUnique_map_homologyFunctor`: maps out of a projective are maps on
  homology.
* `DerivedCategory.map_bijective_of_presentation`: the bijectivity.
-/

noncomputable section

open CategoryTheory Category Limits Pretriangulated

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace DerivedCategory

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]

/-- Homology in degree zero of an object in degree zero. -/
def singleHomologyIso (X : A) : (homologyFunctor A 0).obj ((singleFunctor A 0).obj X) ≅ X :=
  (homologyFunctorFactors A 0).app ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj X) ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 X

theorem singleHomologyIso_inv_naturality {X Y : A} (f : X ⟶ Y) :
    f ≫ (singleHomologyIso Y).inv =
      (singleHomologyIso X).inv ≫ (homologyFunctor A 0).map ((singleFunctor A 0).map f) := by
  have h₁ := (homologyFunctorFactors A 0).inv.naturality
    ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).map f)
  have h₂ := HomologicalComplex.singleObjHomologySelfIso_inv_naturality (ComplexShape.up ℤ) 0 f
  exact ((assoc _ _ _).symm.trans ((h₂.symm =≫ _).trans (assoc _ _ _))).trans
    ((congrArg ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 X).inv ≫ ·)
      h₁).trans (assoc _ _ _).symm)

/-- A map from a projective into a complex is the same as a map into its homology. -/
theorem existsUnique_map_homologyFunctor {P : A} [Projective P] {Y : DerivedCategory A}
    (φ : P ⟶ (homologyFunctor A 0).obj Y) :
    ∃! f : (singleFunctor A 0).obj P ⟶ Y,
      (singleHomologyIso P).inv ≫ (homologyFunctor A 0).map f = φ := by
  let H := homologyFunctor A 0
  let L := Q.objPreimage Y
  let e : Q.obj L ≅ Y := Q.objObjPreimageIso Y
  let K : CochainComplex A ℤ := (HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj P
  let θ : P ⟶ L.homology 0 := φ ≫ H.map e.inv ≫ (homologyFunctorFactors A 0).hom.app L
  let z : P ⟶ L.cycles 0 := Projective.factorThru θ (L.homologyπ 0)
  have hz : z ≫ L.homologyπ 0 = θ := Projective.factorThru_comp θ _
  let g : K ⟶ L := HomologicalComplex.mkHomFromSingle (z ≫ L.iCycles 0) fun k _ ↦ by simp
  have hg : HomologicalComplex.homologyMap g 0 =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 P).hom ≫ θ := by
    have hc : HomologicalComplex.cyclesMap g 0 =
        (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) 0 P).hom ≫ z := by
      rw [← cancel_mono (L.iCycles 0), HomologicalComplex.cyclesMap_i, assoc]
      simp [g, K, HomologicalComplex.singleObjCyclesSelfIso_hom, HomologicalComplex.mkHomFromSingle_f]
    rw [← cancel_epi (K.homologyπ 0), HomologicalComplex.homologyπ_naturality, hc, assoc, hz]
    exact ((HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom
      (ComplexShape.up ℤ) 0 P) =≫ θ).symm.trans (assoc _ _ _)
  have hf : (singleHomologyIso P).inv ≫ H.map (Q.map g ≫ e.hom) = φ := by
    have hn : H.map (Q.map g) ≫ (homologyFunctorFactors A 0).hom.app L =
        (homologyFunctorFactors A 0).hom.app K ≫ HomologicalComplex.homologyMap g 0 :=
      (homologyFunctorFactors A 0).hom.naturality g
    have hn' : H.map (Q.map g) = (homologyFunctorFactors A 0).hom.app K ≫
        HomologicalComplex.homologyMap g 0 ≫ (homologyFunctorFactors A 0).inv.app L := by
      have hn₂ := ((hn =≫ (homologyFunctorFactors A 0).inv.app L).trans (assoc _ _ _))
      refine Eq.trans ?_ hn₂
      exact (((assoc _ _ _).trans
        (congrArg (H.map (Q.map g) ≫ ·) ((homologyFunctorFactors A 0).hom_inv_id_app L))).trans
          (comp_id _)).symm
    refine Eq.trans (congrArg (_ ≫ ·) (H.map_comp (Q.map g) e.hom)) ?_
    rw [hn', hg]
    show ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 P).inv ≫
      (homologyFunctorFactors A 0).inv.app K) ≫ _ = φ
    have calc' : ∀ {X₁ X₂ X₃ X₄ X₅ : A} (a : X₁ ≅ X₂) (b : X₃ ≅ X₁) (c : X₄ ≅ X₅) (d : X₄ ≅ L.homology 0)
        (t : X₂ ⟶ X₅), (a.inv ≫ b.inv) ≫ (b.hom ≫ (a.hom ≫ t ≫ c.inv ≫ d.hom) ≫ d.inv) ≫ c.hom = t := by
      intros
      simp
    exact calc' (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 P)
      ((homologyFunctorFactors A 0).app K) (H.mapIso e) ((homologyFunctorFactors A 0).app L) φ
  refine ⟨_, hf, fun f hf' ↦ ?_⟩
  refine sub_eq_zero.1 (eq_zero_of_homologyMap_eq_zero (P := P) _ ?_)
  refine (cancel_epi (singleHomologyIso P).inv).1 ((?_ : _ = (0 : _ ⟶ _)).trans comp_zero.symm)
  show (singleHomologyIso P).inv ≫ H.map (f - _) = 0
  rw [Functor.map_sub, Preadditive.comp_sub]
  exact sub_eq_zero.2 (hf'.trans hf.symm)

variable {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
  (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- An exact functor with a projective presentation of the image of a projective `P`, along which
maps into the image of any object are the maps out of `P`, is bijective on maps out of `P` in the
derived category. -/
theorem map_bijective_of_presentation {P : A} [Projective P] {P' : B} [Projective P']
    (d : P' ⟶ P') (q : P' ⟶ G.obj P) (w : d ≫ q = 0) (hS : (ShortComplex.mk d q w).ShortExact)
    (hsurj : ∀ (M : A) (ψ : P' ⟶ G.obj M), ∃ χ, d ≫ χ = ψ)
    (hker : ∀ (M : A) (ψ : P' ⟶ G.obj M), d ≫ ψ = 0 → ∃! φ : P ⟶ M, q ≫ G.map φ = ψ)
    (Y : DerivedCategory A) :
    Function.Bijective
      (G.mapDerivedCategory.map : ((singleFunctor A 0).obj P ⟶ Y) → _) := by
  let F := G.mapDerivedCategory
  let H := homologyFunctor A 0
  let H' := homologyFunctor B 0
  let s := singleFunctor B 0
  let sP := (singleFunctor A 0).obj P
  let μ (Y : DerivedCategory A) : H'.obj (F.obj Y) ≅ G.obj (H.obj Y) :=
    (G.mapDerivedHomologyIso 0).app Y
  let ι : F.obj sP ≅ s.obj (G.obj P) := (G.mapDerivedCategorySingleFunctor 0).app P
  let a : G.obj P ≅ G.obj P :=
    (singleHomologyIso (G.obj P)).symm ≪≫ H'.mapIso ι.symm ≪≫ μ sP ≪≫
      G.mapIso (singleHomologyIso P)
  let ι' : s.obj (G.obj P) ≅ F.obj sP := (s.mapIso a).symm ≪≫ ι.symm
  have hι' : (singleHomologyIso (G.obj P)).inv ≫ H'.map ι'.hom ≫ (μ sP).hom =
      G.map (singleHomologyIso P).inv := by
    rw [← cancel_mono (G.map (singleHomologyIso P).hom), ← G.map_comp, Iso.inv_hom_id, G.map_id]
    show ((singleHomologyIso (G.obj P)).inv ≫ H'.map (s.map a.inv ≫ ι.inv) ≫ (μ sP).hom) ≫
      G.map (singleHomologyIso P).hom = _
    rw [H'.map_comp]
    simp only [assoc]
    rw [← reassoc_of% (singleHomologyIso_inv_naturality a.inv)]
    exact a.inv_hom_id
  -- the map on homology of a map out of the image of `P`
  have key : ∀ {Y : DerivedCategory A} (f : sP ⟶ Y),
      (singleHomologyIso P').inv ≫ H'.map (s.map q ≫ ι'.hom ≫ F.map f) ≫ (μ Y).hom =
        q ≫ G.map ((singleHomologyIso P).inv ≫ H.map f) := by
    intro Y f
    have h₂ : H'.map (F.map f) ≫ (μ Y).hom = (μ sP).hom ≫ G.map (H.map f) :=
      (G.mapDerivedHomologyIso 0).hom.naturality f
    simp only [Functor.map_comp, assoc, h₂]
    rw [← reassoc_of% (singleHomologyIso_inv_naturality q), reassoc_of% hι']
  constructor
  · intro f₁ f₂ hf
    have h₁ := key f₁
    rw [show F.map f₁ = F.map f₂ from hf, key f₂] at h₁
    have hd : d ≫ q ≫ G.map ((singleHomologyIso P).inv ≫ H.map f₁) = 0 := by
      rw [reassoc_of% w, zero_comp]
    exact (existsUnique_map_homologyFunctor (P := P) _).unique rfl
      ((hker _ _ hd).unique rfl h₁).symm
  · intro g
    let ψ : P' ⟶ G.obj (H.obj Y) :=
      (singleHomologyIso P').inv ≫ H'.map (s.map q ≫ ι'.hom ≫ g) ≫ (μ Y).hom
    have hT := hS.singleTriangle_distinguished
    have hψ : d ≫ ψ = 0 := by
      simp only [ψ]
      rw [reassoc_of% (singleHomologyIso_inv_naturality d), ← H'.map_comp_assoc, ← assoc (s.map d),
        ← s.map_comp, w, s.map_zero, zero_comp, H'.map_zero, zero_comp, comp_zero]
    obtain ⟨φ, hφ, -⟩ := hker _ ψ hψ
    obtain ⟨f, hf, -⟩ := existsUnique_map_homologyFunctor φ
    refine ⟨f, sub_eq_zero.1 ?_⟩
    let r : s.obj (G.obj P) ⟶ F.obj Y := ι'.hom ≫ (F.map f - g)
    have hr : s.map q ≫ r = 0 := by
      refine (existsUnique_map_homologyFunctor (P := P') _).unique rfl ?_
      show (singleHomologyIso P').inv ≫ H'.map 0 = (singleHomologyIso P').inv ≫ H'.map (s.map q ≫ r)
      rw [← cancel_mono (μ Y).hom, assoc, assoc]
      simp only [r, Functor.map_zero, zero_comp, comp_zero, Preadditive.comp_sub,
        Functor.map_sub, Preadditive.sub_comp]
      rw [key f, hf, hφ]
      exact (sub_self ψ).symm
    obtain ⟨h, hh⟩ : ∃ h : (s.obj P')⟦(1 : ℤ)⟧ ⟶ F.obj Y, r = hS.singleδ ≫ h :=
      Triangle.yoneda_exact₃ _ hT r hr
    -- every map out of the shift of `P'` factors through the shift of `d`
    let Y' : DerivedCategory A := Y⟦(-1 : ℤ)⟧
    let e : (F.obj Y')⟦(1 : ℤ)⟧ ≅ F.obj Y :=
      (F.commShiftIso (1 : ℤ)).symm.app Y' ≪≫
        F.mapIso ((shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by simp)).app Y)
    obtain ⟨l, hl⟩ := (shiftFunctor (DerivedCategory B) (1 : ℤ)).map_surjective (h ≫ e.inv)
    obtain ⟨χ, hχ⟩ := hsurj _ ((singleHomologyIso P').inv ≫ H'.map l ≫ (μ Y').hom)
    obtain ⟨l', hl', -⟩ := existsUnique_map_homologyFunctor (P := P') (χ ≫ (μ Y').inv)
    have hdl : s.map d ≫ l' = l := by
      refine (existsUnique_map_homologyFunctor (P := P') _).unique ?_
        (rfl : (singleHomologyIso P').inv ≫ H'.map l = _)
      show (singleHomologyIso P').inv ≫ H'.map (s.map d ≫ l') = _
      rw [← cancel_mono (μ Y').hom, assoc, assoc, ← hχ, Functor.map_comp, assoc,
        ← reassoc_of% (singleHomologyIso_inv_naturality d), reassoc_of% hl', Iso.inv_hom_id,
        comp_id]
    have hrz : r = 0 := by
      have hh' : h = (s.map d)⟦(1 : ℤ)⟧' ≫ (l'⟦(1 : ℤ)⟧' ≫ e.hom) := by
        rw [← assoc, ← Functor.map_comp, hdl, hl, assoc, e.inv_hom_id, comp_id]
      rw [hh, hh', ← assoc]
      have hz : hS.singleδ ≫ (s.map d)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
      rw [hz, zero_comp]
    exact (cancel_epi ι'.hom).1 (hrz.trans comp_zero.symm)

end DerivedCategory

end
