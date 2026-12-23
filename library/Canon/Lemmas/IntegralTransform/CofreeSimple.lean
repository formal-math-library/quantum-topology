import Canon.Lemmas.InfinityCat.ConservativeHo
import Canon.Lemmas.IntegralTransform.CofreeGenerators
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# The map of comonads at a simple object

Let both comonads split by the shift by minus one and let the value `x` of `d` have only
invertible non-zero endomorphisms.  The forgetful functor then takes the cones of the two units at
`d` to shifts of `x`.  If it is conservative and objects over `x⟦i⟧` have no non-zero maps to
objects over `x⟦i'⟧` for `i' < i`, the hypotheses of the criterion at a nontrivial deformation
hold: a map of the cones killed by it would factor through an object over a lower shift.

## Main results

* `CategoryTheory.Pretriangulated.exists_iso_obj₃_of_splitting`: the cone of a split map.
* `InfinityCat.TwoCells.isIso_comonadMap_app_of_negative`: invertibility at a simple object.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits SSet Simplicial CategoryTheory.Pretriangulated
open SSet.Truncated.HomotopyCategory (mk)

namespace CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The third object of a triangle whose first map is a section of a split epimorphism is the
kernel of that epimorphism. -/
theorem exists_iso_obj₃_of_splitting {T : Triangle C} (hT : T ∈ distTriang C) {K X : C}
    {ι : K ⟶ T.obj₂} {r : T.obj₂ ⟶ X} {w : ι ≫ r = 0} (S : (ShortComplex.mk ι r w).Splitting)
    (e : T.obj₁ ≅ X) (hr : T.mor₁ ≫ r = e.hom) : Nonempty (K ≅ T.obj₃) := by
  have hS₁ : ι ≫ S.r = 𝟙 K := S.f_r
  have hS₂ : S.r ≫ ι + r ≫ S.s = 𝟙 T.obj₂ := S.id
  have hm : Mono T.mor₁ := ⟨fun a b h => by
    rw [← cancel_mono e.hom, ← hr, ← Category.assoc, h, Category.assoc]⟩
  have hδ : T.mor₃ = 0 := (T.mor₃_eq_zero_iff_mono₁ hT).2 hm
  obtain ⟨q, hq⟩ := Triangle.coyoneda_exact₃ _ hT (𝟙 T.obj₃) (by rw [hδ, comp_zero])
  let p := 𝟙 T.obj₂ - r ≫ e.inv ≫ T.mor₁
  have hp : p ≫ T.mor₂ = T.mor₂ := by
    simp [p, comp_distTriang_mor_zero₁₂ _ hT]
  have hpr : p ≫ r = 0 := by simp [p, hr]
  have hpι : (p ≫ S.r) ≫ ι = p := by
    have := congrArg (p ≫ ·) hS₂
    simpa [reassoc_of% hpr] using this
  refine ⟨{ hom := ι ≫ T.mor₂, inv := q ≫ p ≫ S.r, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · have h : (ι ≫ T.mor₂ ≫ q - ι) ≫ T.mor₂ = 0 := by
      simp [← hq]
    obtain ⟨b, hb⟩ := Triangle.coyoneda_exact₂ _ hT _ h
    have hι : ι ≫ p = ι := by simp [p, reassoc_of% w]
    calc (ι ≫ T.mor₂) ≫ q ≫ p ≫ S.r = (ι + b ≫ T.mor₁) ≫ p ≫ S.r := by
          rw [← hb, add_sub_cancel, Category.assoc]
          simp only [Category.assoc]
      _ = 𝟙 K := by
          have : T.mor₁ ≫ p = 0 := by simp [p, reassoc_of% hr]
          simp [reassoc_of% this, reassoc_of% hι, hS₁]
  · rw [Category.assoc, Category.assoc, ← Category.assoc S.r, ← Category.assoc p,
      ← Category.assoc p, hpι, hp, ← hq]

end CategoryTheory.Pretriangulated

namespace InfinityCat.TwoCells

/-- The hom-categories of the bicategory of quasicategories. -/
local instance homCategoryQCatCofreeSimple (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C D E : SSet.QCat.{u}} {l : D ⟶ E} {f : D ⟶ C} {g : C ⟶ D} {f' : E ⟶ C} {g' : C ⟶ E}
  (adj₁ : Bicategory.Adjunction f g) (adj₂ : Bicategory.Adjunction f' g')

/-- **Invertibility at a simple object.**  Let both comonads be split by functors with the values
of the shift by minus one and let `f'` be conservative and exact.  The map of comonads is
invertible at `f d` if the image of the unit at `d` does not split, the endomorphisms of `f d` are
zero or invertible and there are no non-zero maps from objects over a shift of `f d` to objects
over a lower one. -/
theorem isIso_comonadMap_app_of_negative (β : l ≫ f' ⟶ f ≫ 𝟙 C) [IsIso β]
    [Preadditive ((truncation 2).obj C.obj).HomotopyCategory]
    [HasZeroObject ((truncation 2).obj C.obj).HomotopyCategory]
    [HasShift ((truncation 2).obj C.obj).HomotopyCategory ℤ]
    [∀ n : ℤ, (shiftFunctor ((truncation 2).obj C.obj).HomotopyCategory n).Additive]
    [Pretriangulated ((truncation 2).obj C.obj).HomotopyCategory]
    [Preadditive ((truncation 2).obj E.obj).HomotopyCategory]
    [HasZeroObject ((truncation 2).obj E.obj).HomotopyCategory]
    [HasShift ((truncation 2).obj E.obj).HomotopyCategory ℤ]
    [∀ n : ℤ, (shiftFunctor ((truncation 2).obj E.obj).HomotopyCategory n).Additive]
    [Pretriangulated ((truncation 2).obj E.obj).HomotopyCategory]
    [(HoCat.functor f').CommShift ℤ] [(HoCat.functor f').IsTriangulated]
    (hf' : IsConservative f'.hom)
    {M M' : ((truncation 2).obj C.obj).HomotopyCategory ⥤
      ((truncation 2).obj C.obj).HomotopyCategory}
    (hM : ∀ a, Nonempty (M.obj a ≅ a⟦(-1 : ℤ)⟧)) (hM' : ∀ a, Nonempty (M'.obj a ≅ a⟦(-1 : ℤ)⟧))
    {ι : M ⟶ toHo.obj (g ≫ f)} (w : ∀ a, ι.app a ≫ (toHo.map adj₁.counit).app a = 0)
    (hs : ∀ a, Nonempty (ShortComplex.mk _ _ (w a)).Splitting)
    {ι' : M' ⟶ toHo.obj (g' ≫ f')} (w' : ∀ a, ι'.app a ≫ (toHo.map adj₂.counit).app a = 0)
    (hs' : ∀ a, Nonempty (ShortComplex.mk _ _ (w' a)).Splitting) (d : D.obj _⦋0⦌)
    (hns : ¬IsSplitMono ((HoCat.functor l).map ((toHo.map adj₁.unit).app (mk d))))
    (hend : ∀ θ : mk (V := (truncation 2).obj C.obj) (f.hom.app _ d) ⟶ mk (f.hom.app _ d),
      θ ≠ 0 → IsIso θ)
    (hneg : ∀ (a b : ((truncation 2).obj E.obj).HomotopyCategory) (i i' : ℤ), i' < i →
      Nonempty ((HoCat.functor f').obj a ≅
        (mk (V := (truncation 2).obj C.obj) (f.hom.app _ d))⟦i⟧) →
      Nonempty ((HoCat.functor f').obj b ≅
        (mk (V := (truncation 2).obj C.obj) (f.hom.app _ d))⟦i'⟧) → ∀ φ : a ⟶ b, φ = 0) :
    IsIso ((toHo.map (Bicategory.comonadMap adj₁ adj₂ β)).app (mk (f.hom.app _ d))) := by
  let F := HoCat.functor f'
  let G := HoCat.functor g'
  let x := mk (V := (truncation 2).obj C.obj) (f.hom.app _ d)
  let ho₂ := homotopyAdjunction adj₂
  have hcons : F.ReflectsIsomorphisms :=
    have := C.property
    have := E.property
    hf'.reflectsIsomorphisms_hoFunctor
  have hG : G.PreservesZeroMorphisms :=
    have := ho₂.isRightAdjoint
    inferInstance
  have add : ∀ (Z : ((truncation 2).obj C.obj).HomotopyCategory) (a b c : ℤ), a + b = c →
      Nonempty (Z⟦a⟧⟦b⟧ ≅ Z⟦c⟧) := fun Z a b c h =>
    ⟨((shiftFunctorAdd' _ a b c h).app Z).symm⟩
  -- the cone of the unit at an object over a shift lies over the shift below
  have cone : ∀ {y Q : ((truncation 2).obj E.obj).HomotopyCategory}
      {p : G.obj (F.obj y) ⟶ Q} {δ : Q ⟶ y⟦(1 : ℤ)⟧} (i j : ℤ), i - 1 = j →
      Triangle.mk (ho₂.unit.app y) p δ ∈ distTriang _ → Nonempty (F.obj y ≅ x⟦i⟧) →
      Nonempty (F.obj Q ≅ x⟦j⟧) := by
    rintro y Q p δ i j hij hT ⟨e⟩
    obtain ⟨v, rfl⟩ := Truncated.HomotopyCategory.mk_surjective y
    obtain ⟨S⟩ := hs' (F.obj (mk v))
    obtain ⟨a⟩ := hM' (F.obj (mk v))
    obtain ⟨b⟩ := add x i (-1) j (by omega)
    obtain ⟨c⟩ := exists_iso_obj₃_of_splitting (F.map_distinguished _ hT) S (Iso.refl _)
      (ho₂.left_triangle_components (mk v))
    exact ⟨c.symm ≪≫ a ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso e ≪≫ b⟩
  have : IsIso ((toHo.map β).app (mk d)) := (isIso_iff_forall_app β).1 ‹_› d
  let e₀ : F.obj (mk (l.hom.app _ d)) ≅ x := @asIso _ _ _ _ ((toHo.map β).app (mk d)) this
  have h₀ : Nonempty (F.obj (mk (l.hom.app _ d)) ≅ x⟦(0 : ℤ)⟧) :=
    ⟨e₀ ≪≫ ((shiftFunctorZero _ ℤ).app x).symm⟩
  obtain ⟨Q, p, δ, hT⟩ := distinguished_cocone_triangle
    ((HoCat.functor l).map ((toHo.map adj₁.unit).app (mk d)))
  obtain ⟨Q', p', δ', hT'⟩ := distinguished_cocone_triangle (ho₂.unit.app (mk (l.hom.app _ d)))
  obtain ⟨eQ'⟩ := cone 0 (-1) rfl hT' h₀
  -- the cone of the image of the unit at `d`
  obtain ⟨eQ⟩ : Nonempty (F.obj Q ≅ x⟦(-1 : ℤ)⟧) := by
    obtain ⟨S⟩ := hs x
    obtain ⟨a⟩ := hM x
    let u := (toHo.map adj₁.unit).app (mk d)
    have hβ : IsIso ((toHo.map β).app (mk (g.hom.app _ (f.hom.app _ d)))) :=
      (isIso_iff_forall_app β).1 ‹_› _
    let e₁ := @asIso _ _ _ _ ((toHo.map β).app (mk (g.hom.app _ (f.hom.app _ d)))) hβ
    have hu : F.map ((HoCat.functor l).map u) ≫ e₁.hom =
        e₀.hom ≫ (HoCat.functor f).map u :=
      (congrArg (· ≫ _) (functor_comp_map l f' u).symm).trans
        (((toHo.map β).naturality u).trans (congrArg (_ ≫ ·)
          ((functor_comp_map f (𝟙 C) u).trans (functor_id_map _))))
    obtain ⟨c⟩ := exists_iso_obj₃_of_splitting (F.map_distinguished _ hT)
      (ι := ι.app x ≫ e₁.inv) (r := e₁.hom ≫ (toHo.map adj₁.counit).app x)
      (w := (Category.assoc _ _ _).trans ((congrArg (ι.app x ≫ ·)
        (e₁.inv_hom_id_assoc _)).trans (w x)))
      (S.ofIso (ShortComplex.isoMk (Iso.refl _) e₁.symm (Iso.refl _) (Category.id_comp _)
        ((e₁.inv_hom_id_assoc _).trans (Category.comp_id _).symm)))
      e₀ ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hu).trans
        ((Category.assoc _ _ _).trans ((congrArg (e₀.hom ≫ ·)
        ((homotopyAdjunction adj₁).left_triangle_components (mk d))).trans (Category.comp_id _)))))
    exact ⟨c.symm ≪≫ a⟩
  refine isIso_comonadMap_app_of_not_isSplitMono adj₁ adj₂ β d hT hT' hns (fun θ hθ => ?_)
    fun b => ?_
  · by_cases h : F.map θ = 0
    · -- a map killed by `F` factors through an object over a lower shift
      exfalso
      obtain ⟨R, r, ε, hR⟩ := distinguished_cocone_triangle (ho₂.unit.app Q')
      obtain ⟨eR⟩ := cone (-1) (-2) rfl hR ⟨eQ'⟩
      have hz : θ ≫ ho₂.unit.app Q' = 0 :=
        (ho₂.unit.naturality θ).trans (((congrArg (_ ≫ ·) (show G.map (F.map θ) = 0 by
          rw [h, G.map_zero])).trans comp_zero))
      obtain ⟨φ, hφ⟩ :=
        Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hR) θ hz
      obtain ⟨s⟩ := add x (-2) (-1) (-3) (by norm_num)
      refine hθ (hφ.trans ?_)
      rw [hneg Q (R⟦(-1 : ℤ)⟧) (-1) (-3) (by norm_num) ⟨eQ⟩ ⟨(F.commShiftIso (-1 : ℤ)).app R ≪≫
        (shiftFunctor _ (-1 : ℤ)).mapIso eR ≪≫ s⟩ φ]
      exact zero_comp
    · obtain ⟨v, hv⟩ := (shiftFunctor _ (-1 : ℤ)).map_surjective (eQ.inv ≫ F.map θ ≫ eQ'.hom)
      have : IsIso v := hend v fun h₀ => h (by
        rw [← cancel_mono eQ'.hom, ← cancel_epi eQ.inv, ← hv, h₀, Functor.map_zero, zero_comp,
          comp_zero])
      have : IsIso (F.map θ) := by
        rw [show F.map θ = eQ.hom ≫ (shiftFunctor _ (-1 : ℤ)).map v ≫ eQ'.inv by simp [hv]]
        infer_instance
      exact isIso_of_reflects_iso θ F
  · obtain ⟨s⟩ := add x (-1) (-1) (-2) (by norm_num)
    exact hneg _ _ 0 (-2) (by norm_num) h₀ ⟨(F.commShiftIso (-1 : ℤ)).app Q' ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso eQ' ≪≫ s⟩ b

end InfinityCat.TwoCells
