import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre
import Canon.Lemmas.InfinityCat.RelativeLocalization.Cells
import Canon.Lemmas.InfinityCat.RelativeLocalization.CommaNerve
import Canon.Lemmas.InfinityCat.RelativeLocalization.FunctorialAttach
import Canon.Lemmas.InfinityCat.RelativeLocalization.Push

/-!
# Vertical classes of morphisms of an opfibration

Let `p : D ⥤ I` have strongly cocartesian lifts and let `W` be a class of vertical morphisms that
contains the vertical isomorphisms, is closed under composition and is kept by cocartesian
transport.  Then `W` gives classes of edges in the nerves of the categories over the objects of
`I`, kept by the change of object; they present the localization of the nerve of `D` at `W`
(`Canon.Lemmas.InfinityCat.RelativeLocalization.BaseChange`).

## Main definitions and results

* `InfinityCat.RelativeLocalization.IsStableVertical p W`.
* `InfinityCat.RelativeLocalization.pushedClass`, `pushedClass_map`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat.RelativeLocalization

open Monadicity LocalizationExistence
open Export (relativeNerve)

section

variable {D I : Type*} [Category D] [Category I]

/-- A class of vertical morphisms that contains the vertical isomorphisms, is closed under
composition and is kept by cocartesian transport. -/
structure IsStableVertical (p : D ⥤ I) (W : MorphismProperty D) : Prop where
  /-- The class consists of vertical morphisms. -/
  vertical : ∀ ⦃a b : D⦄ (f : a ⟶ b), W f → p.IsHomLift (𝟙 (p.obj a)) f
  /-- Vertical isomorphisms are in the class. -/
  iso : ∀ ⦃a b : D⦄ (f : a ⟶ b) [IsIso f], p.IsHomLift (𝟙 (p.obj a)) f → W f
  /-- The class is closed under composition. -/
  comp : ∀ ⦃a b d : D⦄ (f : a ⟶ b) (g : b ⟶ d), W f → W g → W (f ≫ g)
  /-- The class is kept by cocartesian transport. -/
  transport : ∀ ⦃a a' b b' : D⦄ ⦃i j : I⦄ (f : i ⟶ j) (φ : a ⟶ a') (φ' : b ⟶ b') (w : a ⟶ b)
    (w' : a' ⟶ b'), p.IsStronglyCocartesian f φ → p.IsStronglyCocartesian f φ' →
      p.IsHomLift (𝟙 j) w' → φ ≫ w' = w ≫ φ' → W w → W w'

end

variable {D I : Type u} [SmallCategory D] [SmallCategory I] {p : D ⥤ I}

/-- The inclusion of the category over an object into the comma category. -/
@[simps]
def overInclusion (p : D ⥤ I) (i : I) : CostructuredArrow p i ⥤ Comma p (𝟭 I) where
  obj x := ⟨x.left, i, x.hom⟩
  map f := { left := f.left, right := 𝟙 i }

/-- The family of the inclusion of a value is tautological. -/
theorem valueIncl_val (F : I ⥤ SSet.{u}) (i : I) (k : SimplexCategory) (x : (F.obj i).obj (op k)) :
    (Family.ofHom (valueIncl F i) (valueIncl_proj i)).val k x = x :=
  congrArg (fun φ : Family _ F => φ.val k x) (constFamily F i).ofHom_toHom

/-- The inclusion of a value is the inclusion of the category over its object. -/
theorem valueIncl_overNerves (i : I) :
    valueIncl (overNerves p) i = nerveMap.{u, u} (overInclusion p i) ≫ commaToRelative := by
  have h₁ : (nerveMap.{u, u} (overInclusion p i) ≫ commaToRelative) ≫
      Export.relativeNerve.proj (overNerves p) = SSet.const (objVertex i) := by
    ext k x
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => (Category.comp_id _).symm.trans
      (Category.id_comp _).symm
  refine hom_ext (b := SSet.const (objVertex i)) (valueIncl_proj i) h₁ fun k x => ?_
  refine (valueIncl_val (overNerves p) i k x).trans ?_
  refine Eq.trans ?_ (show _ = (Family.ofHom (nerveMap.{u, u} (overInclusion p i) ≫
    commaToRelative) h₁).val k x from congrArg (fun φ : Family _ (overNerves p) =>
      φ.val k ((nerveMap.{u, u} (overInclusion p i)).app (op k) x))
        (commaFamily (p := p)).ofHom_toHom.symm)
  refine chain_ext (p := p) (fun a => ?_) rfl
  refine CostructuredArrow.obj_ext _ _ rfl ?_
  let X : ComposableArrows (CostructuredArrow p i) k.len := x
  have hR : ((X ⋙ overInclusion p i).map (homOfLE (Fin.le_last a))).right = 𝟙 i := rfl
  change p.map (𝟙 _) ≫ ((X.obj a).hom ≫
    ((X ⋙ overInclusion p i).map (homOfLE (Fin.le_last a))).right ≫ 𝟙 i) = (X.obj a).hom
  rw [hR, p.map_id]
  exact (Category.id_comp _).trans ((congrArg ((X.obj a).hom ≫ ·) (Category.id_comp _)).trans
    (Category.comp_id _))

section Main

/-- Membership is independent of the name of the object. -/
theorem mem_of_eq {F : I ⥤ SSet.{u}} (W : ∀ i, (F.obj i) _⦋1⦌ → Prop) {s : Export.RelativeNerveSimplex F ⦋1⦌}
    {i i' : I} (h : s.chain.obj (Fin.last 1) = i) (h' : s.chain.obj (Fin.last 1) = i')
    (hs : W i (lastValue s h)) : W i' (lastValue s h') := by
  subst h h'
  exact hs

variable (W : MorphismProperty D) (c : CocartesianLifts p)

/-- The edges over an object that are pushed into the class. -/
def pushedClass (i : I) : ((overNerves p).obj i) _⦋1⦌ → Prop := fun g =>
  W (c.push.map ((overInclusion p i).map (g : ComposableArrows (CostructuredArrow p i) 1).hom))

variable {W} (hW : IsStableVertical p W)
include hW

/-- The classes over the objects are kept by the change of object. -/
theorem pushedClass_map ⦃i j : I⦄ (f : i ⟶ j) (g : ((overNerves p).obj i) _⦋1⦌)
    (hg : pushedClass W c i g) : pushedClass W c j (((overNerves p).map f).app _ g) := by
  let g' : ComposableArrows (CostructuredArrow p i) 1 := g
  let x₀ := (overInclusion p i).obj g'.left
  let x₁ := (overInclusion p i).obj g'.right
  let y₀ := (overInclusion p j).obj ((CostructuredArrow.map f).obj g'.left)
  let y₁ := (overInclusion p j).obj ((CostructuredArrow.map f).obj g'.right)
  let θ₀ : x₀ ⟶ y₀ :=
    { left := 𝟙 _, right := f, w := by
        change p.map (𝟙 g'.left.left) ≫ (g'.left.hom ≫ f) = g'.left.hom ≫ f
        rw [p.map_id, Category.id_comp] }
  let θ₁ : x₁ ⟶ y₁ :=
    { left := 𝟙 _, right := f, w := by
        change p.map (𝟙 g'.right.left) ≫ (g'.right.hom ≫ f) = g'.right.hom ≫ f
        rw [p.map_id, Category.id_comp] }
  let w' : y₀ ⟶ y₁ := (overInclusion p j).map ((CostructuredArrow.map f).map g'.hom)
  have : IsIso θ₀.left := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso θ₁.left := inferInstanceAs (IsIso (𝟙 _))
  have hsq : θ₀ ≫ w' = (overInclusion p i).map g'.hom ≫ θ₁ := by
    ext
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  refine hW.transport f (c.push.map θ₀) (c.push.map θ₁) _ (c.push.map w')
    (c.isStronglyCocartesian_push_map θ₀) (c.isStronglyCocartesian_push_map θ₁) ?_ ?_ hg
  · exact inferInstanceAs (p.IsHomLift w'.right (c.mapLift w'))
  · rw [← c.push.map_comp, ← c.push.map_comp, hsq]

end Main

/-- The pullback along the identity is the relative nerve. -/
theorem isIso_totalValue_id (F : I ⥤ SSet.{u}) : IsIso (totalValue (𝟙 (nerve I)) F) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  rw [isIso_iff_bijective]
  exact ⟨fun x y h => Subtype.ext (Prod.ext
    (x.2.trans ((congrArg ((Export.relativeNerve.proj F).app m) h).trans y.2.symm)) h),
      fun s => ⟨⟨((Export.relativeNerve.proj F).app m s, s), rfl⟩, rfl⟩⟩

/-- An edge of the relative nerve over a degenerate edge is the inclusion of its value. -/
theorem eq_valueIncl_of_vertical {F : I ⥤ SSet.{u}} {W : ∀ i, (F.obj i) _⦋1⦌ → Prop}
    {e : (total (𝟙 (nerve I)) F : SSet.{u}) _⦋1⦌} (he : vertical W (𝟙 (nerve I)) e) :
    ∃ (i : I) (g : (F.obj i) _⦋1⦌), W i g ∧
      (valueIncl F i).app _ g = (totalValue (𝟙 (nerve I)) F).app _ e := by
  obtain ⟨⟨v, hv⟩, hg⟩ := he
  obtain ⟨⟨i, rfl⟩⟩ : Nonempty (∃ i, objVertex i = v) :=
    ⟨⟨(show ComposableArrows I 0 from v).obj 0, ComposableArrows.ext₀ rfl⟩⟩
  let σ : SSet.stdSimplex.obj ⦋1⦌ ⟶ (total (𝟙 (nerve I)) F : SSet.{u}) := SSet.yonedaEquiv.symm e
  have hσ : (σ ≫ totalValue (𝟙 (nerve I)) F) ≫ Export.relativeNerve.proj F =
      SSet.const (objVertex i) := by
    rw [Category.assoc, totalValue_proj, Category.comp_id]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine hv.trans ?_
    change (nerve I).map _ (objVertex i) = (nerve I).map _ (objVertex i)
    exact congrArg (fun φ => (nerve I).map φ (objVertex i))
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  let g : (F.obj i) _⦋1⦌ := (Family.ofHom _ hσ).val ⦋1⦌ (topSimplex ⦋1⦌)
  have hlift : SSet.yonedaEquiv.symm g ≫ valueIncl F i = σ ≫ totalValue (𝟙 (nerve I)) F := by
    refine hom_ext (b := SSet.const (objVertex i))
      ((Category.assoc _ _ _).trans ((congrArg (SSet.yonedaEquiv.symm g ≫ ·) (valueIncl_proj i)).trans
        (comp_const _ _))) hσ fun k a => ?_
    refine ((Family.ofHom_comp _ (valueIncl_proj i) (SSet.yonedaEquiv.symm g) k a).trans
      (valueIncl_val F i k _)).trans ?_
    have h := (Family.ofHom _ hσ).compat (SSet.stdSimplex.objEquiv a) (topSimplex ⦋1⦌)
    have hk := (Family.ofHom _ hσ).val_congr (eq_map_topSimplex a)
    refine Eq.trans ?_ hk
    refine Eq.trans ((congrArg ((SSet.yonedaEquiv.symm g).app (op k)) (eq_map_topSimplex a)).symm.trans
      ((NatTrans.naturality_apply (SSet.yonedaEquiv.symm g) _ _).trans
        (congrArg ((F.obj i).map _) (Equiv.apply_symm_apply SSet.yonedaEquiv g)))) ?_
    refine h.symm.trans ?_
    exact congrArg (fun f => (F.map f).app (op k) _)
      ((congrArg (eqToHom _ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _))
  refine ⟨i, g, ?_, ?_⟩
  · have hge : ∀ (a : (total (𝟙 (nerve I)) F : SSet.{u}) _⦋1⦌) (_ : a = e),
        W _ ((Family.ofHom (totalValue (𝟙 (nerve I)) F) (totalValue_proj _ F)).val ⦋1⦌ a) := by
      rintro a rfl; exact hg
    have h' := hge (σ.app _ (topSimplex ⦋1⦌)) (Equiv.apply_symm_apply SSet.yonedaEquiv e)
    exact mem_of_eq W _ _ h'
  · exact ((congrArg ((valueIncl F i).app _) (Equiv.apply_symm_apply SSet.yonedaEquiv g)).symm.trans
      (SSet.yonedaEquiv_comp _ _).symm).trans ((congrArg SSet.yonedaEquiv hlift).trans
        ((SSet.yonedaEquiv_comp _ _).trans (congrArg ((totalValue (𝟙 (nerve I)) F).app _)
          (Equiv.apply_symm_apply SSet.yonedaEquiv e))))

end InfinityCat.RelativeLocalization
