import Canon.Lemmas.InfinityCat.RelativeLocalization.BaseChange
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# The fibres of the localization of an opfibration

The localization of an opfibration at vertical morphisms sends cocartesian morphisms to
coCartesian edges, and on the fibre over an object it is the localization of that fibre.

## Main results

* `InfinityCat.RelativeLocalization.exists_localization_over_fibres_baseChange`, and its part
  `InfinityCat.RelativeLocalization.exists_localization_over_fibres`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat.RelativeLocalization

open Monadicity LocalizationExistence
open Export (RelativeNerveSimplex relativeNerve)

variable {D I : Type u} [SmallCategory D] [SmallCategory I] {p : D ⥤ I} {W : MorphismProperty D}
  (c : CocartesianLifts p)

/-- A strongly cocartesian morphism is one over its image. -/
theorem isStronglyCocartesian_map {a b : D} {i : I} (f : p.obj a ⟶ i) (φ : a ⟶ b)
    [p.IsStronglyCocartesian f φ] : p.IsStronglyCocartesian (p.map φ) φ := by
  obtain rfl : p.obj b = i := IsHomLift.codomain_eq p f φ
  rwa [← IsHomLift.eq_of_isHomLift p f φ]

/-- A morphism over `f` projects to `f`, up to the equality at its target. -/
theorem map_comp_eqToHom {a b : D} {i : I} (f : p.obj a ⟶ i) (φ : a ⟶ b) [p.IsHomLift f φ]
    (h : p.obj b = i) : p.map φ ≫ eqToHom h = f := by
  subst h
  rw [eqToHom_refl, Category.comp_id, ← IsHomLift.eq_of_isHomLift p f φ]

/-- A morphism of the comma category over an equality, cocartesian in `D` and with target
projecting to an isomorphism, is pushed into the class. -/
theorem mapLift_mem (hW : IsStableVertical p W) {x y : Comma p (𝟭 I)} (θ : x ⟶ y)
    (h : x.right = y.right) (hθ : θ.right = eqToHom h)
    [p.IsStronglyCocartesian (p.map θ.left) θ.left] [IsIso y.hom] : W (c.mapLift θ) := by
  have hm₀ : p.IsHomLift θ.right (c.mapLift θ) := inferInstance
  obtain ⟨l₁, r, f₁⟩ := x
  obtain ⟨l₂, r₂, f₂⟩ := y
  obtain rfl : r = r₂ := h
  obtain ⟨θl, θr, w⟩ := θ
  obtain rfl : θr = 𝟙 r := hθ
  let m := c.mapLift (⟨θl, 𝟙 r, w⟩ : (⟨l₁, r, f₁⟩ : Comma p (𝟭 I)) ⟶ ⟨l₂, r, f₂⟩)
  have := c.cocartesian (⟨l₂, r, f₂⟩ : Comma p (𝟭 I))
  have : IsIso (c.lift (⟨l₂, r, f₂⟩ : Comma p (𝟭 I))) :=
    Functor.IsStronglyCocartesian.isIso_of_base_isIso p f₂ _
  have hm : p.IsHomLift (𝟙 r) m := hm₀
  have hcomp : p.IsStronglyCocartesian (f₁ ≫ 𝟙 r) (c.lift (⟨l₁, r, f₁⟩ : Comma p (𝟭 I)) ≫ m) := by
    have e : f₁ ≫ 𝟙 r = p.map θl ≫ f₂ := w.symm
    rw [e, c.lift_mapLift]
    have : p.IsStronglyCocartesian (p.map θl) θl := ‹_›
    have := c.cocartesian (⟨l₂, r, f₂⟩ : Comma p (𝟭 I))
    infer_instance
  have := c.cocartesian (⟨l₁, r, f₁⟩ : Comma p (𝟭 I))
  have hmc : p.IsStronglyCocartesian (𝟙 r) m :=
    @Functor.IsStronglyCocartesian.of_comp _ _ _ _ p _ _ _ _ _ _ f₁ (𝟙 r) _ m this hcomp hm
  have : IsIso m := Functor.IsStronglyCocartesian.isIso_of_base_isIso p (𝟙 r) m
  refine hW.iso m ?_
  rw [show p.obj (c.obj (⟨l₁, r, f₁⟩ : Comma p (𝟭 I))) = r from c.obj_proj _]
  exact hm

/-- The fibre over an object, in the category over it. -/
@[simps]
def fibreInclusion (p : D ⥤ I) (i : I) : p.Fiber i ⥤ CostructuredArrow p i where
  obj d := CostructuredArrow.mk (eqToHom d.2)
  map {a b} f := CostructuredArrow.homMk f.1 (by
    change p.map f.1 ≫ eqToHom b.2 = eqToHom a.2
    have := f.2
    rw [IsHomLift.fac' p (𝟙 i) f.1]
    simp)

/-- The lift of an object over `i`, in the fibre. -/
noncomputable def fibrePush (i : I) : CostructuredArrow p i ⥤ p.Fiber i where
  obj x := ⟨c.obj ((overInclusion p i).obj x), c.obj_proj _⟩
  map θ := ⟨c.mapLift ((overInclusion p i).map θ),
    inferInstanceAs (p.IsHomLift ((overInclusion p i).map θ).right (c.mapLift _))⟩
  map_id x := Subtype.ext ((congrArg c.mapLift ((overInclusion p i).map_id x)).trans
    (c.push.map_id _))
  map_comp θ θ' := Subtype.ext ((congrArg c.mapLift ((overInclusion p i).map_comp θ θ')).trans
    (c.push.map_comp _ _))

/-- On the fibre over an object, the localization over it is a localization. -/
theorem isLocalizationAt_fibreInclusion (hW : IsStableVertical p W) (i : I) {G : SSet.{u}}
    [Quasicategory G] {L : (overNerves p).obj i ⟶ G}
    (hL : InvertsEdges (pushedClass W c i) L) (hL' : LiftsInverting (pushedClass W c i) L) :
    IsLocalizationAt (nerveEdges (W.inverseImage (Functor.Fiber.fiberInclusion : p.Fiber i ⥤ D)))
      (nerveMap.{u, u} (fibreInclusion p i) ≫ L) := by
  let S : MorphismProperty (CostructuredArrow p i) := fun x y θ =>
    W (c.mapLift ((overInclusion p i).map θ))
  have hiso : ∀ d : p.Fiber i, IsIso (c.lift ((overInclusion p i).obj
      ((fibreInclusion p i).obj d))) := fun d =>
    have : IsIso ((overInclusion p i).obj ((fibreInclusion p i).obj d)).hom :=
      inferInstanceAs (IsIso (eqToHom d.2))
    Functor.IsStronglyCocartesian.isIso_of_base_isIso p
      ((overInclusion p i).obj ((fibreInclusion p i).obj d)).hom _
  have hlift : ∀ d : p.Fiber i, p.IsHomLift (𝟙 i)
      (c.lift ((overInclusion p i).obj ((fibreInclusion p i).obj d))) := fun d => by
    refine IsHomLift.of_fac p _ _ d.2 (c.obj_proj _) ?_
    refine Eq.trans ?_ (congrArg (eqToHom d.2.symm ≫ ·)
      (map_comp_eqToHom ((overInclusion p i).obj ((fibreInclusion p i).obj d)).hom
        (c.lift _) (c.obj_proj _)).symm)
    exact (eqToHom_trans d.2.symm d.2).symm
  have hWlift : ∀ d : p.Fiber i,
      W (c.lift ((overInclusion p i).obj ((fibreInclusion p i).obj d))) := fun d => by
    have := hiso d
    refine hW.iso (c.lift _) ?_
    change p.IsHomLift (𝟙 (p.obj d.1)) _
    rw [show p.obj d.1 = i from d.2]
    exact hlift d
  refine isLocalizationAt_nerveMap_comp_of_deformation (S := S)
    (isLocalizationAt_of_liftsInverting L hL hL') (fibreInclusion p i) (fibrePush c i)
    (fun a b f hf => ?_) (fun x y θ hθ => hθ)
    { app := fun d => ⟨c.lift ((overInclusion p i).obj ((fibreInclusion p i).obj d)), hlift d⟩
      naturality := fun a b f => Subtype.ext
        (c.lift_mapLift ((overInclusion p i).map ((fibreInclusion p i).map f))).symm }
    hWlift
    { app := fun x => CostructuredArrow.homMk (c.lift ((overInclusion p i).obj x)) (by
        change p.map (c.lift _) ≫ eqToHom (c.obj_proj ((overInclusion p i).obj x)) = x.hom
        exact map_comp_eqToHom ((overInclusion p i).obj x).hom (c.lift _) (c.obj_proj _))
      naturality := fun x y θ => CostructuredArrow.hom_ext _ _
        (c.lift_mapLift ((overInclusion p i).map θ)).symm }
    fun x => ?_
  · have := hiso a
    have := hiso b
    change W (c.mapLift _)
    have e : c.mapLift ((overInclusion p i).map ((fibreInclusion p i).map f)) =
        inv (c.lift ((overInclusion p i).obj ((fibreInclusion p i).obj a))) ≫ f.1 ≫
          c.lift ((overInclusion p i).obj ((fibreInclusion p i).obj b)) := by
      rw [IsIso.eq_inv_comp, c.lift_mapLift]
      rfl
    rw [e]
    refine hW.comp _ _ (hW.iso (inv (c.lift _)) ?_) (hW.comp f.1 _ hf (hWlift b))
    have := hlift a
    rw [show p.obj (c.obj ((overInclusion p i).obj ((fibreInclusion p i).obj a))) = i from
      c.obj_proj _]
    infer_instance
  · let x' := (overInclusion p i).obj x
    let θ : x' ⟶ (overInclusion p i).obj ((fibreInclusion p i).obj ((fibrePush c i).obj x)) :=
      (overInclusion p i).map (CostructuredArrow.homMk (c.lift x') (by
        change p.map (c.lift x') ≫ eqToHom (c.obj_proj x') = x.hom
        exact map_comp_eqToHom x'.hom (c.lift x') (c.obj_proj x')))
    have : p.IsStronglyCocartesian (p.map θ.left) θ.left :=
      isStronglyCocartesian_map x'.hom (c.lift x')
    have : IsIso ((overInclusion p i).obj
        ((fibreInclusion p i).obj ((fibrePush c i).obj x))).hom :=
      inferInstanceAs (IsIso (eqToHom ((fibrePush c i).obj x).2))
    exact mapLift_mem c hW θ rfl rfl

/-- An edge of the nerve of the comma category ends at an object over the class. -/
theorem isCoCartesianEdge_include {G : I ⥤ SSet.{u}} (L : overNerves p ⟶ G)
    (hq : ∀ i, Quasicategory (G.obj i)) (hW : IsStableVertical p W)
    (hL : ∀ i, InvertsEdges (pushedClass W c i) (L.app i)) {a b : D} (φ : a ⟶ b)
    [p.IsStronglyCocartesian (p.map φ) φ] :
    IsCoCartesianEdge (Export.relativeNerve.proj G)
      ((nerveMap.{u, u} (CocartesianLifts.include_ p) ≫ commaToRelative ≫ nerveMapNat L).app
        (op ⦋1⦌) (ComposableArrows.mk₁ φ)) := by
  refine isCoCartesianEdge_proj hq _ ?_
  let σ : nerve D ⟶ relativeNerve (overNerves p) :=
    nerveMap.{u, u} (CocartesianLifts.include_ p) ≫ commaToRelative
  let x : ComposableArrows (Comma p (𝟭 I)) 1 :=
    (ComposableArrows.mk₁ φ) ⋙ CocartesianLifts.include_ p
  let v := commaFamily.val ⦋1⦌ x
  have key : (Family.ofHom (σ ≫ nerveMapNat L)
      (show _ = σ ≫ Export.relativeNerve.proj (overNerves p) from rfl)).val ⦋1⦌
        (ComposableArrows.mk₁ φ) = (L.app _).app (op ⦋1⦌) v := by
    refine (Family.ofHom_nerveMapNat L σ rfl ⦋1⦌ _).trans (congrArg ((L.app _).app (op ⦋1⦌)) ?_)
    refine (Family.ofHom_comp _ commaFamily.toHom_proj
      (nerveMap.{u, u} (CocartesianLifts.include_ p)) ⦋1⦌ _).trans ?_
    exact congrArg (fun ψ : Family _ (overNerves p) => ψ.val ⦋1⦌ x) commaFamily.ofHom_toHom
  let θ := (overInclusion p (lastObj (commaProj p) x)).map
    (show ComposableArrows (CostructuredArrow p (lastObj (commaProj p) x)) 1 from v).hom
  have : p.IsStronglyCocartesian (p.map θ.left) θ.left := ‹p.IsStronglyCocartesian (p.map φ) φ›
  have : IsIso ((overInclusion p (lastObj (commaProj p) x)).obj
      (show ComposableArrows (CostructuredArrow p (lastObj (commaProj p) x)) 1 from v).right).hom := by
    change IsIso (𝟙 (p.obj b) ≫ (x.map (𝟙 (Fin.last 1))).right ≫ 𝟙 (x.obj (Fin.last 1)).right)
    rw [x.map_id]
    exact IsIso.comp_isIso' (IsIso.id _) (IsIso.comp_isIso' (IsIso.id _) (IsIso.id _))
  have hinv := hL _ v (mapLift_mem c hW θ rfl rfl)
  rw [← key] at hinv
  exact hinv

/-- **The localization of an opfibration with its fibres and its base changes.**  Besides the
localizations of the fibres, the pullback of the localization along a functor of bases is the
localization of the pullback of the opfibration. -/
theorem exists_localization_over_fibres_baseChange (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ)
    (hW : IsStableVertical p W) {S : SSet.{u}} (e : nerve I ⟶ S) [IsIso e] :
    ∃ (E : SSet.{u}) (L : nerve D ⟶ E) (q : E ⟶ S), Quasicategory E ∧
      IsCoCartesianFibration q ∧ L ≫ q = nerveMap.{u, u} p ≫ e ∧
        IsLocalizationAt (nerveEdges W) L ∧
        (∀ {a b : D} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ →
          IsCoCartesianEdge q (L.app (op ⦋1⦌) (ComposableArrows.mk₁ φ))) ∧
        (∀ i : I, ∃ l : nerve (p.Fiber i) ⟶ (fibre q (e.app _ (objVertex i)) : SSet.{u}),
          l ≫ (fibre q (e.app _ (objVertex i))).ι =
              nerveMap.{u, u} (Functor.Fiber.fiberInclusion : p.Fiber i ⥤ D) ≫ L ∧
            IsLocalizationAt (nerveEdges (W.inverseImage Functor.Fiber.fiberInclusion)) l) ∧
        ∀ {J : Type u} [SmallCategory J] (a : J ⥤ I) {E' : SSet.{u}} (π : E' ⟶ E)
          (q' : E' ⟶ nerve J), IsPullback π q' q (nerveMap.{u, u} a ≫ e) →
          ∀ L' : nerve (strictPullback p a).FullSubcategory ⟶ E',
            L' ≫ π = nerveMap.{u, u} ((strictPullback p a).ι ⋙ Comma.fst p a) ≫ L →
            L' ≫ q' = nerveMap.{u, u} ((strictPullback p a).ι ⋙ Comma.snd p a) →
            IsLocalizationAt (nerveEdges (strictClass a W)) L' := by
  obtain ⟨c⟩ := CocartesianLifts.nonempty p hp
  obtain ⟨G, L, hL⟩ := exists_functorialLocalization (pushedClass W c) (pushedClass_map c hW)
  have hq : ∀ i, Quasicategory (G.obj i) := fun i => (hL i).1
  have : InnerFibration (Export.relativeNerve.proj G) := innerFibration_proj G hq
  refine ⟨relativeNerve G,
    nerveMap.{u, u} (CocartesianLifts.include_ p) ≫ commaToRelative ≫ nerveMapNat L,
    Export.relativeNerve.proj G ≫ e, quasicategory_of_innerFibration (Export.relativeNerve.proj G),
    isCoCartesianFibration_proj_comp hq e, rfl, isLocalizationAt_include_localization c hW L hL,
    fun φ hφ => isCoCartesianEdge_comp_iso e
      (isCoCartesianEdge_include c L hq hW (fun i => (hL i).2.2.2.1) φ),
    fun i => ⟨(nerveMap.{u, u} (fibreInclusion p i) ≫ L.app i) ≫ (fibreValueIso G e i).hom,
      ?_, ?_⟩, ?_⟩
  · have hfun : fibreInclusion p i ⋙ overInclusion p i =
        (Functor.Fiber.fiberInclusion : p.Fiber i ⥤ D) ⋙ CocartesianLifts.include_ p := by
      refine CategoryTheory.Functor.ext (fun d => commaObj_ext rfl d.2.symm ?_) fun a b f => ?_
      · change p.map (𝟙 d.1) ≫ 𝟙 (p.obj d.1) = eqToHom d.2 ≫ eqToHom d.2.symm
        rw [p.map_id, Category.comp_id, eqToHom_trans, eqToHom_refl]
      · refine CommaMorphism.ext ?_ ?_
        · rw [Comma.comp_left, Comma.comp_left, Comma.eqToHom_left, Comma.eqToHom_left]
          change f.1 = 𝟙 _ ≫ f.1 ≫ 𝟙 _
          simp
        · have := f.2
          rw [Comma.comp_right, Comma.comp_right, Comma.eqToHom_right, Comma.eqToHom_right]
          change 𝟙 i = eqToHom a.2.symm ≫ p.map f.1 ≫ eqToHom b.2
          rw [IsHomLift.fac' p (𝟙 i) f.1]
          simp
    rw [Category.assoc,
      show (fibreValueIso G e i).hom ≫ (fibre (Export.relativeNerve.proj G ≫ e)
        (e.app _ (objVertex i))).ι = valueIncl G i from rfl]
    refine (Category.assoc _ _ _).trans
      ((congrArg (nerveMap.{u, u} (fibreInclusion p i) ≫ ·) ((valueIncl_nerveMapNat L i).symm.trans
        (congrArg (· ≫ nerveMapNat L) (valueIncl_overNerves i)))).trans ?_)
    change nerveMap.{u, u} (fibreInclusion p i ⋙ overInclusion p i) ≫ commaToRelative ≫ _ = _
    rw [hfun]
    rfl
  · have := hq i
    exact isLocalizationAt_comp_of_isEquivalence
      (isLocalizationAt_fibreInclusion c hW i (hL i).2.2.2.1 (hL i).2.2.2.2)
      (isEquivalence_of_isIso _)
  · intro J _ a E' π q' sq L' hπ hq'
    have sq₀ : IsPullback π q' (Export.relativeNerve.proj G) (nerveMap.{u, u} a) :=
      sq.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso e).symm (by simp) (by simp)
        (by simp) (by simp)
    have hfun : (strictPullback p a).ι ⋙ commaMap p a =
        ((strictPullback p a).ι ⋙ Comma.fst p a) ⋙ CocartesianLifts.include_ p := by
      have ho : ∀ d : (strictPullback p a).FullSubcategory, ∀ (h : p.obj d.obj.left = a.obj d.obj.right),
          d.obj.hom = eqToHom h → d.obj.hom ≫ eqToHom h.symm = 𝟙 _ := fun d h hd =>
        (congrArg (· ≫ eqToHom h.symm) hd).trans (by simp)
      refine CategoryTheory.Functor.ext (fun d => commaObj_ext rfl d.2.choose.symm ?_)
        fun d d' θ => CommaMorphism.ext ?_ ?_
      · change p.map (𝟙 d.obj.left) ≫ 𝟙 (p.obj d.obj.left) =
          d.obj.hom ≫ eqToHom d.2.choose.symm
        rw [p.map_id, Category.comp_id]
        exact (ho d _ d.2.choose_spec).symm
      · rw [Comma.comp_left, Comma.comp_left, Comma.eqToHom_left, Comma.eqToHom_left]
        change θ.hom.left = 𝟙 _ ≫ θ.hom.left ≫ 𝟙 _
        simp
      · rw [Comma.comp_right, Comma.comp_right, Comma.eqToHom_right, Comma.eqToHom_right]
        have h : p.map θ.hom.left ≫ eqToHom d'.2.choose = eqToHom d.2.choose ≫ a.map θ.hom.right :=
          (congrArg (p.map θ.hom.left ≫ ·) d'.2.choose_spec.symm).trans
            (θ.hom.w.trans (congrArg (· ≫ a.map θ.hom.right) d.2.choose_spec))
        change a.map θ.hom.right = eqToHom d.2.choose.symm ≫ p.map θ.hom.left ≫ eqToHom d'.2.choose
        rw [h]
        simp
    let K := sq₀.lift (nerveMap.{u, u} (commaMap p a) ≫ commaToRelative ≫ nerveMapNat L)
      (nerveMap.{u, u} (Comma.snd p a))
      (by
        rw [Category.assoc, Category.assoc, nerveMapNat_proj, Family.toHom_proj]
        rfl)
    have hK := isLocalizationAt_pushedAlong (c := c) a hW L hL π q' sq₀ K (sq₀.lift_fst _ _ _)
      (sq₀.lift_snd _ _ _)
    have hin : InnerFibration (Export.relativeNerve.proj G) := innerFibration_proj G hq
    have : InnerFibration q' := ⟨MorphismProperty.of_isPullback sq₀ hin.mem⟩
    have : Quasicategory E' := quasicategory_of_innerFibration q'
    have hL' : L' = nerveMap.{u, u} (strictPullback p a).ι ≫ K := by
      refine sq₀.hom_ext ?_ ?_
      · rw [Category.assoc, sq₀.lift_fst, hπ]
        exact (congrArg (fun F => nerveMap.{u, u} F ≫ commaToRelative ≫ nerveMapNat L) hfun).symm
      · rw [Category.assoc, sq₀.lift_snd, hq']
        rfl
    rw [hL']
    exact isLocalizationAt_strictPullback a c hW hK

/-- **The localization of an opfibration with its fibres.** -/
theorem exists_localization_over_fibres (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ)
    (hW : IsStableVertical p W) {S : SSet.{u}} (e : nerve I ⟶ S) [IsIso e] :
    ∃ (E : SSet.{u}) (L : nerve D ⟶ E) (q : E ⟶ S), Quasicategory E ∧
      IsCoCartesianFibration q ∧ L ≫ q = nerveMap.{u, u} p ≫ e ∧
        IsLocalizationAt (nerveEdges W) L ∧
        (∀ {a b : D} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ →
          IsCoCartesianEdge q (L.app (op ⦋1⦌) (ComposableArrows.mk₁ φ))) ∧
        ∀ i : I, ∃ l : nerve (p.Fiber i) ⟶ (fibre q (e.app _ (objVertex i)) : SSet.{u}),
          l ≫ (fibre q (e.app _ (objVertex i))).ι =
              nerveMap.{u, u} (Functor.Fiber.fiberInclusion : p.Fiber i ⥤ D) ≫ L ∧
            IsLocalizationAt (nerveEdges (W.inverseImage Functor.Fiber.fiberInclusion)) l := by
  obtain ⟨E, L, q, hE, hq, hLq, hL, hcc, hfib, -⟩ :=
    exists_localization_over_fibres_baseChange hp hW e
  exact ⟨E, L, q, hE, hq, hLq, hL, hcc, hfib⟩

end InfinityCat.RelativeLocalization
