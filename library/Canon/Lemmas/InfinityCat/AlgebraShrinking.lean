import Canon.InfinityCat.LeftModules
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.OrderedActionModules
import Canon.Lemmas.InfinityCat.PostTransform

/-!
# Restriction of scalars along a decreasing endomorphism

Let the ordered monoid `G` act on the partial order `X`, and let `c` be a monotone endomorphism
of monoids with `c g ≤ g` for all `g`.  For an algebra `a` the inequality `c a ≤ a` is an edge of
algebras, and carrying the module of `x` over `a` to the module of `x` over `c a` is restriction
of scalars along it.

## Main results

* `InfinityCat.OrderedAction.exists_isRestrictionOfScalars`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace OrderedAction

open MonoidBar

variable {G X : Type u} [Monoid G] [PartialOrder G] [MulLeftMono G] [MulRightMono G]
  [PartialOrder X] [MulAction G X] [IsOrderedSMul G X]
  (c : G →* G) (hc : Monotone c) (hle : ∀ g, c g ≤ g)

omit [MulLeftMono G] [MulRightMono G] [PartialOrder G] in
theorem map_segProd {k : ℕ} (t : Fin k → G) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ k) :
    segProd (fun l => c (t l)) i j = c (segProd t i j) := by
  induction j, hij using Nat.le_induction with
  | base => rw [segProd_self, segProd_self, map_one]
  | succ j hij ih =>
    rw [← segProd_mul _ hij (Nat.le_succ j), ← segProd_mul t hij (Nat.le_succ j),
      segProd_succ _ j (by omega), segProd_succ t j (by omega), map_mul, ih (by omega)]

/-- The endomorphism on families. -/
def shrinkBar : OrderedElements (orderedBarFunctor G) ⥤ OrderedElements (orderedBarFunctor G) where
  obj x := ⟨x.base, fun l => c (x.val l)⟩
  map {x _} f := ⟨f.1, fun l => (le_of_eq (map_segProd c x.val _ _
    (Fin.le_def.1 ((f.1.unop 0).toOrderHom.monotone (Fin.castSucc_lt_succ).le))
    (Fin.is_le _))).trans (hc (f.2 l))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The endomorphism on families with a marked element. -/
def shrinkAct : OrderedElements (actFunctor G X) ⥤ OrderedElements (actFunctor G X) where
  obj x := ⟨x.base, (fun l => c (x.val.1 l), x.val.2)⟩
  map {x _} f := ⟨f.1, fun l => (le_of_eq (map_segProd c x.val.1 _ _
      (Fin.le_def.1 ((f.1.unop 0).toOrderHom.monotone (Fin.castSucc_lt_succ).le))
      (Fin.is_le _))).trans (hc (f.2.1 l)),
    (le_of_eq (congrArg (· • x.val.2) (map_segProd c x.val.1 _ _ (Fin.is_le _) le_rfl))).trans
      ((IsOrderedSMul.smul_le_smul_right _ _ (hle _) _).trans f.2.2)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inequalities `c g ≤ g` on families. -/
def shrinkBarTransformation : shrinkBar c hc ⟶ 𝟭 (OrderedElements (orderedBarFunctor G)) where
  app x := ⟨𝟙 x.base,
    (le_of_eq (congrArg (fun φ : (orderedBarFunctor G).obj x.base ⟶ _ =>
        φ ((shrinkBar c hc).obj x).val) ((orderedBarFunctor G).map_id x.base))).trans
      fun l => hle (x.val l)⟩
  naturality _ _ f := Subtype.ext ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)

/-- The inequalities `c g ≤ g` on families with a marked element. -/
def shrinkActTransformation :
    shrinkAct c hc hle ⟶ 𝟭 (OrderedElements (actFunctor G X)) where
  app x := ⟨𝟙 x.base,
    (le_of_eq (congrArg (fun φ : (actFunctor G X).obj x.base ⟶ _ =>
        φ ((shrinkAct c hc hle).obj x).val) ((actFunctor G X).map_id x.base))).trans
      ⟨fun l => hle (x.val.1 l), le_rfl⟩⟩
  naturality _ _ f := Subtype.ext ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)

/-- The transformation lies over the one on families. -/
theorem shrinkAct_comp_proj :
    nerveHomotopy (shrinkActTransformation (X := X) c hc hle) ≫ proj G X =
      proj G X ▷ Δ[1] ≫ nerveHomotopy (shrinkBarTransformation c hc hle) := by
  have h : transformationFunctor (shrinkActTransformation (X := X) c hc hle) ⋙ forgetElement G X =
      Functor.prod (𝟭 (Fin 2)) (forgetElement G X) ⋙
        transformationFunctor (shrinkBarTransformation c hc hle) := by
    have hobj : ∀ z : Fin 2 × OrderedElements (actFunctor G X),
        (transformationFunctor (shrinkActTransformation c hc hle) ⋙ forgetElement G X).obj z =
          (Functor.prod (𝟭 (Fin 2)) (forgetElement G X) ⋙
            transformationFunctor (shrinkBarTransformation c hc hle)).obj z := by
      rintro ⟨i, x⟩
      fin_cases i <;> rfl
    refine CategoryTheory.Functor.ext hobj ?_
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨g, f⟩
    refine (OrderedElements.π _).map_injective ?_
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    fin_cases i <;> fin_cases j
    · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact absurd (leOfHom g) (not_le.2 Fin.zero_lt_one)
    · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  ext Δ σ
  exact congrArg
    ((SimplexCategory.toCat.map (stdSimplex.objEquiv σ.2)).toFunctor.prod' σ.1 ⋙ ·) h

/-- The transformation on families lies over the identity of the base. -/
theorem shrinkBar_comp_π :
    nerveHomotopy (shrinkBarTransformation c hc hle) ≫ orderedBarProj G =
      fst _ _ ≫ orderedBarProj G := by
  have h : transformationFunctor (shrinkBarTransformation c hc hle) ⋙
        OrderedElements.π (orderedBarFunctor G) =
      CategoryTheory.Prod.snd (Fin 2) _ ⋙ OrderedElements.π (orderedBarFunctor G) := by
    refine CategoryTheory.Functor.hext ?_ ?_
    · rintro ⟨i, x⟩
      fin_cases i <;> rfl
    · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨g, f⟩
      fin_cases i <;> fin_cases j
      · exact heq_of_eq (Category.comp_id f.1)
      · exact heq_of_eq (Category.comp_id f.1)
      · exact absurd (leOfHom g) (not_le.2 Fin.zero_lt_one)
      · exact heq_of_eq (Category.comp_id f.1)
  ext Δ σ
  exact congrArg
    ((SimplexCategory.toCat.map (stdSimplex.objEquiv σ.2)).toFunctor.prod' σ.1 ⋙ ·) h

/-- The endomorphism carries algebras to algebras. -/
theorem algebraSection_comp_shrink (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) (h₁' : 1 ≤ c a)
    (h₂' : c a * c a ≤ c a) :
    algebraSection a h₁ h₂ ≫ nerveMap (shrinkBar c hc) = algebraSection (c a) h₁' h₂' :=
  rfl

/-- The endomorphism carries modules to modules. -/
theorem moduleSection_comp_shrink (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) (h₁' : 1 ≤ c a)
    (h₂' : c a * c a ≤ c a) (x : X) (hx : a • x ≤ x) (hx' : c a • x ≤ x) :
    moduleSection a h₁ h₂ x hx ≫ nerveMap (shrinkAct c hc hle) =
      moduleSection (c a) h₁' h₂' x hx' :=
  rfl

variable (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) (h₁' : 1 ≤ c a) (h₂' : c a * c a ≤ c a)

/-- A module over the algebra of `a` is the module of an `x`. -/
theorem exists_eq_moduleVertex_of_over
    (μ : (leftModulesOver (orderedBarProj G) (proj G X) (algebraVertex a h₁ h₂)) _⦋0⦌) :
    ∃ (x : X) (hx : a • x ≤ x), μ.1 = moduleVertex a h₁ h₂ x hx := by
  obtain ⟨μ, hμ⟩ := μ
  obtain ⟨a', h₁a, h₂a, x, hx, rfl⟩ := exists_eq_moduleVertex μ
  have ha : a' = a := scalar_injective G (by
    rw [← algebraForget_algebraVertex a' h₁a h₂a, ← algebraForget_algebraVertex a h₁ h₂]
    exact congrArg ((algebraForget (orderedBarProj G)).app (op ⦋0⦌))
      ((leftModulesToAlgebras_moduleVertex a' h₁a h₂a x hx).symm.trans
        ((vertex_mem_fibre_iff _ _ _).1 hμ)))
  subst ha
  exact ⟨x, hx, rfl⟩

/-- The maps from the modules over `a`. -/
noncomputable abbrev modulesIncl :
    leftModulesOver (orderedBarProj G) (proj G X) (algebraVertex a h₁ h₂) ⟶
      (ihom (NDelta.{u} 1)).obj (nerve (OrderedElements (actFunctor G X))) :=
  (fibre (leftModulesToAlgebras (orderedBarProj G) (proj G X)) (algebraVertex a h₁ h₂)).ι ≫
    (leftModules (orderedBarProj G) (proj G X)).ι

/-- The inequality `c a ≤ a`, as a path of sections. -/
noncomputable def shrinkPath :
    Δ[1] ⟶ (ihom (NDelta.{u} 1)).obj (nerve (OrderedElements (orderedBarFunctor G))) :=
  lift (SSet.const (algebraVertex a h₁ h₂).1) (𝟙 _) ≫
    postTransform (nerveHomotopy (shrinkBarTransformation c hc hle))

/-- The transformation from the modules over `c a` to the modules over `a`. -/
noncomputable def shrinkHomotopy :
    leftModulesOver (orderedBarProj G) (proj G X) (algebraVertex a h₁ h₂) ⊗ Δ[1] ⟶
      (ihom (NDelta.{u} 1)).obj (nerve (OrderedElements (actFunctor G X))) :=
  modulesIncl a h₁ h₂ ▷ Δ[1] ≫
    postTransform (nerveHomotopy (shrinkActTransformation (X := X) c hc hle))

/-- The transformation lies over the path. -/
theorem shrinkHomotopy_comp :
    shrinkHomotopy (X := X) c hc hle a h₁ h₂ ≫ (ihom (NDelta.{u} 1)).map (proj G X) =
      snd _ _ ≫ shrinkPath c hc hle a h₁ h₂ := by
  have hincl : modulesIncl a h₁ h₂ ≫ (ihom (NDelta.{u} 1)).map (proj G X) =
      SSet.const (algebraVertex a h₁ h₂).1 :=
    congrArg (· ≫ (DeltaAlg (𝟙 (NDelta.{u} 1)) (orderedBarProj G)).ι)
      (fibre_ι_comp (leftModulesToAlgebras (orderedBarProj G) (proj G X)) (algebraVertex a h₁ h₂))
  rw [shrinkHomotopy, Category.assoc, postTransform_comp, shrinkAct_comp_proj,
    postTransform_whiskerRight, ← Category.assoc, ← comp_whiskerRight, hincl]
  ext n x
  rfl

/-- The path lies over the identity of the base. -/
theorem shrinkPath_comp :
    shrinkPath c hc hle a h₁ h₂ ≫ (ihom (NDelta.{u} 1)).map (orderedBarProj G) =
      SSet.const (homVertexEquiv (NDelta.{u} 1) (NDelta.{u} 1) (𝟙 _)) := by
  rw [shrinkPath, Category.assoc, postTransform_comp, shrinkBar_comp_π, postTransform_fst,
    lift_fst_assoc]
  ext n x
  exact ((NatTrans.naturality_apply ((ihom (NDelta.{u} 1)).map (orderedBarProj G))
    (SimplexCategory.const n.unop ⦋0⦌ 0).op _)).trans
      (congrArg _ ((vertex_mem_fibre_iff _ _ _).1 (algebraVertex a h₁ h₂).2.1))

/-- The path starts at `c a`. -/
theorem shrinkPath_zero :
    (shrinkPath c hc hle a h₁ h₂).app _ (stdSimplex.obj₀Equiv.symm 0) =
      (algebraVertex (c a) h₁' h₂').1 := by
  refine (congrFun (congrArg (fun φ : (ihom (NDelta.{u} 1)).obj _ ⟶ _ => ⇑(φ.app (op ⦋0⦌)))
    ((ι₀_postTransform _).trans (congrArg _ (ι₀_nerveHomotopy _))))
      (algebraVertex a h₁ h₂).1).trans ?_
  refine (homVertexEquiv _ _).symm.injective ?_
  rw [homVertexEquiv_symm_map (nerveMap (shrinkBar c hc))]
  rfl

/-- The path ends at `a`. -/
theorem shrinkPath_one :
    (shrinkPath c hc hle a h₁ h₂).app _ (stdSimplex.obj₀Equiv.symm 1) =
      (algebraVertex a h₁ h₂).1 := by
  refine (congrFun (congrArg (fun φ : (ihom (NDelta.{u} 1)).obj _ ⟶ _ => ⇑(φ.app (op ⦋0⦌)))
    ((ι₁_postTransform _).trans (congrArg _ (ι₁_nerveHomotopy _))))
      (algebraVertex a h₁ h₂).1).trans ?_
  refine (homVertexEquiv _ _).symm.injective ?_
  rw [homVertexEquiv_symm_map (nerveMap (𝟭 _))]
  rfl

include h₁' h₂' in
/-- The path consists of algebras. -/
theorem range_shrinkPath_le :
    Subcomplex.range (shrinkPath c hc hle a h₁ h₂) ≤
      DeltaAlg (𝟙 (NDelta.{u} 1)) (orderedBarProj G) := by
  refine le_inf (range_le_fibre _ _ _ (shrinkPath_comp c hc hle a h₁ h₂))
    (range_le_fullSubcomplex _ fun y => ?_)
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  fin_cases i
  · exact (shrinkPath_zero c hc hle a h₁ h₂ h₁' h₂').symm ▸
      (vertex_mem_fullSubcomplex_iff _).1 (algebraVertex (c a) h₁' h₂').2.2
  · exact (shrinkPath_one c hc hle a h₁ h₂).symm ▸
      (vertex_mem_fullSubcomplex_iff _).1 (algebraVertex a h₁ h₂).2.2

/-- The ends of the transformation. -/
theorem shrinkHomotopy_ends
    (μ : (leftModulesOver (orderedBarProj G) (proj G X) (algebraVertex a h₁ h₂)) _⦋0⦌) :
    ∃ (x : X) (hx : a • x ≤ x) (hx' : c a • x ≤ x),
      (shrinkHomotopy c hc hle a h₁ h₂).app _ (ι₀.app _ μ) =
          (moduleVertex (c a) h₁' h₂' x hx').1 ∧
        (shrinkHomotopy c hc hle a h₁ h₂).app _ (ι₁.app _ μ) =
          (moduleVertex a h₁ h₂ x hx).1 := by
  obtain ⟨x, hx, hμ⟩ := exists_eq_moduleVertex_of_over a h₁ h₂ μ
  refine ⟨x, hx, (IsOrderedSMul.smul_le_smul_right _ _ (hle a) x).trans hx, ?_, ?_⟩
  · refine (congrFun (congrArg (fun φ : leftModulesOver (orderedBarProj G) (proj G X) _ ⟶ _ =>
      ⇑(φ.app (op ⦋0⦌))) (congrArg (modulesIncl a h₁ h₂ ≫ ·)
        ((ι₀_postTransform _).trans (congrArg _ (ι₀_nerveHomotopy _))))) μ).trans ?_
    change ((ihom (NDelta.{u} 1)).map (nerveMap (shrinkAct c hc hle))).app _ μ.1.1 = _
    rw [hμ]
    refine (homVertexEquiv _ _).symm.injective ?_
    rw [homVertexEquiv_symm_map (nerveMap (shrinkAct c hc hle))]
    rfl
  · refine (congrFun (congrArg (fun φ : leftModulesOver (orderedBarProj G) (proj G X) _ ⟶ _ =>
      ⇑(φ.app (op ⦋0⦌))) (congrArg (modulesIncl a h₁ h₂ ≫ ·)
        ((ι₁_postTransform _).trans (congrArg _ (ι₁_nerveHomotopy _))))) μ).trans ?_
    change ((ihom (NDelta.{u} 1)).map (nerveMap (𝟭 _))).app _ μ.1.1 = _
    rw [hμ]
    refine (homVertexEquiv _ _).symm.injective ?_
    rw [homVertexEquiv_symm_map (nerveMap (𝟭 _))]
    rfl

include h₁' h₂' in
/-- The transformation consists of modules. -/
theorem range_shrinkHomotopy_le :
    Subcomplex.range (shrinkHomotopy (X := X) c hc hle a h₁ h₂) ≤
      leftModules (orderedBarProj G) (proj G X) := by
  refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun y => ?_)
  · rw [Functor.map_comp, ← Category.assoc, shrinkHomotopy_comp, Category.assoc, shrinkPath_comp,
      comp_const]
  obtain ⟨x, hx, hx', e₀, e₁⟩ := shrinkHomotopy_ends c hc hle a h₁ h₂ h₁' h₂' y.1
  rcases vertex_eq_ι₀_or_ι₁ y with e | e
  · rw [e, e₀]
    exact (vertex_mem_fullSubcomplex_iff _).1 (moduleVertex (c a) h₁' h₂' x hx').2.2
  · rw [e, e₁]
    exact (vertex_mem_fullSubcomplex_iff _).1 (moduleVertex a h₁ h₂ x hx).2.2

/-- Maps into a fibre of ordered elements are determined by vertices. -/
theorem fibre_hom_ext {B : Type u} [Category.{0} B] {F : B ⥤ PartOrd.{u}} {b : B} {K : SSet.{u}}
    {φ ψ : K ⟶ (fibre (nerveMap (OrderedElements.π F)) (nerveEquiv.symm b) : SSet.{u})}
    (h : ∀ k : K _⦋0⦌, φ.app _ k = ψ.app _ k) : φ = ψ :=
  (cancel_mono (OrderedElements.fibreIso F b).inv).1 (nerve_hom_ext_of_isThin fun k =>
    congrArg ((OrderedElements.fibreIso F b).inv.app (op ⦋0⦌)) (h k))

include hc hle in
/-- Restriction of scalars from `a` to `c a`. -/
theorem exists_isRestrictionOfScalars :
    ∃ (f : Edge (algebraVertex (c a) h₁' h₂') (algebraVertex a h₁ h₂))
      (R : leftModulesOver (orderedBarProj G) (proj G X) (algebraVertex a h₁ h₂) ⟶
        leftModulesOver (orderedBarProj G) (proj G X) (algebraVertex (c a) h₁' h₂')),
      IsRestrictionOfScalars f R := by
  let b := algebraVertex a h₁ h₂
  let g := shrinkPath c hc hle a h₁ h₂
  let k : Δ[1] ⟶ algebraObjects (orderedBarProj G) :=
    Subcomplex.lift g (range_shrinkPath_le c hc hle a h₁ h₂ h₁' h₂')
  let f : Edge (algebraVertex (c a) h₁' h₂') b := Edge.mk (yonedaEquiv k)
    (Subtype.ext (by
      refine Eq.trans ?_ (shrinkPath_zero c hc hle a h₁ h₂ h₁' h₂')
      refine (NatTrans.naturality_apply g _ _).symm.trans (congrArg _ ?_)
      ext i
      fin_cases i
      rfl))
    (Subtype.ext (by
      refine Eq.trans ?_ (shrinkPath_one c hc hle a h₁ h₂)
      refine (NatTrans.naturality_apply g _ _).symm.trans (congrArg _ ?_)
      ext i
      fin_cases i
      rfl))
  have hk : yonedaEquiv.symm f.edge = k := Equiv.symm_apply_apply _ _
  let h := Subcomplex.lift (shrinkHomotopy (X := X) c hc hle a h₁ h₂)
    (range_shrinkHomotopy_le c hc hle a h₁ h₂ h₁' h₂')
  have hθ : h ≫ leftModulesToAlgebras (orderedBarProj G) (proj G X) =
      snd _ _ ≫ yonedaEquiv.symm f.edge := by
    rw [hk, ← cancel_mono (DeltaAlg (𝟙 (NDelta.{u} 1)) (orderedBarProj G)).ι]
    exact shrinkHomotopy_comp c hc hle a h₁ h₂
  let R := Subcomplex.lift (ι₀ ≫ h) (range_le_fibre
    (leftModulesToAlgebras (orderedBarProj G) (proj G X)) (algebraVertex (c a) h₁' h₂') (ι₀ ≫ h)
    (by
      rw [Category.assoc, hθ, hk]
      ext n x
      exact Subtype.ext ((congrArg (g.app n) rfl).trans ((NatTrans.naturality_apply g
        (SimplexCategory.const n.unop ⦋0⦌ 0).op _).trans
          (congrArg _ (shrinkPath_zero c hc hle a h₁ h₂ h₁' h₂'))))))
  have hι₁ : ι₁ ≫ h = (fibre (leftModulesToAlgebras (orderedBarProj G) (proj G X)) b).ι := by
    rw [← cancel_mono (leftModules (orderedBarProj G) (proj G X)).ι]
    refine (congrArg (modulesIncl a h₁ h₂ ≫ ·) ((ι₁_postTransform _).trans
      (congrArg _ (ι₁_nerveHomotopy _)))).trans ?_
    rw [show nerveMap (𝟭 (OrderedElements (actFunctor G X))) = 𝟙 _ from rfl,
      CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have hval : h ≫ leftModulesUnderlyingMap (orderedBarProj G) (proj G X) =
      fst _ _ ≫ leftModulesForget (orderedBarProj G) (proj G X) b := by
    refine fibre_hom_ext (F := actFunctor G X) (b := level.{u} 0) fun y => ?_
    obtain ⟨x, hx, hx', e₀, e₁⟩ := shrinkHomotopy_ends c hc hle a h₁ h₂ h₁' h₂' y.1
    have e : h.app _ (ι₁.app _ y.1) = y.1.1 :=
      congrFun (congrArg (fun φ : leftModulesOver (orderedBarProj G) (proj G X) b ⟶ _ =>
        ⇑(φ.app (op ⦋0⦌))) hι₁) y.1
    have k₀ : h.app _ (ι₀.app _ y.1) = moduleVertex (c a) h₁' h₂' x hx' := Subtype.ext e₀
    have k₁ : y.1.1 = moduleVertex a h₁ h₂ x hx := e.symm.trans (Subtype.ext e₁)
    have goal₀ : (leftModulesUnderlyingMap (orderedBarProj G) (proj G X)).app _
        (h.app _ (ι₀.app _ y.1)) =
          (leftModulesUnderlyingMap (orderedBarProj G) (proj G X)).app _ y.1.1 := by
      rw [k₀, k₁, leftModulesUnderlyingMap_moduleVertex, leftModulesUnderlyingMap_moduleVertex]
    rcases vertex_eq_ι₀_or_ι₁ y with he | he
    · exact (congrArg (fun z => (h ≫ leftModulesUnderlyingMap _ _).app (op ⦋0⦌) z) he).trans goal₀
    · exact (congrArg (fun z => (h ≫ leftModulesUnderlyingMap _ _).app (op ⦋0⦌) z) he).trans
        (congrArg ((leftModulesUnderlyingMap _ _).app (op ⦋0⦌)) e)
  refine ⟨f, R, h, hθ, (Subcomplex.lift_ι _ _).symm, hι₁, ?_⟩
  rw [hval]
  exact fun μ => isInvertibleEdge_of_edge_eq
    (f := Edge.id ((leftModulesForget (orderedBarProj G) (proj G X) b).app _ μ))
    ((Edge.id_edge _).trans (component_fst_comp (K := leftModulesOver _ _ b)
      (leftModulesForget (orderedBarProj G) (proj G X) b) μ).symm) (isInvertibleEdge_id _)

end OrderedAction

end InfinityCat
