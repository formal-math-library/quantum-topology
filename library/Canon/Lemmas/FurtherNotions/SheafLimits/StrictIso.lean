import Canon.Lemmas.InfinityCat.CoherentEquivalence
import Canon.Lemmas.InfinityCat.MarkedFamiliesLocal
import Canon.Lemmas.FurtherNotions.SheafLimits.LinearFamilies
import Canon.Lemmas.FurtherNotions.SheafLimits.Prestacks
import Canon.Lemmas.FurtherNotions.SheafLimits.SheafPullbacks
import Canon.Lemmas.FurtherNotions.SheafLimits.StrictMaps

/-!
# Linear functors to sheaves are maps to a left fibration

Let `C` be a DG category and let the complexes that act be given as sheaves on the point.  A linear
functor from `C` to the sheaves on a prestack `Z` that preserves small colimits is one to the modules
over the algebra of each dg point of `Z`, compatible with base change.  So these functors are the
maps from the dg points of `Z` to the left fibration of linear functors from `C` to modules over dg
algebras, and pullback of sheaves is composition with the maps of dg points.

## Main definitions and results

* `FurtherNotions.SheafLimits.linearFibration s C`: the left fibration.
* `FurtherNotions.SheafLimits.exists_strictIso_hom`: the isomorphism, on all simplices.
* `FurtherNotions.SheafLimits.exists_strictIso`: it is compatible with pullback.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat DerivedGeometry DerivedGeometry.Prestack
open SimplicialCategory (sHom homEquiv')

noncomputable section

namespace FurtherNotions.SheafLimits

variable {k : Type u} [CommRing k] [Algebra ℚ k] {M L : SSet.{u + 1}} {Z : Prestack k}
  {b : M ⟶ NMarked.{u + 1} Unit} {w : M ⟶ (QCohTensor (point k) : SSet.{u + 1})}

attribute [local instance] quasicategory_dgAlgebra

/-- The family of arrows of tuples of modules that a map to the linear families gives. -/
abbrev familyOf (V : L ⟶ (linearFamilies b w : SSet.{u + 1})) :
    (M ⊗ Δ[1]) ⊗ L ⟶ moduleFamily k :=
  relativeFamiliesMap (V ≫ (linearFamilies b w).ι)

variable (M L Z) in
/-- The order of the factors. -/
def reorder : (dgPoints Z : SSet.{u + 1}) ⊗ (Δ[1] ⊗ (M ⊗ L)) ⟶
    (M ⊗ Δ[1]) ⊗ ((dgPoints Z : SSet.{u + 1}) ⊗ L) :=
  lift (lift (snd _ _ ≫ snd _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _))
    (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _))

/-- The edges of the map that a vertex of maps is, through the family. -/
theorem homVertexEquiv_symm_app_edge {A K X : SSet.{u}} (h : K ⟶ (ihom A).obj X) (x : K _⦋0⦌)
    (e : A _⦋1⦌) : ((homVertexEquiv A X).symm (h.app _ x)).app _ e =
      (MonoidalClosed.uncurry h).app _ ((e, K.σ 0 x) : (A ⊗ K : SSet.{u}) _⦋1⦌) := by
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, NatTrans.comp_app_apply, lift_id_const_app_one]

/-- Maps of dg points to the linear functors out of `M` give functors from `M` to the sheaves. -/
theorem exists_toSheaves (hb : w ≫ qcohProj (point k) = b ≫ NMarked.collapse)
    (V : (dgPoints Z : SSet.{u + 1}) ⊗ L ⟶ (linearFamilies b w : SSet.{u + 1}))
    (hV : V ≫ linearFamiliesProj b w = fst _ _ ≫ dgPointsMap (toPoint Z)) :
    ∃ U : M ⊗ L ⟶ sheafModule Z, modulesOf U = reorder M L Z ≫ familyOf V ∧
      U ≫ functorModule.toBase _ _ = fst _ _ ≫ b ∧
      U ≫ functorModule.toAlgebra _ _ = fst _ _ ≫ w := by
  have hV' : ∀ {m : SimplexCategoryᵒᵖ} (z : (dgPoints Z : SSet.{u + 1}).obj m) (x : L.obj m),
      (linearFamiliesProj b w).app m (V.app m (z, x)) = (dgPointsMap (toPoint Z)).app m z :=
    fun {m} z x => ConcreteCategory.congr_hom (congr_app hV m)
      ((z, x) : ((dgPoints Z : SSet.{u + 1}) ⊗ L).obj m)
  refine exists_hom_sheafModule _ _ _ ?_ ?_ ?_ ?_ ?_
  · refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨z, t, c, x⟩
    have h := ConcreteCategory.congr_hom (congr_app
      (relativeFamiliesMap_comp (V ≫ (linearFamilies b w).ι)) m)
      (((c, t), (z, x)) : ((M ⊗ Δ[1]) ⊗ ((dgPoints Z : SSet.{u + 1}) ⊗ L)).obj m)
    refine h.trans ?_
    refine Prod.ext ?_ ?_
    · refine (congrArg ((dgPoints.algebra (point k)).app m) (hV' z x)).trans ?_
      exact ConcreteCategory.congr_hom (congr_app (dgPointsMap_algebra (toPoint Z)) m) z
    · rfl
  · rw [Category.assoc, hb, Category.assoc]
  · rintro e ⟨t, c, x⟩
    exact isCoCartesianEdge_relativeFamiliesMap (V ≫ (linearFamilies b w).ι) (c, t)
      ((e, L.σ 0 x) : ((dgPoints Z : SSet.{u + 1}) ⊗ L) _⦋1⦌)
  · rintro y ⟨c, x⟩
    have h := ((vertex_mem_fullSubcomplex_iff _).1 (V.app _ ((y, x) :
      ((dgPoints Z : SSet.{u + 1}) ⊗ L) _⦋0⦌)).2).isCoCartesianEdge_arrow c
    refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mpr h
    exact (homVertexEquiv_symm_app_edge ((V ≫ (linearFamilies b w).ι) ≫
      (relativeFamilies _ _ _ _).ι ≫ fst _ _) ((y, x) : ((dgPoints Z : SSet.{u + 1}) ⊗ L) _⦋0⦌)
        ((M.σ 0 c, SSet.yonedaEquiv (𝟙 Δ[1])) : (M ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌)).symm
  · refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨z, c, x⟩
    have h := ConcreteCategory.congr_hom (congr_app
      (whiskerRight_comp_relativeFamiliesMap (V ≫ (linearFamilies b w).ι)) m)
      ((⟨(ι₁ : M ⟶ M ⊗ Δ[1]).app m c, c, rfl⟩, (z, x)) :
        ((Subcomplex.range (ι₁ : M ⟶ M ⊗ Δ[1]) : SSet.{u + 1}) ⊗
          ((dgPoints Z : SSet.{u + 1}) ⊗ L)).obj m)
    refine h.trans ?_
    refine (congrArg (fun y => (familiesMap (moduleFamilyProj k)
      (dgPoints.algebra (point k) ▷ NFin.{u + 1})).app m (y, w.app m c)) (hV' z x)).trans ?_
    exact (pre_app_app (dgPointsMap (toPoint Z)) (w.app m c).1.1 (𝟙 m) z).symm

variable (M L Z) in
/-- The order of the factors, the other way. -/
def reorderBack : (M ⊗ Δ[1]) ⊗ ((dgPoints Z : SSet.{u + 1}) ⊗ L) ⟶
    (dgPoints Z : SSet.{u + 1}) ⊗ (Δ[1] ⊗ (M ⊗ L)) :=
  lift (snd _ _ ≫ fst _ _)
    (lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _)))

/-- Families of linear functors from `M` to the modules at the dg points are maps of dg points to the
linear functors out of `M`. -/
theorem exists_hom_linearFamilies
    (l : (dgPoints Z : SSet.{u + 1}) ⊗ (Δ[1] ⊗ (M ⊗ L)) ⟶ moduleFamily k)
    (hl₁ : l ≫ moduleFamilyProj k = (dgPoints Z : SSet.{u + 1}) ◁
      MonoidalClosed.uncurry ((fst _ _ ≫ b) ≫ NMarked.forgetMarkedArrow) ≫
        (dgPoints.algebra Z ▷ NFin.{u + 1}))
    (hl₂ : (dgPoints Z : SSet.{u + 1}) ◁ lift (SSet.const vertexOne) (𝟙 (M ⊗ L)) ≫ l =
      MonoidalClosed.uncurry (((fst _ _ ≫ w) ≫ pullback (toPoint Z)) ≫ (QCohTensor Z).ι ≫ fst _ _))
    (hY : ∀ (e : (dgPoints Z : SSet.{u + 1}) _⦋1⦌) (x : (Δ[1] ⊗ (M ⊗ L) : SSet.{u + 1}) _⦋0⦌),
      IsCoCartesianEdge (moduleFamilyProj k) (l.app _ (e, (Δ[1] ⊗ (M ⊗ L) : SSet.{u + 1}).σ 0 x)))
    (hE : ∀ (y : (dgPoints Z : SSet.{u + 1}) _⦋0⦌) (t : (Δ[1] : SSet.{u + 1}) _⦋0⦌) (c : M _⦋0⦌)
      (e : L _⦋1⦌), IsCoCartesianEdge (moduleFamilyProj k) (l.app _
        (((dgPoints Z : SSet.{u + 1}).σ 0 y, ((Δ[1] : SSet.{u + 1}).σ 0 t, (M.σ 0 c, e))) :
          ((dgPoints Z : SSet.{u + 1}) ⊗ (Δ[1] ⊗ (M ⊗ L))) _⦋1⦌)))
    (hL : ∀ (x : L _⦋0⦌) (y : (dgPoints Z : SSet.{u + 1}) _⦋0⦌), IsLinearFamily b
      ((dgPoints.algebra Z).app _ y)
      (lift (𝟙 _) (SSet.const ((y, x) : ((dgPoints Z : SSet.{u + 1}) ⊗ L) _⦋0⦌)) ≫
        reorderBack M L Z ≫ l)) :
    ∃ V : (dgPoints Z : SSet.{u + 1}) ⊗ L ⟶ (linearFamilies b w : SSet.{u + 1}),
      familyOf V = reorderBack M L Z ≫ l ∧
        V ≫ linearFamiliesProj b w = fst _ _ ≫ dgPointsMap (toPoint Z) := by
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨h, hh₁, hh₂⟩ : ∃ h : (dgPoints Z : SSet.{u + 1}) ⊗ L ⟶
      (relativeFamilies (moduleFamilyProj k) (linearBase k b) _ (linearEnd w) : SSet.{u + 1}),
      relativeFamiliesMap h = reorderBack M L Z ≫ l ∧
        h ≫ relativeFamiliesProj _ _ _ _ = fst _ _ ≫ dgPointsMap (toPoint Z) := by
    refine exists_hom_relativeFamilies _ _ ?_ ?_ ?_
    · refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ ?_)
      rintro ⟨⟨c, t⟩, z, x⟩
      refine (ConcreteCategory.congr_hom (congr_app hl₁ m)
        ((z, (t, (c, x))) : ((dgPoints Z : SSet.{u + 1}) ⊗ (Δ[1] ⊗ (M ⊗ L))).obj m)).trans ?_
      refine Prod.ext ?_ ?_
      · exact (ConcreteCategory.congr_hom (congr_app (dgPointsMap_algebra (toPoint Z)) m) z).symm
      · rfl
    · refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ ?_)
      rintro ⟨⟨_, c, rfl⟩, z, x⟩
      refine (ConcreteCategory.congr_hom (congr_app hl₂ m)
        ((z, (c, x)) : ((dgPoints Z : SSet.{u + 1}) ⊗ (M ⊗ L)).obj m)).trans ?_
      exact pre_app_app (dgPointsMap (toPoint Z)) (w.app m c).1.1 (𝟙 m) z
    · rintro x ⟨e, f⟩
      have hG : ∀ g : ((dgPoints Z : SSet.{u + 1}) ⊗ L) _⦋1⦌,
          (lift (SSet.const x) (𝟙 ((dgPoints Z : SSet.{u + 1}) ⊗ L)) ≫
            reorderBack M L Z ≫ l).app _ g =
          (reorderBack M L Z ≫ l).app _ ((M ⊗ Δ[1] : SSet.{u + 1}).σ 0 x, g) := fun g =>
        congrArg (fun v => (reorderBack M L Z ≫ l).app (op ⦋1⦌) (v, g)) (const_app_one x g)
      exact (congrArg (IsCoCartesianEdge _) (hG (e, f))).mp (isCoCartesianEdge_app_pair hq.1.1 _
        (fun e x' => (congrArg (IsCoCartesianEdge _) (hG _)).mpr (hY e (x.2, (x.1, x'))))
        (fun y f => (congrArg (IsCoCartesianEdge _) (hG _)).mpr (hE y x.2 x.1 f)) e f)
  refine ⟨Subcomplex.lift h (range_le_fullSubcomplex _ fun ⟨y, x⟩ => ?_), ?_, ?_⟩
  · have e₁ := ConcreteCategory.congr_hom (congr_app hh₂ (op ⦋0⦌))
      ((y, x) : ((dgPoints Z : SSet.{u + 1}) ⊗ L) _⦋0⦌)
    have e₂ := homVertexEquiv_symm_app_eq_lift_comp_uncurry (h ≫ (relativeFamilies _ _ _ _).ι ≫
      fst _ _) ((y, x) : ((dgPoints Z : SSet.{u + 1}) ⊗ L) _⦋0⦌)
    have e₃ := ConcreteCategory.congr_hom (congr_app (dgPointsMap_algebra (toPoint Z)) (op ⦋0⦌)) y
    exact (congrArg₂ (IsLinearFamily b)
      ((congrArg ((dgPoints.algebra (point k)).app (op ⦋0⦌)) e₁).trans e₃)
      (e₂.trans (congrArg (lift _ _ ≫ ·) hh₁))).mpr (hL x y)
  · exact (congrArg relativeFamiliesMap (Subcomplex.lift_ι h _)).trans hh₁
  · exact (Subcomplex.lift_ι_assoc h _ _).trans hh₂

section Over

variable {B : SSet.{u}} {X X' : Over B} {K K' : SSet.{u}}

/-- The map out of a product that a map to a mapping complex over a base is. -/
abbrev ofOverSHom (h : K ⟶ overSHom X X') : X.left ⊗ K ⟶ X'.left :=
  MonoidalClosed.uncurry (h ≫ (overSHomFibre X X').ι)

theorem ofOverSHom_comp (h : K ⟶ overSHom X X') : ofOverSHom h ≫ X'.hom = fst _ _ ≫ X.hom := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨x, y⟩
  exact ConcreteCategory.congr_hom ((h.app m y).2 m (𝟙 m)) x

theorem exists_hom_overSHom (F : X.left ⊗ K ⟶ X'.left) (hF : F ≫ X'.hom = fst _ _ ≫ X.hom) :
    ∃ h : K ⟶ overSHom X X', ofOverSHom h = F := by
  refine ⟨Subfunctor.lift (MonoidalClosed.curry F) ?_, ?_⟩
  · rintro n _ ⟨y, rfl⟩ m f
    ext x
    exact ConcreteCategory.congr_hom (congr_app hF m) ((x, K.map f y) : (X.left ⊗ K).obj m)
  · exact MonoidalClosed.uncurry_curry F

theorem overSHom_hom_ext {h h' : K ⟶ overSHom X X'} (e : ofOverSHom h = ofOverSHom h') : h = h' :=
  (cancel_mono (overSHomFibre X X').ι).1 (MonoidalClosed.uncurry_injective e)

theorem ofOverSHom_whiskerLeft (a : K' ⟶ K) (h : K ⟶ overSHom X X') :
    ofOverSHom (a ≫ h) = X.left ◁ a ≫ ofOverSHom h :=
  MonoidalClosed.uncurry_natural_left a (h ≫ (overSHomFibre X X').ι)

theorem overSHom_app (h : K ⟶ overSHom X X') {n m : SimplexCategoryᵒᵖ} (x : K.obj n) (f : n ⟶ m)
    (y : X.left.obj m) :
    (h.app n x).1.app m f y = (ofOverSHom h).app m ((y, K.map f x) : (X.left ⊗ K).obj m) := by
  have e := congrArg (fun σ : (overSHom X X').obj m => σ.1.app m (𝟙 m) y)
    (NatTrans.naturality_apply h f x)
  refine Eq.trans ?_ e.symm
  exact congrArg (fun g => (h.app n x).1.app m g y) (Category.comp_id f).symm

theorem homEquiv'_symm_left (h : K ⟶ overSHom X X') (x : K _⦋0⦌) :
    ((homEquiv' X X').symm (h.app _ x)).left = lift (𝟙 _) (SSet.const x) ≫ ofOverSHom h := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun y => ?_)
  exact overSHom_app h x _ y

end Over

/-- An edge with invertible image stays invertible when the other arguments are fixed. -/
theorem isInvertibleEdge_fixed {P I N K K' X : SSet.{u}} [Quasicategory X]
    (l : P ⊗ (I ⊗ (N ⊗ K)) ⟶ X) (h : K' ⟶ K) {l' : P ⊗ (I ⊗ (N ⊗ K')) ⟶ X}
    (hl : l' = P ◁ (I ◁ (N ◁ h)) ≫ l) (y : P _⦋0⦌) (t : I _⦋0⦌) (c : N _⦋0⦌) {e : K' _⦋1⦌}
    (he : IsInvertibleEdge (Edge.mk' (h.app _ e))) : X.IsInvertibleEdge
      (l'.app _ ((P.σ 0 y, (I.σ 0 t, (N.σ 0 c, e))) : (P ⊗ (I ⊗ (N ⊗ K')) : SSet.{u}) _⦋1⦌)) := by
  subst hl
  have h₁ := (isInvertibleEdge_iff_edge _).1 (he.map
    (lift (SSet.const y) (lift (SSet.const t) (lift (SSet.const c) (𝟙 K))) ≫ l))
  refine (congrArg X.IsInvertibleEdge ?_).mp h₁
  exact congrArg (fun z => l.app (op ⦋1⦌) z) (Prod.ext (const_app_one y (h.app _ e))
    (Prod.ext (const_app_one t (h.app _ e)) (Prod.ext (const_app_one c (h.app _ e)) rfl)))

theorem slice_comp {N N' : SSet.{u}} {K K' : SSet.{u}} {U : K ⊗ K' ⟶ N} {f : N ⟶ N'} {g : K ⟶ N'}
    (h : U ≫ f = fst _ _ ≫ g) (x : K' _⦋0⦌) : (lift (𝟙 K) (SSet.const x) ≫ U) ≫ f = g := by
  rw [Category.assoc, h, lift_fst_assoc, Category.id_comp]

/-- The family at a point of a functor in a simplex of functors to the sheaves. -/
theorem pointFamily_slice (U : M ⊗ L ⟶ sheafModule Z) (x : L _⦋0⦌)
    (y : (dgPoints Z : SSet.{u + 1}) _⦋0⦌) :
    pointFamily (lift (𝟙 M) (SSet.const x) ≫ U) y =
      lift (𝟙 _) (SSet.const ((y, x) : ((dgPoints Z : SSet.{u + 1}) ⊗ L) _⦋0⦌)) ≫
        reorderBack M L Z ≫ modulesOf U := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨c, t⟩
  rfl

/-- The modules of a simplex of linear functors to the sheaves. -/
abbrev functorModules {C : CocompleteDGCategory k}
    (h : L ⟶ overSHom C.toOver (sheafCategory Z).toOver) :
    (dgPoints Z : SSet.{u + 1}) ⊗ (Δ[1] ⊗ (C.total ⊗ L)) ⟶ moduleFamily k :=
  modulesOf (ofOverSHom h)

theorem functorModules_whiskerLeft {C : CocompleteDGCategory k} {L' : SSet.{u + 1}} (a : L' ⟶ L)
    (h : L ⟶ overSHom C.toOver (sheafCategory Z).toOver) :
    functorModules (a ≫ h) = (dgPoints Z : SSet.{u + 1}) ◁ ((Δ[1] : SSet.{u + 1}) ◁ (C.total ◁ a)) ≫
      functorModules h :=
  (congrArg modulesOf (ofOverSHom_whiskerLeft a h)).trans (modulesOf_whiskerLeft _ _)

variable (s : (Vect k : SSet.{u + 1}) ⟶ (QCohTensor (point k) : SSet.{u + 1}))
  (C : CocompleteDGCategory k)

/-- The linear functors out of a DG category, over the dg points of the point. -/
abbrev linearFibration : Over (dgPoints (point k) : SSet.{u + 1}) :=
  Over.mk (linearFamiliesProj C.toBase (C.toVect ≫ s))

variable {s C} in
/-- The modules of a family of linear functors. -/
abbrev linearModules (h : L ⟶ overSHom (overPoint Z) (linearFibration s C)) :
    (C.total ⊗ Δ[1]) ⊗ ((dgPoints Z : SSet.{u + 1}) ⊗ L) ⟶ moduleFamily k :=
  familyOf (ofOverSHom h)

variable {s C} in
theorem linearModules_whiskerLeft {L' : SSet.{u + 1}} (a : L' ⟶ L)
    (h : L ⟶ overSHom (overPoint Z) (linearFibration s C)) :
    linearModules (a ≫ h) =
      (C.total ⊗ Δ[1]) ◁ ((dgPoints Z : SSet.{u + 1}) ◁ a) ≫ linearModules h :=
  (congrArg familyOf (ofOverSHom_whiskerLeft a h)).trans (relativeFamiliesMap_whiskerLeft _ _)

variable {s} (hs : s ≫ evaluation (point k) (groundPoint k) = 𝟙 _)
include hs

theorem toVect_section_proj :
    (C.toVect ≫ s) ≫ qcohProj (point k) = C.toBase ≫ NMarked.collapse := by
  rw [← C.isCommutativeModule.comp_eq, Category.assoc, ← evaluation_proj (point k) (groundPoint k),
    reassoc_of% hs]
  rfl

theorem leftFibrations_linearFibration : leftFibrations (linearFibration s C).hom :=
  have := C.isStableCategory.quasicategory
  leftFibrations_linearFamiliesProj (toVect_section_proj C hs)

/-- A family of linear functors is a simplex of linear functors to the sheaves. -/
theorem exists_toStrictMaps [KanComplex L] (h : L ⟶ overSHom (overPoint Z) (linearFibration s C)) :
    ∃ h' : L ⟶ (strictMaps s C Z : SSet.{u + 1}),
      modulesOf (ofOverSHom (h' ≫ (strictMaps s C Z).ι)) =
        reorder C.total L Z ≫ linearModules h := by
  obtain ⟨U, hU, hU₁, hU₂⟩ := exists_toSheaves (toVect_section_proj C hs) (ofOverSHom h)
    (ofOverSHom_comp h)
  have hv : U ≫ (sheafCategory Z).toVect = fst _ _ ≫ C.toVect := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ evaluation (point k) (groundPoint k))
      hU₂).trans ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)))
    exact (Category.assoc _ _ _).trans ((congrArg (C.toVect ≫ ·) hs).trans (Category.comp_id _))
  obtain ⟨h₀, rfl⟩ := exists_hom_overSHom (X := C.toOver) (X' := (sheafCategory Z).toOver) U
    ((comp_lift _ _ _).trans ((congrArg₂ lift hU₁ hv).trans (comp_lift _ _ _).symm))
  have hm : Subcomplex.range h₀ ≤ CocompleteDGCategory.mappingSpace C (sheafCategory Z) := by
    refine le_inf (range_le_core_of_kanComplex _) (range_le_fullSubcomplex _ fun x => ?_)
    refine (congrArg (IsCocontinuousModuleFunctor.{u} C.toBase C.toVect (sheafCategory Z).toBase
      (sheafCategory Z).toVect) (homEquiv'_symm_left h₀ x)).mpr
        ((isCocontinuousModuleFunctor_iff hs C _ (slice_comp hU₁ x) (slice_comp hU₂ x)).2
          fun y => ?_)
    · have key := (vertex_mem_fullSubcomplex_iff _).1 ((ofOverSHom h).app _ ((y, x) :
        ((dgPoints Z : SSet.{u + 1}) ⊗ L) _⦋0⦌)).2
      refine (congrArg₂ (IsLinearFamily C.toBase) ?_ ?_).mpr key
      · have e₁ := ConcreteCategory.congr_hom (congr_app (ofOverSHom_comp h) (op ⦋0⦌))
          ((y, x) : ((dgPoints Z : SSet.{u + 1}) ⊗ L) _⦋0⦌)
        have e₂ := ConcreteCategory.congr_hom (congr_app (dgPointsMap_algebra (toPoint Z))
          (op ⦋0⦌)) y
        exact e₂.symm.trans (congrArg ((dgPoints.algebra (point k)).app (op ⦋0⦌)) e₁.symm)
      · refine (pointFamily_slice (ofOverSHom h₀) x y).trans ((congrArg (fun l =>
          lift _ _ ≫ reorderBack _ _ _ ≫ l) hU).trans ?_)
        refine Eq.trans ?_ (homVertexEquiv_symm_app_eq_lift_comp_uncurry ((ofOverSHom h ≫
          (linearFamilies _ _).ι) ≫ (relativeFamilies _ _ _ _).ι ≫ fst _ _)
            ((y, x) : ((dgPoints Z : SSet.{u + 1}) ⊗ L) _⦋0⦌)).symm
        rfl
  have hr : Subcomplex.range h₀ ≤ strictMaps s C Z := by
    rintro n _ ⟨x, rfl⟩
    refine ⟨hm _ ⟨x, rfl⟩, fun m f c => ?_⟩
    rw [overSHom_app]
    exact ConcreteCategory.congr_hom (congr_app hU₂ m) ((c, L.map f x) : (C.total ⊗ L).obj m)
  exact ⟨Subcomplex.lift h₀ hr, hU⟩

/-- A simplex of linear functors to the sheaves is a family of linear functors. -/
theorem exists_ofStrictMaps (h' : L ⟶ (strictMaps s C Z : SSet.{u + 1})) :
    ∃ h : L ⟶ overSHom (overPoint Z) (linearFibration s C), linearModules h =
      reorderBack C.total L Z ≫ modulesOf (ofOverSHom (h' ≫ (strictMaps s C Z).ι)) := by
  let h₀ : L ⟶ overSHom C.toOver (sheafCategory Z).toOver := h' ≫ (strictMaps s C Z).ι
  have hU₁ : ofOverSHom h₀ ≫ functorModule.toBase _ _ = fst _ _ ≫ C.toBase := by
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨c, x⟩
    exact congrArg Prod.fst (ConcreteCategory.congr_hom ((h'.app m x).1.2 m (𝟙 m)) c)
  have hU₂ : ofOverSHom h₀ ≫ functorModule.toAlgebra _ _ = fst _ _ ≫ C.toVect ≫ s := by
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨c, x⟩
    exact (h'.app m x).2.2 m (𝟙 m) c
  suffices H : (∀ (y : (dgPoints Z : SSet.{u + 1}) _⦋0⦌) (t : (Δ[1] : SSet.{u + 1}) _⦋0⦌)
      (c : C.total _⦋0⦌) (e : L _⦋1⦌), IsCoCartesianEdge (moduleFamilyProj k)
        ((modulesOf (ofOverSHom h₀)).app _ (((dgPoints Z : SSet.{u + 1}).σ 0 y,
          ((Δ[1] : SSet.{u + 1}).σ 0 t, (C.total.σ 0 c, e))) :
            ((dgPoints Z : SSet.{u + 1}) ⊗ (Δ[1] ⊗ (C.total ⊗ L))) _⦋1⦌))) ∧
      ∀ (x : L _⦋0⦌) (y : (dgPoints Z : SSet.{u + 1}) _⦋0⦌), IsLinearFamily C.toBase
        ((dgPoints.algebra Z).app _ y)
        (lift (𝟙 _) (SSet.const ((y, x) : ((dgPoints Z : SSet.{u + 1}) ⊗ L) _⦋0⦌)) ≫
          reorderBack C.total L Z ≫ modulesOf (ofOverSHom h₀)) by
    obtain ⟨V, hV, hVp⟩ := exists_hom_linearFamilies (b := C.toBase) (w := C.toVect ≫ s)
      (modulesOf (ofOverSHom h₀))
      ((modulesOf_comp _).trans (congrArg (fun b => _ ◁ MonoidalClosed.uncurry
        (b ≫ NMarked.forgetMarkedArrow) ≫ _) hU₁))
      ((modulesOf_end _).trans (congrArg (fun a => MonoidalClosed.uncurry
        ((a ≫ pullback (toPoint Z)) ≫ (QCohTensor Z).ι ≫ fst _ _)) hU₂))
      (isCoCartesianEdge_modulesOf _) H.1 H.2
    obtain ⟨h, hh⟩ := exists_hom_overSHom (X := overPoint Z) (X' := linearFibration s C) V hVp
    exact ⟨h, (congrArg familyOf hh).trans hV⟩
  refine ⟨fun y t c e => ?_, fun x y => ?_⟩
  · have := quasicategory_tensor_NFin (DGAlgebra k)
    have := quasicategory_moduleFamily k
    have he := (h'.app _ e).2.1.1 (𝟙 ⦋1⦌)
    exact isCoCartesianEdge_of_isInvertibleEdge (isCoCartesianFamily_moduleFamilyProj k).1.1
      (Edge.mk' _) (isInvertibleEdge_fixed (functorModules (𝟙 _)) h₀
        ((congrArg functorModules (Category.comp_id h₀).symm).trans
          (functorModules_whiskerLeft h₀ (𝟙 _))) y t c
        (isInvertibleEdge_of_edge_eq (Functor.map_id_apply _ _ _) he))
  · refine (congrArg (IsLinearFamily C.toBase _) (pointFamily_slice (ofOverSHom h₀) x y)).mp
      ((isCocontinuousModuleFunctor_iff hs C _ (slice_comp hU₁ x) (slice_comp hU₂ x)).1 ?_ y)
    exact (congrArg (IsCocontinuousModuleFunctor.{u} C.toBase C.toVect (sheafCategory Z).toBase
      (sheafCategory Z).toVect) (homEquiv'_symm_left h₀ x)).mp
        ((vertex_mem_fullSubcomplex_iff _).1 (h'.app _ x).2.1.2)

omit hs in
/-- The modules of a family of linear functors determine it. -/
theorem linearFibration_hom_ext {h₁ h₂ : L ⟶ overSHom (overPoint Z) (linearFibration s C)}
    (h : linearModules h₁ = linearModules h₂) : h₁ = h₂ := by
  refine overSHom_hom_ext ((cancel_mono (linearFamilies _ _).ι).1
    (relativeFamilies_hom_ext h ?_))
  exact (ofOverSHom_comp h₁).trans (ofOverSHom_comp h₂).symm

omit hs in
/-- The modules of a simplex of linear functors to the sheaves determine it, if the sheaves on the
point that act are prescribed. -/
theorem functors_hom_ext {h₁ h₂ : L ⟶ overSHom C.toOver (sheafCategory Z).toOver}
    (h : functorModules h₁ = functorModules h₂)
    (h' : ofOverSHom h₁ ≫ functorModule.toAlgebra (qcohProj Z) (pullback (toPoint Z)) =
      ofOverSHom h₂ ≫ functorModule.toAlgebra (qcohProj Z) (pullback (toPoint Z))) : h₁ = h₂ := by
  refine overSHom_hom_ext (sheafModule_hom_ext h ?_ h')
  exact congrArg (· ≫ fst _ _) ((ofOverSHom_comp h₁).trans (ofOverSHom_comp h₂).symm)

omit hs in
/-- The sheaves on the point that act are those prescribed. -/
theorem strictMaps_toAlgebra (h' : L ⟶ (strictMaps s C Z : SSet.{u + 1})) :
    ofOverSHom (h' ≫ (strictMaps s C Z).ι) ≫
      functorModule.toAlgebra (qcohProj Z) (pullback (toPoint Z)) = fst _ _ ≫ C.toVect ≫ s := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨c, x⟩
  exact (h'.app m x).2.2 m (𝟙 m) c

/-- **Linear functors to the sheaves on `Z`, with prescribed sheaves on the point that act, are the
maps of the dg points of `Z` to the fibration of linear functors.** -/
theorem exists_strictIso_hom (Z : Prestack k) :
    ∃ Φ : overSHom (overPoint Z) (linearFibration s C) ≅ (strictMaps s C Z : SSet.{u + 1}),
      functorModules (Φ.hom ≫ (strictMaps s C Z).ι) =
        reorder C.total _ Z ≫ linearModules (𝟙 _) := by
  have := kanComplex_overSHom (overPoint Z) _ (leftFibrations_linearFibration C hs)
  obtain ⟨f, hf⟩ := exists_toStrictMaps (Z := Z) C hs (𝟙 _)
  obtain ⟨g, hg⟩ := exists_ofStrictMaps (Z := Z) C hs (𝟙 _)
  refine ⟨⟨f, g, linearFibration_hom_ext C ?_, ?_⟩, hf⟩
  · exact (linearModules_whiskerLeft f g).trans ((congrArg (_ ◁ (_ ◁ f) ≫ ·) hg).trans
      ((congrArg (reorderBack _ _ _ ≫ ·) (functorModules_whiskerLeft f
        (𝟙 _ ≫ (strictMaps s C Z).ι)).symm).trans (congrArg (reorderBack _ _ _ ≫ ·) hf)))
  · refine (cancel_mono (strictMaps s C Z).ι).1 (functors_hom_ext C ?_
      ((strictMaps_toAlgebra C _).trans (strictMaps_toAlgebra C _).symm))
    exact (functorModules_whiskerLeft g (f ≫ (strictMaps s C Z).ι)).trans
      ((congrArg (_ ◁ (_ ◁ (_ ◁ g)) ≫ ·) hf).trans
        ((congrArg (reorder _ _ _ ≫ ·) (linearModules_whiskerLeft g (𝟙 _)).symm).trans
          (congrArg (reorder _ _ _ ≫ ·) hg)))

/-- **Linear functors to the sheaves are the maps to a left fibration over the dg points of the
point**, compatibly with pullback. -/
theorem exists_strictIso :
    ∃ (E : Over (dgPoints (point k) : SSet.{u + 1})) (_ : leftFibrations E.hom)
      (Φ : ∀ Z : Prestack k, sHom (overPoint Z) E ≅ (strictMaps s C Z : SSet.{u + 1})),
      ∀ (P : Prestack k) (e : overPoint P ⟶ E),
        ∃ ξ : @Quiver.Hom (CocompleteDGCategory.subcategory k).Obj _ C (sheafCategory P),
          ∀ Z : Prestack k, (pointsMap Z P ≫ eHomWhiskerLeft SSet.{u + 1} (overPoint Z) e) ≫
            (Φ Z).hom ≫ Subcomplex.homOfLE (strictMaps_le s C Z) =
              sheafSpace Z P ≫ CoherentNerve.sPrecomp
                (C := (CocompleteDGCategory.subcategory k).Obj) ξ (sheafCategory Z) := by
  choose Φ hΦ using exists_strictIso_hom C hs
  refine ⟨linearFibration s C, leftFibrations_linearFibration C hs, Φ, fun P e => ?_⟩
  let v := (Φ P).hom.app (op ⦋0⦌) (homEquiv' (overPoint P) (linearFibration s C) e)
  let ξ : @Quiver.Hom (CocompleteDGCategory.subcategory k).Obj _ C (sheafCategory P) :=
    ⟨(homEquiv' C.toOver (sheafCategory P).toOver).symm v.1,
      (congrArg (· ∈ (CocompleteDGCategory.mappingSpace C (sheafCategory P)).obj (op ⦋0⦌))
        (Equiv.apply_symm_apply (homEquiv' C.toOver (sheafCategory P).toOver) v.1)).mpr v.2.1⟩
  obtain ⟨F, hF, hFm, hFa⟩ : ∃ F : C.total ⟶ sheafModule P, F = ξ.1.left ∧
      modulesOf F = (dgPoints P : SSet.{u + 1}) ◁ ((Δ[1] : SSet.{u + 1}) ◁
        lift (𝟙 _) (SSet.const (homEquiv' (overPoint P) (linearFibration s C) e))) ≫
          reorder C.total _ P ≫ linearModules (𝟙 _) ∧
      F ≫ functorModule.toAlgebra (qcohProj P) (pullback (toPoint P)) = C.toVect ≫ s := by
    refine ⟨_, rfl, ?_, ?_⟩
    · exact (congrArg modulesOf (homEquiv'_symm_left ((Φ P).hom ≫ (strictMaps s C P).ι) _)).trans
        ((modulesOf_whiskerLeft _ _).trans (congrArg (_ ◁ (_ ◁ _) ≫ ·) (hΦ P)))
    · exact (congrArg (· ≫ functorModule.toAlgebra (qcohProj P) (pullback (toPoint P)))
        (homEquiv'_symm_left ((Φ P).hom ≫ (strictMaps s C P).ι) _)).trans
          (slice_comp (strictMaps_toAlgebra C (Φ P).hom) _)
  refine ⟨ξ, fun Z => ?_⟩
  let A : sHom Z P ⟶ overSHom (overPoint Z) (linearFibration s C) :=
    pointsMap Z P ≫ eHomWhiskerLeft SSet.{u + 1} (overPoint Z) e
  obtain ⟨B, hB, hBF⟩ : ∃ B : sHom Z P ⟶ overSHom C.toOver (sheafCategory Z).toOver,
      B = (sheafSpace Z P ≫ CoherentNerve.sPrecomp
        (C := (CocompleteDGCategory.subcategory k).Obj) ξ (sheafCategory Z)) ≫
          (CocompleteDGCategory.mappingSpace C (sheafCategory Z)).ι ∧
      ∀ {m : SimplexCategoryᵒᵖ} (c : C.total.obj m) (g : (sHom Z P).obj m),
        (ofOverSHom B).app m ((c, g) : (C.total ⊗ sHom Z P : SSet.{u + 1}).obj m) =
          ((sheafMaps Z P).app m g).1.app m (𝟙 m) (F.app m c) := by
    refine ⟨_, rfl, fun c g => ?_⟩
    rw [hF]
    rfl
  suffices key : A ≫ (Φ Z).hom ≫ (strictMaps s C Z).ι = B from
    (cancel_mono (CocompleteDGCategory.mappingSpace C (sheafCategory Z)).ι).1 (key.trans hB)
  refine functors_hom_ext C ?_ ?_
  · refine ((functorModules_whiskerLeft A ((Φ Z).hom ≫ (strictMaps s C Z).ι)).trans
      (congrArg (_ ◁ (_ ◁ (_ ◁ A)) ≫ ·) (hΦ Z))).trans ?_
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨z, t, c, g⟩
    refine Eq.trans ?_ (modulesOf_app_of_eq (hBF c g) z t).symm
    rw [hFm]
    exact congrArg (fun u => (relativeFamiliesMap (linearFamilies C.toBase (C.toVect ≫ s)).ι).app m
      ((c, t), u)) (rfl : (A.app m g).1.app m (𝟙 m) z =
        e.left.app m (((dgPointsSHom Z P).app m g).app m (𝟙 m) z))
  · refine (strictMaps_toAlgebra C (A ≫ (Φ Z).hom)).trans ?_
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨c, g⟩
    refine Eq.trans ?_ (congrArg
      ((functorModule.toAlgebra (qcohProj Z) (pullback (toPoint Z))).app m) (hBF c g)).symm
    refine Eq.trans ?_ (functorModule.toAlgebra_action (F.app m c) _).symm
    exact (ConcreteCategory.congr_hom (congr_app hFa m) c).symm

end FurtherNotions.SheafLimits

end
