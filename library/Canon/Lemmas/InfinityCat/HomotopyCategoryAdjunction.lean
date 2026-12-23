/-
An adjunction of quasicategories induces an adjunction of their homotopy categories.
-/
import Canon.InfinityCat.Adjunction
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.TwoCells
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Adjunctions on homotopy categories

A homotopy between two maps of quasicategories has a class: a natural transformation between the
functors that the maps induce on homotopy categories, with the classes of the component edges as
components. Prisms give composites. So an adjunction of quasicategories induces an adjunction of
homotopy categories, and its counit is invertible exactly when the functor induced by the right
adjoint is fully faithful. Thus the criteria for invertible counits that are proved for ordinary
(triangulated) categories apply to functors of quasicategories.

## Main results

* `InfinityCat.HoCat.component_natural`: the components of a homotopy form a natural
  transformation of the functors on homotopy categories.
* `InfinityCat.Adjunction.homotopyCategoryAdjunction`: the induced adjunction.
* `InfinityCat.Adjunction.isInvertibleTransformation_counit_iff`: the counit is invertible exactly
  when the induced counit is.
* `InfinityCat.Adjunction.isInvertibleTransformation_counit_iff_fullyFaithful`: and exactly when
  the right adjoint is fully faithful on homotopy categories.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace HoCat

variable {C D E : SSet.QCat.{u}}

/-- The functor that a map of quasicategories induces on homotopy categories. -/
abbrev functor (f : C ⟶ D) :
    ((truncation 2).obj C.obj).HomotopyCategory ⥤ ((truncation 2).obj D.obj).HomotopyCategory :=
  Truncated.mapHomotopyCategory ((truncation 2).map f.hom)

variable {f g j : C ⟶ D}

/-- The class of a component of a homotopy. -/
abbrev component (h : C.obj ⊗ Δ[1] ⟶ D.obj) (h₀ : ι₀ ≫ h = f.hom) (h₁ : ι₁ ≫ h = g.hom)
    (k : C.obj _⦋0⦌) :
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj D.obj) (f.hom.app _ k) ⟶
      Truncated.HomotopyCategory.mk (g.hom.app _ k) :=
  Truncated.HomotopyCategory.homMk (TwoCells.componentEdge h h₀ h₁ k).toTruncated

/-- A commutative square of classes of edges transfers to edges with the same simplices. -/
theorem square_congr {X : SSet.{u}} {p q r s p' q' r' s' : X _⦋0⦌} {a : SSet.Edge p q}
    {b : SSet.Edge q s} {c : SSet.Edge p r} {d : SSet.Edge r s} {a' : SSet.Edge p' q'}
    {b' : SSet.Edge q' s'} {c' : SSet.Edge p' r'} {d' : SSet.Edge r' s'}
    (key : Truncated.HomotopyCategory.homMk a.toTruncated ≫
        Truncated.HomotopyCategory.homMk b.toTruncated =
      Truncated.HomotopyCategory.homMk c.toTruncated ≫
        Truncated.HomotopyCategory.homMk d.toTruncated)
    (ha : a.edge = a'.edge) (hb : b.edge = b'.edge) (hc : c.edge = c'.edge)
    (hd : d.edge = d'.edge) :
    Truncated.HomotopyCategory.homMk a'.toTruncated ≫
        Truncated.HomotopyCategory.homMk b'.toTruncated =
      Truncated.HomotopyCategory.homMk c'.toTruncated ≫
        Truncated.HomotopyCategory.homMk d'.toTruncated := by
  obtain rfl : p = p' := a.src_eq.symm.trans ((congrArg _ ha).trans a'.src_eq)
  obtain rfl : q = q' := a.tgt_eq.symm.trans ((congrArg _ ha).trans a'.tgt_eq)
  obtain rfl : s = s' := b.tgt_eq.symm.trans ((congrArg _ hb).trans b'.tgt_eq)
  obtain rfl : r = r' := c.tgt_eq.symm.trans ((congrArg _ hc).trans c'.tgt_eq)
  obtain rfl := SSet.Edge.ext ha
  obtain rfl := SSet.Edge.ext hb
  obtain rfl := SSet.Edge.ext hc
  obtain rfl := SSet.Edge.ext hd
  exact key

/-- The components of a homotopy commute with the images of edges. -/
theorem component_natural (h : C.obj ⊗ Δ[1] ⟶ D.obj) (h₀ : ι₀ ≫ h = f.hom)
    (h₁ : ι₁ ≫ h = g.hom) {x y : C.obj _⦋0⦌} (e : SSet.Edge x y) :
    Truncated.HomotopyCategory.homMk (e.map f.hom).toTruncated ≫ component h h₀ h₁ y =
      component h h₀ h₁ x ≫ Truncated.HomotopyCategory.homMk (e.map g.hom).toTruncated := by
  have := D.property
  let q : SSet.Edge (X := (Δ[1] : SSet.{u})) ((Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 _)))
      ((Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (𝟙 _))) :=
    SSet.Edge.mk (SSet.yonedaEquiv (𝟙 _)) rfl rfl
  refine square_congr (LocalizationExistence.homMk_square h e q) ?_ ?_ ?_ ?_
  · conv_rhs => rw [← h₀]
    exact congrArg (h.app _) (Prod.ext rfl (stdSimplex.objEquiv.injective (by
      ext (i : Fin 2); fin_cases i <;> rfl)))
  · refine Eq.trans ?_ (TwoCells.component_eq_app h y).symm
    refine congrArg (h.app _) (Prod.ext ?_ rfl)
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => C.obj.map θ.op y) (Subsingleton.elim _ _)
  · refine Eq.trans ?_ (TwoCells.component_eq_app h x).symm
    refine congrArg (h.app _) (Prod.ext ?_ rfl)
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => C.obj.map θ.op x) (Subsingleton.elim _ _)
  · conv_rhs => rw [← h₁]
    exact congrArg (h.app _) (Prod.ext rfl (stdSimplex.objEquiv.injective (by
      ext (i : Fin 2); fin_cases i <;> rfl)))

/-- Composing a homotopy with a map applies the map to its component edges. -/
theorem component_comp_map {K X Y : SSet.{u}} (h : K ⊗ Δ[1] ⟶ X) (φ : X ⟶ Y) (k : K _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h ≫ φ) =
      φ.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)) := rfl

/-- Restricting a homotopy along a map restricts the component edges. -/
theorem component_whiskerRight {K L X : SSet.{u}} (h : L ⊗ Δ[1] ⟶ X) (φ : K ⟶ L) (k : K _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ (φ ▷ Δ[1]) ≫ h) =
      SSet.yonedaEquiv (lift (SSet.const (φ.app _ k)) (𝟙 Δ[1]) ≫ h) := by
  rw [← Category.assoc, lift_whiskerRight, const_comp]

/-- The components of the constant homotopy are identities. -/
theorem component_fst (f : C ⟶ D) (k : C.obj _⦋0⦌) :
    component (f := f) (g := f) (fst C.obj Δ[1] ≫ f.hom) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) k =
      𝟙 _ := by
  rw [component, TwoCells.componentEdge_fst]
  exact Truncated.HomotopyCategory.homMk_id _

/-- A prism composes the classes of the components of its sides. -/
theorem component_trans {a b c : C.obj ⊗ Δ[1] ⟶ D.obj}
    {a₀ : ι₀ ≫ a = f.hom} {a₁ : ι₁ ≫ a = g.hom} {b₀ : ι₀ ≫ b = g.hom} {b₁ : ι₁ ≫ b = j.hom}
    {c₀ : ι₀ ≫ c = f.hom} {c₁ : ι₁ ≫ c = j.hom} {σ : C.obj ⊗ Δ[2] ⟶ D.obj}
    (h₂ : (C.obj ◁ stdSimplex.δ 2) ≫ σ = a) (h₀ : (C.obj ◁ stdSimplex.δ 0) ≫ σ = b)
    (h₁ : (C.obj ◁ stdSimplex.δ 1) ≫ σ = c) (k : C.obj _⦋0⦌) :
    component a a₀ a₁ k ≫ component b b₀ b₁ k = component c c₀ c₁ k :=
  have ⟨s⟩ := TwoCells.nonempty_compStruct_componentEdge (a₀ := a₀) (a₁ := a₁) (b₀ := b₀)
    (b₁ := b₁) (c₀ := c₀) (c₁ := c₁) h₂ h₀ h₁ k
  Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated

end HoCat

namespace Adjunction

open HoCat

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- The adjunction of homotopy categories of an adjunction of quasicategories. -/
def homotopyCategoryAdjunction (adj : InfinityCat.Adjunction F G) :
    functor F ⊣ functor G where
  unit := Truncated.HomotopyCategory.mkNatTrans
    (fun k => component (f := 𝟙 C) (g := F ≫ G) adj.unit adj.ι₀_unit adj.ι₁_unit k)
    (fun _ _ e => (component_natural (f := 𝟙 C) (g := F ≫ G) adj.unit adj.ι₀_unit adj.ι₁_unit
      (SSet.Edge.ofTruncated e)))
  counit := Truncated.HomotopyCategory.mkNatTrans
    (fun k => component (f := G ≫ F) (g := 𝟙 D) adj.counit adj.ι₀_counit adj.ι₁_counit k)
    (fun _ _ e => (component_natural (f := G ≫ F) (g := 𝟙 D) adj.counit adj.ι₀_counit
      adj.ι₁_counit (SSet.Edge.ofTruncated e)))
  left_triangle_components X := by
    obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨σ, h₂, h₀, h₁⟩ := adj.left_triangle
    have key := component_trans (f := F) (g := (F ≫ G) ≫ F) (j := F)
      (a₀ := by rw [← Category.assoc, adj.ι₀_unit]; exact Category.id_comp _)
      (a₁ := by rw [← Category.assoc, adj.ι₁_unit]; rfl)
      (b₀ := by rw [← Category.assoc, ι₀_comp, Category.assoc, adj.ι₀_counit]; rfl)
      (b₁ := by rw [← Category.assoc, ι₁_comp, Category.assoc, adj.ι₁_counit];
                exact Category.comp_id _)
      (c₀ := ι₀_fst_assoc _ _) (c₁ := ι₁_fst_assoc _ _) h₂ h₀ h₁ k
    replace key := key.trans (component_fst F k)
    refine Eq.trans ?_ key
    refine congrArg₂ (· ≫ ·) ?_ ?_
    · exact congrArg (fun d => Truncated.HomotopyCategory.homMk d)
        (Truncated.Edge.ext (component_comp_map adj.unit F.hom k).symm)
    · exact congrArg (fun d => Truncated.HomotopyCategory.homMk d)
        (Truncated.Edge.ext (component_whiskerRight adj.counit F.hom k).symm)
  right_triangle_components X := by
    obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨τ, h₂, h₀, h₁⟩ := adj.right_triangle
    have key := component_trans (f := G) (g := (G ≫ F) ≫ G) (j := G)
      (a₀ := by rw [← Category.assoc, ι₀_comp, Category.assoc, adj.ι₀_unit];
                exact Category.comp_id _)
      (a₁ := by rw [← Category.assoc, ι₁_comp, Category.assoc, adj.ι₁_unit]; rfl)
      (b₀ := by rw [← Category.assoc, adj.ι₀_counit]; rfl)
      (b₁ := by rw [← Category.assoc, adj.ι₁_counit]; exact Category.id_comp _)
      (c₀ := ι₀_fst_assoc _ _) (c₁ := ι₁_fst_assoc _ _) h₂ h₀ h₁ k
    replace key := key.trans (component_fst G k)
    refine Eq.trans ?_ key
    refine congrArg₂ (· ≫ ·) ?_ ?_
    · exact congrArg (fun d => Truncated.HomotopyCategory.homMk d)
        (Truncated.Edge.ext (component_whiskerRight adj.unit G.hom k).symm)
    · exact congrArg (fun d => Truncated.HomotopyCategory.homMk d)
        (Truncated.Edge.ext (component_comp_map adj.counit G.hom k).symm)

/-- The counit of an adjunction of quasicategories is invertible exactly when the induced counit
of homotopy categories is. -/
theorem isInvertibleTransformation_counit_iff (adj : InfinityCat.Adjunction F G) :
    IsInvertibleTransformation adj.counit ↔ IsIso adj.homotopyCategoryAdjunction.counit := by
  rw [TwoCells.isInvertibleTransformation_iff_isIso (f := G ≫ F) (g := 𝟙 D) adj.counit
    adj.ι₀_counit adj.ι₁_counit, NatTrans.isIso_iff_isIso_app]
  refine ⟨fun h X => ?_, fun h k => h (Truncated.HomotopyCategory.mk k)⟩
  obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
  exact h k

/-- The counit of an adjunction of quasicategories is invertible exactly when the functor that
the right adjoint induces on homotopy categories is fully faithful. -/
theorem isInvertibleTransformation_counit_iff_fullyFaithful (adj : InfinityCat.Adjunction F G) :
    IsInvertibleTransformation adj.counit ↔ Nonempty (functor G).FullyFaithful := by
  rw [adj.isInvertibleTransformation_counit_iff]
  refine ⟨fun _ => ⟨adj.homotopyCategoryAdjunction.fullyFaithfulROfIsIsoCounit⟩, fun ⟨h⟩ => ?_⟩
  have := h.full
  have := h.faithful
  infer_instance

end Adjunction

end InfinityCat
