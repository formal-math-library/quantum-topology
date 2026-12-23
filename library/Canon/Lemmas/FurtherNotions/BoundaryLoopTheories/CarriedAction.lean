import Canon.HigherCat.Equivariant
import Canon.HigherCat.WeakEquivalence
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.WeakEquivalence
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Actions carried along a weak homotopy equivalence

An action of a simplicial group `G` on a simplicial set `X` is carried along a weak homotopy
equivalence `v : X ⟶ Y` to a Kan complex `Y`: up to homotopy there is exactly one map
`G ⊗ Y ⟶ Y` for which `v` is equivariant.  This is how the source lets the orthogonal group act on
the objects of a category with duals, along the evaluation of field theories at the point.

## Main definitions and results

* `FurtherNotions.BoundaryLoopTheories.IsHomotopyAction`: the actions up to homotopy.
* `FurtherNotions.BoundaryLoopTheories.IsCarried`: the actions carried along `v`.
* `FurtherNotions.BoundaryLoopTheories.exists_isCarried`: there is one, unique up to homotopy.
* `FurtherNotions.BoundaryLoopTheories.IsCarried.isHomotopyAction`: it is an action up to homotopy.
* `FurtherNotions.BoundaryLoopTheories.IsCarried.comp`: equivariant maps stay equivariant.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial HigherCat

namespace FurtherNotions.BoundaryLoopTheories

variable {G G' X X' Y Y' : SSet.{u}}

/-- The map `b : G ⊗ Y ⟶ Y` is an *action up to homotopy* of the simplicial monoid `G`: the unit
acts trivially, and products act one factor after the other, both up to homotopy. -/
structure IsHomotopyAction [MonObj G] (b : G ⊗ Y ⟶ Y) : Prop where
  /-- The unit acts trivially. -/
  one_smul : HomotopyClass.mk ((λ_ Y).inv ≫ MonObj.one (X := G) ▷ Y ≫ b) = HomotopyClass.mk (𝟙 Y)
  /-- Products act one factor after the other. -/
  mul_smul : HomotopyClass.mk (MonObj.mul (X := G) ▷ Y ≫ b) =
    HomotopyClass.mk ((α_ G G Y).hom ≫ G ◁ b ≫ b)

/-- The map `b : G ⊗ Y ⟶ Y` is *carried* from `a : G ⊗ X ⟶ X` along `v : X ⟶ Y`: for these two maps
`v` is equivariant up to homotopy. -/
def IsCarried (a : G ⊗ X ⟶ X) (v : X ⟶ Y) (b : G ⊗ Y ⟶ Y) : Prop :=
  HomotopyClass.mk (G ◁ v ≫ b) = HomotopyClass.mk (a ≫ v)

/-- Homotopic maps have homotopic products with a map. -/
theorem mk_tensorHom_congr (j : G ⟶ G') {f f' : X ⟶ Y}
    (h : HomotopyClass.mk f = HomotopyClass.mk f') :
    HomotopyClass.mk (j ⊗ₘ f) = HomotopyClass.mk (j ⊗ₘ f') := by
  rw [HomotopyClass.mk_eq_mk_iff] at h
  induction h with
  | rel f f' h =>
    obtain ⟨H⟩ := h
    have i₀ : (SSet.ι₀ : G ⊗ X ⟶ (G ⊗ X) ⊗ Δ[1]) ≫ (α_ G X Δ[1]).hom = G ◁ SSet.ι₀ := by
      ext : 1
      · simp [SSet.ι₀]
      · ext : 1 <;> simp [SSet.ι₀]
    have i₁ : (SSet.ι₁ : G ⊗ X ⟶ (G ⊗ X) ⊗ Δ[1]) ≫ (α_ G X Δ[1]).hom = G ◁ SSet.ι₁ := by
      ext : 1
      · simp [SSet.ι₁]
      · ext : 1 <;> simp [SSet.ι₁]
    refine HomotopyClass.mk_eq_of_homotopy
      { h := (α_ G X Δ[1]).hom ≫ (j ⊗ₘ H.h), h₀ := ?_, h₁ := ?_, rel := ?_ }
    · rw [reassoc_of% i₀, whiskerLeft_comp_tensorHom, H.h₀]
      rfl
    · rw [reassoc_of% i₁, whiskerLeft_comp_tensorHom, H.h₁]
      rfl
    · refine NatTrans.ext (funext fun _ => ?_)
      ext ⟨⟨_, hx⟩, _⟩
      exact False.elim hx
  | refl f => rfl
  | symm f f' _ h => exact h.symm
  | trans f f' f'' _ _ h h' => exact h.trans h'

/-- **Actions are carried along weak homotopy equivalences** to Kan complexes, and up to homotopy in
one way only. -/
theorem exists_isCarried (a : G ⊗ X ⟶ X) {v : X ⟶ Y} (hv : IsWeakEquivalence v)
    [SSet.KanComplex Y] :
    ∃ b, IsCarried a v b ∧
      ∀ b', IsCarried a v b' → HomotopyClass.mk b' = HomotopyClass.mk b := by
  have h := FurtherTheory.FusionLoops.HigherCat.isWeakEquivalence_whiskerLeft G hv Y
  obtain ⟨c, hc⟩ := h.2 (HomotopyClass.mk (a ≫ v))
  obtain ⟨b, rfl⟩ := HomotopyClass.mk_surjective c
  exact ⟨b, hc, fun b' hb' => h.1 (hb'.trans hc.symm)⟩

namespace IsCarried

section Laws

variable {G X Y : SSet.{u}} [MonObj G] [ModObj G X] {v : X ⟶ Y} {b : G ⊗ Y ⟶ Y}

/-- **Carried actions are actions**, up to homotopy. -/
theorem isHomotopyAction (hb : IsCarried (ModObj.smul (M := G) (X := X)) v b)
    (hv : IsWeakEquivalence v) [SSet.KanComplex Y] : IsHomotopyAction b where
  one_smul := by
    refine (hv Y).1 ?_
    show HomotopyClass.mk (v ≫ (λ_ Y).inv ≫ MonObj.one (X := G) ▷ Y ≫ b) =
      HomotopyClass.mk (v ≫ 𝟙 Y)
    have e : v ≫ (λ_ Y).inv ≫ MonObj.one (X := G) ▷ Y ≫ b =
        ((λ_ X).inv ≫ MonObj.one (X := G) ▷ X) ≫ G ◁ v ≫ b := by
      rw [Category.assoc, ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]
    rw [e]
    refine (HomotopyClass.mk_comp_congr_right _ hb).trans ?_
    have h : MonObj.one (X := G) ▷ X ≫ ModObj.smul (M := G) (X := X) = (λ_ X).hom :=
      ModObj.one_smul_self G X
    rw [Category.assoc, reassoc_of% h, Iso.inv_hom_id_assoc, Category.comp_id]
  mul_smul := by
    refine (FurtherTheory.FusionLoops.HigherCat.isWeakEquivalence_whiskerLeft (G ⊗ G) hv Y).1 ?_
    show HomotopyClass.mk ((G ⊗ G) ◁ v ≫ MonObj.mul (X := G) ▷ Y ≫ b) =
      HomotopyClass.mk ((G ⊗ G) ◁ v ≫ (α_ G G Y).hom ≫ G ◁ b ≫ b)
    have h₁ := mk_tensorHom_congr (𝟙 G) hb
    rw [id_tensorHom, id_tensorHom] at h₁
    calc HomotopyClass.mk ((G ⊗ G) ◁ v ≫ MonObj.mul (X := G) ▷ Y ≫ b)
      _ = HomotopyClass.mk (MonObj.mul (X := G) ▷ X ≫ G ◁ v ≫ b) := by rw [whisker_exchange_assoc]
      _ = HomotopyClass.mk (MonObj.mul (X := G) ▷ X ≫ ModObj.smul (M := G) (X := X) ≫ v) :=
        HomotopyClass.mk_comp_congr_right _ hb
      _ = HomotopyClass.mk (((α_ G G X).hom ≫ G ◁ ModObj.smul (M := G) (X := X)) ≫
          ModObj.smul (M := G) (X := X) ≫ v) := by
        have h : MonObj.mul (X := G) ▷ X ≫ ModObj.smul (M := G) (X := X) =
            (α_ G G X).hom ≫ G ◁ ModObj.smul (M := G) (X := X) ≫ ModObj.smul (M := G) (X := X) :=
          ModObj.mul_smul_self G X
        rw [reassoc_of% h, Category.assoc]
      _ = HomotopyClass.mk (((α_ G G X).hom ≫ G ◁ ModObj.smul (M := G) (X := X)) ≫ G ◁ v ≫ b) :=
        HomotopyClass.mk_comp_congr_right _ hb.symm
      _ = HomotopyClass.mk ((α_ G G X).hom ≫ G ◁ (ModObj.smul (M := G) (X := X) ≫ v) ≫ b) := by
        rw [Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc]
      _ = HomotopyClass.mk ((α_ G G X).hom ≫ G ◁ (G ◁ v ≫ b) ≫ b) :=
        HomotopyClass.mk_comp_congr_right _ (HomotopyClass.mk_comp_congr_left h₁.symm b)
      _ = _ := by
        rw [MonoidalCategory.whiskerLeft_comp_assoc, ← associator_naturality_right_assoc]

end Laws

variable {a : G ⊗ X ⟶ X} {v : X ⟶ Y} {b : G ⊗ Y ⟶ Y} {a' : G' ⊗ X' ⟶ X'} {v' : X' ⟶ Y'}
  {b' : G' ⊗ Y' ⟶ Y'}

/-- **Equivariant maps stay equivariant.**  Let `r : X ⟶ X'` be equivariant along `j : G ⟶ G'` and
`t : Y ⟶ Y'` a map that it covers up to homotopy.  Then `t` is equivariant up to homotopy for the
carried actions. -/
theorem comp (hb : IsCarried a v b) (hb' : IsCarried a' v' b') (hv : IsWeakEquivalence v)
    [SSet.KanComplex Y'] (j : G ⟶ G') {r : X ⟶ X'} {t : Y ⟶ Y'} (hr : a ≫ r = (j ⊗ₘ r) ≫ a')
    (ht : HomotopyClass.mk (v ≫ t) = HomotopyClass.mk (r ≫ v')) :
    HomotopyClass.mk (b ≫ t) = HomotopyClass.mk ((j ⊗ₘ t) ≫ b') := by
  refine (FurtherTheory.FusionLoops.HigherCat.isWeakEquivalence_whiskerLeft G hv Y').1 ?_
  show HomotopyClass.mk (G ◁ v ≫ b ≫ t) = HomotopyClass.mk (G ◁ v ≫ (j ⊗ₘ t) ≫ b')
  calc HomotopyClass.mk (G ◁ v ≫ b ≫ t)
    _ = HomotopyClass.mk (a ≫ v ≫ t) := by
      simpa only [Category.assoc] using HomotopyClass.mk_comp_congr_left hb t
    _ = HomotopyClass.mk (a ≫ r ≫ v') := HomotopyClass.mk_comp_congr_right a ht
    _ = HomotopyClass.mk ((j ⊗ₘ r) ≫ a' ≫ v') := by rw [← Category.assoc, hr, Category.assoc]
    _ = HomotopyClass.mk ((j ⊗ₘ r) ≫ G' ◁ v' ≫ b') := HomotopyClass.mk_comp_congr_right _ hb'.symm
    _ = HomotopyClass.mk ((j ⊗ₘ (r ≫ v')) ≫ b') := by
      rw [← Category.assoc, tensorHom_comp_whiskerLeft]
    _ = HomotopyClass.mk ((j ⊗ₘ (v ≫ t)) ≫ b') :=
      HomotopyClass.mk_comp_congr_left (mk_tensorHom_congr j ht.symm) b'
    _ = _ := by rw [← Category.assoc, whiskerLeft_comp_tensorHom]

end IsCarried

end FurtherNotions.BoundaryLoopTheories
