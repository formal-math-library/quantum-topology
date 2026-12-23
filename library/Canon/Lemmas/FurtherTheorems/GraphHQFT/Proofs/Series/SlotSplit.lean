/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.Rename
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.SlotWeight

/-!
# The weight of a composite by slits for the colour of the strand between

A coupon is composed with a morphism at one strand.  When the identity of the colour of this strand
is a sum over slits, the weight of the composite is a sum over them of weights of composites between
slits.

## Main results

* `FurtherTheorems.GraphHQFT.pageWeight_comp_placeHom`: a morphism at one strand last.
* `FurtherTheorems.GraphHQFT.pageWeight_placeHom_comp`: a morphism at one strand first.
-/

open Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open DefectTQFT.TetraSystem
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows FieldTheoryResults.CutExterior FurtherProofs.HQFTComparison
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction Pivotal CategoryTheory.Semisimple DefectTQFT.SurgeryHQFT.OpenBook.Stages

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Rows

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (Z : BraidedGCrossed k G C) {ι : Type}
  {V V' : ι → C} (r₂ : List (G × ι)) {x y : G × ι}

/-- A morphism at one strand is natural in the colours. -/
theorem rowMap_placeHom {h : (Z.action.F x.1).obj (V x.2) ⟶ (Z.action.F y.1).obj (V y.2)}
    {h' : (Z.action.F x.1).obj (V' x.2) ⟶ (Z.action.F y.1).obj (V' y.2)} (φ : ∀ a, V a ⟶ V' a)
    (e : (Z.action.F x.1).map (φ x.2) ≫ h' = h ≫ (Z.action.F y.1).map (φ y.2)) :
    ∀ r₁, rowMap Z (r₁ ++ x :: r₂) (fun _ => φ) ≫ placeHom Z V' r₂ h' r₁ =
      placeHom Z V r₂ h r₁ ≫ rowMap Z (r₁ ++ y :: r₂) fun _ => φ
  | [] => by
    have key : ∀ {A A' B B' R R' : C} (a : A ⟶ A') (b : B ⟶ B') (h : A ⟶ B) (h' : A' ⟶ B')
        (f : R ⟶ R'), a ≫ h' = h ≫ b → (a ⊗ₘ f) ≫ h' ▷ R' = h ▷ R ≫ (b ⊗ₘ f) := by
      intro A A' B B' R R' a b h h' f e
      rw [MonoidalCategory.tensorHom_def', MonoidalCategory.tensorHom_def', Category.assoc,
        ← comp_whiskerRight, e, comp_whiskerRight, whisker_exchange_assoc]
    exact key _ _ _ _ _ e
  | a :: r₁ => by
    have key : ∀ {A A' R R' Q Q' : C} (a : A ⟶ A') (f : R ⟶ R') (g : Q ⟶ Q') (h : R ⟶ Q)
        (h' : R' ⟶ Q'), f ≫ h' = h ≫ g → (a ⊗ₘ f) ≫ A' ◁ h' = A ◁ h ≫ (a ⊗ₘ g) := by
      intro A A' R R' Q Q' a f g h h' e
      rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, Category.assoc,
        ← whiskerLeft_comp, e, whiskerLeft_comp, whisker_exchange_assoc]
    exact key _ _ _ _ _ (rowMap_placeHom φ e r₁)

/-- A sum of morphisms at one strand. -/
theorem placeHom_sum [MonoidalPreadditive C] {σ : Type*} (A : Finset σ)
    (h : σ → ((Z.action.F x.1).obj (V x.2) ⟶ (Z.action.F y.1).obj (V y.2))) :
    ∀ r₁, placeHom Z V r₂ (∑ a ∈ A, h a) r₁ = ∑ a ∈ A, placeHom Z V r₂ (h a) r₁
  | [] => sum_whiskerRight _ _ _
  | a :: r₁ => (congrArg ((Z.action.F a.1).obj (V a.2) ◁ ·) (placeHom_sum A h r₁)).trans
      (whiskerLeft_sum _ _ _)

/-- The action on a sum of morphisms. -/
theorem map_action_sum {σ : Type*} (A : Finset σ) (g : G) {P Q : C} (f : σ → (P ⟶ Q)) :
    (Z.action.F g).map (∑ a ∈ A, f a) = ∑ a ∈ A, (Z.action.F g).map (f a) :=
  map_sum (AddMonoidHom.mk' (fun f : P ⟶ Q => (Z.action.F g).map f) fun f f' => Z.map_add g f f') f
    A

end Rows

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  (hγ : γ.IsGFusion k) [IsIdempotentComplete C]
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A) {ι : Type} {V : ι → γ.GCentre}
  (m : ∀ a, SlitMap R (V a))

section SlitHom

variable {x y : G × ι}

/-- A morphism at one strand between the slits. -/
def strandSlit (h : ((Crossing.structure' hγ.anchor cr).action.F x.1).obj (V x.2) ⟶
      ((Crossing.structure' hγ.anchor cr).action.F y.1).obj (V y.2)) :
    ((Crossing.structure' hγ.anchor cr).action.F x.1).obj
        (slit (fun a => (m a).hi) (fun a => (m a).lo) x.2) ⟶
      ((Crossing.structure' hγ.anchor cr).action.F y.1).obj
        (slit (fun a => (m a).hi) (fun a => (m a).lo) y.2) :=
  ((Crossing.structure' hγ.anchor cr).action.F x.1).map (m x.2).q ≫ h ≫
    ((Crossing.structure' hγ.anchor cr).action.F y.1).map (m y.2).p

variable (h : ((Crossing.structure' hγ.anchor cr).action.F x.1).obj (V x.2) ⟶
    ((Crossing.structure' hγ.anchor cr).action.F y.1).obj (V y.2)) {r r₁ r₂ : List (G × ι)}

theorem slitHom_placeHom :
    slitHom hγ cr m (placeHom (Crossing.structure' hγ.anchor cr) V [] h []) =
      placeHom _ _ [] (strandSlit hγ cr m h) [] := by
  have key : ∀ {P Q A B D : γ.GCentre} (a : P ⟶ Q) (h : Q ⟶ A) (b : A ⟶ B),
      (a ⊗ₘ 𝟙 D) ≫ h ▷ D ≫ (b ⊗ₘ 𝟙 D) = (a ≫ h ≫ b) ▷ D := by
    simp
  exact key _ _ _

theorem slitHom_comp_placeHom
    (f : rowObj (Crossing.structure' hγ.anchor cr) V r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V (r₁ ++ x :: r₂)) :
    slitHom hγ cr m (f ≫ placeHom _ V r₂
        (((Crossing.structure' hγ.anchor cr).action.F x.1).map ((m x.2).p ≫ (m x.2).q) ≫ h) r₁) =
      slitHom hγ cr m f ≫ placeHom _ _ r₂ (strandSlit hγ cr m h) r₁ := by
  have e := rowMap_placeHom (Crossing.structure' hγ.anchor cr) r₂ (V := V)
    (V' := slit (fun a => (m a).hi) fun a => (m a).lo) (h := ((Crossing.structure' hγ.anchor
      cr).action.F x.1).map ((m x.2).p ≫ (m x.2).q) ≫ h) (h' := strandSlit hγ cr m h)
    (fun a => (m a).p) (by simp [strandSlit]) r₁
  rw [slitHom, slitHom, Category.assoc, ← e, Category.assoc, Category.assoc]

theorem slitHom_placeHom_comp
    (f : rowObj (Crossing.structure' hγ.anchor cr) V (r₁ ++ y :: r₂) ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V r) :
    slitHom hγ cr m (placeHom _ V r₂
        (h ≫ ((Crossing.structure' hγ.anchor cr).action.F y.1).map ((m y.2).p ≫ (m y.2).q)) r₁ ≫
          f) =
      placeHom _ _ r₂ (strandSlit hγ cr m h) r₁ ≫ slitHom hγ cr m f := by
  have e := rowMap_placeHom (Crossing.structure' hγ.anchor cr) r₂ (V' := V)
    (V := slit (fun a => (m a).hi) fun a => (m a).lo) (h' := h ≫ ((Crossing.structure' hγ.anchor
      cr).action.F y.1).map ((m y.2).p ≫ (m y.2).q)) (h := strandSlit hγ cr m h)
    (fun a => (m a).q) (by simp [strandSlit]) r₁
  rw [slitHom, slitHom, Category.assoc, reassoc_of% e]

end SlitHom

section Sum

variable [Finite ι] {r r' : List (G × ι)} {n : ℕ} (hn : 0 < n)

omit [Finite ι] in
/-- The mate of a sum of morphisms of rows. -/
theorem rowMate_add (E : Finset G) (hi lo : ι → R.FinLabel E)
    (f g : rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) r') :
    rowMate hγ R cr E hi lo r r' (f + g) =
      rowMate hγ R cr E hi lo r r' f + rowMate hγ R cr E hi lo r r' g := by
  let _ := finRowPairing hγ R cr E hi lo (r.map (moveLabel 1))
  let _ := finRowPairing hγ R cr E hi lo (r'.map (moveLabel 1))
  refine Eq.trans ?_ (rightMate_add _ _)
  rw [rowMate, (Crossing.structure' hγ.anchor cr).map_add, Preadditive.add_comp,
    Preadditive.comp_add]
  rfl

/-- **The weight of a coupon is additive.** -/
theorem pageWeight_sum {σ : Type*} (A : Finset σ)
    (f : σ → (rowObj (Crossing.structure' hγ.anchor cr) V r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V r'))
    (χ : Bool → couponPage n → R.Label) (s : Bool → couponPage n → ℕ) :
    pageWeight hγ cr m (∑ a ∈ A, f a) hn χ s = ∑ a ∈ A, pageWeight hγ cr m (f a) hn χ s := by
  classical
  refine map_sum (AddMonoidHom.mk' (fun f => pageWeight hγ cr m f hn χ s) fun f g => ?_) f A
  have h : slitHom hγ cr m (f + g) = slitHom hγ cr m f + slitHom hγ cr m g := by
    simp only [slitHom, Preadditive.add_comp, Preadditive.comp_add]
  simp only [pageWeight, h]
  rw [← add_mul]
  refine congrArg (· * _) ((congrArg (fun M => segPairing _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => M) 0 _ _
    _ _) (rowMate_add hγ cr _ _ _ _ _)).trans ?_)
  simp only [couponWeight, pairingIn, segPairing, segWeight, slotsHom]
  simp

/-- The weight of a coupon sees the slits of its strands only. -/
theorem pageWeight_congr_slits {m m' : ∀ a, SlitMap R (V a)} (h : ∀ a ∈ r ++ r', m a.2 = m' a.2)
    (f : rowObj (Crossing.structure' hγ.anchor cr) V r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V r')
    (χ : Bool → couponPage n → R.Label) (s : Bool → couponPage n → ℕ) :
    pageWeight hγ cr m f hn χ s = pageWeight hγ cr m' f hn χ s := by
  have hrow : ∀ l : List (G × ι), (∀ a ∈ l, m a.2 = m' a.2) →
      ∃ l' : List (G × {a // m a = m' a}), l = l'.map (Prod.map id Subtype.val) := fun l hl =>
    ⟨l.pmap (fun a h => (a.1, ⟨a.2, h⟩)) hl, by simp [List.map_pmap]⟩
  obtain ⟨q, rfl⟩ := hrow r fun a ha => h a (List.mem_append_left _ ha)
  obtain ⟨q', rfl⟩ := hrow r' fun a ha => h a (List.mem_append_right _ ha)
  have e := rowObj_map (Crossing.structure' hγ.anchor cr) V (Subtype.val : {a // m a = m' a} → ι)
  have hf : f ≍ eqToHom (e q).symm ≫ f ≫ eqToHom (e q') := by
    simp
  rw [pageWeight_rename hγ cr Subtype.val rfl (fun _ => HEq.rfl) rfl rfl hf hn χ s,
    pageWeight_rename hγ cr (m := m') Subtype.val rfl (fun _ => HEq.rfl) rfl rfl hf hn χ s]
  exact congrArg (fun m => pageWeight hγ cr m _ hn χ s) (funext fun a => a.2)

variable {K : Type*} [Fintype K] {m} {m' : K → ∀ a, SlitMap R (V a)} {x y : G × ι}
  {r₁ r₂ : List (G × ι)}
  (h : ((Crossing.structure' hγ.anchor cr).action.F x.1).obj (V x.2) ⟶
    ((Crossing.structure' hγ.anchor cr).action.F y.1).obj (V y.2))

/-- **A morphism at one strand last**, by slits for the colour of the strand before it. -/
theorem pageWeight_comp_placeHom (hm : ∀ κ a, a ≠ x.2 → m' κ a = m a)
    (hK : ∑ κ, (m' κ x.2).p ≫ (m' κ x.2).q = 𝟙 (V x.2))
    (hr : ∀ a ∈ r ++ (r₁ ++ y :: r₂), a.2 ≠ x.2)
    (f : rowObj (Crossing.structure' hγ.anchor cr) V r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V (r₁ ++ x :: r₂))
    (χ : Bool → couponPage n → R.Label) (s : Bool → couponPage n → ℕ) :
    pageWeight hγ cr m (f ≫ placeHom _ V r₂ h r₁) hn χ s =
      ∑ κ, cellsWeight hγ cr
        (slitHom hγ cr (m' κ) f ≫ placeHom _ _ r₂ (strandSlit hγ cr (m' κ) h) r₁)
        (χ false (pageSide hn ⟨0, hn⟩ 0 0 2))
        (χ false (pageSide hn ⟨n - 1, Nat.sub_one_lt hn.ne'⟩ 3 0 2))
        (pageCells hn (χ true) (s true)) (pageCells hn (χ false) (s false)) := by
  have e : f ≫ placeHom (Crossing.structure' hγ.anchor cr) V r₂ h r₁ =
      ∑ κ, f ≫ placeHom _ V r₂ (((Crossing.structure' hγ.anchor cr).action.F x.1).map
        ((m' κ x.2).p ≫ (m' κ x.2).q) ≫ h) r₁ := by
    rw [← Preadditive.comp_sum, ← placeHom_sum, ← Preadditive.sum_comp, ← map_action_sum, hK,
      CategoryTheory.Functor.map_id, Category.id_comp]
  rw [e, pageWeight_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [pageWeight_congr_slits hγ cr hn (m' := m' κ) (fun a ha => (hm κ _ (hr a ha)).symm),
    ← slitHom_comp_placeHom]
  rfl

/-- **A morphism at one strand first**, by slits for the colour of the strand after it. -/
theorem pageWeight_placeHom_comp (hm : ∀ κ a, a ≠ y.2 → m' κ a = m a)
    (hK : ∑ κ, (m' κ y.2).p ≫ (m' κ y.2).q = 𝟙 (V y.2))
    (hr : ∀ a ∈ (r₁ ++ x :: r₂) ++ r, a.2 ≠ y.2)
    (f : rowObj (Crossing.structure' hγ.anchor cr) V (r₁ ++ y :: r₂) ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V r)
    (χ : Bool → couponPage n → R.Label) (s : Bool → couponPage n → ℕ) :
    pageWeight hγ cr m (placeHom _ V r₂ h r₁ ≫ f) hn χ s =
      ∑ κ, cellsWeight hγ cr
        (placeHom _ _ r₂ (strandSlit hγ cr (m' κ) h) r₁ ≫ slitHom hγ cr (m' κ) f)
        (χ false (pageSide hn ⟨0, hn⟩ 0 0 2))
        (χ false (pageSide hn ⟨n - 1, Nat.sub_one_lt hn.ne'⟩ 3 0 2))
        (pageCells hn (χ true) (s true)) (pageCells hn (χ false) (s false)) := by
  have e : placeHom (Crossing.structure' hγ.anchor cr) V r₂ h r₁ ≫ f =
      ∑ κ, placeHom _ V r₂ (h ≫ ((Crossing.structure' hγ.anchor cr).action.F y.1).map
        ((m' κ y.2).p ≫ (m' κ y.2).q)) r₁ ≫ f := by
    rw [← Preadditive.sum_comp, ← placeHom_sum, ← Preadditive.comp_sum, ← map_action_sum, hK,
      CategoryTheory.Functor.map_id, Category.comp_id]
  rw [e, pageWeight_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [pageWeight_congr_slits hγ cr hn (m' := m' κ) (fun a ha => (hm κ _ (hr a ha)).symm),
    ← slitHom_placeHom_comp]
  rfl

end Sum

end FurtherTheorems.GraphHQFT

end
