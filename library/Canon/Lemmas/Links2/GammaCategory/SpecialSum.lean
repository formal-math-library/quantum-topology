/-
The Γ-category of a symmetric monoidal category is special.
-/
import Canon.Lemmas.HigherCat.GammaDiagramMonoidal
import Canon.Lemmas.Links2.GammaCategory.SumDiagram
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The Γ-category of a symmetric monoidal category is special

A sum diagram over `⟨m⟩` in a symmetric monoidal category is determined, up to a unique isomorphism,
by its objects at the `m` elements, and these can be chosen freely; so can the values of a morphism
at the elements.

## Main results

* `Published2.SumDiagram.exists_hom`: a morphism with given values at the elements.
* `Published2.SumDiagram.exists_obj`: a sum diagram with given objects at the elements.
* `Published2.SumDiagram.segalDiagram_gammaCategory`: the Γ-category is special.
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat

namespace Published2.SumDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {m : ℕ}

section Hom

variable {X Y : SumDiagram C m} {S T U ST TU V : Index m}

/-- Morphisms at three disjoint sets and at their unions: if they respect three of the four tensor
products, they respect the last one. -/
theorem sum_square (h₁ : S.IsSum T ST) (h₂ : ST.IsSum U V) (h₃ : T.IsSum U TU) (h₄ : S.IsSum TU V)
    {a : X.obj S ⟶ Y.obj S} {b : X.obj T ⟶ Y.obj T} {c : X.obj U ⟶ Y.obj U}
    {ab : X.obj ST ⟶ Y.obj ST} {bc : X.obj TU ⟶ Y.obj TU} {w : X.obj V ⟶ Y.obj V}
    (e₁ : (X.sum h₁).hom ≫ ab = (a ⊗ₘ b) ≫ (Y.sum h₁).hom)
    (e₂ : (X.sum h₂).hom ≫ w = (ab ⊗ₘ c) ≫ (Y.sum h₂).hom)
    (e₃ : (X.sum h₃).hom ≫ bc = (b ⊗ₘ c) ≫ (Y.sum h₃).hom) :
    (X.sum h₄).hom ≫ w = (a ⊗ₘ bc) ≫ (Y.sum h₄).hom := by
  rw [← cancel_epi (X.obj S ◁ (X.sum h₃).hom), ← cancel_epi (α_ _ _ _).hom]
  have e := X.sum_assoc h₁ h₂ h₃ h₄
  have e' := Y.sum_assoc h₁ h₂ h₃ h₄
  calc _ = (X.sum h₁).hom ▷ X.obj U ≫ (X.sum h₂).hom ≫ w := by
        simp only [← Category.assoc, e]
    _ = (((X.sum h₁).hom ≫ ab) ⊗ₘ c) ≫ (Y.sum h₂).hom := by
        rw [e₂, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = ((a ⊗ₘ b) ⊗ₘ c) ≫ (Y.sum h₁).hom ▷ Y.obj U ≫ (Y.sum h₂).hom := by
        rw [e₁, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = (α_ _ _ _).hom ≫ (a ⊗ₘ ((X.sum h₃).hom ≫ bc)) ≫ (Y.sum h₄).hom := by
        rw [e', associator_naturality_assoc, e₃, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          Category.comp_id]
    _ = _ := by rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- Morphisms that respect the tensor product of two objects respect it in the other order. -/
theorem sum_square_symm (h : S.IsSum T U) {a : X.obj S ⟶ Y.obj S} {b : X.obj T ⟶ Y.obj T}
    {c : X.obj U ⟶ Y.obj U} (e : (X.sum h).hom ≫ c = (a ⊗ₘ b) ≫ (Y.sum h).hom) :
    (X.sum h.symm).hom ≫ c = (b ⊗ₘ a) ≫ (Y.sum h.symm).hom := by
  rw [← X.sum_comm h.symm h, ← Y.sum_comm h.symm h, Category.assoc, e,
    BraidedCategory.braiding_naturality_assoc]

/-- A morphism respects the tensor product with the object at the empty set. -/
theorem sum_square_empty (a : X.obj S ⟶ Y.obj S) (h : S.IsSum .empty S) :
    (X.sum h).hom ≫ a =
      (a ⊗ₘ eqToHom (X.obj_empty.trans Y.obj_empty.symm)) ≫ (Y.sum h).hom := by
  rw [X.sum_empty, Y.sum_empty, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    eqToHom_trans, Category.comp_id, Category.assoc, ← rightUnitor_naturality, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]

/-- The set without an element. -/
def Index.erase (S : Index m) (i : Fin m) : Index m :=
  ⟨(S.1 : Set (Fin (m + 1))) \ {i.succ}, fun h => S.2 h.1⟩

/-- A set is the union of the set without an element and the set of this element. -/
theorem Index.isSum_erase {S : Index m} {i : Fin m} (h : i.succ ∈ S.1) :
    (S.erase i).IsSum (elements {i}) S := by
  rw [Index.IsSum, elements_singleton_val]
  exact ⟨Set.disjoint_sdiff_left, Set.sdiff_union_of_subset (Set.singleton_subset_iff.2 h)⟩

/-- **Morphisms of sum diagrams** can have any values at the sets with one element. -/
theorem exists_hom (g : ∀ i, X.obj (elements {i}) ⟶ Y.obj (elements {i})) :
    ∃ f : X ⟶ Y, ∀ i, f.1 (elements {i}) = g i := by
  classical
  -- the values at the subsets of a set
  let p (V : Index m) : Prop := ∃ f : ∀ S : Index m, S.1 ⊆ V.1 → (X.obj S ⟶ Y.obj S),
    (∀ h, f .empty h = eqToHom (X.obj_empty.trans Y.obj_empty.symm)) ∧
      (∀ i h, f (elements {i}) h = g i) ∧ ∀ {S T U} (h : S.IsSum T U) (hS hT hU),
        (X.sum h).hom ≫ f U hU = (f S hS ⊗ₘ f T hT) ≫ (Y.sum h).hom
  suffices H : ∀ V, p V by
    obtain ⟨f, h₀, h₁, h₂⟩ := H ⟨{0}ᶜ, fun h => h rfl⟩
    have hV (S : Index m) : S.1 ⊆ {0}ᶜ := fun i hi h => S.2 (h ▸ hi)
    exact ⟨⟨fun S => f S (hV S), h₀ _, fun h => h₂ h _ _ _⟩, fun i => h₁ i _⟩
  refine induction_elements ?_ fun i V V' hV ⟨f, h₀, h₁, h₂⟩ => ?_
  · have e {S : Index m} (h : S.1 ⊆ (Index.empty : Index m).1) : S = .empty :=
      Subtype.ext (Set.subset_empty_iff.1 h)
    refine ⟨fun S h => eqToHom (by rw [e h, X.obj_empty, Y.obj_empty]), fun _ => rfl,
      fun i h => ?_, fun {S T U} h hS hT hU => ?_⟩
    · rw [elements_singleton_val] at h
      exact (h rfl).elim
    · obtain rfl := e hS
      obtain rfl := e hT
      obtain rfl := e hU
      exact sum_square_empty _ h
  rw [Index.IsSum, elements_singleton_val] at hV
  have hiV : i.succ ∉ V.1 := Set.disjoint_singleton_left.1 hV.1
  have hV₀ {S : Index m} (h : S.1 ⊆ V'.1) (hi : i.succ ∉ S.1) : S.1 ⊆ V.1 := fun j hj =>
    ((hV.2.symm ▸ h hj : j ∈ {i.succ} ∪ V.1)).resolve_left fun e => hi (e ▸ hj)
  have hV₁ {S : Index m} (h : S.1 ⊆ V'.1) : (S.erase i).1 ⊆ V.1 :=
    hV₀ (fun j hj => h hj.1) fun h => h.2 rfl
  let f' (S : Index m) (h : S.1 ⊆ V'.1) : X.obj S ⟶ Y.obj S :=
    if hi : i.succ ∈ S.1 then (X.sum (Index.isSum_erase hi)).inv ≫
      (f (S.erase i) (hV₁ h) ⊗ₘ g i) ≫ (Y.sum (Index.isSum_erase hi)).hom else f S (hV₀ h hi)
  have hA {S : Index m} (h : S.1 ⊆ V'.1) (hi : i.succ ∉ S.1) : f' S h = f S (hV₀ h hi) :=
    dif_neg hi
  have hB {S : Index m} (h : S.1 ⊆ V'.1) (hi : i.succ ∈ S.1) :
      (X.sum (Index.isSum_erase hi)).hom ≫ f' S h =
        (f (S.erase i) (hV₁ h) ⊗ₘ g i) ≫ (Y.sum (Index.isSum_erase hi)).hom := by
    rw [show f' S h = _ from dif_pos hi, Iso.hom_inv_id_assoc]
  have key {S T U : Index m} (h : S.IsSum T U) (hS hT hU) (hi : i.succ ∈ T.1) :
      (X.sum h).hom ≫ f' U hU = (f' S hS ⊗ₘ f' T hT) ≫ (Y.sum h).hom := by
    have hi' : i.succ ∉ S.1 := fun hi' => Set.disjoint_left.1 h.1 hi' hi
    have hiU : i.succ ∈ U.1 := h.2 ▸ Or.inr hi
    have h₀ : S.IsSum (T.erase i) (U.erase i) := by
      refine ⟨h.1.mono_right Set.sdiff_subset, ?_⟩
      change S.1 ∪ T.1 \ {i.succ} = U.1 \ {i.succ}
      rw [← h.2, Set.union_sdiff_distrib, Set.sdiff_singleton_eq_self hi']
    rw [hA hS hi']
    exact sum_square h₀ (Index.isSum_erase hiU) (Index.isSum_erase hi) h (h₂ h₀ _ _ _) (hB hU hiU)
      (hB hT hi)
  refine ⟨f', fun h => (hA h id).trans (h₀ _), fun j h => ?_, fun {S T U} h hS hT hU => ?_⟩
  · by_cases hj : i.succ ∈ (elements {j}).1
    · obtain rfl : i = j := by
        rw [elements_singleton_val] at hj
        exact Fin.succ_injective m hj
      have H {E : Index m} (e : E.IsSum (elements {i}) (elements {i})) (hE : E.1 ⊆ V.1)
          (h : E = .empty) : (X.sum e).hom ≫ g i = (f E hE ⊗ₘ g i) ≫ (Y.sum e).hom := by
        subst h
        rw [h₀]
        exact sum_square_symm e.symm (sum_square_empty (g i) e.symm)
      rw [← cancel_epi (X.sum (Index.isSum_erase hj)).hom, hB h hj]
      refine (H _ _ (Subtype.ext ?_)).symm
      change (elements {i}).1 \ {i.succ} = ∅
      rw [elements_singleton_val, sdiff_self]
      rfl
    · exact (hA h hj).trans (h₁ j _)
  · by_cases hiT : i.succ ∈ T.1
    · exact key h hS hT hU hiT
    · by_cases hiS : i.succ ∈ S.1
      · exact sum_square_symm h.symm (key h.symm hT hS hU hiS)
      · have hiU : i.succ ∉ U.1 := h.2 ▸ fun h => h.elim hiS hiT
        rw [hA hS hiS, hA hT hiT, hA hU hiU]
        exact h₂ h _ _ _

end Hom

section Cone

variable (c : C)

/-- An object, or its tensor product with `c`. -/
def coneObj (A : C) : Bool → C
  | false => A
  | true => A ⊗ c

/-- Truth values of which at most one is true, with their sum. -/
abbrev IsBoolSum (a b d : Bool) : Prop := (a && b) = false ∧ (a || b) = d

/-- The tensor product of two objects of which one at most has the factor `c`. -/
def coneSum {A B D : C} (e : A ⊗ B ≅ D) : ∀ {a b d : Bool}, IsBoolSum a b d →
    (coneObj c A a ⊗ coneObj c B b ≅ coneObj c D d)
  | false, false, false, _ => e
  | false, true, true, _ => (α_ A B c).symm ≪≫ whiskerRightIso e c
  | true, false, true, _ => α_ A c B ≪≫ whiskerLeftIso A (β_ c B) ≪≫ (α_ A B c).symm ≪≫
      whiskerRightIso e c

variable {c} {A B D AB BD V : C}

/-- The tensor products respect the exchange. -/
theorem coneSum_comm {e : A ⊗ B ≅ D} {e' : B ⊗ A ≅ D} (h : (β_ A B).hom ≫ e'.hom = e.hom)
    {a b d : Bool} (hs : IsBoolSum a b d) (hs' : IsBoolSum b a d) :
    (β_ (coneObj c A a) (coneObj c B b)).hom ≫ (coneSum c e' hs').hom = (coneSum c e hs).hom := by
  rcases a with _ | _ <;> rcases b with _ | _ <;> rcases d with _ | _
  · exact h
  · exact absurd hs.2 (by decide)
  · exact absurd hs.2 (by decide)
  · change (β_ A (B ⊗ c)).hom ≫ (α_ B c A).hom ≫ B ◁ (β_ c A).hom ≫ (α_ B A c).inv ≫ e'.hom ▷ c =
      (α_ A B c).inv ≫ e.hom ▷ c
    rw [← h, SymmetricCategory.braiding_swap_eq_inv_braiding A c]
    simp
  · exact absurd hs.2 (by decide)
  · change (β_ (A ⊗ c) B).hom ≫ (α_ B A c).inv ≫ e'.hom ▷ c =
      (α_ A c B).hom ≫ A ◁ (β_ c B).hom ≫ (α_ A B c).inv ≫ e.hom ▷ c
    rw [← h]
    simp
  · exact absurd hs.1 (by decide)
  · exact absurd hs.1 (by decide)

/-- The tensor products respect the associativity. -/
theorem coneSum_assoc {e₁ : A ⊗ B ≅ AB} {e₂ : AB ⊗ D ≅ V} {e₃ : B ⊗ D ≅ BD} {e₄ : A ⊗ BD ≅ V}
    (h : e₁.hom ▷ D ≫ e₂.hom = (α_ A B D).hom ≫ A ◁ e₃.hom ≫ e₄.hom) {a b d ab bd w : Bool}
    (h₁ : IsBoolSum a b ab) (h₂ : IsBoolSum ab d w) (h₃ : IsBoolSum b d bd)
    (h₄ : IsBoolSum a bd w) :
    (coneSum c e₁ h₁).hom ▷ coneObj c D d ≫ (coneSum c e₂ h₂).hom =
      (α_ _ _ _).hom ≫ coneObj c A a ◁ (coneSum c e₃ h₃).hom ≫ (coneSum c e₄ h₄).hom := by
  obtain ⟨h₁, rfl⟩ := h₁
  obtain ⟨h₂, rfl⟩ := h₂
  obtain ⟨h₃, rfl⟩ := h₃
  rcases a with _ | _ <;> rcases b with _ | _ <;> rcases d with _ | _
  · exact h
  · change e₁.hom ▷ (D ⊗ c) ≫ (α_ AB D c).inv ≫ e₂.hom ▷ c =
      (α_ A B (D ⊗ c)).hom ≫ A ◁ ((α_ B D c).inv ≫ e₃.hom ▷ c) ≫ (α_ A BD c).inv ≫ e₄.hom ▷ c
    calc _ = (α_ (A ⊗ B) D c).inv ≫ (e₁.hom ▷ D ≫ e₂.hom) ▷ c := by monoidal
      _ = _ := by rw [h]; monoidal
  · change ((α_ A B c).inv ≫ e₁.hom ▷ c) ▷ D ≫ (α_ AB c D).hom ≫ AB ◁ (β_ c D).hom ≫
        (α_ AB D c).inv ≫ e₂.hom ▷ c =
      (α_ A (B ⊗ c) D).hom ≫ A ◁ ((α_ B c D).hom ≫ B ◁ (β_ c D).hom ≫ (α_ B D c).inv ≫
        e₃.hom ▷ c) ≫ (α_ A BD c).inv ≫ e₄.hom ▷ c
    calc _ = (α_ A B c).inv ▷ D ≫ (α_ (A ⊗ B) c D).hom ≫ (A ⊗ B) ◁ (β_ c D).hom ≫
          (α_ (A ⊗ B) D c).inv ≫ (e₁.hom ▷ D ≫ e₂.hom) ▷ c := by
          simp only [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
            ← whisker_exchange_assoc, associator_inv_naturality_left_assoc]
      _ = _ := by rw [h]; monoidal
  · exact absurd h₃ (by decide)
  · change ((α_ A c B).hom ≫ A ◁ (β_ c B).hom ≫ (α_ A B c).inv ≫ e₁.hom ▷ c) ▷ D ≫
        (α_ AB c D).hom ≫ AB ◁ (β_ c D).hom ≫ (α_ AB D c).inv ≫ e₂.hom ▷ c =
      (α_ (A ⊗ c) B D).hom ≫ (A ⊗ c) ◁ e₃.hom ≫ (α_ A c BD).hom ≫ A ◁ (β_ c BD).hom ≫
        (α_ A BD c).inv ≫ e₄.hom ▷ c
    calc _ = (α_ A c B).hom ▷ D ≫ (A ◁ (β_ c B).hom) ▷ D ≫ (α_ A B c).inv ▷ D ≫
          (α_ (A ⊗ B) c D).hom ≫ (A ⊗ B) ◁ (β_ c D).hom ≫ (α_ (A ⊗ B) D c).inv ≫
            (e₁.hom ▷ D ≫ e₂.hom) ▷ c := by
          simp only [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
            ← whisker_exchange_assoc, associator_inv_naturality_left_assoc]
      _ = (α_ (A ⊗ c) B D).hom ≫ (α_ A c (B ⊗ D)).hom ≫ A ◁ (β_ c (B ⊗ D)).hom ≫
          (α_ A (B ⊗ D) c).inv ≫ (A ◁ e₃.hom) ▷ c ≫ e₄.hom ▷ c := by
          rw [h, BraidedCategory.braiding_tensor_right_hom]
          monoidal
      _ = _ := by
        simp only [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
          BraidedCategory.braiding_naturality_right]
        simp
  · exact absurd h₂ (by decide)
  · exact absurd h₁ (by decide)
  · exact absurd h₁ (by decide)

/-- The tensor products respect the unit. -/
theorem coneSum_unit {Z : C} (hZ : Z = 𝟙_ C) {e : A ⊗ Z ≅ A}
    (he : e.hom = A ◁ eqToHom hZ ≫ (ρ_ A).hom) {a z : Bool} (hz : z = false)
    (h : IsBoolSum a z a) (h' : coneObj c Z z = 𝟙_ C) :
    (coneSum c e h).hom = coneObj c A a ◁ eqToHom h' ≫ (ρ_ (coneObj c A a)).hom := by
  subst hz hZ
  rcases a with _ | _
  · exact he
  · change (α_ A c (𝟙_ C)).hom ≫ A ◁ (β_ c (𝟙_ C)).hom ≫ (α_ A (𝟙_ C) c).inv ≫ e.hom ▷ c =
      (A ⊗ c) ◁ 𝟙 _ ≫ (ρ_ (A ⊗ c)).hom
    rw [he]
    simp

/-- The elements of a set other than the last one. -/
def Index.low (S : Index (m + 1)) : Index m := ⟨Fin.castSucc ⁻¹' S.1, S.2⟩

open Classical in
/-- Whether a set contains the last element. -/
noncomputable def Index.top (S : Index (m + 1)) : Bool := decide (Fin.last (m + 1) ∈ S.1)

/-- The empty set does not contain the last element. -/
theorem Index.top_empty : (Index.empty : Index (m + 1)).top = false :=
  @decide_eq_false _ (Classical.propDecidable _) id

/-- The elements other than the last one of a union of disjoint sets. -/
theorem Index.IsSum.low {S T U : Index (m + 1)} (h : S.IsSum T U) : S.low.IsSum T.low U.low :=
  ⟨h.1.preimage _, congrArg (Fin.castSucc ⁻¹' ·) h.2⟩

/-- The last element is in a union of disjoint sets when it is in one of them. -/
theorem Index.IsSum.top {S T U : Index (m + 1)} (h : S.IsSum T U) :
    IsBoolSum S.top T.top U.top := by
  have h₁ (hS : Fin.last (m + 1) ∈ S.1) : Fin.last (m + 1) ∉ T.1 := Set.disjoint_left.1 h.1 hS
  have h₂ : Fin.last (m + 1) ∈ U.1 ↔ Fin.last (m + 1) ∈ S.1 ∨ Fin.last (m + 1) ∈ T.1 :=
    (Set.ext_iff.1 h.2 _).symm
  by_cases hS : Fin.last (m + 1) ∈ S.1 <;> simp_all [Index.top, IsBoolSum]

/-- A sum diagram with one object more. -/
noncomputable def cone (X : SumDiagram C m) (c : C) : SumDiagram C (m + 1) where
  obj S := coneObj c (X.obj S.low) S.top
  sum h := coneSum c (X.sum h.low) h.top
  obj_empty := by
    rw [Index.top_empty]
    exact X.obj_empty
  sum_empty h := coneSum_unit X.obj_empty (X.sum_empty h.low) Index.top_empty h.top _
  sum_comm h h' := coneSum_comm (X.sum_comm h.low h'.low) h.top h'.top
  sum_assoc h₁ h₂ h₃ h₄ := coneSum_assoc (X.sum_assoc h₁.low h₂.low h₃.low h₄.low) h₁.top h₂.top
    h₃.top h₄.top

/-- **Sum diagrams** exist with any objects at the sets with one element. -/
theorem exists_obj (c : Fin m → C) :
    ∃ X : SumDiagram C m, ∀ i, Nonempty (X.obj (elements {i}) ≅ c i) := by
  induction m with
  | zero => exact ⟨unit C 0, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨X, hX⟩ := ih fun i => c i.castSucc
    have e {A B : C} {a b : Bool} (h : A = B) (h' : a = b) :
        coneObj (c (Fin.last m)) A a = coneObj (c (Fin.last m)) B b := h ▸ h' ▸ rfl
    refine ⟨X.cone (c (Fin.last m)), Fin.lastCases ?_ fun i => ?_⟩
    · have h : (elements {Fin.last m}).low = .empty := Subtype.ext <| by
        change Fin.castSucc ⁻¹' (elements {Fin.last m}).1 = ∅
        rw [elements_singleton_val, Fin.succ_last]
        exact Set.eq_empty_iff_forall_notMem.2 fun j hj => (Fin.castSucc_lt_last j).ne hj
      have h' : (elements {Fin.last m}).top = true := by
        rw [Index.top, elements_singleton_val]
        simp
      exact ⟨eqToIso (e ((congrArg X.obj h).trans X.obj_empty) h') ≪≫ λ_ _⟩
    · have h : (elements {i.castSucc}).low = elements {i} := Subtype.ext <| by
        change Fin.castSucc ⁻¹' (elements {i.castSucc}).1 = _
        rw [elements_singleton_val, elements_singleton_val, Fin.succ_castSucc]
        exact Set.ext fun j => (Fin.castSucc_injective _).eq_iff
      have h' : (elements {i.castSucc}).top = false := by
        rw [Index.top, elements_singleton_val, Fin.succ_castSucc]
        exact @decide_eq_false _ (Classical.propDecidable _) (Fin.castSucc_lt_last i.succ).ne'
      exact ⟨eqToIso (e (congrArg X.obj h) h') ≪≫ (hX i).some⟩

end Cone

section Special

/-- Sum diagrams with isomorphic objects at the sets with one element are isomorphic. -/
theorem nonempty_iso {X Y : SumDiagram C m}
    (h : ∀ i, Nonempty (X.obj (elements {i}) ≅ Y.obj (elements {i}))) : Nonempty (X ≅ Y) := by
  obtain ⟨f, hf⟩ := exists_hom fun i => (h i).some.hom
  obtain ⟨g, hg⟩ := exists_hom fun i => (h i).some.inv
  exact ⟨⟨f, g,
    hom_ext_elements fun i => (congrArg₂ (· ≫ ·) (hf i) (hg i)).trans (Iso.hom_inv_id _),
    hom_ext_elements fun i => (congrArg₂ (· ≫ ·) (hg i) (hf i)).trans (Iso.inv_hom_id _)⟩⟩

/-- The elements of `⟨m⟩` that a Segal morphism keeps. -/
theorem pre_segalMorphism (β : Fin m) :
    (elements {0}).pre (SegalGamma.segalMorphism m β) = elements {β} := by
  refine Subtype.ext (Set.ext fun (j : Fin (m + 1)) => ?_)
  change (if j.val = β.succ.val then (1 : Fin 2) else 0) ∈ Fin.succ '' _ ↔ j ∈ Fin.succ '' _
  simp [Fin.ext_iff]

/-- **The Γ-category of a symmetric monoidal category is special.** -/
theorem segalDiagram_gammaCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : SegalDiagram (gammaCategory C) := fun m => by
  refine
    { faithful := ⟨fun {W W' f g} h => hom_ext_elements fun β => ?_⟩
      full := ⟨fun {W W'} u => ?_⟩
      essSurj := ⟨fun x => ?_⟩ }
  · have key {S : Index m} (hS : (elements {0}).pre (SegalGamma.segalMorphism m β) = S) :
        f.1 S = g.1 S := by
      subst hS
      exact congrFun (congrArg Subtype.val (congrFun h β)) (elements {0})
    exact key (pre_segalMorphism β)
  · have key (β : Fin m) {S : Index m}
        (hS : (elements {0}).pre (SegalGamma.segalMorphism m β) = S) :
        ∃ a : W.obj S ⟶ W'.obj S, ∀ f : W ⟶ W', f.1 S = a →
          (gammaPr (gammaCategory C) (SegalGamma.segalMorphism m β)).map f = u β := by
      subst hS
      exact ⟨(u β).1 (elements {0}), fun f hf => hom_ext_elements fun i => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact hf⟩
    choose a ha using fun β => key β (pre_segalMorphism β)
    obtain ⟨f, hf⟩ := exists_hom a
    exact ⟨f, funext fun β => ha β f (hf β)⟩
  · obtain ⟨X, hX⟩ := exists_obj fun β => (x β).obj (elements {0})
    refine ⟨X, ⟨Pi.isoMk fun β => (nonempty_iso fun i => ?_).some⟩⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨eqToIso (congrArg X.obj (pre_segalMorphism β)) ≪≫ (hX β).some⟩

end Special

end Published2.SumDiagram
