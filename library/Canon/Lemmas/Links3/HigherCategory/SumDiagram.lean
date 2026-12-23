import Canon.Published3.HigherCategory.SumDiagram
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Sum diagrams in a symmetric monoidal category

A sum diagram in a symmetric monoidal category `C` over a finite pointed set `A` has an object for
each set of elements of `A` other than the base point, and isomorphisms from the tensor products of
the objects at two disjoint sets to the object at their union.  It is determined, up to isomorphism,
by its values at the sets with one element, and these values can be any objects of `C`.  So the
category of sum diagrams over `A` is equivalent to the category of families of objects.

## Main results

* `Published3.SumDiagrams.isEquivalence_pi'_value`: sum diagrams are families of objects.-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.SumDiagrams

section Swap

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The interchange of the first two factors. -/
def swap (Y x Z : C) : Y ⊗ (x ⊗ Z) ≅ x ⊗ (Y ⊗ Z) :=
  (α_ Y x Z).symm ≪≫ whiskerRightIso (β_ Y x) Z ≪≫ α_ x Y Z

/-- The braiding with a tensor product, moved past the first factor. -/
theorem braiding_right (Y x Z : C) :
    (β_ Y (x ⊗ Z)).hom ≫ (α_ x Z Y).hom = (swap Y x Z).hom ≫ x ◁ (β_ Y Z).hom := by
  simp [swap]

/-- The braiding of a tensor product with an object, moved past the first factor. -/
theorem braiding_left (x Y Z : C) :
    (β_ (x ⊗ Y) Z).hom ≫ (swap Z x Y).hom = (α_ x Y Z).hom ≫ x ◁ (β_ Y Z).hom := by
  simp [swap, ← comp_whiskerRight_assoc]

/-- The interchange of factors and the associativity. -/
theorem swap_assoc (Y x Z V : C) :
    (swap Y x Z).hom ▷ V ≫ (α_ x (Y ⊗ Z) V).hom ≫ x ◁ (α_ Y Z V).hom =
      (α_ Y (x ⊗ Z) V).hom ≫ Y ◁ (α_ x Z V).hom ≫ (swap Y x (Z ⊗ V)).hom := by
  simp [swap]

/-- The interchange of a factor with a tensor product. -/
theorem swap_tensor (Y Z x V : C) :
    (swap (Y ⊗ Z) x V).hom ≫ x ◁ (α_ Y Z V).hom =
      (α_ Y Z (x ⊗ V)).hom ≫ Y ◁ (swap Z x V).hom ≫ (swap Y x (Z ⊗ V)).hom := by
  simp [swap]

/-- The interchange is natural in the first factor. -/
theorem swap_naturality_left {Y Y' : C} (f : Y ⟶ Y') (x Z : C) :
    f ▷ (x ⊗ Z) ≫ (swap Y' x Z).hom = (swap Y x Z).hom ≫ x ◁ (f ▷ Z) := by
  simp [swap, ← comp_whiskerRight_assoc]

/-- The interchange is natural in the last factor. -/
theorem swap_naturality_right (Y x : C) {Z Z' : C} (f : Z ⟶ Z') :
    Y ◁ (x ◁ f) ≫ (swap Y x Z').hom = (swap Y x Z).hom ≫ x ◁ (Y ◁ f) := by
  simp only [swap, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]

end Swap

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {A : FinitePointed}

section Front

variable (x : C)

/-- The object `Y`, with a further factor `x` in front if `p` is true. -/
def front : Bool → C → C
  | true, Y => x ⊗ Y
  | false, Y => Y

/-- Sums with a further factor in front of at most one summand. -/
def frontAdd {Y Z W : C} (e : Y ⊗ Z ≅ W) : ∀ {p q r : Bool}, (p && q) = false → (p || q) = r →
    (front x p Y ⊗ front x q Z ≅ front x r W)
  | true, false, true, _, _ => α_ x Y Z ≪≫ whiskerLeftIso x e
  | false, true, true, _, _ => swap Y x Z ≪≫ whiskerLeftIso x e
  | false, false, false, _, _ => e

/-- The sums with a further factor respect the braiding. -/
theorem frontAdd_comm {Y Z W : C} {e : Y ⊗ Z ≅ W} {e' : Z ⊗ Y ≅ W}
    (he : (β_ Y Z).hom ≫ e'.hom = e.hom) : ∀ {p q r : Bool} (h : (p && q) = false)
      (h' : (q && p) = false) (hr : (p || q) = r) (hr' : (q || p) = r),
      (β_ (front x p Y) (front x q Z)).hom ≫ (frontAdd x e' h' hr').hom = (frontAdd x e h hr).hom
  | true, false, true, _, _, _, _ => by
    change (β_ (x ⊗ Y) Z).hom ≫ (swap Z x Y).hom ≫ x ◁ e'.hom = (α_ x Y Z).hom ≫ x ◁ e.hom
    rw [← Category.assoc, braiding_left, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, he]
  | false, true, true, _, _, _, _ => by
    change (β_ Y (x ⊗ Z)).hom ≫ (α_ x Z Y).hom ≫ x ◁ e'.hom = (swap Y x Z).hom ≫ x ◁ e.hom
    rw [← Category.assoc, braiding_right, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, he]
  | false, false, false, _, _, _, _ => he

/-- The sums with a further factor respect the associativity. -/
theorem frontAdd_assoc {Y Z V P Q W : C} {e₁ : Y ⊗ Z ≅ P} {e₂ : P ⊗ V ≅ W} {e₃ : Z ⊗ V ≅ Q}
    {e₄ : Y ⊗ Q ≅ W} (he : e₁.hom ▷ V ≫ e₂.hom = (α_ Y Z V).hom ≫ Y ◁ e₃.hom ≫ e₄.hom) :
    ∀ {p q r s t w : Bool} (h₁ : (p && q) = false) (hs : (p || q) = s) (h₂ : (s && r) = false)
      (hw : (s || r) = w) (h₃ : (q && r) = false) (ht : (q || r) = t) (h₄ : (p && t) = false)
      (hw' : (p || t) = w), (frontAdd x e₁ h₁ hs).hom ▷ front x r V ≫ (frontAdd x e₂ h₂ hw).hom =
        (α_ _ _ _).hom ≫ front x p Y ◁ (frontAdd x e₃ h₃ ht).hom ≫ (frontAdd x e₄ h₄ hw').hom
  | true, false, false, true, false, true, _, _, _, _, _, _, _, _ => by
    change ((α_ x Y Z).hom ≫ x ◁ e₁.hom) ▷ V ≫ (α_ x P V).hom ≫ x ◁ e₂.hom =
      (α_ (x ⊗ Y) Z V).hom ≫ (x ⊗ Y) ◁ e₃.hom ≫ (α_ x Y Q).hom ≫ x ◁ e₄.hom
    have h := congrArg (x ◁ ·) he
    simp only [MonoidalCategory.whiskerLeft_comp] at h
    simp [h]
  | false, true, false, true, true, true, _, _, _, _, _, _, _, _ => by
    change ((swap Y x Z).hom ≫ x ◁ e₁.hom) ▷ V ≫ (α_ x P V).hom ≫ x ◁ e₂.hom =
      (α_ Y (x ⊗ Z) V).hom ≫ Y ◁ ((α_ x Z V).hom ≫ x ◁ e₃.hom) ≫ (swap Y x Q).hom ≫ x ◁ e₄.hom
    have h := congrArg (x ◁ ·) he
    simp only [MonoidalCategory.whiskerLeft_comp] at h
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_middle_assoc, h, reassoc_of% swap_naturality_right Y x e₃.hom,
      reassoc_of% swap_assoc Y x Z V]
  | false, false, true, false, true, true, _, _, _, _, _, _, _, _ => by
    change e₁.hom ▷ (x ⊗ V) ≫ (swap P x V).hom ≫ x ◁ e₂.hom =
      (α_ Y Z (x ⊗ V)).hom ≫ Y ◁ ((swap Z x V).hom ≫ x ◁ e₃.hom) ≫ (swap Y x Q).hom ≫ x ◁ e₄.hom
    have h := congrArg (x ◁ ·) he
    simp only [MonoidalCategory.whiskerLeft_comp] at h
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% swap_naturality_left e₁.hom x V, h,
      reassoc_of% swap_naturality_right Y x e₃.hom, reassoc_of% swap_tensor Y Z x V]
  | false, false, false, false, false, false, _, _, _, _, _, _, _, _ => he

/-- The sums with a further factor respect the unit. -/
theorem frontAdd_unit {Y E : C} {e : Y ⊗ E ≅ Y} (hE : E = 𝟙_ C)
    (he : e.hom = Y ◁ eqToHom hE ≫ (ρ_ Y).hom) : ∀ {p q : Bool}, q = false →
      ∀ (h : (p && q) = false) (hr : (p || q) = p) (hE' : front x q E = 𝟙_ C),
      (frontAdd x e h hr).hom = front x p Y ◁ eqToHom hE' ≫ (ρ_ _).hom
  | true, false, _, _, _, _ => by
    subst hE
    change (α_ x Y _).hom ≫ x ◁ e.hom = (x ⊗ Y) ◁ 𝟙 (𝟙_ C) ≫ (ρ_ (x ⊗ Y)).hom
    simp [he]
  | false, false, _, _, _, _ => he

end Front

/-- The empty set of elements. -/
def emptySet : UnbasedSet A := ⟨∅, Set.notMem_empty _⟩

/-- The set with the one element `a`. -/
def single (a : A.obj.X) (ha : a ≠ A.obj.point) : UnbasedSet A := ⟨{a}, fun h => ha h.symm⟩

/-- The set without the element `b`. -/
def erase (b : A.obj.X) (S : UnbasedSet A) : UnbasedSet A := ⟨S.1 \ {b}, fun h => S.2 h.1⟩

open Classical in
/-- A sum diagram with the further summand `x` at the element `b`, in place of the one there. -/
noncomputable def cons (b : A.obj.X) (x : C) (X : SumDiagram C A) : SumDiagram C A :=
  have hE {E : UnbasedSet A} (h : E.1 = ∅) : (erase b E).1 = ∅ := by
    simp [erase, h]
  have hb {E : UnbasedSet A} (h : E.1 = ∅) : decide (b ∈ E.1) = false := by
    simp [h]
  have hX {E : UnbasedSet A} (h : E.1 = ∅) :
      front x (decide (b ∈ E.1)) (X.obj (erase b E)) = 𝟙_ C := by
    rw [hb h]
    exact X.obj_empty (hE h)
  { obj S := front x (decide (b ∈ S.1)) (X.obj (erase b S))
    sum {S T R} h hR := frontAdd x (X.sum (S := erase b S) (T := erase b T) (R := erase b R)
      (h.mono Set.sdiff_subset Set.sdiff_subset)
      (Set.union_sdiff_distrib.symm.trans (congrArg (· \ {b}) hR)))
      (by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not, ← not_and_or]
        exact fun h' => Set.disjoint_left.1 h h'.1 h'.2)
      (by
        rw [Bool.eq_iff_iff]
        simp [← hR])
    obj_empty := hX
    sum_empty h _ _ := frontAdd_unit x (X.obj_empty (hE h)) (X.sum_empty (hE h) _ _) (hb h) _ _ _
    sum_comm _ _ _ := frontAdd_comm x (X.sum_comm _ _ _) _ _ _ _
    sum_assoc _ _ _ _ _ _ _ _ := frontAdd_assoc x (X.sum_assoc _ _ _ _ _ _ _ _) _ _ _ _ _ _ _ _ }

variable (C A) in
/-- The sum diagram of units. -/
def units : SumDiagram C A where
  obj _ := 𝟙_ C
  sum _ _ := λ_ (𝟙_ C)
  obj_empty _ := rfl
  sum_empty _ _ _ := by simp [unitors_equal]
  sum_comm _ _ _ := by rw [braiding_leftUnitor, unitors_equal]
  sum_assoc _ _ _ _ _ _ _ _ := by monoidal

/-- Every family of objects is, up to isomorphism, the family of values of a sum diagram at the
one-element sets. -/
theorem exists_iso (x : A.obj.X → C) :
    ∃ X : SumDiagram C A, ∀ a ha, Nonempty (X.obj (single a ha) ≅ x a) := by
  classical
  have : Finite A.obj.X := A.property
  have := Fintype.ofFinite A.obj.X
  suffices H : ∀ s : Finset A.obj.X, ∃ X : SumDiagram C A, ∀ a ha, a ∈ s →
      Nonempty (X.obj (single a ha) ≅ x a) by
    obtain ⟨X, hX⟩ := H Finset.univ
    exact ⟨X, fun a ha => hX a ha (Finset.mem_univ a)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨units C A, fun a ha h => absurd h (Finset.notMem_empty a)⟩
  | insert b s hb ih =>
    obtain ⟨X, hX⟩ := ih
    refine ⟨cons b (x b) X, fun a ha h => ?_⟩
    rcases eq_or_ne a b with rfl | hab
    · have h₁ : decide (a ∈ (single a ha).1) = true := decide_eq_true rfl
      have h₂ : (erase a (single a ha)).1 = ∅ := Set.sdiff_self
      change Nonempty (front (x a) (decide (a ∈ (single a ha).1)) (X.obj (erase a _)) ≅ x a)
      rw [h₁, X.obj_empty h₂]
      exact ⟨ρ_ (x a)⟩
    · have h₁ : decide (b ∈ (single a ha).1) = false := decide_eq_false fun h => hab h.symm
      have h₂ : erase b (single a ha) = single a ha :=
        Subtype.ext (Set.sdiff_singleton_eq_self fun h => hab h.symm)
      change Nonempty (front (x b) (decide (b ∈ (single a ha).1)) (X.obj (erase b _)) ≅ x a)
      rw [h₁, h₂]
      exact hX a ha (Finset.mem_of_mem_insert_of_ne h hab)

section Hom

variable {X Y : SumDiagram C A}

/-- A set is the union of one of its elements and the others. -/
theorem single_union_erase {b : A.obj.X} (hb : b ≠ A.obj.point) {S : UnbasedSet A} (h : b ∈ S.1) :
    Disjoint (single b hb).1 (erase b S).1 ∧ (single b hb).1 ∪ (erase b S).1 = S.1 :=
  ⟨Set.disjoint_sdiff_right, Set.union_sdiff_cancel (Set.singleton_subset_iff.2 h)⟩

/-- A map of sum diagrams is determined by its values at the one-element sets. -/
theorem hom_ext {f g : X ⟶ Y} (h : ∀ a ha, f.app (single a ha) = g.app (single a ha)) : f = g := by
  classical
  have : Finite A.obj.X := A.property
  have := Fintype.ofFinite A.obj.X
  suffices H : ∀ (s : Finset A.obj.X) (S : UnbasedSet A), S.1 ⊆ s → f.app S = g.app S from
    SumDiagram.Hom.ext (funext fun S => H Finset.univ S (by simp))
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro S hS
    have hS' : S.1 = ∅ := Set.subset_empty_iff.1 (by simpa using hS)
    exact (f.app_empty hS').trans (g.app_empty hS').symm
  | insert b s hb ih =>
    intro S hS
    have hS' : (erase b S).1 ⊆ s := fun x hx => Finset.mem_of_mem_insert_of_ne (hS hx.1) hx.2
    by_cases hbS : b ∈ S.1
    · have hb' : b ≠ A.obj.point := fun h => S.2 (h ▸ hbS)
      obtain ⟨h1, h2⟩ := single_union_erase hb' hbS
      rw [← cancel_epi (X.sum h1 h2).hom, f.naturality, g.naturality, h, ih _ hS']
    · exact ih S fun x hx => Finset.mem_of_mem_insert_of_ne (hS hx) fun h => hbS (h ▸ hx)

/-- Maps between the values at the one-element sets extend to a map of sum diagrams. -/
theorem exists_hom (g : ∀ a ha, X.obj (single a ha) ⟶ Y.obj (single a ha)) :
    ∃ f : X ⟶ Y, ∀ a ha, f.app (single a ha) = g a ha := by
  classical
  have : Finite A.obj.X := A.property
  have := Fintype.ofFinite A.obj.X
  suffices H : ∀ s : Finset A.obj.X, ∃ f : ∀ S : UnbasedSet A, S.1 ⊆ s → (X.obj S ⟶ Y.obj S),
      (∀ {E : UnbasedSet A} (hE : E.1 = ∅) h,
        f E h = eqToHom ((X.obj_empty hE).trans (Y.obj_empty hE).symm)) ∧
      (∀ a ha h, f (single a ha) h = g a ha) ∧
      ∀ {S T R : UnbasedSet A} (h : Disjoint S.1 T.1) (hR : S.1 ∪ T.1 = R.1) (hS hT hR'),
        (X.sum h hR).hom ≫ f R hR' = (f S hS ⊗ₘ f T hT) ≫ (Y.sum h hR).hom by
    obtain ⟨f, h1, h2, h3⟩ := H Finset.univ
    exact ⟨⟨fun S => f S (by simp), fun h => h1 h _, fun h hR => h3 h hR _ _ _⟩,
      fun a ha => h2 a ha _⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have hE : ∀ S : UnbasedSet A, S.1 ⊆ ((∅ : Finset A.obj.X) : Set A.obj.X) → S.1 = ∅ :=
      fun S h => Set.subset_empty_iff.1 (by simpa using h)
    refine ⟨fun S h => eqToHom ((X.obj_empty (hE S h)).trans (Y.obj_empty (hE S h)).symm),
      fun _ _ => rfl, fun a ha h => absurd (h rfl) (by simp), fun {S T R} h hR hS hT hR' => ?_⟩
    obtain rfl : S = R := Subtype.ext ((hE S hS).trans (hE R hR').symm)
    rw [X.sum_empty (hE T hT) h hR, Y.sum_empty (hE T hT) h hR, MonoidalCategory.tensorHom_def,
      Category.assoc, Category.assoc, ← rightUnitor_naturality, whisker_exchange_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, eqToHom_trans]
  | insert b s hb ih =>
    obtain ⟨f, h1, h2, h3⟩ := ih
    have hs : ∀ {S : UnbasedSet A}, S.1 ⊆ (insert b s : Finset A.obj.X) → b ∉ S.1 → S.1 ⊆ s :=
      fun hS h x hx => Finset.mem_of_mem_insert_of_ne (hS hx) fun h' => h (h' ▸ hx)
    by_cases hbp : b = A.obj.point
    · have hn : ∀ S : UnbasedSet A, b ∉ S.1 := fun S => hbp ▸ S.2
      exact ⟨fun S hS => f S (hs hS (hn S)), fun h _ => h1 h _, fun a ha h => h2 a ha _,
        fun h hR hS hT hR' => h3 h hR _ _ _⟩
    have hs' : ∀ {S : UnbasedSet A}, S.1 ⊆ (insert b s : Finset A.obj.X) → (erase b S).1 ⊆ s :=
      fun hS => hs (Set.sdiff_subset.trans hS) fun h => h.2 rfl
    obtain ⟨f', hf, hf'⟩ : ∃ f' : ∀ S : UnbasedSet A, S.1 ⊆ (insert b s : Finset A.obj.X) →
        (X.obj S ⟶ Y.obj S), (∀ {S : UnbasedSet A} (hS) (h : b ∈ S.1),
          (X.sum (single_union_erase hbp h).1 (single_union_erase hbp h).2).hom ≫ f' S hS =
            (g b hbp ⊗ₘ f (erase b S) (hs' hS)) ≫
              (Y.sum (single_union_erase hbp h).1 (single_union_erase hbp h).2).hom) ∧
        ∀ {S : UnbasedSet A} (hS) (h : b ∉ S.1), f' S hS = f S (hs hS h) :=
      ⟨fun S hS => if h : b ∈ S.1 then
          (X.sum (single_union_erase hbp h).1 (single_union_erase hbp h).2).inv ≫
            (g b hbp ⊗ₘ f (erase b S) (hs' hS)) ≫
              (Y.sum (single_union_erase hbp h).1 (single_union_erase hbp h).2).hom
        else f S (hs hS h), fun hS h => by simp [h], fun hS h => by simp [h]⟩
    have hk : ∀ {S T R : UnbasedSet A} (h : Disjoint S.1 T.1) (hR : S.1 ∪ T.1 = R.1) (hS hT hR'),
        b ∈ S.1 → (X.sum h hR).hom ≫ f' R hR' = (f' S hS ⊗ₘ f' T hT) ≫ (Y.sum h hR).hom := by
      intro S T R h hR hS hT hR' hbS
      have hbT : b ∉ T.1 := fun h' => Set.disjoint_left.1 h hbS h'
      have hbR : b ∈ R.1 := hR ▸ Or.inl hbS
      have hd : Disjoint (erase b S).1 T.1 := h.mono_left Set.sdiff_subset
      have hu : (erase b S).1 ∪ T.1 = (erase b R).1 := by
        simp only [erase, ← hR, Set.union_sdiff_distrib, Set.sdiff_singleton_eq_self hbT]
      obtain ⟨hS1, hS2⟩ := single_union_erase hbp hbS
      obtain ⟨hR1, hR2⟩ := single_union_erase hbp hbR
      rw [← cancel_epi ((X.sum hS1 hS2).hom ▷ X.obj T), ← Category.assoc,
        X.sum_assoc hS1 hS2 h hR hd hu hR1 hR2, Category.assoc, Category.assoc, hf hR' hbR,
        hf' hT hbT]
      have e₁ : (X.sum hS1 hS2).hom ▷ X.obj T ≫ (f' S hS ⊗ₘ f T (hs hT hbT)) =
          ((g b hbp ⊗ₘ f (erase b S) (hs' hS)) ⊗ₘ f T (hs hT hbT)) ≫
            (Y.sum hS1 hS2).hom ▷ Y.obj T := by
        rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
          Category.id_comp, hf hS hbS, ← MonoidalCategory.tensorHom_id,
          MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
      have e₂ : X.obj (single b hbp) ◁ (X.sum hd hu).hom ≫ (g b hbp ⊗ₘ f (erase b R) (hs' hR')) =
          (g b hbp ⊗ₘ (f (erase b S) (hs' hS) ⊗ₘ f T (hs hT hbT))) ≫
            Y.obj (single b hbp) ◁ (Y.sum hd hu).hom := by
        rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
          Category.id_comp, h3 hd hu (hs' hS) (hs hT hbT) (hs' hR'),
          ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
          Category.comp_id]
      rw [reassoc_of% e₁, reassoc_of% e₂, Y.sum_assoc hS1 hS2 h hR hd hu hR1 hR2,
        associator_naturality_assoc]
    refine ⟨f', fun {E} hE h => (hf' h (hE ▸ Set.notMem_empty b)).trans (h1 hE _), fun a ha h => ?_,
      fun {S T R} h hR hS hT hR' => ?_⟩
    · by_cases hab : b ∈ (single a ha).1
      · obtain rfl : b = a := hab
        have hE : (erase b (single b ha)).1 = ∅ := Set.sdiff_self
        have h4 := hf h (Set.mem_singleton b)
        rw [X.sum_empty hE, Y.sum_empty hE, h1 hE, MonoidalCategory.tensorHom_def,
          Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, eqToHom_trans,
          ← whisker_exchange_assoc, rightUnitor_naturality] at h4
        exact (cancel_epi _).1 ((cancel_epi _).1 h4)
      · rw [hf' h hab, h2 a ha]
    · by_cases hbS : b ∈ S.1
      · exact hk h hR hS hT hR' hbS
      by_cases hbT : b ∈ T.1
      · have hR'' : T.1 ∪ S.1 = R.1 := by rw [Set.union_comm, hR]
        rw [← X.sum_comm h hR hR'', ← Y.sum_comm h hR hR'', Category.assoc,
          hk h.symm hR'' hT hS hR' hbT, BraidedCategory.braiding_naturality_assoc]
      · have hbR : b ∉ R.1 := by rw [← hR]; exact fun h => h.elim hbS hbT
        rw [hf' _ hbS, hf' _ hbT, hf' _ hbR]
        exact h3 h hR _ _ _

end Hom

section Value

variable (C A)

/-- The value of sum diagrams at the set with the one element `a`. -/
@[simps]
def value (a : A.obj.X) (ha : a ≠ A.obj.point) : SumDiagram C A ⥤ C where
  obj X := X.obj (single a ha)
  map f := f.app (single a ha)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Sum diagrams are families of objects: the values at the one-element sets are an equivalence of
categories. -/
theorem isEquivalence_pi'_value {ι : Type} (e : ι ≃ {a // a ≠ A.obj.point}) :
    (Functor.pi' fun i => value C A (e i).1 (e i).2).IsEquivalence where
  faithful := ⟨fun {X Y f g} h => hom_ext fun a ha =>
    (e.surjective.forall (p := fun p => f.app (single p.1 p.2) = g.app (single p.1 p.2))).2
      (fun i => congrFun h i) ⟨a, ha⟩⟩
  full := ⟨fun {X Y} g => by
    let P (a : {a // a ≠ A.obj.point}) : Type _ := X.obj (single a.1 a.2) ⟶ Y.obj (single a.1 a.2)
    obtain ⟨f, hf⟩ := exists_hom fun a ha => Equiv.piCongrLeft P e g ⟨a, ha⟩
    exact ⟨f, funext fun i => (hf _ _).trans (Equiv.piCongrLeft_apply_apply P e g i)⟩⟩
  essSurj := ⟨fun x => by
    classical
    obtain ⟨X, hX⟩ := exists_iso (A := A) fun a =>
      if h : a ≠ A.obj.point then x (e.symm ⟨a, h⟩) else 𝟙_ C
    refine ⟨X, ⟨Pi.isoMk fun i => (hX (e i).1 (e i).2).some ≪≫ eqToIso ?_⟩⟩
    rw [dif_pos (e i).2, Subtype.coe_eta, e.symm_apply_apply]⟩

variable {A}

/-- If there is one element besides the base point, the value there is an equivalence of
categories. -/
theorem isEquivalence_value {b : A.obj.X} (hb : b ≠ A.obj.point) (h : ∀ x ≠ A.obj.point, x = b) :
    (value C A b hb).IsEquivalence where
  faithful := ⟨fun h' => hom_ext fun a ha => by
    obtain rfl := h a ha
    exact h'⟩
  full := ⟨fun g => by
    obtain ⟨f, hf⟩ := exists_hom fun a ha => by
      obtain rfl := h a ha
      exact g
    exact ⟨f, hf b hb⟩⟩
  essSurj := ⟨fun x => (exists_iso fun _ => x).imp fun X hX => hX b hb⟩

end Value

end Published3.SumDiagrams
