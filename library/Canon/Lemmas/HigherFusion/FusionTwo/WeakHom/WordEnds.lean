import Canon.Lemmas.Bicategory.LiftComparison
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.ThinSquares

/-!
# Ends of words

By Mac Lane's coherence theorem every formal tensor product of objects has an end, and there is one
structural square between the ends of two of them.  A word is an operator on formal tensor products
that tensors with one of them, so words compose strictly.  Hence the squares between the ends of
words have a strictly associative and unital tensor product (`CategoryTheory.Bicategory.Ends.box`).

## Main definitions

* `CategoryTheory.FreeMonoidalCategory.Word C`: words in the elements of `C`.
* `CategoryTheory.Bicategory.Ends.wordEnd H v`: the end of a word.
* `CategoryTheory.Bicategory.Ends.box f g`: the tensor product of squares between ends of words.
-/

universe w u w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.FreeMonoidalCategory

open MonoidalCategory

/-- The operators on formal tensor products that tensor with a formal tensor product. -/
def Word (C : Type u) :=
  {φ : FreeMonoidalCategory C → FreeMonoidalCategory C // ∀ x, Nonempty (φ x ⟶ φ (𝟙_ _) ⊗ x)}

namespace Word

variable {C : Type u}

/-- The formal tensor product of a word. -/
def formal (v : Word C) : FreeMonoidalCategory C := v.1 (𝟙_ _)

/-- The empty word. -/
def nil : Word C := ⟨id, fun x => ⟨(λ_ x).inv⟩⟩

/-- The word with one letter. -/
def of (c : C) : Word C :=
  ⟨fun x => FreeMonoidalCategory.of c ⊗ x, fun x => ⟨(ρ_ _).inv ▷ x⟩⟩

/-- One word after the other. -/
def append (v w : Word C) : Word C :=
  ⟨v.1 ∘ w.1, fun x => ⟨(v.2 (w.1 x)).some ≫ _ ◁ (w.2 x).some ≫ (α_ _ _ _).inv ≫
    CategoryTheory.inv (v.2 (w.1 (𝟙_ _))).some ▷ x⟩⟩

/-- The formal tensor product of two words. -/
noncomputable def formalAppend (v w : Word C) : (v.append w).formal ≅ v.formal ⊗ w.formal :=
  Groupoid.isoEquivHom _ _ |>.symm (v.2 (w.1 (𝟙_ _))).some

end Word

end CategoryTheory.FreeMonoidalCategory

open CategoryTheory Bicategory FurtherProofs.MultifusionClassification

namespace CategoryTheory.Bicategory.Ends

open Pseudofunctor.OverEnd MonoidalBicategory.IsGray FreeMonoidalCategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : MonoidalBicategory M} {S' : MonoidalBicategory M'} [S.IsGray] [S'.IsGray]
  [Strict M] [Strict M'] (H : MonoidalHomomorphism S S')

/-- The ends of formal tensor products of objects. -/
noncomputable def formalEnd : FreeMonoidalCategory M ⥤ Thin H :=
  project fun a => ⟨⟨H.obj a, a, 𝟙 _⟩⟩

/-- The end of a formal tensor product of objects. -/
noncomputable abbrev formalObj (x : FreeMonoidalCategory M) : Ends H := ((formalEnd H).obj x).obj

variable {H}

/-- The end of a formal tensor product of objects is an equivalence. -/
theorem isEquivalence_formalObj (x : FreeMonoidalCategory M) :
    IsEquivalence (formalObj H x).mor := by
  induction x with
  | of a => exact IsEquivalence.id _
  | unit => exact ⟨H.ι.inv, ⟨H.ι.unit⟩, ⟨H.ι.counit⟩⟩
  | tensor x y hx hy =>
    exact MonoidalHomomorphismData.isEquivalence_tensorEnd (H := H.toMonoidalHomomorphismData) hx hy

/-- A square between ends of formal tensor products. -/
noncomputable def formalHom {x y : FreeMonoidalCategory M} (p : x ⟶ y) :
    formalObj H x ⟶ formalObj H y :=
  ((formalEnd H).map p).hom

/-- The sides of a square between ends of formal tensor products are identities. -/
theorem thin_formalHom {x y : FreeMonoidalCategory M} (p : x ⟶ y) :
    thin _ (formalHom (H := H) p) :=
  ((formalEnd H).map p).property

/-- Squares between ends of formal tensor products compose to such squares. -/
theorem formalHom_comp {x y z : FreeMonoidalCategory M} (p : x ⟶ y) (q : y ⟶ z) (r : x ⟶ z) :
    formalHom (H := H) p ≫ formalHom q = formalHom r :=
  congrArg InducedWideCategory.Hom.hom (((formalEnd H).map_comp p q).symm.trans
    (congrArg (formalEnd H).map (Subsingleton.elim _ _)))

/-- There is one square between the same end of a formal tensor product. -/
theorem formalHom_self {x : FreeMonoidalCategory M} (p : x ⟶ x) :
    formalHom (H := H) p = 𝟙 _ :=
  congrArg InducedWideCategory.Hom.hom ((congrArg (formalEnd H).map (Subsingleton.elim _ _)).trans
    ((formalEnd H).map_id x))

open MonoidalCategory in
/-- Tensor products of squares between ends of formal tensor products are such squares. -/
theorem tensorHom_formalHom {x y z t : FreeMonoidalCategory M} (p : x ⟶ y) (q : z ⟶ t)
    (r : x ⊗ z ⟶ y ⊗ t) : tensorHom (formalHom (H := H) p) (formalHom q) = formalHom r := by
  rw [Subsingleton.elim r (p ⊗ₘ q)]
  induction p using Quotient.inductionOn
  induction q using Quotient.inductionOn
  rfl

variable (H) in
/-- The end of a word. -/
noncomputable abbrev wordEnd (v : Word M) : Ends H := formalObj H v.formal

variable {v v' v'' w w' w'' x x' : Word M}

/-- The tensor product of two squares between ends of words. -/
noncomputable def box (f : wordEnd H v ⟶ wordEnd H v') (g : wordEnd H w ⟶ wordEnd H w') :
    wordEnd H (v.append w) ⟶ wordEnd H (v'.append w') :=
  formalHom (v.formalAppend w).hom ≫ tensorHom f g ≫ formalHom (v'.formalAppend w').inv

/-- The tensor product of identities is an identity. -/
theorem box_id : box (𝟙 (wordEnd H v)) (𝟙 (wordEnd H w)) = 𝟙 _ :=
  (congrArg (_ ≫ · ≫ _) (tensorHom_id _ _)).trans
    ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
      ((formalHom_comp _ _ (𝟙 _)).trans (formalHom_self _)))

/-- A composite of conjugates. -/
theorem _root_.CategoryTheory.conj_comp_conj {C : Type*} [Category C] {a b c d e f : C} (i : a ⟶ b)
    {g : b ⟶ c} {j : c ⟶ d} {j' : d ⟶ c} {g' : c ⟶ e} (l : e ⟶ f) {g'' : b ⟶ e} (h : j ≫ j' = 𝟙 c)
    (h' : g ≫ g' = g'') : (i ≫ g ≫ j) ≫ (j' ≫ g' ≫ l) = i ≫ g'' ≫ l := by
  subst h'
  simp [reassoc_of% h]

/-- A composite of tensor products of squares between ends of words. -/
theorem box_comp_box (f : wordEnd H v ⟶ wordEnd H v') (f' : wordEnd H v' ⟶ wordEnd H v'')
    (g : wordEnd H w ⟶ wordEnd H w') (g' : wordEnd H w' ⟶ wordEnd H w'') :
    box f g ≫ box f' g' = formalHom (v.formalAppend w).hom ≫
      (tensorHom f g ≫ tensorHom f' g') ≫ formalHom (v''.formalAppend w'').inv :=
  conj_comp_conj _ _ ((formalHom_comp _ _ (𝟙 _)).trans (formalHom_self _)) rfl

/-- The tensor product of composites, when an inner square has identities as sides. -/
theorem box_comp (f : wordEnd H v ⟶ wordEnd H v') (f' : wordEnd H v' ⟶ wordEnd H v'')
    (g : wordEnd H w ⟶ wordEnd H w') (g' : wordEnd H w' ⟶ wordEnd H w'')
    (h : thin _ f' ∨ thin _ g) : box f g ≫ box f' g' = box (f ≫ f') (g ≫ g') :=
  (box_comp_box f f' g g').trans (congrArg (_ ≫ · ≫ _) (tensorHom_comp f f' g g' h))

/-- Conjugates of morphisms that isomorphisms carry to each other. -/
theorem _root_.CategoryTheory.conj_eq_conj {C : Type*} [Category C] {a b b' c c' d : C} {i : a ⟶ b}
    {t : b ⟶ c} {j : c ⟶ d} {i' : a ⟶ b'} {t' : b' ⟶ c'} {j' : c' ⟶ d} (l : b ⟶ b') (l' : c ⟶ c')
    (h : t ≫ l' = l ≫ t') (hi : i ≫ l = i') (hj : l' ≫ j' = j) : i ≫ t ≫ j = i' ≫ t' ≫ j' := by
  subst hi hj
  simp [reassoc_of% h]

/-- The empty word is a left unit for tensor products. -/
theorem nil_box (g : wordEnd H w ⟶ wordEnd H w') : box (𝟙 (wordEnd H Word.nil)) g = g :=
  (conj_eq_conj _ _ (leftHom_naturality g)
    (formalHom_comp _ (MonoidalCategoryStruct.leftUnitor _).hom (𝟙 _))
    (formalHom_comp (MonoidalCategoryStruct.leftUnitor _).hom (𝟙 _) _)).trans (by
      simp [formalHom_self])

/-- The empty word is a right unit for tensor products. -/
theorem box_nil (f : wordEnd H v ⟶ wordEnd H v') : box f (𝟙 (wordEnd H Word.nil)) = f :=
  (conj_eq_conj _ _ (rightHom_naturality f)
    (formalHom_comp _ (MonoidalCategoryStruct.rightUnitor _).hom (𝟙 _))
    (formalHom_comp (MonoidalCategoryStruct.rightUnitor _).hom (𝟙 _) _)).trans (by
      simp [formalHom_self])

open MonoidalCategory in
/-- A conjugate by structural squares, tensored with a square on the right. -/
theorem tensorHom_conj_left {x x' y y' : FreeMonoidalCategory M} (i : x ⟶ y)
    (t : formalObj H y ⟶ formalObj H y') (j : y' ⟶ x') {z z' : FreeMonoidalCategory M}
    (h : formalObj H z ⟶ formalObj H z') (i' : x ⊗ z ⟶ y ⊗ z) (j' : y' ⊗ z' ⟶ x' ⊗ z') :
    tensorHom (formalHom i ≫ t ≫ formalHom j) h =
      formalHom i' ≫ tensorHom t h ≫ formalHom j' := by
  have h₁ := tensorHom_comp (formalHom i) (t ≫ formalHom j) (𝟙 _) h (.inr ⟨rfl, rfl⟩)
  have h₂ := tensorHom_comp t (formalHom j) h (𝟙 _) (.inl (thin_formalHom j))
  rw [Category.id_comp] at h₁
  rw [Category.comp_id] at h₂
  rw [← h₁, ← h₂, ← tensorHom_formalHom i (𝟙 z) i', ← tensorHom_formalHom j (𝟙 z') j',
    formalHom_self, formalHom_self]
  rfl

open MonoidalCategory in
/-- A conjugate by structural squares, tensored with a square on the left. -/
theorem tensorHom_conj_right {x x' y y' : FreeMonoidalCategory M} (i : x ⟶ y)
    (t : formalObj H y ⟶ formalObj H y') (j : y' ⟶ x') {z z' : FreeMonoidalCategory M}
    (h : formalObj H z ⟶ formalObj H z') (i' : z ⊗ x ⟶ z ⊗ y) (j' : z' ⊗ y' ⟶ z' ⊗ x') :
    tensorHom h (formalHom i ≫ t ≫ formalHom j) =
      formalHom i' ≫ tensorHom h t ≫ formalHom j' := by
  have h₁ := tensorHom_comp (𝟙 _) h (formalHom i) (t ≫ formalHom j) (.inr (thin_formalHom i))
  have h₂ := tensorHom_comp h (𝟙 _) t (formalHom j) (.inl ⟨rfl, rfl⟩)
  rw [Category.id_comp] at h₁
  rw [Category.comp_id] at h₂
  rw [← h₁, ← h₂, ← tensorHom_formalHom (𝟙 z) i i', ← tensorHom_formalHom (𝟙 z') j j',
    formalHom_self, formalHom_self]
  rfl

/-- A conjugate of a conjugate. -/
theorem _root_.CategoryTheory.conj_conj {C : Type*} [Category C] {a b c d e f : C} {h : a ⟶ b}
    {i : b ⟶ c} {t : c ⟶ d} {j : d ⟶ e} {l : e ⟶ f} {i' : a ⟶ c} {j' : d ⟶ f} (hi : h ≫ i = i')
    (hj : j ≫ l = j') : h ≫ (i ≫ t ≫ j) ≫ l = i' ≫ t ≫ j' := by
  subst hi hj
  simp

open MonoidalCategory in
/-- The tensor product of squares between ends of words is strictly associative. -/
theorem box_assoc (f : wordEnd H v ⟶ wordEnd H v') (g : wordEnd H w ⟶ wordEnd H w')
    (h : wordEnd H x ⟶ wordEnd H x') : box (box f g) h = box f (box g h) := by
  have h₁ := tensorHom_conj_left (H := H) (y' := v'.formal ⊗ w'.formal) (v.formalAppend w).hom
    (tensorHom f g) (v'.formalAppend w').inv h ((v.formalAppend w).hom ▷ _)
    ((v'.formalAppend w').inv ▷ _)
  have h₂ := tensorHom_conj_right (H := H) (y' := w'.formal ⊗ x'.formal) (w.formalAppend x).hom
    (tensorHom g h) (w'.formalAppend x').inv f (_ ◁ (w.formalAppend x).hom)
    (_ ◁ (w'.formalAppend x').inv)
  let i := (v.formalAppend (w.append x)).hom ≫ _ ◁ (w.formalAppend x).hom
  let j := _ ◁ (w'.formalAppend x').inv ≫ (v'.formalAppend (w'.append x')).inv
  let a (x y z : FreeMonoidalCategory M) := MonoidalCategoryStruct.associator x y z
  refine (congrArg (_ ≫ · ≫ _) h₁).trans (Eq.trans ?_ (congrArg (_ ≫ · ≫ _) h₂).symm)
  refine (conj_conj (formalHom_comp _ _ (i ≫ (a _ _ _).inv))
    (formalHom_comp _ _ ((a _ _ _).hom ≫ j))).trans
      (Eq.trans ?_ (conj_conj (formalHom_comp _ _ i) (formalHom_comp _ _ j)).symm)
  exact conj_eq_conj _ _ (assocHom_naturality f g h) (formalHom_comp _ (a _ _ _).hom i)
    (formalHom_comp (a _ _ _).hom j _)

end CategoryTheory.Bicategory.Ends
