/-
Pseudofunctors from one point in every class of objects.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Image
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.LocalEquivalence
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.OfMonoidal
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.GeneratorRetraction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.GeneratorSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Classes.Basic

/-!
# Pseudofunctors from points

Let the objects of a bicategory fall into classes without nonzero 1-morphisms between different
classes. Pseudofunctors on the classes whose values have no nonzero 1-morphisms between different
classes either glue to one pseudofunctor. So monoidal equivalences on the endomorphisms of one point
in every class extend to a pseudofunctor that is an equivalence on all 1-morphisms, when every
object is a retract of the point of its class and separable monads split. It is linear when the
monoidal equivalences are.

## Main results

* `FurtherProofs.EmergentFermions.gluePseudofunctor`: pseudofunctors on the classes glue.
* `FurtherProofs.EmergentFermions.exists_pseudofunctor_of_points`: pseudofunctors from points.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Limits HigherFusion

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {Γ : Type*} {cls : M → Γ} {R : Γ → M}

section Linear

variable {γ : Γ} [∀ a b : M, Preadditive (a ⟶ b)]

instance (X Y : ClassPart cls γ) : Preadditive (X ⟶ Y) :=
  inferInstanceAs (Preadditive (X.obj ⟶ Y.obj))

variable {k : Type w} [Field k] [∀ a b : M, Linear k (a ⟶ b)]

instance (X Y : ClassPart cls γ) : Linear k (X ⟶ Y) := inferInstanceAs (Linear k (X.obj ⟶ Y.obj))

instance [LocallyLinear k M] : LocallyLinear k (ClassPart cls γ) where
  homFinite X Y := LocallyLinear.homFinite X.obj Y.obj
  whiskerLeft_add {X Y Z} f _ _ η θ :=
    LocallyLinear.whiskerLeft_add k (x := X.obj) (y := Y.obj) (z := Z.obj) f η θ
  whiskerLeft_smul {X Y Z} f _ _ t η :=
    LocallyLinear.whiskerLeft_smul (x := X.obj) (y := Y.obj) (z := Z.obj) f t η
  add_whiskerRight {X Y Z} _ _ η θ h :=
    LocallyLinear.add_whiskerRight k (x := X.obj) (y := Y.obj) (z := Z.obj) η θ h
  smul_whiskerRight {X Y Z} _ _ t η h :=
    LocallyLinear.smul_whiskerRight (x := X.obj) (y := Y.obj) (z := Z.obj) t η h

end Linear

section Glue

variable (G : ∀ γ, ClassPart cls γ ⥤ᵖ D) {γ δ ε ζ : Γ}

/-- The functors on the 1-morphisms of one class, and zero between different classes. -/
def glueFunctor [LocallyPointed D] (d : Decidable (γ = δ)) (X : ClassPart cls γ)
    (Y : ClassPart cls δ) : (X.obj ⟶ Y.obj) ⥤ ((G γ).obj X ⟶ (G δ).obj Y) :=
  match d with
  | isTrue h => by
    subst h
    exact (G γ).mapFunctor X Y
  | isFalse _ =>
    (Functor.const _).obj (LocallyPointed.hasZeroObject ((G γ).obj X) ((G δ).obj Y)).zero.choose

/-- The 1-morphisms between different classes are zero, before and after pseudofunctors on the
classes that preserve zero. -/
structure IsClasswise : Prop where
  isZero {X Y : M} (f : X ⟶ Y) : cls X ≠ cls Y → IsZero f
  isZero_map {γ : Γ} {X Y : ClassPart cls γ} {f : X ⟶ Y} : IsZero f → IsZero ((G γ).map f)
  isZero_target {γ δ : Γ} {X : ClassPart cls γ} {Y : ClassPart cls δ}
    (g : (G γ).obj X ⟶ (G δ).obj Y) : γ ≠ δ → IsZero g

variable {G} (hG : IsClasswise G) {X : ClassPart cls γ} {Y : ClassPart cls δ}
  {Z : ClassPart cls ε} {W : ClassPart cls ζ}

include hG in
theorem IsClasswise.isZero_glue [LocallyPointed D] (d : Decidable (γ = δ)) {f : X.obj ⟶ Y.obj}
    (hf : IsZero f) : IsZero ((glueFunctor G d X Y).obj f) := by
  cases d with
  | isTrue h =>
    subst h
    exact hG.isZero_map hf
  | isFalse h => exact hG.isZero_target _ h

include hG in
/-- The functors on the 1-morphisms are equivalences when they are so in every class. -/
theorem isEquivalence_glueFunctor [LocallyPointed M] [LocallyPointed D] (d : Decidable (γ = δ))
    (h : ∀ (γ : Γ) (X Y : ClassPart cls γ), ((G γ).mapFunctor X Y).IsEquivalence) :
    (glueFunctor G d X Y).IsEquivalence := by
  cases d with
  | isTrue h' =>
    subst h'
    exact h γ X Y
  | isFalse h' =>
    have h₁ (f : X.obj ⟶ Y.obj) : IsZero f := hG.isZero f (by rwa [X.cls_obj, Y.cls_obj])
    exact
      { faithful := ⟨fun {f g} _ _ _ => (h₁ f).eq_of_src _ _⟩
        full := ⟨fun {f g} _ => ⟨(h₁ f).to_ g, (hG.isZero_target _ h').eq_of_src _ _⟩⟩
        essSurj := ⟨fun Z => ⟨(LocallyPointed.hasZeroObject X.obj Y.obj).zero.choose,
          ⟨(hG.isZero_target _ h').iso (hG.isZero_target _ h')⟩⟩⟩ }

include hG in
/-- The functors on the 1-morphisms are linear when they are so in every class. -/
theorem glueFunctor_linear {k : Type w} [Field k] [∀ a b : M, Preadditive (a ⟶ b)]
    [∀ a b : M, Linear k (a ⟶ b)] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
    [LocallyPointed D] (d : Decidable (γ = δ)) (h : ∀ γ, (G γ).IsLinear k) :
    (glueFunctor G d X Y).Additive ∧ (glueFunctor G d X Y).Linear k := by
  cases d with
  | isTrue h' =>
    subst h'
    exact ⟨(h γ).additive X Y, (h γ).linear X Y⟩
  | isFalse h' =>
    exact ⟨⟨(hG.isZero_target _ h').eq_of_src _ _⟩,
      ⟨fun _ _ => (hG.isZero_target _ h').eq_of_src _ _⟩⟩

/-- The comparison of identities. -/
def glueId [LocallyPointed D] (d : Decidable (γ = γ)) (X : ClassPart cls γ) :
    (glueFunctor G d X X).obj (𝟙 X.obj) ≅ 𝟙 ((G γ).obj X) :=
  match d with
  | isTrue _ => (G γ).mapId X
  | isFalse h => (h rfl).elim

variable (k : Type w) [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [LocallyLinear k M]

include k hG in
/-- Composites that leave a class are zero. -/
theorem IsClasswise.isZero_comp (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) (h : ¬(γ = δ ∧ δ = ε)) :
    IsZero (f ≫ g) := by
  by_cases h' : γ = δ
  · exact isZero_comp_right k f
      (hG.isZero g (by rw [Y.cls_obj, Z.cls_obj]; exact fun h'' => h ⟨h', h''⟩))
  · exact isZero_comp_left k (hG.isZero f (by rwa [X.cls_obj, Y.cls_obj])) g

variable [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]
  [LocallyPointed D]

/-- The comparison of composites. -/
def glueComp (d₁ : Decidable (γ = δ)) (d₂ : Decidable (δ = ε)) (d₃ : Decidable (γ = ε))
    (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) : (glueFunctor G d₃ X Z).obj (f ≫ g) ≅
      (glueFunctor G d₁ X Y).obj f ≫ (glueFunctor G d₂ Y Z).obj g :=
  match d₁, d₂, d₃ with
  | isTrue h₁, isTrue h₂, isTrue _ => by
    subst h₁ h₂
    exact (G γ).mapComp f g
  | isTrue h₁, isTrue h₂, isFalse h₃ => (h₃ (h₁.trans h₂)).elim
  | isFalse h, d₂, d₃ => IsZero.iso
      (hG.isZero_glue d₃ (hG.isZero_comp k f g fun h' => h h'.1))
      (isZero_comp_left k (hG.isZero_target _ h) _)
  | isTrue _, isFalse h, d₃ => IsZero.iso
      (hG.isZero_glue d₃ (hG.isZero_comp k f g fun h' => h h'.2))
      (isZero_comp_right k _ (hG.isZero_target _ h))

theorem glue_whiskerLeft (d₁ : Decidable (γ = δ)) (d₂ : Decidable (δ = ε)) (d₃ : Decidable (γ = ε))
    (f : X.obj ⟶ Y.obj) {g h : Y.obj ⟶ Z.obj} (η : g ⟶ h) :
    (glueFunctor G d₃ X Z).map (f ◁ η) = (glueComp hG k d₁ d₂ d₃ f g).hom ≫
      (glueFunctor G d₁ X Y).obj f ◁ (glueFunctor G d₂ Y Z).map η ≫
        (glueComp hG k d₁ d₂ d₃ f h).inv := by
  by_cases h' : γ = δ ∧ δ = ε
  · obtain ⟨rfl, rfl⟩ := h'
    obtain rfl : d₁ = isTrue rfl := Subsingleton.elim _ _
    obtain rfl : d₂ = isTrue rfl := Subsingleton.elim _ _
    obtain rfl : d₃ = isTrue rfl := Subsingleton.elim _ _
    exact (G γ).map₂_whisker_left f η
  · exact (hG.isZero_glue d₃ (hG.isZero_comp k f g h')).eq_of_src _ _

theorem glue_whiskerRight (d₁ : Decidable (γ = δ)) (d₂ : Decidable (δ = ε))
    (d₃ : Decidable (γ = ε)) {f g : X.obj ⟶ Y.obj} (η : f ⟶ g) (h : Y.obj ⟶ Z.obj) :
    (glueFunctor G d₃ X Z).map (η ▷ h) = (glueComp hG k d₁ d₂ d₃ f h).hom ≫
      (glueFunctor G d₁ X Y).map η ▷ (glueFunctor G d₂ Y Z).obj h ≫
        (glueComp hG k d₁ d₂ d₃ g h).inv := by
  by_cases h' : γ = δ ∧ δ = ε
  · obtain ⟨rfl, rfl⟩ := h'
    obtain rfl : d₁ = isTrue rfl := Subsingleton.elim _ _
    obtain rfl : d₂ = isTrue rfl := Subsingleton.elim _ _
    obtain rfl : d₃ = isTrue rfl := Subsingleton.elim _ _
    exact (G γ).map₂_whisker_right η h
  · exact (hG.isZero_glue d₃ (hG.isZero_comp k f h h')).eq_of_src _ _

theorem glue_associator (d₁₂ : Decidable (γ = δ)) (d₂₃ : Decidable (δ = ε))
    (d₃₄ : Decidable (ε = ζ)) (d₁₃ : Decidable (γ = ε)) (d₂₄ : Decidable (δ = ζ))
    (d₁₄ : Decidable (γ = ζ)) (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) (h : Z.obj ⟶ W.obj) :
    (glueFunctor G d₁₄ X W).map (α_ f g h).hom = (glueComp hG k d₁₃ d₃₄ d₁₄ (f ≫ g) h).hom ≫
      (glueComp hG k d₁₂ d₂₃ d₁₃ f g).hom ▷ (glueFunctor G d₃₄ Z W).obj h ≫ (α_ _ _ _).hom ≫
        (glueFunctor G d₁₂ X Y).obj f ◁ (glueComp hG k d₂₃ d₃₄ d₂₄ g h).inv ≫
          (glueComp hG k d₁₂ d₂₄ d₁₄ f (g ≫ h)).inv := by
  by_cases h' : γ = δ ∧ δ = ε
  · by_cases h'' : ε = ζ
    · obtain ⟨rfl, rfl⟩ := h'
      subst h''
      obtain rfl : d₁₂ = isTrue rfl := Subsingleton.elim _ _
      obtain rfl : d₂₃ = isTrue rfl := Subsingleton.elim _ _
      obtain rfl : d₃₄ = isTrue rfl := Subsingleton.elim _ _
      obtain rfl : d₁₃ = isTrue rfl := Subsingleton.elim _ _
      obtain rfl : d₂₄ = isTrue rfl := Subsingleton.elim _ _
      obtain rfl : d₁₄ = isTrue rfl := Subsingleton.elim _ _
      exact (G γ).map₂_associator f g h
    · exact (hG.isZero_glue d₁₄ (hG.isZero_comp k (f ≫ g) h fun h' => h'' h'.2)).eq_of_src _ _
  · exact (hG.isZero_glue d₁₄ (isZero_comp_left k (hG.isZero_comp k f g h') h)).eq_of_src _ _

theorem glue_leftUnitor (d₀ : Decidable (γ = γ)) (d : Decidable (γ = δ)) (f : X.obj ⟶ Y.obj) :
    (glueFunctor G d X Y).map (λ_ f).hom = (glueComp hG k d₀ d d (𝟙 X.obj) f).hom ≫
      (glueId d₀ X).hom ▷ (glueFunctor G d X Y).obj f ≫ (λ_ _).hom := by
  by_cases h : γ = δ
  · subst h
    obtain rfl : d₀ = isTrue rfl := Subsingleton.elim _ _
    obtain rfl : d = isTrue rfl := Subsingleton.elim _ _
    exact (G γ).map₂_left_unitor f
  · exact (hG.isZero_target _ h).eq_of_tgt _ _

theorem glue_rightUnitor (d₀ : Decidable (δ = δ)) (d : Decidable (γ = δ)) (f : X.obj ⟶ Y.obj) :
    (glueFunctor G d X Y).map (ρ_ f).hom = (glueComp hG k d d₀ d f (𝟙 Y.obj)).hom ≫
      (glueFunctor G d X Y).obj f ◁ (glueId d₀ Y).hom ≫ (ρ_ _).hom := by
  by_cases h : γ = δ
  · subst h
    obtain rfl : d₀ = isTrue rfl := Subsingleton.elim _ _
    obtain rfl : d = isTrue rfl := Subsingleton.elim _ _
    exact (G γ).map₂_right_unitor f
  · exact (hG.isZero_target _ h).eq_of_tgt _ _

/-- An object in its class. -/
abbrev inClass (cls : M → Γ) (X : M) : ClassPart cls (cls X) := ⟨X, rfl⟩

open Classical in
/-- **Pseudofunctors on the classes as one pseudofunctor.** -/
def gluePseudofunctor : M ⥤ᵖ D where
  obj X := (G (cls X)).obj (inClass cls X)
  map {X Y} f := (glueFunctor G (propDecidable _) (inClass cls X) (inClass cls Y)).obj f
  map₂ {X Y} _ _ η := (glueFunctor G (propDecidable _) (inClass cls X) (inClass cls Y)).map η
  mapId X := glueId (propDecidable _) (inClass cls X)
  mapComp {X Y Z} f g := glueComp hG k (X := inClass cls X) (Y := inClass cls Y)
    (Z := inClass cls Z) (propDecidable _) (propDecidable _) (propDecidable _) f g
  map₂_id {X Y} f := (glueFunctor G _ (inClass cls X) (inClass cls Y)).map_id f
  map₂_comp {X Y} _ _ _ η θ := (glueFunctor G _ (inClass cls X) (inClass cls Y)).map_comp η θ
  map₂_whisker_left {X Y Z} f _ _ η :=
    glue_whiskerLeft hG k (X := inClass cls X) (Y := inClass cls Y) (Z := inClass cls Z) _ _ _ f η
  map₂_whisker_right {X Y Z} _ _ η h :=
    glue_whiskerRight hG k (X := inClass cls X) (Y := inClass cls Y) (Z := inClass cls Z) _ _ _ η h
  map₂_associator {X Y Z W} f g h :=
    glue_associator hG k (X := inClass cls X) (Y := inClass cls Y) (Z := inClass cls Z)
      (W := inClass cls W) _ _ _ _ _ _ f g h
  map₂_left_unitor {X Y} f :=
    glue_leftUnitor hG k (X := inClass cls X) (Y := inClass cls Y) _ _ f
  map₂_right_unitor {X Y} f :=
    glue_rightUnitor hG k (X := inClass cls X) (Y := inClass cls Y) _ _ f

end Glue

section Zero

variable (k : Type w) [Field k] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  [LocallyLinear k D] {a b c : D} {p : a ⟶ b} {q : b ⟶ a} (r : Retract (𝟙 b) (q ≫ p))
include k r

/-- A 1-morphism out of a retract is zero if it is so at the point. -/
theorem isZero_of_point {g : b ⟶ c} (h : IsZero (p ≫ g)) : IsZero g :=
  isZero_of_retract ((Retract.ofIso (λ_ g).symm).trans
    ((r.map (postcomp b g)).trans (Retract.ofIso (α_ q p g)))) (isZero_comp_right k q h)

/-- A 1-morphism into a retract is zero if it is so behind the 1-morphism back. -/
theorem isZero_of_back {g : c ⟶ b} (h : IsZero (g ≫ q)) : IsZero g :=
  isZero_of_retract ((Retract.ofIso (ρ_ g).symm).trans
    ((r.map (precomp b g)).trans (Retract.ofIso (α_ g q p).symm))) (isZero_comp_left k h p)

end Zero

/-- **Pseudofunctors from one point in every class.** -/
theorem exists_pseudofunctor_of_points (k : Type w) [Field k] [∀ a b : M, Preadditive (a ⟶ b)]
    [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M] [LocallyPointed M]
    [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]
    [LocallyPointed D]
    (hR : ∀ γ, cls (R γ) = γ)
    (hM : ∀ X, ∃ (r : PointRetraction (R (cls X)) X) (adj : r.point ⊣ r.back), adj.counit = r.ret)
    (hM' : ∀ a b : M, IsIdempotentComplete (a ⟶ b))
    (h₀ : ∀ {X Y : M} (f : X ⟶ Y), cls X ≠ cls Y → IsZero f)
    (hD : ∀ a b : D, IsIdempotentComplete (a ⟶ b)) (hsplit : SeparableMonadsSplit D)
    {I : Γ → D} (hI : ∀ γ δ (f : I γ ⟶ I δ), γ ≠ δ → IsZero f)
    (F : ∀ γ, EndMonoidal (R γ) ⥤ EndMonoidal (I γ)) [∀ γ, (F γ).Monoidal]
    [∀ γ, (F γ).IsEquivalence] :
    ∃ G : M ⥤ᵖ D, (∀ X Y, (G.mapFunctor X Y).IsEquivalence) ∧
      (∀ γ, Nonempty (Bicategory.Equivalence (I γ) (G.obj (R γ)))) ∧
        ((∀ γ, (F γ).Additive ∧ (F γ).Linear k) → G.LocallyLinear k) := by
  -- the extension on one class
  have hM₁ (γ : Γ) (X : ClassPart cls γ) : ∃ (r : PointRetraction (⟨R γ, hR γ⟩ : ClassPart cls γ) X)
      (adj : r.point ⊣ r.back), adj.counit = r.ret := by
    obtain ⟨X, rfl⟩ := X
    obtain ⟨r, adj, h⟩ := hM X
    exact ⟨⟨r.point, r.back, r.sec, r.ret, r.sec_ret⟩,
      ⟨adj.unit, adj.counit, adj.left_triangle, adj.right_triangle⟩, h⟩
  let F' (γ : Γ) : EndMonoidal (⟨R γ, hR γ⟩ : ClassPart cls γ) ⥤ EndMonoidal (I γ) := F γ
  have (γ : Γ) : (F' γ).Monoidal := inferInstanceAs (F γ).Monoidal
  have (γ : Γ) : (F' γ).IsEquivalence := inferInstanceAs (F γ).IsEquivalence
  choose G ι σ hι hσ _ _ using fun γ =>
    Realisation.exists_extension_ofMonoidal (F' γ) hD (hM₁ γ) hsplit
  choose r _ _ using hM₁
  have hGe (γ : Γ) (X Y : ClassPart cls γ) : ((G γ).mapFunctor X Y).IsEquivalence :=
    have := Reduction.mapFunctor_isEquivalence_of_square (hι γ) (σ γ) (hσ γ)
    (G γ).mapFunctor_isEquivalence_of_retraction (r γ) (fun X Y => hM' X.obj Y.obj) X Y
  have hGl (hF : ∀ γ, (F γ).Additive ∧ (F γ).Linear k) (γ : Γ) : (G γ).IsLinear k := by
    obtain ⟨_, _⟩ := hF γ
    obtain ⟨_, _⟩ := Reduction.mapFunctor_linear_of_square (k := k) (hι γ) (σ γ) (hσ γ)
      (fun _ _ => (F γ).map_add) fun t η => (F γ).map_smul t η
    exact Reduction.isLinear_of_retraction k (G γ) (r γ)
  choose ι' u v using hι
  -- the values have no 1-morphisms between different classes
  let ret {γ : Γ} (X : ClassPart cls γ) :
      Retract (𝟙 ((G γ).obj X)) ((G γ).map (r γ X).back ≫ (G γ).map (r γ X).point) :=
    ⟨(Realisation.image (G γ) (r γ X)).sec, (Realisation.image (G γ) (r γ X)).ret,
      (Realisation.image (G γ) (r γ X)).sec_ret⟩
  have hG : IsClasswise G :=
    { isZero := h₀
      isZero_map := fun {γ X Y f} hf => ((G γ).mapFunctor X Y).map_isZero hf
      isZero_target := fun {γ δ X Y} g h => isZero_of_point k (ret X) <|
        isZero_of_point k (Retract.ofIso (v γ).some.symm) <| isZero_of_back k (ret Y) <|
          isZero_of_back k (Retract.ofIso (v δ).some.symm) (hI _ _ _ h) }
  refine ⟨gluePseudofunctor hG k, fun X Y => isEquivalence_glueFunctor hG
    (X := inClass cls X) (Y := inClass cls Y) _ hGe, fun γ => ?_, fun hF => ?_⟩
  · have h (δ : Γ) (h : cls (R γ) = δ) :
        Nonempty (Bicategory.Equivalence (I γ) ((G δ).obj ⟨R γ, h⟩)) := by
      obtain rfl : γ = δ := (hR γ).symm.trans h
      exact ⟨.mkOfAdjointifyCounit (u γ).some (v γ).some⟩
    exact h _ rfl
  · have h (X Y : M) := glueFunctor_linear hG (X := inClass cls X) (Y := inClass cls Y)
      (Classical.propDecidable _) (hGl hF)
    exact ⟨fun {X Y f g} η θ => (h X Y).1.map_add, fun {X Y f g} t η => (h X Y).2.map_smul η t⟩

end FurtherProofs.EmergentFermions

end
