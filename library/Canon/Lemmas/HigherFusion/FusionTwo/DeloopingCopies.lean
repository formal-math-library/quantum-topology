import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence
import Canon.Lemmas.Bicategory.Presemisimple.ZeroCategory
import Canon.Lemmas.HigherFusion.FusionTwo.DeloopingGrayCat

/-!
# Copies of the delooping of a braided fusion category

For a braided fusion category `C`, a set `ι` and a monoid `M` there is a linear Gray category on
`ι` whose 2-category of morphisms from `i` to `j` has one object for each element of `M` when
`i = j` and none otherwise, the words of `C` as endomorphisms of each object and only zero words
between different objects.  The tensor product multiplies the labels and keeps the words.

## Main definitions

* `HigherFusion.Delooping.Copy k C M i j`: the objects of one 2-category of morphisms.
* `HigherFusion.Delooping.copies k C ι M`: the linear Gray category.
* `HigherFusion.Delooping.copiesCentralFunctor`: a braided linear functor to transparent words,
  as a central functor to the copies.

## Main results

* `HigherFusion.Delooping.exists_detectedBy_copies`, `HigherFusion.Delooping.hasDuals_copies`:
  finitely many labels detect the copies and labels from a group give duals.
-/

universe w u

open CategoryTheory Bicategory MonoidalCategory DouglasReutter Limits ZeroObject

namespace HigherFusion.Delooping

variable {k : Type w} [Field k] {C : Type u} [Category.{u} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [TensorCat.IsFusion k C]

/-- A label, between equal indices. -/
@[ext]
structure Copy (k : Type w) (C : Type u) {ι : Type} (M : Type u) (i j : ι) : Type u where
  /-- The label. -/
  val : M
  eq : i = j

namespace Copy

variable {ι : Type} {M : Type u} {i j : ι}

/-- A 1-morphism between labels: a word, zero unless the labels agree. -/
@[ext]
structure Arrow (x y : Copy k C M i j) : Type u where
  /-- The word. -/
  obj : SignedWord C
  isZero : x.val ≠ y.val → IsZero obj

instance (x y : Copy k C M i j) : Category.{u} (Arrow x y) where
  Hom V W := V.obj ⟶ W.obj
  id V := 𝟙 V.obj
  comp f g := f ≫ g

/-- An isomorphism of words is an isomorphism of 1-morphisms. -/
abbrev isoMk {x y : Copy k C M i j} {V W : Arrow x y} (e : V.obj ≅ W.obj) : V ≅ W :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

/-- A composite with a zero word is a zero word. -/
theorem isZero_tensor (k : Type w) [Field k] [Linear k C] [TensorCat.IsFusion k C]
    {V W : SignedWord C} (h : IsZero V ∨ IsZero W) : IsZero (V ⊗ W) := by
  have := SignedWord.monoidalPreadditive k (C := C)
  rw [IsZero.iff_id_eq_zero, ← id_tensorHom_id]
  rcases h with h | h <;> rw [IsZero.iff_id_eq_zero] at h <;> rw [h] <;> simp

/-- The identity 1-morphism: the empty word. -/
abbrev id₁ (x : Copy k C M i j) : Arrow x x := ⟨𝟙_ _, fun h => absurd rfl h⟩

/-- The composite of two 1-morphisms: the tensor product of the words. -/
abbrev comp₁ {x y z : Copy k C M i j} (V : Arrow x y) (W : Arrow y z) : Arrow x z :=
  ⟨V.obj ⊗ W.obj, fun h => isZero_tensor k (by
    by_cases e : x.val = y.val
    · exact Or.inr (W.isZero fun e' => h (e.trans e'))
    · exact Or.inl (V.isZero e))⟩

/-- Whiskering on the left. -/
abbrev whiskerLeft₁ {x y z : Copy k C M i j} (V : Arrow x y) {W W' : Arrow y z} (f : W ⟶ W') :
    comp₁ V W ⟶ comp₁ V W' :=
  V.obj ◁ (show W.obj ⟶ W'.obj from f)

/-- Whiskering on the right. -/
abbrev whiskerRight₁ {x y z : Copy k C M i j} {V V' : Arrow x y} (f : V ⟶ V') (W : Arrow y z) :
    comp₁ V W ⟶ comp₁ V' W :=
  (show V.obj ⟶ V'.obj from f) ▷ W.obj

/-- The associator. -/
abbrev associator₁ {x y z t : Copy k C M i j} (V : Arrow x y) (W : Arrow y z) (U : Arrow z t) :
    comp₁ (comp₁ V W) U ≅ comp₁ V (comp₁ W U) :=
  isoMk (MonoidalCategoryStruct.associator V.obj W.obj U.obj)

/-- The left unitor. -/
abbrev leftUnitor₁ {x y : Copy k C M i j} (V : Arrow x y) : comp₁ (id₁ x) V ≅ V :=
  isoMk (MonoidalCategoryStruct.leftUnitor V.obj)

/-- The right unitor. -/
abbrev rightUnitor₁ {x y : Copy k C M i j} (V : Arrow x y) : comp₁ V (id₁ y) ≅ V :=
  isoMk (MonoidalCategoryStruct.rightUnitor V.obj)

instance instBicategory : Bicategory.{u, u} (Copy k C M i j) where
  Hom x y := Arrow x y
  id x := id₁ x
  comp V W := comp₁ V W
  whiskerLeft V _ _ f := whiskerLeft₁ V f
  whiskerRight f W := whiskerRight₁ f W
  associator V W U := associator₁ V W U
  leftUnitor V := leftUnitor₁ V
  rightUnitor V := rightUnitor₁ V
  whiskerLeft_id f g := MonoidalCategory.whiskerLeft_id (C := SignedWord C) f.obj g.obj
  whiskerLeft_comp f _ _ _ η θ :=
    MonoidalCategory.whiskerLeft_comp (C := SignedWord C) f.obj η θ
  id_whiskerLeft η := MonoidalCategory.id_whiskerLeft (C := SignedWord C) η
  comp_whiskerLeft f g h h' η :=
    MonoidalCategory.tensor_whiskerLeft (C := SignedWord C) f.obj g.obj (Z := h.obj)
      (Z' := h'.obj) η
  id_whiskerRight f g := MonoidalCategory.id_whiskerRight (C := SignedWord C) f.obj g.obj
  comp_whiskerRight η θ U := MonoidalCategory.comp_whiskerRight (C := SignedWord C) η θ U.obj
  whiskerRight_id η := MonoidalCategory.whiskerRight_id (C := SignedWord C) η
  whiskerRight_comp {_ _ _ _ f f'} η g h :=
    MonoidalCategory.whiskerRight_tensor (C := SignedWord C) (X := f.obj) (X' := f'.obj) η g.obj
      h.obj
  whisker_assoc f g g' η h :=
    MonoidalCategory.whisker_assoc (C := SignedWord C) f.obj (Y := g.obj) (Y' := g'.obj) η h.obj
  whisker_exchange η θ := CategoryTheory.MonoidalCategory.whisker_exchange (C := SignedWord C) η θ
  pentagon f g h U := MonoidalCategory.pentagon (C := SignedWord C) f.obj g.obj h.obj U.obj
  triangle f g := MonoidalCategory.triangle (C := SignedWord C) f.obj g.obj

/-- The morphism of an equality of 1-morphisms is that of the equality of their words. -/
theorem eqToHom_eq {x y : Copy k C M i j} {V W : x ⟶ y} (h : V = W) :
    (eqToHom h : V ⟶ W) = (eqToHom (congrArg Arrow.obj h) : V.obj ⟶ W.obj) := by
  subst h; rfl

instance : Bicategory.Strict (Copy k C M i j) where
  id_comp f := Arrow.ext (SignedWord.ext (List.nil_append _))
  comp_id f := Arrow.ext (SignedWord.ext (List.append_nil _))
  assoc f g h := Arrow.ext (SignedWord.ext (List.append_assoc _ _ _))
  leftUnitor_eqToIso f := Iso.ext (by rw [eqToIso.hom, eqToHom_eq]; rfl)
  rightUnitor_eqToIso f := Iso.ext (by rw [eqToIso.hom, eqToHom_eq]; rfl)
  associator_eqToIso f g h := Iso.ext (by rw [eqToIso.hom, eqToHom_eq]; rfl)

instance (x y : Copy k C M i j) : Preadditive (x ⟶ y) where
  homGroup V W := inferInstanceAs (AddCommGroup (V.obj ⟶ W.obj))
  add_comp _ _ _ f g h := Preadditive.add_comp (C := SignedWord C) _ _ _ f g h
  comp_add _ _ _ f g h := Preadditive.comp_add (C := SignedWord C) _ _ _ f g h

instance (x y : Copy k C M i j) : Linear k (x ⟶ y) where
  homModule V W := inferInstanceAs (Module k (V.obj ⟶ W.obj))
  smul_comp _ _ _ c f g := Linear.smul_comp (C := SignedWord C) _ _ _ c f g
  comp_smul _ _ _ f c g := Linear.comp_smul (C := SignedWord C) _ _ _ f c g

instance : LocallyLinear k (Copy k C M i j) where
  homFinite _ _ := ⟨fun V W => SignedWord.finiteDimensional_hom k V.obj W.obj⟩
  whiskerLeft_add f _ _ η θ :=
    (SignedWord.monoidalPreadditive k).whiskerLeft_add (X := f.obj) η θ
  whiskerLeft_smul f _ _ r η :=
    @MonoidalLinear.whiskerLeft_smul k _ (SignedWord C) _ _ _ _ (SignedWord.monoidalPreadditive k)
      (SignedWord.monoidalLinear k) f.obj _ _ r η
  add_whiskerRight η θ h :=
    (SignedWord.monoidalPreadditive k).add_whiskerRight (X := h.obj) η θ
  smul_whiskerRight r η h :=
    @MonoidalLinear.smul_whiskerRight k _ (SignedWord C) _ _ _ _ (SignedWord.monoidalPreadditive k)
      (SignedWord.monoidalLinear k) r _ _ η h.obj

/-- A 1-morphism read between two other labels, equal whenever the first ones are. -/
abbrev relabel {i' j' : ι} {x y : Copy k C M i j} {x' y' : Copy k C M i' j'}
    (h : x.val = y.val → x'.val = y'.val) : (x ⟶ y) ⥤ (x' ⟶ y') where
  obj V := ⟨V.obj, fun hn => V.isZero fun e => hn (h e)⟩
  map f := f

/-- Reading between the same labels is the identity. -/
theorem relabel_heq_id {x y x' y' : Copy k C M i j} (h : x.val = y.val → x'.val = y'.val)
    (hx : x' = x) (hy : y' = y) : HEq (relabel h) (𝟭 (x ⟶ y)) := by
  subst hx hy; rfl

/-- Reading between equal labels gives the same functor. -/
theorem relabel_heq {i' j' : ι} {x y : Copy k C M i j} {x' y' x'' y'' : Copy k C M i' j'}
    (h : x.val = y.val → x'.val = y'.val) (h' : x.val = y.val → x''.val = y''.val)
    (hx : x' = x'') (hy : y' = y'') : HEq (relabel h) (relabel h') := by
  subst hx hy; rfl

/-- 2-morphisms between equal words are equal when they are equal as morphisms of words. -/
theorem cell_heq {x y x' y' : Copy k C M i j} {V W : x ⟶ y} {V' W' : x' ⟶ y'} (f : V ⟶ W)
    (f' : V' ⟶ W') (hx : x = x') (hy : y = y') (hV : V.obj = V'.obj) (hW : W.obj = W'.obj)
    (hf : HEq (show V.obj ⟶ W.obj from f) (show V'.obj ⟶ W'.obj from f')) : HEq f f' := by
  subst hx hy
  obtain rfl : V = V' := Arrow.ext hV
  obtain rfl : W = W' := Arrow.ext hW
  exact hf

/-- The letters of a composite. -/
theorem letters_comp {x y z : Copy k C M i j} (V : x ⟶ y) (W : y ⟶ z) :
    (V ≫ W).obj.letters = V.obj.letters ++ W.obj.letters := rfl

/-- The word of an equality of labels is empty. -/
theorem eqToHom_obj {x y : Copy k C M i j} (h : x = y) :
    (eqToHom h : x ⟶ y).obj = 𝟙_ (SignedWord C) := by
  subst h; rfl

variable (x y : Copy k C M i j) in
/-- The word of a 1-morphism, as a functor. -/
abbrev forget : (x ⟶ y) ⥤ SignedWord C where
  obj V := V.obj
  map f := f

/-- A 1-morphism between copies is zero exactly when its word is. -/
theorem isZero_iff {x y : Copy k C M i j} (V : x ⟶ y) : IsZero V ↔ IsZero V.obj := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  rfl

/-- Between equal labels every word is a 1-morphism. -/
theorem isEquivalence_forget {x y : Copy k C M i j} (h : x.val = y.val) :
    (forget x y).IsEquivalence where
  faithful := ⟨fun h => h⟩
  full := ⟨fun f => ⟨f, rfl⟩⟩
  essSurj := ⟨fun V => ⟨⟨V, fun n => absurd h n⟩, ⟨Iso.refl _⟩⟩⟩

/-- A 1-morphism with equal labels is simple exactly when its word is. -/
theorem simple_iff {x y : Copy k C M i j} (h : x.val = y.val) (V : x ⟶ y) :
    Simple V ↔ Simple V.obj :=
  haveI := isEquivalence_forget h
  (simple_obj_iff (forget x y) V).symm

/-- The categories of 1-morphisms are finite semisimple. -/
theorem isFiniteSemisimple (x y : Copy k C M i j) : Linear.IsFiniteSemisimple k (x ⟶ y) := by
  classical
  have hfin : ∀ V W : x ⟶ y, Module.Finite k (V ⟶ W) := fun V W =>
    SignedWord.finiteDimensional_hom k V.obj W.obj
  have hW := (SignedWord.isFiniteSemisimpleCategory k (C := C)).toIsSemisimpleCategory
  by_cases h : x.val = y.val
  · have := isEquivalence_forget h
    obtain ⟨n, S, -, hex⟩ := TensorCat.IsMultifusion.finite_simples (k := k) (C := C)
    refine ⟨{ isSemisimpleObject := fun V => ?_
              comp_ne_zero := fun {X Y Z} _ _ _ {f g} hf hg => ?_
              out := fun m => ⟨fun F => ?_⟩
              idempotents_split := fun V p hp => ?_ }, hfin,
      Finset.univ.image fun l => (⟨⟨[(S l, true)]⟩, fun e => absurd h e⟩ : x ⟶ y), fun T hT => ?_⟩
    · obtain ⟨m, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := hW.isSemisimpleObject V.obj
      let T' : Fin m → (x ⟶ y) := fun l => ⟨T l, fun e => absurd h e⟩
      let B : Bicone T' :=
        { pt := ⟨b.pt, fun e => absurd h e⟩
          π := b.π
          ι := b.ι
          ι_π := b.ι_π }
      exact ⟨m, T', B, fun l => (simple_iff h (T' l)).2 (hT l),
        ⟨isBilimitOfTotal B (IsBilimit.total (b := b) hb)⟩, ⟨isoMk e⟩⟩
    · have := (simple_iff h X).1 inferInstance
      have := (simple_iff h Y).1 inferInstance
      have := (simple_iff h Z).1 inferInstance
      exact hW.comp_ne_zero (f := (f : X.obj ⟶ Y.obj)) (g := (g : Y.obj ⟶ Z.obj)) hf hg
    · have := hW.toHasFiniteBiproducts
      let b := biproduct.bicone fun l => (F l).obj
      let B : Bicone F :=
        { pt := ⟨b.pt, fun e => absurd h e⟩
          π := b.π
          ι := b.ι
          ι_π := b.ι_π }
      exact HasBiproduct.mk ⟨B, isBilimitOfTotal B (IsBilimit.total (b := b)
        (biproduct.isBilimit _))⟩
    · have := hW.toIsIdempotentComplete
      obtain ⟨Y, u, e, h₁, h₂⟩ :=
        IsIdempotentComplete.idempotents_split (C := SignedWord C) V.obj p hp
      exact ⟨⟨Y, fun e => absurd h e⟩, u, e, h₁, h₂⟩
    · have := (simple_iff h T).1 hT
      obtain ⟨l, ⟨e⟩⟩ := hex T.obj.obj (simple_obj (SignedWord.forget C) T.obj)
      exact ⟨_, Finset.mem_image.2 ⟨l, Finset.mem_univ l, rfl⟩, ⟨isoMk
        (SignedWord.fullyFaithfulForget.preimageIso (e ≪≫ (rightUnitor (S l)).symm))⟩⟩
  · have hz : ∀ V : x ⟶ y, IsZero V := fun V => (isZero_iff V).2 (V.isZero h)
    have := hW.toHasFiniteBiproducts
    have : HasZeroObject (SignedWord C) := inferInstance
    have : Nonempty (x ⟶ y) := ⟨⟨0, fun _ => isZero_zero _⟩⟩
    exact ⟨isSemisimpleCategory_of_forall_isZero hz, hfin, ∅, fun T _ =>
      absurd (hz T) (Simple.not_isZero T)⟩

/-- A word with an exact pairing with a zero word is a zero word. -/
theorem isZero_of_exactPairing (k : Type w) [Field k] [Linear k C] [TensorCat.IsFusion k C]
    {V W : SignedWord C} [ExactPairing V W] (h : IsZero V) : IsZero W := by
  have := SignedWord.monoidalPreadditive k (C := C)
  rw [IsZero.iff_id_eq_zero]
  have h0 : η_ V W = 0 := (isZero_tensor k (Or.inl h)).eq_of_tgt _ _
  have := ExactPairing.coevaluation_evaluation V W
  rw [h0, MonoidalPreadditive.whiskerLeft_zero, zero_comp] at this
  have h2 : (MonoidalCategoryStruct.rightUnitor W).hom = 0 := by
    rw [← cancel_mono (MonoidalCategoryStruct.leftUnitor W).inv, ← this, zero_comp]
  rw [← cancel_epi (MonoidalCategoryStruct.rightUnitor W).hom, h2, zero_comp, zero_comp]

/-- An exact pairing of words gives an adjunction. -/
def adjunctionOfExactPairing {x y : Copy k C M i j} (V : x ⟶ y) (W : y ⟶ x)
    [ExactPairing V.obj W.obj] : Bicategory.Adjunction V W where
  unit := η_ V.obj W.obj
  counit := ε_ V.obj W.obj
  left_triangle := by
    unfold leftZigzag bicategoricalComp
    dsimp only [BicategoricalCoherence.iso]
    refine Eq.trans ?_ (ExactPairing.evaluation_coevaluation V.obj W.obj)
    change η_ V.obj W.obj ▷ V.obj ≫
      ((MonoidalCategoryStruct.associator V.obj W.obj V.obj).hom ≫
        𝟙 V.obj ▷ (W.obj ⊗ V.obj)) ≫ V.obj ◁ ε_ V.obj W.obj = _
    rw [MonoidalCategory.id_whiskerRight, Category.comp_id]
  right_triangle := by
    unfold rightZigzag bicategoricalComp
    dsimp only [BicategoricalCoherence.iso]
    refine Eq.trans ?_ (ExactPairing.coevaluation_evaluation V.obj W.obj)
    change W.obj ◁ η_ V.obj W.obj ≫
      (𝟙 W.obj ▷ (V.obj ⊗ W.obj) ≫ (MonoidalCategoryStruct.associator W.obj V.obj W.obj).inv) ≫
        ε_ V.obj W.obj ▷ W.obj = _
    rw [MonoidalCategory.id_whiskerRight, Category.id_comp]

variable [BraidedCategory C]

/-- Every 1-morphism has both adjoints, by the dual word. -/
theorem hasAdjoints {x y : Copy k C M i j} (V : x ⟶ y) : HasAdjoints V := by
  have key : ∀ W : SignedWord C, ExactPairing W W.dual := fun W =>
    SignedWord.pairing (Iso.refl _) W
  have key' : ExactPairing V.obj.dual V.obj := by
    have e := key V.obj.dual
    rwa [SignedWord.dual_dual] at e
  let W : y ⟶ x := ⟨V.obj.dual, fun h =>
    letI := key V.obj
    isZero_of_exactPairing k (V.isZero fun e => h e.symm)⟩
  exact ⟨⟨W, ⟨@adjunctionOfExactPairing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V W (key V.obj)⟩⟩,
    W, ⟨@adjunctionOfExactPairing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W V key'⟩⟩

end Copy

variable (k C) in
/-- One 2-category of morphisms of the copies. -/
def copyCat {ι : Type} (M : Type u) (i j : ι) : LinearTwoCat.{w, u} k where
  Obj := Copy k C M i j

section Copies

variable [BraidedCategory C] (ι : Type) (M : Type u) [Monoid M]

/-- Tensoring with a label on one side. -/
def shift {i j i' j' : ι} (t : copyCat k C M i j → copyCat k C M i' j')
    (ht : ∀ x y, x.val = y.val → (t x).val = (t y).val) :
    LinearTwoFun (copyCat k C M i j) (copyCat k C M i' j') t where
  map x y := Copy.relabel (ht x y)
  linear _ _ := ⟨{ map_add := rfl }, { map_smul := fun _ _ => rfl }⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  map_whiskerLeft _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map_whiskerRight _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (k C) in
/-- The copies of the delooping of `C` labelled by `M`, between equal elements of `ι`. -/
noncomputable def copies : LinearGrayCat.{w, u} k ι where
  hom i j := copyCat k C M i j
  unit _ := ⟨1, rfl⟩
  tensor a b := ⟨a.val * b.val, a.eq.trans b.eq⟩
  tensor_assoc _ _ _ := Copy.ext (mul_assoc _ _ _)
  unit_tensor _ := Copy.ext (one_mul _)
  tensor_unit _ := Copy.ext (mul_one _)
  left {_ _ _} a := shift ι M _ fun _ _ h => congrArg (a.val * ·) h
  right {_ _ _} b := shift ι M _ fun _ _ h => congrArg (· * b.val) h
  left_unit _ _ := Copy.relabel_heq_id (fun h => congrArg (_ * ·) h) (Copy.ext (one_mul _))
    (Copy.ext (one_mul _))
  right_unit _ _ := Copy.relabel_heq_id (fun h => congrArg (· * _) h) (Copy.ext (mul_one _))
    (Copy.ext (mul_one _))
  left_tensor _ _ _ _ := Copy.relabel_heq
    (fun h => congrArg (_ * ·) (congrArg (_ * ·) h)) (fun h => congrArg (_ * ·) h)
    (Copy.ext (mul_assoc _ _ _).symm) (Copy.ext (mul_assoc _ _ _).symm)
  right_tensor _ _ _ _ := Copy.relabel_heq
    (fun h => congrArg (· * _) (congrArg (· * _) h)) (fun h => congrArg (· * _) h)
    (Copy.ext (mul_assoc _ _ _)) (Copy.ext (mul_assoc _ _ _))
  left_right _ _ _ _ := Copy.relabel_heq
    (fun h => congrArg (_ * ·) (congrArg (· * _) h))
        (fun h => congrArg (· * _) (congrArg (_ * ·) h))
    (Copy.ext (mul_assoc _ _ _).symm) (Copy.ext (mul_assoc _ _ _).symm)
  interchange {_ _ _ a a' b b'} f g :=
    Copy.isoMk ((grayCat k C).interchange (i := 0) (j := 0) (l := 0) (a := ⟨⟩) (a' := ⟨⟩)
      (b := ⟨⟩) (b' := ⟨⟩) f.obj g.obj)
  interchange_natural_left η g :=
    (grayCat k C).interchange_natural_left (i := 0) (j := 0) (l := 0) (a := ⟨⟩) (a' := ⟨⟩)
      (b := ⟨⟩) (b' := ⟨⟩) η g.obj
  interchange_natural_right f _ _ θ :=
    (grayCat k C).interchange_natural_right (i := 0) (j := 0) (l := 0) (a := ⟨⟩) (a' := ⟨⟩)
      (b := ⟨⟩) (b' := ⟨⟩) f.obj θ
  interchange_comp_left f f' g := by
    erw [Copy.eqToHom_eq, Copy.eqToHom_eq]
    exact (grayCat k C).interchange_comp_left (i := 0) (j := 0) (l := 0) (a := ⟨⟩) (a' := ⟨⟩)
      (a'' := ⟨⟩) (b := ⟨⟩) (b' := ⟨⟩) f.obj f'.obj g.obj
    all_goals rfl
  interchange_comp_right f g g' := by
    erw [Copy.eqToHom_eq, Copy.eqToHom_eq]
    exact (grayCat k C).interchange_comp_right (i := 0) (j := 0) (l := 0) (a := ⟨⟩) (a' := ⟨⟩)
      (b := ⟨⟩) (b' := ⟨⟩) (b'' := ⟨⟩) f.obj g.obj g'.obj
    all_goals rfl
  left_interchange := @fun _ _ _ _ _ _ _ _ _ _ _ => Copy.cell_heq _ _
    (Copy.ext (mul_assoc _ _ _).symm) (Copy.ext (mul_assoc _ _ _).symm) rfl rfl HEq.rfl
  right_interchange := @fun _ _ _ _ _ _ _ _ _ _ _ => Copy.cell_heq _ _
    (Copy.ext (mul_assoc _ _ _)) (Copy.ext (mul_assoc _ _ _)) rfl rfl HEq.rfl
  middle_interchange := @fun _ _ _ _ _ _ _ _ _ _ _ => Copy.cell_heq _ _
    (Copy.ext (mul_assoc _ _ _)) (Copy.ext (mul_assoc _ _ _)) rfl rfl HEq.rfl

variable {ι} {M}

/-- Copies labelled by a group have duals. -/
theorem hasDuals_copies (Q : Type u) [Group Q] : (copies k C ι Q).HasDuals := by
  have h : ∀ {i j : ι} (x : (copies k C ι Q).hom i j) (y : (copies k C ι Q).hom j i),
      x.val * y.val = 1 → (copies k C ι Q).IsDualPair x y := fun {i j} x y e => by
    have e' : y.val * x.val = 1 := mul_eq_one_comm.1 e
    refine ⟨⟨𝟙_ (SignedWord C), fun n => absurd e' n⟩,
      ⟨𝟙_ (SignedWord C), fun n => absurd e.symm n⟩, ⟨eqToIso ?_⟩, ⟨eqToIso ?_⟩⟩
    all_goals
      refine Copy.Arrow.ext (SignedWord.ext ?_)
      iterate 4 erw [Copy.letters_comp]
      repeat erw [Copy.eqToHom_obj]
      rfl
  intro i j x
  exact ⟨⟨⟨x.val⁻¹, x.eq.symm⟩, h _ _ (mul_inv_cancel x.val)⟩,
    ⟨x.val⁻¹, x.eq.symm⟩, h _ _ (inv_mul_cancel x.val)⟩

variable (Q : Type u) [Monoid Q]

/-- Each identity 1-morphism between copies is non-zero. -/
theorem not_isZero_id_copies {i j : ι} (x : (copies k C ι Q).hom i j) : ¬ IsZero (𝟙 x) :=
  fun h =>
    haveI := SignedWord.simple_unit k (C := C)
    Simple.not_isZero (𝟙_ (SignedWord C)) ((Copy.isZero_iff _).1 h)

/-- Finitely many labels detect the copies. -/
theorem exists_detectedBy_copies [Finite Q] (i : ι) :
    ∃ (n : ℕ) (p : Fin n → (copies k C ι Q).hom i i),
      ((copies k C ι Q).hom i i).DetectedBy p := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  refine ⟨n, fun a => ⟨e.symm a, rfl⟩, fun y' y h H => ?_⟩
  have hy : (⟨e.symm (e y.val), rfl⟩ : Copy k C Q i i) = y := Copy.ext (e.symm_apply_apply _)
  refine (Copy.isZero_iff h).2 (((Copy.isZero_iff _).1 (H (e y.val) (eqToHom hy.symm))).of_iso
    (eqToIso (C := SignedWord C) (SignedWord.ext ?_)))
  erw [Copy.letters_comp, Copy.eqToHom_obj]
  exact (List.append_nil _).symm

/-- A family of copies that misses a label does not detect them. -/
theorem not_detectedBy_copies {i j : ι} {α : Sort*} (p : α → (copies k C ι Q).hom i j)
    (y : (copies k C ι Q).hom i j) (hy : ∀ a, (p a).val ≠ y.val) :
    ¬ ((copies k C ι Q).hom i j).DetectedBy p := fun h =>
  not_isZero_id_copies Q y (h (𝟙 y) fun a f =>
    LinearTwoCat.isZero_comp_left _ ((Copy.isZero_iff f).2 (f.isZero fun e => hy a e.symm)))

end Copies

namespace Copy

section

variable {ι : Type} {M : Type u} {i j : ι}

/-- A composite of transports is a transport. -/
theorem comp_eqToHom_five {x y : Copy k C M i j} {A B B' D D' F : x ⟶ y} (h₁ : A = B)
    (h₂ : B' = D) (h₃ : D' = F) (f : B ⟶ B') (g : D ⟶ D') (e : B.obj = B'.obj)
    (e' : D.obj = D'.obj) (e'' : A.obj = F.obj)
    (hf : f = (eqToHom e : B.obj ⟶ B'.obj)) (hg : g = (eqToHom e' : D.obj ⟶ D'.obj)) :
    eqToHom h₁ ≫ f ≫ eqToHom h₂ ≫ g ≫ eqToHom h₃ = (eqToHom e'' : A.obj ⟶ F.obj) := by
  subst h₁ h₂ h₃ hf hg
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact eqToHom_trans (C := SignedWord C) e e'

/-- A 2-morphism following two whiskered transports is that 2-morphism. -/
theorem whisker_transport_heq {x : Copy k C M i j} {A B₁ B₂ B₁' B₂' D F : x ⟶ x}
    (h₁ : A = B₁ ≫ B₂) (h₂ : B₁' ≫ B₂' = D) (f : B₁ ⟶ B₁') (g : B₂ ⟶ B₂') (t : D ⟶ F)
    (e : B₁.obj = B₁'.obj) (e' : B₂.obj = B₂'.obj)
    (hf : f = (eqToHom e : B₁.obj ⟶ B₁'.obj)) (hg : g = (eqToHom e' : B₂.obj ⟶ B₂'.obj)) :
    HEq (eqToHom h₁ ≫ Bicategory.whiskerRight f B₂ ≫ Bicategory.whiskerLeft B₁' g ≫ eqToHom h₂ ≫ t)
      t := by
  subst h₁ h₂ hf hg
  obtain ⟨B₁, _⟩ := B₁
  obtain ⟨B₁', _⟩ := B₁'
  obtain ⟨B₂, _⟩ := B₂
  obtain ⟨B₂', _⟩ := B₂'
  dsimp only at e e'
  subst e e'
  simp only [eqToHom_refl, Category.id_comp]
  refine heq_of_eq ?_
  change (𝟙 B₁ ▷ B₂) ≫ (B₁ ◁ 𝟙 B₂) ≫ t = t
  simp

/-- The word of a 1-morphism is unchanged by transport. -/
theorem castEnd_word {x x' : copyCat k C M i j} (h : x = x') (p : x ⟶ x) :
    ((LinearTwoCat.castEnd h).obj p).obj = p.obj := by
  subst h; rfl

end

variable [BraidedCategory C] {ι : Type} {M : Type u} [Monoid M] {i j : ι}

/-- Acting on the left keeps the word. -/
theorem actLeft_word (x : (copies k C ι M).hom i j) (z : (copies k C ι M).EndUnit j) :
    (((copies k C ι M).actLeft x).obj z).obj = z.obj :=
  castEnd_word _ _

/-- Acting on the right keeps the word. -/
theorem actRight_word (x : (copies k C ι M).hom i j) (z : (copies k C ι M).EndUnit i) :
    (((copies k C ι M).actRight x).obj z).obj = z.obj :=
  castEnd_word _ _

end Copy

section Central

variable [BraidedCategory C]

variable (k C) (ι : Type) (M : Type u) [Monoid M]

/-- The words as endomorphisms of a unit of the copies. -/
def toCopyUnit (i : ι) : SignedWord C ⥤ (copies k C ι M).EndUnit i where
  obj W := ⟨W, fun h => absurd rfl h⟩
  map f := f

noncomputable instance (i : ι) : (toCopyUnit k C ι M i).Monoidal :=
  CategoryTheory.Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun u v w => by
        exact (by simp : 𝟙 (u ⊗ v) ▷ w ≫ 𝟙 ((u ⊗ v) ⊗ w) ≫ (α_ u v w).hom =
          (α_ u v w).hom ≫ u ◁ 𝟙 (v ⊗ w) ≫ 𝟙 (u ⊗ (v ⊗ w)))
      left_unitality := fun u => by
        exact (by simp : (λ_ u).hom = 𝟙 (𝟙_ _) ▷ u ≫ 𝟙 (𝟙_ _ ⊗ u) ≫ (λ_ u).hom)
      right_unitality := fun u => by
        exact (by simp : (ρ_ u).hom = u ◁ 𝟙 (𝟙_ _) ≫ 𝟙 (u ⊗ 𝟙_ _) ≫ (ρ_ u).hom) }

noncomputable instance (i : ι) : (toCopyUnit k C ι M i).Braided where
  braided u v := by
    refine ((Category.id_comp _).trans ?_).trans (Category.comp_id _).symm
    exact (eq_of_heq (((copies k C ι M).grayMonoid i).endUnitBraiding_inv
      ((toCopyUnit k C ι M i).obj v) ((toCopyUnit k C ι M i).obj u))).symm

variable {k C ι M}

omit [Preadditive C] in
/-- Words equal to a transparent word slide past every word. -/
theorem slide_eq {A B A' B' z f : SignedWord C} (hA : A = z) (hB : B = z) (hA' : A' = z)
    (hB' : B' = z) (hz : TensorCat.mugerCenter (SignedWord C) z) (r : A ⊗ f ⟶ f ⊗ A')
    (s : B ⊗ f ⟶ f ⊗ B') (hr : HEq r (β_ f z).inv) (hs : HEq s (β_ z f).hom) :
    eqToHom (hA.trans hB.symm) ▷ f ≫ s = r ≫ f ◁ eqToHom (hA'.trans hB'.symm) := by
  subst hA hB hA' hB'
  obtain rfl := eq_of_heq hr
  obtain rfl := eq_of_heq hs
  simpa using (Iso.comp_hom_eq_id _).1 (hz f trivial)

variable {E : Type*} [Category E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] (j : E ⥤ SignedWord C) [j.Braided] [j.Additive] [j.Linear k]
  (hj : ∀ e, TensorCat.mugerCenter (SignedWord C) (j.obj e))

variable (ι M) in
/-- A braided linear functor to transparent words, as a central functor to the copies. -/
noncomputable def copiesCentralFunctor : (copies k C ι M).CentralFunctor E where
  fn i := j ⋙ toCopyUnit k C ι M i
  linear i := ⟨⟨fun {_ _ f g} => j.map_add (f := f) (g := g)⟩, ⟨fun f r => j.map_smul r f⟩⟩
  halfBraiding e {i l} x := Copy.isoMk (eqToIso
    ((Copy.actRight_word x ((j ⋙ toCopyUnit k C ι M i).obj e)).trans
      (Copy.actLeft_word x ((j ⋙ toCopyUnit k C ι M l).obj e)).symm))
  natural e {i l x y} f := by
    refine slide_eq (f := f.obj) (Copy.actRight_word x _) (Copy.actLeft_word x _)
      (Copy.actRight_word y _) (Copy.actLeft_word y _) (hj e)
      ((copies k C ι M).swapRight _ f).hom ((copies k C ι M).swapLeft _ f).hom ?_ ?_
    · exact LinearTwoCat.castSquare_hom_heq _ _ _ _
    · exact LinearTwoCat.castSquare_hom_heq _ _ _ _
  tensor e {i l m} x y := (Copy.comp_eqToHom_five
    ((copies k C ι M).actRight_tensor x y ((j ⋙ toCopyUnit k C ι M i).obj e))
    ((copies k C ι M).act_middle x y ((j ⋙ toCopyUnit k C ι M l).obj e))
    ((copies k C ι M).actLeft_tensor x y ((j ⋙ toCopyUnit k C ι M m).obj e)).symm _ _
    ((Copy.actRight_word x ((j ⋙ toCopyUnit k C ι M i).obj e)).trans
      (Copy.actLeft_word x ((j ⋙ toCopyUnit k C ι M l).obj e)).symm)
    ((Copy.actRight_word y ((j ⋙ toCopyUnit k C ι M l).obj e)).trans
      (Copy.actLeft_word y ((j ⋙ toCopyUnit k C ι M m).obj e)).symm)
    ((Copy.actRight_word ((copies k C ι M).tensor x y) ((j ⋙ toCopyUnit k C ι M i).obj e)).trans
      (Copy.actLeft_word ((copies k C ι M).tensor x y)
        ((j ⋙ toCopyUnit k C ι M m).obj e)).symm) rfl rfl).symm
  natural_hom {e e'} a {i l} x := by
    refine eq_of_heq ((comp_eqToHom_heq (C := SignedWord C) _
      ((Copy.actRight_word x ((j ⋙ toCopyUnit k C ι M i).obj e')).trans
        (Copy.actLeft_word x ((j ⋙ toCopyUnit k C ι M l).obj e')).symm)).trans
      (HEq.trans ?_ (eqToHom_comp_heq (C := SignedWord C) _
        ((Copy.actRight_word x ((j ⋙ toCopyUnit k C ι M i).obj e)).trans
          (Copy.actLeft_word x ((j ⋙ toCopyUnit k C ι M l).obj e)).symm)).symm))
    refine (LinearTwoCat.castEnd_map_heq _ _).trans (HEq.trans ?_
      (LinearTwoCat.castEnd_map_heq ((copies k C ι M).tensor_unit x)
        ((((copies k C ι M).left x).map _ _).map ((j ⋙ toCopyUnit k C ι M l).map a))).symm)
    exact HEq.rfl
  monoidal e e' {i l} x := by
    refine eq_of_heq ((comp_eqToHom_heq (C := SignedWord C) _
      ((Copy.actRight_word x ((j ⋙ toCopyUnit k C ι M i).obj (e ⊗ e'))).trans
        (Copy.actLeft_word x ((j ⋙ toCopyUnit k C ι M l).obj (e ⊗ e'))).symm)).trans
      (HEq.trans ?_ (Copy.whisker_transport_heq
        ((copies k C ι M).actRight_comp x ((j ⋙ toCopyUnit k C ι M i).obj e)
          ((j ⋙ toCopyUnit k C ι M i).obj e'))
        ((copies k C ι M).actLeft_comp x ((j ⋙ toCopyUnit k C ι M l).obj e)
          ((j ⋙ toCopyUnit k C ι M l).obj e')).symm _ _ _
        ((Copy.actRight_word x ((j ⋙ toCopyUnit k C ι M i).obj e)).trans
          (Copy.actLeft_word x ((j ⋙ toCopyUnit k C ι M l).obj e)).symm)
        ((Copy.actRight_word x ((j ⋙ toCopyUnit k C ι M i).obj e')).trans
          (Copy.actLeft_word x ((j ⋙ toCopyUnit k C ι M l).obj e')).symm) rfl rfl).symm))
    refine (LinearTwoCat.castEnd_map_heq _ _).trans (HEq.trans ?_
      (LinearTwoCat.castEnd_map_heq ((copies k C ι M).tensor_unit x)
        ((((copies k C ι M).left x).map _ _).map
          (Functor.LaxMonoidal.μ (j ⋙ toCopyUnit k C ι M l) e e'))).symm)
    exact HEq.rfl

end Central

end HigherFusion.Delooping
