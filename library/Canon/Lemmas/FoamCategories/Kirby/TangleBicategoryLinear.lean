/-
The hom categories of the bicategory of complexes of tangles are linear, and so is whiskering.
-/
import Canon.Lemmas.FoamCategories.Kirby.BlockCalculus

/-!
# Linearity of the bicategory of complexes of tangles

Homotopy classes of chain maps form modules, and stacking is linear in either class.  So whiskering
in the bicategory of complexes of tangles, and extending a map of a block to a tower, are linear.

## Main results

* `FoamCat.stackClass_add_left`, `FoamCat.stackClass_smul_left`: linearity of stacking.
* `FoamCat.extendBelow_smul`, `FoamCat.extendAbove_smul`: linearity of extending.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {a b c : ℕ}

section Entries

/-- Stacking smoothings is additive in the upper morphism. -/
theorem stackMap_add_left {P P' : ShiftedDotted k (b + c)} {Q Q' : ShiftedDotted k (a + b)}
    (f f' : P ⟶ P') (g : Q ⟶ Q') : stackMap (f + f') g = stackMap f g + stackMap f' g := by
  have key : ∀ u : P ⟶ P', (fun l => (stackSlotsHom u g l).hom) =
      Function.update (fun l => (stackSlotsHom f g l).hom) (0 : Fin 2) u.hom := fun u => by
    funext l
    match l with
    | ⟨0, _⟩ => exact (Function.update_self (0 : Fin 2) u.hom
      (fun l => (stackSlotsHom f g l).hom)).symm
    | ⟨1, _⟩ => exact (Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide) u.hom
      (fun l => (stackSlotsHom f g l).hom)).symm
  refine WideSubcategory.hom_ext _ ?_
  change (stackArcs a b c).dotlMap k (isDrawable_stackArcs a b c)
      (fun l => (stackSlotsHom (f + f') g l).hom) =
    (stackArcs a b c).dotlMap k (isDrawable_stackArcs a b c)
        (fun l => (stackSlotsHom f g l).hom) +
      (stackArcs a b c).dotlMap k (isDrawable_stackArcs a b c)
        (fun l => (stackSlotsHom f' g l).hom)
  rw [key (f + f'), key f, key f']
  exact (stackArcs a b c).dotlMap_update_add k (isDrawable_stackArcs a b c) _ _ _ _

/-- Stacking smoothings is additive in the lower morphism. -/
theorem stackMap_add_right {P P' : ShiftedDotted k (b + c)} {Q Q' : ShiftedDotted k (a + b)}
    (f : P ⟶ P') (g g' : Q ⟶ Q') : stackMap f (g + g') = stackMap f g + stackMap f g' := by
  have key : ∀ u : Q ⟶ Q', (fun l => (stackSlotsHom f u l).hom) =
      Function.update (fun l => (stackSlotsHom f g l).hom) (1 : Fin 2) u.hom := fun u => by
    funext l
    match l with
    | ⟨0, _⟩ => exact (Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide) u.hom
      (fun l => (stackSlotsHom f g l).hom)).symm
    | ⟨1, _⟩ => exact (Function.update_self (1 : Fin 2) u.hom
      (fun l => (stackSlotsHom f g l).hom)).symm
  refine WideSubcategory.hom_ext _ ?_
  change (stackArcs a b c).dotlMap k (isDrawable_stackArcs a b c)
      (fun l => (stackSlotsHom f (g + g') l).hom) =
    (stackArcs a b c).dotlMap k (isDrawable_stackArcs a b c)
        (fun l => (stackSlotsHom f g l).hom) +
      (stackArcs a b c).dotlMap k (isDrawable_stackArcs a b c)
        (fun l => (stackSlotsHom f g' l).hom)
  rw [key (g + g'), key g, key g']
  exact (stackArcs a b c).dotlMap_update_add k (isDrawable_stackArcs a b c) _ _ _ _

/-- Entries are additive in the chain map. -/
theorem slotEntry_slotHom_add {n : ℕ} {K L : CochainComplex (Mat_ (ShiftedDotted k n)) ℤ}
    (f g : K ⟶ L) (x : ComplexSummand K) (y : ComplexSummand L) :
    slotEntry (slotHom (f + g)) x y = slotEntry (slotHom f) x y + slotEntry (slotHom g) x y := by
  obtain ⟨⟨p, hp⟩, x⟩ := x
  obtain ⟨⟨q, hq⟩, y⟩ := y
  simp only [slotEntry]
  by_cases h : p = q
  · subst h
    rw [slotHom_self, slotHom_self, slotHom_self]
    rfl
  · rw [slotHom_of_ne _ h, slotHom_of_ne _ h, slotHom_of_ne _ h]
    exact (add_zero _).symm

variable {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)}

/-- Stacking is additive in the upper chain map. -/
theorem stackHom_add_left (f f' : X.1 ⟶ X'.1) (g : Y.1 ⟶ Y'.1) :
    stackHom (f + f') g = stackHom f g + stackHom f' g := by
  refine HomologicalComplex.hom_ext _ _ fun r => funext fun z => funext fun w => ?_
  refine (cancel_mono (stackSummandIso w.1).hom).1 ?_
  refine (stackHom_summand (f + f') g z w).trans ?_
  rw [slotEntry_slotHom_add, stackMap_add_left]
  exact (Preadditive.comp_add _ _ _ _ _ _).trans ((congrArg₂ (· + ·) (stackHom_summand f g z w).symm
    (stackHom_summand f' g z w).symm).trans (Preadditive.add_comp _ _ _ _ _ _).symm)

/-- Stacking is additive in the lower chain map. -/
theorem stackHom_add_right (f : X.1 ⟶ X'.1) (g g' : Y.1 ⟶ Y'.1) :
    stackHom f (g + g') = stackHom f g + stackHom f g' := by
  refine HomologicalComplex.hom_ext _ _ fun r => funext fun z => funext fun w => ?_
  refine (cancel_mono (stackSummandIso w.1).hom).1 ?_
  refine (stackHom_summand f (g + g') z w).trans ?_
  rw [slotEntry_slotHom_add, stackMap_add_right]
  exact (Preadditive.comp_add _ _ _ _ _ _).trans ((congrArg₂ (· + ·) (stackHom_summand f g z w).symm
    (stackHom_summand f g' z w).symm).trans (Preadditive.add_comp _ _ _ _ _ _).symm)

variable (f f' : toHtpy.obj X.1 ⟶ toHtpy.obj X'.1) (g g' : toHtpy.obj Y.1 ⟶ toHtpy.obj Y'.1)

/-- Stacking classes is additive in the upper one. -/
theorem stackClass_add_left : stackClass (f + f') g = stackClass f g + stackClass f' g := by
  obtain ⟨f, rfl⟩ := toHtpy.map_surjective f
  obtain ⟨f', rfl⟩ := toHtpy.map_surjective f'
  obtain ⟨g, rfl⟩ := toHtpy.map_surjective g
  simp only [← Functor.map_add, stackClass_map, stackHom_add_left]

/-- Stacking classes is additive in the lower one. -/
theorem stackClass_add_right : stackClass f (g + g') = stackClass f g + stackClass f g' := by
  obtain ⟨f, rfl⟩ := toHtpy.map_surjective f
  obtain ⟨g, rfl⟩ := toHtpy.map_surjective g
  obtain ⟨g', rfl⟩ := toHtpy.map_surjective g'
  simp only [← Functor.map_add, stackClass_map, stackHom_add_right]

/-- Stacking classes is linear in the upper one. -/
theorem stackClass_smul_left (s : k) : stackClass (s • f) g = s • stackClass f g := by
  obtain ⟨f, rfl⟩ := toHtpy.map_surjective f
  obtain ⟨g, rfl⟩ := toHtpy.map_surjective g
  simp only [← Functor.map_smul, stackClass_map, stackHom_smul_left]

/-- Stacking classes is linear in the lower one. -/
theorem stackClass_smul_right (s : k) : stackClass f (s • g) = s • stackClass f g := by
  obtain ⟨f, rfl⟩ := toHtpy.map_surjective f
  obtain ⟨g, rfl⟩ := toHtpy.map_surjective g
  simp only [← Functor.map_smul, stackClass_map, stackHom_smul_right]

end Entries

/-- The hom categories of the bicategory of complexes of tangles are preadditive. -/
instance TangleBicat.homPreadditive (x y : TangleBicat k) : Preadditive (x ⟶ y) where
  homGroup f g := inferInstanceAs (AddCommGroup (toHtpy.obj f.1 ⟶ toHtpy.obj g.1))
  add_comp P Q R f f' g := Preadditive.add_comp (toHtpy.obj P.1) (toHtpy.obj Q.1)
    (toHtpy.obj R.1) f f' g
  comp_add P Q R f g g' := Preadditive.comp_add (toHtpy.obj P.1) (toHtpy.obj Q.1)
    (toHtpy.obj R.1) f g g'

/-- The hom categories of the bicategory of complexes of tangles are linear. -/
instance TangleBicat.homLinear (x y : TangleBicat k) : Linear k (x ⟶ y) where
  homModule f g := inferInstanceAs (Module k (toHtpy.obj f.1 ⟶ toHtpy.obj g.1))
  smul_comp P Q R s f g := Linear.smul_comp (toHtpy.obj P.1) (toHtpy.obj Q.1) (toHtpy.obj R.1) s f g
  comp_smul P Q R f s g := Linear.comp_smul (toHtpy.obj P.1) (toHtpy.obj Q.1) (toHtpy.obj R.1) f s g

namespace TangleBicat

variable {x y z : TangleBicat k} (f : x ⟶ y) {g g' : y ⟶ z} {h h' : x ⟶ y} (i : y ⟶ z)

/-- Whiskering on the left is additive. -/
@[simp]
theorem whiskerLeft_add (η θ : g ⟶ g') : f ◁ (η + θ) = f ◁ η + f ◁ θ :=
  stackClass_add_left η θ _

/-- Whiskering on the left is linear. -/
@[simp]
theorem whiskerLeft_smul (s : k) (η : g ⟶ g') : f ◁ (s • η) = s • f ◁ η :=
  stackClass_smul_left η _ s

/-- Whiskering on the left keeps zero. -/
@[simp]
theorem whiskerLeft_zero : f ◁ (0 : g ⟶ g') = 0 := by
  simpa using whiskerLeft_smul f (0 : k) (0 : g ⟶ g')

/-- Whiskering on the right is additive. -/
@[simp]
theorem add_whiskerRight (η θ : h ⟶ h') : (η + θ) ▷ i = η ▷ i + θ ▷ i :=
  stackClass_add_right _ η θ

/-- Whiskering on the right is linear. -/
@[simp]
theorem smul_whiskerRight (s : k) (η : h ⟶ h') : (s • η) ▷ i = s • η ▷ i :=
  stackClass_smul_right _ η s

/-- Whiskering on the right keeps zero. -/
@[simp]
theorem zero_whiskerRight : (0 : h ⟶ h') ▷ i = 0 := by
  simpa using smul_whiskerRight i (0 : k) (0 : h ⟶ h')

end TangleBicat

section Extend

variable {n m p c : ℕ} (pre : List TowerStage) {B B' : List TowerStage} (post : List TowerStage)
  (hpre : towerAfter n pre = m)

/-- Extending below is linear. -/
theorem extendBelow_smul (hB : towerAfter m B = c) (hB' : towerAfter m B' = c)
    (h : towerAfter n (pre ++ B) = c) (h' : towerAfter n (pre ++ B') = c) (s : k)
    (g : towerArrow k m B hB ⟶ towerArrow k m B' hB') :
    extendBelow pre hpre hB hB' h h' (s • g) = s • extendBelow pre hpre hB hB' h h' g := by
  simp [extendBelow]

/-- Extending below is additive. -/
theorem extendBelow_add (hB : towerAfter m B = c) (hB' : towerAfter m B' = c)
    (h : towerAfter n (pre ++ B) = c) (h' : towerAfter n (pre ++ B') = c)
    (g g' : towerArrow k m B hB ⟶ towerArrow k m B' hB') :
    extendBelow pre hpre hB hB' h h' (g + g') =
      extendBelow pre hpre hB hB' h h' g + extendBelow pre hpre hB hB' h h' g' := by
  simp [extendBelow]

/-- Extending above is linear. -/
theorem extendAbove_smul {b : ℕ} (hB : towerAfter m B = b) (hB' : towerAfter m B' = b)
    (hpost : towerAfter b post = c) (h : towerAfter m (B ++ post) = c)
    (h' : towerAfter m (B' ++ post) = c) (s : k)
    (g : towerArrow k m B hB ⟶ towerArrow k m B' hB') :
    extendAbove post hB hB' hpost h h' (s • g) = s • extendAbove post hB hB' hpost h h' g := by
  simp [extendAbove]

/-- Extending above is additive. -/
theorem extendAbove_add {b : ℕ} (hB : towerAfter m B = b) (hB' : towerAfter m B' = b)
    (hpost : towerAfter b post = c) (h : towerAfter m (B ++ post) = c)
    (h' : towerAfter m (B' ++ post) = c)
    (g g' : towerArrow k m B hB ⟶ towerArrow k m B' hB') :
    extendAbove post hB hB' hpost h h' (g + g') =
      extendAbove post hB hB' hpost h h' g + extendAbove post hB hB' hpost h h' g' := by
  simp [extendAbove]

end Extend

end FoamCat

end
