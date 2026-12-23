/-
Tests of the stacks of chain maps and of their extensions to towers.
-/
import Canon.Lemmas.FoamCategories.Kirby.TowerWhisker
import Canon.Lemmas.FoamCategories.Kirby.StackCalculus
import Canon.Lemmas.FoamCategories.Kirby.StackUnitNaturality
import Canon.Lemmas.FoamCategories.Kirby.StraightStages
import Canon.Lemmas.FoamCategories.Kirby.Planar.ShiftedDot
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.NonzeroSummands
import Canon.Lemmas.BarNatan.JonesWenzl.StackComplexUnits
import Canon.Lemmas.FoamCategories.Kirby.StrandDot
import Canon.FoamCategories.Kirby.LocalMove.Sanity

/-!
# Tests of stacked maps

* Identities stack to the identity, stacks compose factor by factor, a zero factor gives zero and
  homotopic maps have homotopic stacks.
* Stacked maps are the composite of the maps of one factor, in either order.
* Straight strands are a unit: a map stacked with their identity, on either side, is that map.
* Cobordisms in any two heights stack to the stacked cobordism without a sign, the entries of a
  stack of any maps are the stacks of their entries, and the stack is linear in either map.
* Extending an identity gives the identity, extending composable maps gives the composite, zero
  gives zero and homotopic maps have homotopic extensions.
* Stacking maps three high does not depend on the bracketing.
* A map that is neither zero nor the identity stays so when a straight stage is put below it.
* Above one or two stages, with any crossings and shifts, a map is stacked on their identities; so
  a homotopy equivalence for the second Reidemeister move extends to one above any stage.
* A dot on a strand put above a stage is its stack with an identity and stays nonzero.
* Straight strands on straight strands are not zero, so their identity is not the zero map.
-/

noncomputable section

namespace FoamCat.TowerWhiskerTest

open CategoryTheory CategoryTheory.Limits BarNatan

variable {k : Type} [CommRing k]

/-- Identities stack to the identity. -/
theorem stackHom_identities {a b c : ℕ} (X : TangleKom k (b + c)) (Y : TangleKom k (a + b)) :
    stackHom (𝟙 X.1) (𝟙 Y.1) = 𝟙 (X.stack Y).1 :=
  stackHom_id X Y

/-- Stacks compose factor by factor. -/
theorem stackHom_composites {a b c : ℕ} {X X' X'' : TangleKom k (b + c)}
    {Y Y' Y'' : TangleKom k (a + b)} (f : X.1 ⟶ X'.1) (f' : X'.1 ⟶ X''.1) (g : Y.1 ⟶ Y'.1)
    (g' : Y'.1 ⟶ Y''.1) : stackHom f g ≫ stackHom f' g' = stackHom (f ≫ f') (g ≫ g') :=
  stackHom_comp f f' g g'

/-- The matrices of the zero map are zero. -/
theorem slotHom_zero {A : Type*} [Category A] [Preadditive A]
    {K L : HomologicalComplex (Mat_ A) (ComplexShape.up ℤ)} (p q : ℤ) :
    slotHom (0 : K ⟶ L) p q = 0 := by
  unfold slotHom
  split <;> simp

/-- The stack of the zero map is zero. -/
theorem stackHom_zero {a b c : ℕ} {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)}
    (g : Y.1 ⟶ Y'.1) : stackHom (0 : X.1 ⟶ X'.1) g = 0 :=
  HomologicalComplex.hom_ext _ _ fun _ => funext fun _ => funext fun _ =>
    (one_smul ℤ _).trans (isSlotAdditive_stackOp.map_eq_zero _ 0
      (congrFun (congrFun (slotHom_zero _ _) _) _))

/-- A zero map in the lower factor gives zero too, whatever the upper map is. -/
theorem stackHom_zero_lower {a b c : ℕ} {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)}
    (f : X.1 ⟶ X'.1) : stackHom f (0 : Y.1 ⟶ Y'.1) = 0 :=
  HomologicalComplex.hom_ext _ _ fun _ => funext fun _ => funext fun _ =>
    (one_smul ℤ _).trans (isSlotAdditive_stackOp.map_eq_zero _ 1
      (congrFun (congrFun (slotHom_zero _ _) _) _))

/-- Homotopic maps have homotopic stacks. -/
theorem stackHom_homotopic {a b c : ℕ} {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)}
    {f f' : X.1 ⟶ X'.1} {g g' : Y.1 ⟶ Y'.1} (hf : Homotopy f f') (hg : Homotopy g g') :
    Nonempty (Homotopy (stackHom f g) (stackHom f' g')) :=
  nonempty_homotopy_stackHom hf hg

/-- **Straight strands below are a unit for maps**: a map stacked on their identity is the map,
along the isomorphism that removes the strands. -/
theorem stackHom_straight_below {b c : ℕ} {X X' : TangleKom k (b + c)} (f : X.1 ⟶ X'.1) :
    (stackUnitBelowIso X).inv ≫ stackHom f (𝟙 (wordComplex k b []).1) ≫
      (stackUnitBelowIso X').hom = f :=
  (congrArg ((stackUnitBelowIso X).inv ≫ ·) (stackUnitBelowIso_naturality f).symm).trans
    (Iso.inv_hom_id_assoc _ _)

/-- **Straight strands above are a unit for maps** in the same way. -/
theorem stackHom_straight_above {a b : ℕ} {Y Y' : TangleKom k (a + b)} (g : Y.1 ⟶ Y'.1) :
    (stackUnitAboveIso Y).inv ≫ stackHom (𝟙 (wordComplex k b []).1) g ≫
      (stackUnitAboveIso Y').hom = g :=
  (congrArg ((stackUnitAboveIso Y).inv ≫ ·) (stackUnitAboveIso_naturality g).symm).trans
    (Iso.inv_hom_id_assoc _ _)

/-- **Cobordisms stack without a sign in any heights**: for maps `u` and `v` of single smoothings
in heights `r` and `r'`, odd or even, the only entry of the stack is `u` on top of `v`. -/
theorem stackHom_cobordisms {a b c : ℕ} (r r' : ℤ) {P P' : ShiftedDotted k (b + c)}
    {Q Q' : ShiftedDotted k (a + b)} (u : P ⟶ P') (v : Q ⟶ Q')
    (z : AboveIndex (stackFamily (summandKom r P).1 (summandKom r' Q).1) (r + r'))
    (w : AboveIndex (stackFamily (summandKom r P').1 (summandKom r' Q').1) (r + r')) :
    (stackHom (X := summandKom r P) (X' := summandKom r P') (Y := summandKom r' Q)
        (Y' := summandKom r' Q') (oneSummandHom r u) (oneSummandHom r' v)).f (r + r') z w ≫
      (stackSummandIso w.1).hom = (stackSummandIso z.1).hom ≫ stackMap u v :=
  (stackHom_summand _ _ z w).trans (congrArg ((stackSummandIso z.1).hom ≫ ·)
    (congrArg₂ stackMap (slotEntry_oneSummandHom r u _ _) (slotEntry_oneSummandHom r' v _ _)))

/-- **The entries of a stack of maps** of any complexes: between two pairs of summands the entry of
the upper map on top of the entry of the lower one, with the sign `+1`. -/
theorem stackHom_entries {a b c : ℕ} {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)}
    (f : X.1 ⟶ X'.1) (g : Y.1 ⟶ Y'.1) {r : ℤ} (z : AboveIndex (stackFamily X.1 Y.1) r)
    (w : AboveIndex (stackFamily X'.1 Y'.1) r) :
    (stackHom f g).f r z w ≫ (stackSummandIso w.1).hom = (stackSummandIso z.1).hom ≫
      stackMap (slotEntry (slotHom f) (upperSummand z.1) (upperSummand w.1))
        (slotEntry (slotHom g) (lowerSummand z.1) (lowerSummand w.1)) :=
  stackHom_summand f g z w

/-- No other chain map has these entries. -/
theorem eq_stackHom {a b c : ℕ} {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)}
    {f : X.1 ⟶ X'.1} {g : Y.1 ⟶ Y'.1} {h : (X.stack Y).1 ⟶ (X'.stack Y').1}
    (hh : ∀ (r : ℤ) (z : AboveIndex (stackFamily X.1 Y.1) r)
      (w : AboveIndex (stackFamily X'.1 Y'.1) r),
      h.f r z w ≫ (stackSummandIso w.1).hom = (stackSummandIso z.1).hom ≫
        stackMap (slotEntry (slotHom f) (upperSummand z.1) (upperSummand w.1))
          (slotEntry (slotHom g) (lowerSummand z.1) (lowerSummand w.1))) : h = stackHom f g :=
  HomologicalComplex.hom_ext _ _ fun r => funext fun z => funext fun w =>
    (cancel_mono (stackSummandIso w.1).hom).1 ((hh r z w).trans (stackHom_summand f g z w).symm)

/-- The stack is linear in the upper and in the lower map. -/
theorem stackHom_linear {a b c : ℕ} {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)}
    (s : k) (f : X.1 ⟶ X'.1) (g : Y.1 ⟶ Y'.1) :
    stackHom (s • f) g = s • stackHom f g ∧ stackHom f (s • g) = s • stackHom f g :=
  ⟨stackHom_smul_left s f g, stackHom_smul_right s f g⟩

/-- Straight strands on straight strands are not zero. -/
theorem stack_straight_ne_zero [Nontrivial k] (n : ℕ) :
    ¬ IsZero ((wordComplex k n []).stack (wordComplex k n [])).1 := by
  intro h
  let D := Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)
  have hD : boundedAbove (diagramComplex k (ComplexShape.up ℤ) D) :=
    (boundedAbove_oneSummand (c := ComplexShape.up ℤ) 0 (ShiftedDotted.of k D 0)).imp fun N hN i hi =>
      (hN i hi).of_iso ((HomologicalComplex.eval _ _ i).mapIso (diagramIsoOneSummand (sh := ComplexShape.up ℤ) D))
  obtain ⟨e⟩ := nonempty_stackComplex_id_left (Or.inl rfl) (wordComplex k n []).1 hD
    (wordComplex k n []).2
  have h1 := (h.of_iso (stackComplexMapIso (Or.inl rfl) hD (wordComplex k n []).2
    (wordComplex k n []).2 (wordComplex k n []).2 (diagramIsoOneSummand D) (Iso.refl _))).of_iso
    e.symm
  exact id_shiftedDotted_ne_zero (ShiftedDotted.of k D 0)
    (id_eq_zero_of_isZero (sh := ComplexShape.up ℤ) 0 (ShiftedDotted.of k D 0) ((HomologicalComplex.eval _ _ 0).map_isZero h1))

/-- So the identity of two stages of straight strands is not zero. -/
theorem stackHom_id_ne_zero [Nontrivial k] (n : ℕ) :
    stackHom (𝟙 (wordComplex k n []).1) (𝟙 (wordComplex k n []).1) ≠ 0 := fun h =>
  stack_straight_ne_zero n ((IsZero.iff_id_eq_zero _).2 ((stackHom_id _ _).symm.trans h))

/-- An identity above a fixed complex is the identity of the stack. -/
theorem stackAboveHom_id {a b c : ℕ} (X : TangleKom k (b + c)) (Y : TangleKom k (a + b)) :
    stackAboveHom Y rfl (X' := X) (𝟙 X.1) = 𝟙 (X.stack Y).1 :=
  stackHom_id X Y

/-- An identity renamed and carried along an isomorphism and back is the identity. -/
theorem transportHom_id {a b c : ℕ} (e : b = c) {A : TangleKom k (a + c)} {X : TangleKom k (a + b)}
    (α : A.1 ≅ (castTop e X).1) :
    transportHom e e rfl rfl α α (𝟙 X.1) = 𝟙 A.1 := by
  subst e
  exact (congrArg (α.hom ≫ ·) (Category.id_comp α.inv)).trans α.hom_inv_id

/-- **An identity of the stages above extends to the identity of the tower.** -/
theorem whiskerBelow_id : ∀ {n : ℕ} (pre : List TowerStage) {M : List TowerStage} (hM : M ≠ []),
    whiskerBelow pre hM hM rfl rfl (𝟙 (towerComplex k (towerAfter n pre) M).1) =
      𝟙 (towerComplex k n (pre ++ M)).1
  | _, [], _, _ => rfl
  | n, [s], _, hM => by
    exact (congrArg (transportHom _ _ rfl rfl (towerConsIso n s hM) (towerConsIso n s hM))
      (stackHom_id _ _)).trans (transportHom_id _ _)
  | n, s :: t :: pre, M, hM => by
    refine Eq.trans (congrArg (transportHom _ _ rfl rfl
      (towerConsIso n s (S := t :: pre ++ M) (List.cons_ne_nil _ _))
      (towerConsIso n s (S := t :: pre ++ M) (List.cons_ne_nil _ _))) ?_) (transportHom_id _ _)
    exact (congrArg (fun g => stackHom g (𝟙 (s.toKom k n).1))
      (whiskerBelow_id (t :: pre) hM)).trans (stackHom_id _ _)

/-- **Stacking maps is associative**, along the associator. -/
theorem stackHom_assoc {a b c d : ℕ} {X X' : TangleKom k (c + d)} {Y Y' : TangleKom k (b + c)}
    {Z Z' : TangleKom k (a + b)} (f : X.1 ⟶ X'.1) (g : Y.1 ⟶ Y'.1) (h : Z.1 ⟶ Z'.1) :
    (stackComplexAssocIso (Or.inl rfl) X.2 Y.2 Z.2).hom ≫ stackHom (X := X.stack Y)
        (X' := X'.stack Y') (stackHom f g) h =
      stackHom (Y := Y.stack Z) (Y' := Y'.stack Z') f (stackHom g h) ≫
        (stackComplexAssocIso (Or.inl rfl) X'.2 Y'.2 Z'.2).hom :=
  stackComplexAssocIso_naturality f g h

/-- Carrying along an isomorphism keeps composites, zero and homotopies. -/
theorem transportHom_laws {a b c : ℕ} (e : b = c) {A : TangleKom k (a + c)}
    {X : TangleKom k (a + b)} (α : A.1 ≅ (castTop e X).1) :
    (∀ f g : X.1 ⟶ X.1, transportHom e e rfl rfl α α (f ≫ g) =
        transportHom e e rfl rfl α α f ≫ transportHom e e rfl rfl α α g) ∧
      transportHom e e rfl rfl α α (0 : X.1 ⟶ X.1) = 0 ∧
      ∀ f g : X.1 ⟶ X.1, Homotopy f g →
        Nonempty (Homotopy (transportHom e e rfl rfl α α f) (transportHom e e rfl rfl α α g)) := by
  subst e
  refine ⟨fun f g => ?_, ?_, fun f g h => ⟨(h.compRight α.inv).compLeft α.hom⟩⟩
  · let β : A.1 ≅ X.1 := α
    show β.hom ≫ (f ≫ g) ≫ β.inv = (β.hom ≫ f ≫ β.inv) ≫ β.hom ≫ g ≫ β.inv
    simp
  · exact (congrArg (α.hom ≫ ·) zero_comp).trans comp_zero

/-- **Extending respects composition, zero and homotopy.** -/
theorem whiskerBelow_laws : ∀ {n : ℕ} (pre : List TowerStage) {M : List TowerStage} (hM : M ≠ []),
    (∀ f g : (towerComplex k (towerAfter n pre) M).1 ⟶ (towerComplex k (towerAfter n pre) M).1,
        whiskerBelow pre hM hM rfl rfl (f ≫ g) =
          whiskerBelow pre hM hM rfl rfl f ≫ whiskerBelow pre hM hM rfl rfl g) ∧
      whiskerBelow pre hM hM rfl rfl (0 : (towerComplex k (towerAfter n pre) M).1 ⟶
        (towerComplex k (towerAfter n pre) M).1) = 0 ∧
      ∀ f g : (towerComplex k (towerAfter n pre) M).1 ⟶ (towerComplex k (towerAfter n pre) M).1,
        Homotopy f g → Nonempty (Homotopy (whiskerBelow pre hM hM rfl rfl f)
          (whiskerBelow pre hM hM rfl rfl g))
  | _, [], _, _ => ⟨fun _ _ => rfl, rfl, fun _ _ h => ⟨h⟩⟩
  | n, [s], M, hM => by
    obtain ⟨h1, h2, h3⟩ := transportHom_laws (k := k) _ (towerConsIso n s hM)
    refine ⟨fun f g => ?_, ?_, fun f g h => ?_⟩
    · refine Eq.trans (congrArg (transportHom _ _ rfl rfl _ _) ?_) (h1 _ _)
      exact ((stackHom_comp f g (𝟙 (s.toKom k n).1) (𝟙 _)).trans
        (congrArg (stackHom (f ≫ g)) (Category.id_comp _))).symm
    · exact (congrArg (transportHom _ _ rfl rfl _ _) (stackHom_zero _)).trans h2
    · obtain ⟨H⟩ := nonempty_homotopy_stackHom h (Homotopy.refl (𝟙 (s.toKom k n).1))
      exact h3 _ _ H
  | n, s :: t :: pre, M, hM => by
    obtain ⟨h1, h2, h3⟩ := transportHom_laws (k := k) _
      (towerConsIso n s (S := t :: pre ++ M) (List.cons_ne_nil _ _))
    obtain ⟨i1, i2, i3⟩ := whiskerBelow_laws (n := wordAfter n s.word) (t :: pre) hM
    refine ⟨fun f g => ?_, ?_, fun f g h => ?_⟩
    · refine Eq.trans (congrArg (transportHom _ _ rfl rfl _ _) ?_) (h1 _ _)
      exact (congrArg (fun u => stackHom u (𝟙 (s.toKom k n).1)) (i1 f g)).trans
        ((stackHom_comp _ _ (𝟙 (s.toKom k n).1) (𝟙 _)).trans
          (congrArg (stackHom _) (Category.id_comp _))).symm
    · exact (congrArg (transportHom _ _ rfl rfl _ _)
        ((congrArg (fun u => stackHom u (𝟙 (s.toKom k n).1)) i2).trans (stackHom_zero _))).trans h2
    · obtain ⟨H⟩ := i3 f g h
      obtain ⟨H'⟩ := nonempty_homotopy_stackHom H (Homotopy.refl (𝟙 (s.toKom k n).1))
      exact h3 _ _ H'

/-- **Below a map that is neither zero nor the identity a straight stage changes neither fact.** -/
theorem whiskerBelow_straight_ne [Nontrivial k] {n : ℕ} {M : List TowerStage} (hM : M ≠ [])
    {g : (towerComplex k n M).1 ⟶ (towerComplex k n M).1} (h0 : g ≠ 0) (h1 : g ≠ 𝟙 _) :
    whiskerBelow [((0 : ℤ), (0 : ℤ), [])] hM hM rfl rfl g ≠ 0 ∧
      whiskerBelow [((0 : ℤ), (0 : ℤ), [])] hM hM rfl rfl g ≠ 𝟙 _ := by
  have inj := whiskerBelow_straight_injective (k := k) (n := n) hM hM rfl rfl
  refine ⟨fun h => h0 (inj ?_), fun h => h1 (inj ?_)⟩
  · exact h.trans (whiskerBelow_laws (k := k) (n := n) [((0 : ℤ), (0 : ℤ), [])] hM).2.1.symm
  · exact h.trans (whiskerBelow_id (k := k) (n := n) [((0 : ℤ), (0 : ℤ), [])] hM).symm

/-- **A dot above a stage**: put above any stage, the dot on a strand is the stack of the dot with
the identity of the stage, and above a straight stage it is not zero. -/
theorem whiskerBelow_dot [Nontrivial k] (n : ℕ) (p : Fin n) (q : ℤ) :
    (∀ g : (towerComplex k n [((0 : ℤ), q, [])]).1 ⟶ (towerComplex k n [((0 : ℤ), q + 2, [])]).1,
      whiskerBelow (n := n) [((0 : ℤ), (0 : ℤ), [])] (M := [((0 : ℤ), q, [])])
          (M' := [((0 : ℤ), q + 2, [])]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) rfl rfl g =
        stackHom g (𝟙 (TowerStage.toKom k n ((0 : ℤ), (0 : ℤ), [])).1)) ∧
      whiskerBelow (n := n) [((0 : ℤ), (0 : ℤ), [])] (M := [((0 : ℤ), q, [])])
        (M' := [((0 : ℤ), q + 2, [])]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) rfl rfl
        (oneSummandHom 0 (strandDot k n p q)) ≠ 0 := by
  have e : ∀ g : (towerComplex k n [((0 : ℤ), q, [])]).1 ⟶
      (towerComplex k n [((0 : ℤ), q + 2, [])]).1,
      whiskerBelow (n := n) [((0 : ℤ), (0 : ℤ), [])] (M := [((0 : ℤ), q, [])])
          (M' := [((0 : ℤ), q + 2, [])]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) rfl rfl g =
        stackHom g (𝟙 (TowerStage.toKom k n ((0 : ℤ), (0 : ℤ), [])).1) := fun g =>
    (Category.id_comp _).trans (Category.comp_id _)
  refine ⟨e, fun h => ?_⟩
  have inj := whiskerBelow_straight_injective (k := k) (n := n) (M := [((0 : ℤ), q, [])])
    (M' := [((0 : ℤ), q + 2, [])]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) rfl rfl
  have h0 : (oneSummandHom 0 (strandDot k n p q) :
      oneSummand (ComplexShape.up ℤ) 0 _ ⟶ oneSummand (ComplexShape.up ℤ) 0 _) = 0 :=
    inj (h.trans ((e _).trans (stackHom_zero _)).symm)
  exact LocalMove.Sanity.strandDot_ne_zero n p 0 q
    ((congrArg (HomotopyCategory.quotient _ _).map h0).trans (Functor.map_zero _ _ _))

end FoamCat.TowerWhiskerTest

namespace Supplements.TowerWhiskerTest

open CategoryTheory FoamCat

variable {k : Type} [CommRing k]

/-- **One factor at a time**: stacked maps are the map of the upper factor followed by that of the
lower one, each with an identity in the other factor, and the same in the other order. -/
theorem stackHom_eq_comp {a b c : ℕ} {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)}
    (f : X.1 ⟶ X'.1) (g : Y.1 ⟶ Y'.1) :
    stackHom f g = stackHom f (𝟙 Y.1) ≫ stackHom (𝟙 X'.1) g ∧
      stackHom f g = stackHom (𝟙 X.1) g ≫ stackHom f (𝟙 Y'.1) := by
  constructor <;> rw [stackHom_comp, Category.comp_id, Category.id_comp]

/-- **A map above one stage**, with crossings and shifts or without: extended by the stage, a map
between two words with any shifts is stacked on the identity of the stage, without a sign. -/
theorem whiskerBelow_stage (n : ℕ) (s : TowerStage) (w : List PlanarPiece) (h q h' q' : ℤ)
    (g : (towerComplex k (wordAfter n s.word) [(h, q, w)]).1 ⟶
      (towerComplex k (wordAfter n s.word) [(h', q', w)]).1) :
    whiskerBelow (n := n) [s] (M := [(h, q, w)]) (M' := [(h', q', w)]) (List.cons_ne_nil _ _)
        (List.cons_ne_nil _ _) rfl rfl g = stackHom g (𝟙 (s.toKom k n).1) :=
  (Category.id_comp _).trans (Category.comp_id _)

/-- **A map above two stages** is stacked on the identity of the upper one, and the result on the
identity of the lower one. -/
theorem whiskerBelow_two_stages (n : ℕ) (s t : TowerStage) (w : List PlanarPiece) (h q h' q' : ℤ)
    (g : (towerComplex k (wordAfter (wordAfter n s.word) t.word) [(h, q, w)]).1 ⟶
      (towerComplex k (wordAfter (wordAfter n s.word) t.word) [(h', q', w)]).1) :
    whiskerBelow (n := n) [s, t] (M := [(h, q, w)]) (M' := [(h', q', w)]) (List.cons_ne_nil _ _)
        (List.cons_ne_nil _ _) rfl rfl g =
      stackHom (stackHom g (𝟙 (t.toKom k (wordAfter n s.word)).1)) (𝟙 (s.toKom k n).1) :=
  ((Category.id_comp _).trans (Category.comp_id _)).trans
    (congrArg (stackHom · _) (whiskerBelow_stage (wordAfter n s.word) t w h q h' q' g))

/-- **The second Reidemeister move above a stage**: let `f` and `g` be maps between two opposite
crossings of neighbouring strands and straight strands.  Above any stage they extend to their stacks
on its identity, and where `f ≫ g` is homotopic to the identity, so is the composite of the
extensions. -/
theorem whiskerBelow_second_move (n i : ℕ) (o : Bool) (s : TowerStage)
    (f : (towerComplex k (wordAfter n s.word) [((0 : ℤ), (0 : ℤ), [.cross i o, .cross i !o])]).1 ⟶
      (towerComplex k (wordAfter n s.word) [((0 : ℤ), (0 : ℤ), [])]).1)
    (g : (towerComplex k (wordAfter n s.word) [((0 : ℤ), (0 : ℤ), [])]).1 ⟶
      (towerComplex k (wordAfter n s.word) [((0 : ℤ), (0 : ℤ), [.cross i o, .cross i !o])]).1)
    (H : Homotopy (f ≫ g) (𝟙 _)) :
    let F := whiskerBelow (n := n) [s] (M := [((0 : ℤ), (0 : ℤ), [.cross i o, .cross i !o])])
      (M' := [((0 : ℤ), (0 : ℤ), [])]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) rfl rfl f
    let G := whiskerBelow (n := n) [s] (M := [((0 : ℤ), (0 : ℤ), [])])
      (M' := [((0 : ℤ), (0 : ℤ), [.cross i o, .cross i !o])]) (List.cons_ne_nil _ _)
      (List.cons_ne_nil _ _) rfl rfl g
    F = stackHom f (𝟙 (s.toKom k n).1) ∧ G = stackHom g (𝟙 (s.toKom k n).1) ∧
      Nonempty (Homotopy (F ≫ G) (𝟙 _)) := by
  have hF := (Category.id_comp _).trans (Category.comp_id (stackHom f (𝟙 (s.toKom k n).1)))
  have hG := (Category.id_comp _).trans (Category.comp_id (stackHom g (𝟙 (s.toKom k n).1)))
  refine ⟨hF, hG, ?_⟩
  obtain ⟨K⟩ := nonempty_homotopy_stackHom H (Homotopy.refl (𝟙 (s.toKom k n).1))
  refine ⟨(Homotopy.ofEq ?_).trans (K.trans (Homotopy.ofEq (stackHom_id _ _)))⟩
  refine (congrArg₂ (· ≫ ·) hF hG).trans ((stackHom_comp f g _ _).trans ?_)
  rw [Category.comp_id]

end Supplements.TowerWhiskerTest

end
