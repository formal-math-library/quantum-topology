/-
Linearity of stacking of chain maps, and straight strands as a natural unit.
-/
import Canon.CategoryTheory.Preadditive.Graded
import Canon.Lemmas.BarNatan.JonesWenzl.StackSingle
import Canon.Lemmas.BarNatan.JonesWenzl.StackUnits
import Canon.Lemmas.FoamCategories.Kirby.StackCalculus
import Mathlib.Algebra.Homology.Linear

/-!
# Linearity and units of stacked chain maps

The stack of two chain maps is linear in either map, and straight strands in degree zero are a
natural unit on either side.

## Main results

* `FoamCat.stackHom_smul_left`, `FoamCat.stackHom_smul_right`: linearity.
* `FoamCat.stackUnitBelowIso`, `FoamCat.stackUnitBelowIso_naturality`: the unit below.
* `FoamCat.stackUnitAboveIso`, `FoamCat.stackUnitAboveIso_naturality`: the unit above.
-/

open CategoryTheory Limits BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {a b c : ℕ}

section Linear

variable {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)}

/-- Stacking smoothings is linear in the upper morphism. -/
theorem stackMap_smul_left {P P' : ShiftedDotted k (b + c)} {Q Q' : ShiftedDotted k (a + b)}
    (s : k) (f : P ⟶ P') (g : Q ⟶ Q') : stackMap (s • f) g = s • stackMap f g := by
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
      (fun l => (stackSlotsHom (s • f) g l).hom) =
    s • (stackArcs a b c).dotlMap k (isDrawable_stackArcs a b c)
      (fun l => (stackSlotsHom f g l).hom)
  rw [key (s • f), key f]
  exact (stackArcs a b c).dotlMap_update_smul k (isDrawable_stackArcs a b c) _ _ _ _

/-- Stacking smoothings is linear in the lower morphism. -/
theorem stackMap_smul_right {P P' : ShiftedDotted k (b + c)} {Q Q' : ShiftedDotted k (a + b)}
    (s : k) (f : P ⟶ P') (g : Q ⟶ Q') : stackMap f (s • g) = s • stackMap f g := by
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
      (fun l => (stackSlotsHom f (s • g) l).hom) =
    s • (stackArcs a b c).dotlMap k (isDrawable_stackArcs a b c)
      (fun l => (stackSlotsHom f g l).hom)
  rw [key (s • g), key g]
  exact (stackArcs a b c).dotlMap_update_smul k (isDrawable_stackArcs a b c) _ _ _ _

/-- Entries are linear in the chain map. -/
theorem slotEntry_slotHom_smul {n : ℕ} {K L : CochainComplex (Mat_ (ShiftedDotted k n)) ℤ} (s : k)
    (f : K ⟶ L) (x : ComplexSummand K) (y : ComplexSummand L) :
    slotEntry (slotHom (s • f)) x y = s • slotEntry (slotHom f) x y := by
  obtain ⟨⟨p, hp⟩, x⟩ := x
  obtain ⟨⟨q, hq⟩, y⟩ := y
  simp only [slotEntry]
  by_cases h : p = q
  · subst h
    rw [slotHom_self, slotHom_self]
    rfl
  · rw [slotHom_of_ne _ h, slotHom_of_ne _ h]
    exact (smul_zero s).symm

/-- Stacking is linear in the upper chain map. -/
theorem stackHom_smul_left (s : k) (f : X.1 ⟶ X'.1) (g : Y.1 ⟶ Y'.1) :
    stackHom (s • f) g = s • stackHom f g := by
  refine HomologicalComplex.hom_ext _ _ fun r => funext fun z => funext fun w => ?_
  refine (cancel_mono (stackSummandIso w.1).hom).1 ?_
  refine (stackHom_summand (s • f) g z w).trans ?_
  rw [slotEntry_slotHom_smul, stackMap_smul_left]
  exact (Linear.comp_smul _ _ _ _ s _).trans ((congrArg (s • ·) (stackHom_summand f g z w).symm).trans
    (Linear.smul_comp _ _ _ s _ _).symm)

/-- Stacking is linear in the lower chain map. -/
theorem stackHom_smul_right (s : k) (f : X.1 ⟶ X'.1) (g : Y.1 ⟶ Y'.1) :
    stackHom f (s • g) = s • stackHom f g := by
  refine HomologicalComplex.hom_ext _ _ fun r => funext fun z => funext fun w => ?_
  refine (cancel_mono (stackSummandIso w.1).hom).1 ?_
  refine (stackHom_summand f (s • g) z w).trans ?_
  rw [slotEntry_slotHom_smul, stackMap_smul_right]
  exact (Linear.comp_smul _ _ _ _ s _).trans ((congrArg (s • ·) (stackHom_summand f g z w).symm).trans
    (Linear.smul_comp _ _ _ s _ _).symm)

end Linear

section Unit

open TemperleyLiebB (Diagram)

variable (k) in
/-- Straight strands in degree zero. -/
abbrev straightKom (n : ℕ) : TangleKom k (n + n) :=
  TangleKom.single (Smoothing.ofDiagram (Diagram.id n)) 0 0

/-- The differential of a stack with one summand below. -/
theorem stackEntry_oneSummand_below {X : CochainComplex (Mat_ (ShiftedDotted k (b + c))) ℤ}
    {Y₀ : ShiftedDotted k (a + b)} (x x' : ComplexSummand X)
    (y y' : ComplexSummand (oneSummand (ComplexShape.up ℤ) 0 Y₀)) :
    stackEntry x x' y y' = stackMap (summandD X x x') (𝟙 Y₀) := by
  rw [stackEntry, summandD_oneSummand, summandId_oneSummand, stackMap_zero_right, smul_zero,
    add_zero]
  rfl

/-- The differential of a stack with one summand above. -/
theorem stackEntry_oneSummand_above {Y : CochainComplex (Mat_ (ShiftedDotted k (a + b))) ℤ}
    {X₀ : ShiftedDotted k (b + c)} (x x' : ComplexSummand (oneSummand (ComplexShape.up ℤ) 0 X₀))
    (y y' : ComplexSummand Y) : stackEntry x x' y y' = stackMap (𝟙 X₀) (summandD Y y y') := by
  have h0 : ((x.1 : ℤ).negOnePow : ℤ) = 1 :=
    (congrArg (fun q : ℤ => (q.negOnePow : ℤ)) x.2.down).trans
      (congrArg Units.val Int.negOnePow_zero)
  rw [stackEntry, summandD_oneSummand, summandId_oneSummand, stackMap_zero_left, zero_add, h0,
    one_smul]
  rfl

/-- Straight strands below a smoothing. -/
def summandUnitBelow (P : ShiftedDotted k (b + c)) :
    stackObj P (ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) 0) ≅ P :=
  (stackBotIdIso (R := k) (a := b) (b := c)).app P

/-- Straight strands above a smoothing. -/
def summandUnitAbove (Q : ShiftedDotted k (a + b)) :
    stackObj (ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) 0) Q ≅ Q :=
  (stackTopIdIso (R := k) (a := a) (b := b)).app Q

/-- The unit below a smoothing is natural. -/
theorem summandUnitBelow_naturality {P P' : ShiftedDotted k (b + c)} (f : P ⟶ P') :
    stackMap f (𝟙 (ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) 0)) ≫
      (summandUnitBelow P').hom = (summandUnitBelow P).hom ≫ f :=
  (stackBotIdIso (R := k) (a := b) (b := c)).hom.naturality f

/-- The unit above a smoothing is natural. -/
theorem summandUnitAbove_naturality {Q Q' : ShiftedDotted k (a + b)} (g : Q ⟶ Q') :
    stackMap (𝟙 (ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) 0)) g ≫
      (summandUnitAbove Q').hom = (summandUnitAbove Q).hom ≫ g :=
  (stackTopIdIso (R := k) (a := a) (b := b)).hom.naturality g

/-- **Straight strands below change nothing.** -/
def stackUnitBelowIso (X : TangleKom k (b + c)) : (X.stack (straightKom k b)).1 ≅ X.1 :=
  HomologicalComplex.isoOfSummandCorrespondence
    (T := fun r => {t : Σ p, (X.1.X p).ι // t.1 = r})
    (O := fun _ t => (X.1.X t.1.1).X t.1.2)
    (fun r z => ⟨⟨((upperSummand z.1).1 : ℤ), (upperSummand z.1).2⟩, by
      have h0 : ((lowerSummand z.1).1 : ℤ) = 0 := (lowerSummand z.1).2.down
      have := upperSummand_add_lowerSummand z
      change ((upperSummand z.1).1 : ℤ) = r
      omega⟩)
    (fun r w => ⟨⟨r, w⟩, rfl⟩)
    (fun r z w h => Subtype.ext (summands_ext (by
      obtain ⟨h1, h2⟩ := Sigma.mk.inj (congrArg Subtype.val h)
      exact Sigma.ext (Subtype.ext h1) h2) (eq_of_complexSummand_oneSummand _ _)))
    (fun r z w h => eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2)
    (fun r z => stackSummandIso z.1 ≪≫ summandUnitBelow ((X.1.X (upperSummand z.1).1).X (upperSummand z.1).2)) (fun r w => Iso.refl _)
    (fun r t ht => by
      obtain ⟨⟨p, w⟩, rfl⟩ := t
      by_cases hp : IsZero (X.1.X p)
      · exact Mat_.isZero_summand hp w
      by_cases h0 : IsZero ((straightKom k b).1.X 0)
      · exact IsZero.of_iso ((stackTop b ((X.1.X p).X w)).map_isZero
          ((IsZero.iff_id_eq_zero _).2 (id_eq_zero_of_isZero 0
            (ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) 0) h0)))
          (summandUnitBelow ((X.1.X p).X w)).symm
      exact absurd rfl (ht ⟨pairSummand ⟨⟨p, hp⟩, w⟩ ⟨⟨0, h0⟩, ⟨rfl⟩⟩,
        (Fin.sum_univ_two _).trans (add_zero p)⟩))
    (fun r t ht => by
      obtain ⟨⟨p, w⟩, rfl⟩ := t
      exact absurd rfl (ht w))
    (fun r s t t' => X.1.d t.1.1 t'.1.1 t.1.2 t'.1.2)
    (fun r s hrs z w => by
      refine comp_trans_hom_eq (stackComplex_d_apply (hc := Or.inl rfl) (hX := X.2) (hY := (straightKom k b).2) z w) ?_
      exact (congrArg (· ≫ _) (stackEntry_oneSummand_below (upperSummand z.1) (upperSummand w.1)
        (lowerSummand z.1) (lowerSummand w.1))).trans (summandUnitBelow_naturality _))
    (fun r s _ b b' => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The unit below is natural. -/
theorem stackUnitBelowIso_naturality {X X' : TangleKom k (b + c)} (f : X.1 ⟶ X'.1) :
    (stackUnitBelowIso X).hom ≫ f = stackHom f (𝟙 (straightKom k b).1) ≫ (stackUnitBelowIso X').hom := by
  unfold stackUnitBelowIso
  refine isoOfSummandCorrespondence_naturality _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun _ t t' => slotHom f t.1.1 t'.1.1 t.1.2 t'.1.2) _ _ (fun r z w => ?_)
    fun r z w => ?_
  · refine comp_trans_hom_eq (stackHom_summand _ _ z w) ?_
    refine Eq.trans (congrArg (· ≫ _) (congrArg (stackMap _)
      ((summandId_eq_slotEntry _ _ _).symm.trans (summandId_oneSummand _ _ _ _)))) ?_
    exact summandUnitBelow_naturality _
  · exact (Category.comp_id _).trans ((congrFun (congrFun (slotHom_self f r) z) w).symm.trans
      (Category.id_comp _).symm)

/-- **Straight strands above change nothing.** -/
def stackUnitAboveIso (Y : TangleKom k (a + b)) : ((straightKom k b).stack Y).1 ≅ Y.1 :=
  HomologicalComplex.isoOfSummandCorrespondence
    (T := fun r => {t : Σ p, (Y.1.X p).ι // t.1 = r})
    (O := fun _ t => (Y.1.X t.1.1).X t.1.2)
    (fun r z => ⟨⟨((lowerSummand z.1).1 : ℤ), (lowerSummand z.1).2⟩, by
      have h0 : ((upperSummand z.1).1 : ℤ) = 0 := (upperSummand z.1).2.down
      have := upperSummand_add_lowerSummand z
      change ((lowerSummand z.1).1 : ℤ) = r
      omega⟩)
    (fun r w => ⟨⟨r, w⟩, rfl⟩)
    (fun r z w h => Subtype.ext (summands_ext (eq_of_complexSummand_oneSummand _ _) (by
      obtain ⟨h1, h2⟩ := Sigma.mk.inj (congrArg Subtype.val h)
      exact Sigma.ext (Subtype.ext h1) h2)))
    (fun r z w h => eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2)
    (fun r z => stackSummandIso z.1 ≪≫ summandUnitAbove ((Y.1.X (lowerSummand z.1).1).X (lowerSummand z.1).2)) (fun r w => Iso.refl _)
    (fun r t ht => by
      obtain ⟨⟨p, w⟩, rfl⟩ := t
      by_cases hp : IsZero (Y.1.X p)
      · exact Mat_.isZero_summand hp w
      by_cases h0 : IsZero ((straightKom k b).1.X 0)
      · exact IsZero.of_iso ((stackBot b ((Y.1.X p).X w)).map_isZero
          ((IsZero.iff_id_eq_zero _).2 (id_eq_zero_of_isZero 0
            (ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) 0) h0)))
          (summandUnitAbove ((Y.1.X p).X w)).symm
      exact absurd rfl (ht ⟨pairSummand ⟨⟨0, h0⟩, ⟨rfl⟩⟩ ⟨⟨p, hp⟩, w⟩,
        (Fin.sum_univ_two _).trans (zero_add p)⟩))
    (fun r t ht => by
      obtain ⟨⟨p, w⟩, rfl⟩ := t
      exact absurd rfl (ht w))
    (fun r s t t' => Y.1.d t.1.1 t'.1.1 t.1.2 t'.1.2)
    (fun r s hrs z w => by
      refine comp_trans_hom_eq (stackComplex_d_apply (hc := Or.inl rfl) (hX := (straightKom k b).2) (hY := Y.2) z w) ?_
      exact (congrArg (· ≫ _) (stackEntry_oneSummand_above (upperSummand z.1) (upperSummand w.1)
        (lowerSummand z.1) (lowerSummand w.1))).trans (summandUnitAbove_naturality _))
    (fun r s _ b b' => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The unit above is natural. -/
theorem stackUnitAboveIso_naturality {Y Y' : TangleKom k (a + b)} (g : Y.1 ⟶ Y'.1) :
    (stackUnitAboveIso Y).hom ≫ g = stackHom (𝟙 (straightKom k b).1) g ≫ (stackUnitAboveIso Y').hom := by
  unfold stackUnitAboveIso
  refine isoOfSummandCorrespondence_naturality _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun _ t t' => slotHom g t.1.1 t'.1.1 t.1.2 t'.1.2) _ _ (fun r z w => ?_)
    fun r z w => ?_
  · refine comp_trans_hom_eq (stackHom_summand _ _ z w) ?_
    refine Eq.trans (congrArg (· ≫ _) (congrArg (stackMap · _)
      ((summandId_eq_slotEntry _ _ _).symm.trans (summandId_oneSummand _ _ _ _)))) ?_
    exact summandUnitAbove_naturality _
  · exact (Category.comp_id _).trans ((congrFun (congrFun (slotHom_self g r) z) w).symm.trans
      (Category.id_comp _).symm)

end Unit

end FoamCat

end
