/-
Shifted straight strands pass every complex of tangles, naturally.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ShiftedStacks
import Canon.Lemmas.FoamCategories.Kirby.TangleBicategory

/-!
# Shifted straight strands are central

Straight strands with a homological shift `h` and a quantum shift `q`, put below a complex of
tangles or above it, both move it by `(h, q)`; above, the signs of the lower differential are
absorbed by the isomorphism.  So a shift is carried from one level of a tower to another,
commuting with all maps of the complexes that it passes: it moves the shift of the crossings at
the lowest junction, or that at a marked point, into another stage.

## Main definitions

* `FoamCat.shiftedStraightKom`: shifted straight strands.
* `FoamCat.passShiftIso`: they pass a complex.

## Main results

* `FoamCat.passShiftIso_naturality`: naturally in it.
-/

open CategoryTheory Limits BarNatan

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

variable {k : Type} [CommRing k] {a b c : ℕ}

variable (k) in
/-- Straight strands moved by `h` in the homological and by `q` in the quantum degree. -/
abbrev shiftedStraightKom (n : ℕ) (h q : ℤ) : TangleKom k (n + n) :=
  TangleKom.single (Smoothing.ofDiagram (Diagram.id n)) h q

/-- The straight strands moved by `q`. -/
def shiftedIdIso (n : ℕ) (q : ℤ) :
    (ShiftedDotted.shiftBy k (n + n) q).obj
        (ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id n)) 0) ≅
      ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id n)) q :=
  eqToIso (ShiftedDotted.eq_of_obj_eq rfl (zero_add q))

/-- Shifted straight strands below a smoothing. -/
def summandShiftBelow (P : ShiftedDotted k (b + c)) (q : ℤ) :
    stackObj P (ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) q) ≅
      (ShiftedDotted.shiftBy k (b + c) q).obj P :=
  stackIso ((shiftByZeroIso k (b + c)).app P).symm (shiftedIdIso b q).symm ≪≫
    stackObjShiftByIso 0 q P (ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) 0) ≪≫
    (eqToIso (congrArg (ShiftedDotted.shiftBy k (b + c)) (zero_add q))).app _ ≪≫
    (ShiftedDotted.shiftBy k (b + c) q).mapIso (summandUnitBelow P)

/-- Shifted straight strands below a smoothing, naturally. -/
theorem summandShiftBelow_naturality {P P' : ShiftedDotted k (b + c)} (f : P ⟶ P') (q : ℤ) :
    stackMap f (𝟙 (ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) q)) ≫
        (summandShiftBelow P' q).hom =
      (summandShiftBelow P q).hom ≫ (ShiftedDotted.shiftBy k (b + c) q).map f := by
  let I := ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) 0
  let U := eqToIso (congrArg (ShiftedDotted.shiftBy k (b + c)) (zero_add q))
  simp only [summandShiftBelow, Iso.trans_hom, Category.assoc]
  have h₁ : stackMap f (𝟙 _) ≫
        (stackIso ((shiftByZeroIso k (b + c)).app P').symm (shiftedIdIso (k := k) b q).symm).hom =
      (stackIso ((shiftByZeroIso k (b + c)).app P).symm (shiftedIdIso (k := k) b q).symm).hom ≫
        stackMap ((ShiftedDotted.shiftBy k (b + c) 0).map f)
          ((ShiftedDotted.shiftBy k (b + b) q).map (𝟙 I)) := by
    refine (stackMap_comp _ _ _ _).trans (Eq.trans ?_ (stackMap_comp _ _ _ _).symm)
    refine congrArg₂ stackMap ((shiftByZeroIso k (b + c)).inv.naturality f) ?_
    exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm))
  rw [reassoc_of% h₁, reassoc_of% (stackObjShiftByIso_naturality 0 q f (𝟙 I))]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (U.hom.naturality (stackMap f (𝟙 I))))).trans ((Category.assoc _ _ _).trans ?_)
  refine congrArg (_ ≫ ·) ?_
  exact ((Functor.map_comp _ _ _).symm.trans (congrArg _ (summandUnitBelow_naturality f))).trans
    (Functor.map_comp _ _ _)

/-- Shifted straight strands above a smoothing. -/
def summandShiftAbove (Q : ShiftedDotted k (a + b)) (q : ℤ) :
    stackObj (ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) q) Q ≅
      (ShiftedDotted.shiftBy k (a + b) q).obj Q :=
  stackIso (shiftedIdIso b q).symm ((shiftByZeroIso k (a + b)).app Q).symm ≪≫
    stackObjShiftByIso q 0 (ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) 0) Q ≪≫
    (eqToIso (congrArg (ShiftedDotted.shiftBy k (a + b)) (add_zero q))).app _ ≪≫
    (ShiftedDotted.shiftBy k (a + b) q).mapIso (summandUnitAbove Q)

/-- Shifted straight strands above a smoothing, naturally. -/
theorem summandShiftAbove_naturality {Q Q' : ShiftedDotted k (a + b)} (g : Q ⟶ Q') (q : ℤ) :
    stackMap (𝟙 (ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) q)) g ≫
        (summandShiftAbove Q' q).hom =
      (summandShiftAbove Q q).hom ≫ (ShiftedDotted.shiftBy k (a + b) q).map g := by
  let I := ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) 0
  let U := eqToIso (congrArg (ShiftedDotted.shiftBy k (a + b)) (add_zero q))
  simp only [summandShiftAbove, Iso.trans_hom, Category.assoc]
  have h₁ : stackMap (𝟙 _) g ≫
        (stackIso (shiftedIdIso (k := k) b q).symm ((shiftByZeroIso k (a + b)).app Q').symm).hom =
      (stackIso (shiftedIdIso (k := k) b q).symm ((shiftByZeroIso k (a + b)).app Q).symm).hom ≫
        stackMap ((ShiftedDotted.shiftBy k (b + b) q).map (𝟙 I))
          ((ShiftedDotted.shiftBy k (a + b) 0).map g) := by
    refine (stackMap_comp _ _ _ _).trans (Eq.trans ?_ (stackMap_comp _ _ _ _).symm)
    refine congrArg₂ stackMap ?_ ((shiftByZeroIso k (a + b)).inv.naturality g)
    exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm))
  rw [reassoc_of% h₁, reassoc_of% (stackObjShiftByIso_naturality q 0 (𝟙 I) g)]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (U.hom.naturality (stackMap (𝟙 I) g)))).trans ((Category.assoc _ _ _).trans ?_)
  refine congrArg (_ ≫ ·) ?_
  exact ((Functor.map_comp _ _ _).symm.trans (congrArg _ (summandUnitAbove_naturality g))).trans
    (Functor.map_comp _ _ _)

/-- The differential of a stack with one summand in any degree below. -/
theorem stackEntry_summand_below {X : CochainComplex (Mat_ (ShiftedDotted k (b + c))) ℤ} {d : ℤ}
    {Y₀ : ShiftedDotted k (a + b)} (x x' : ComplexSummand X)
    (y y' : ComplexSummand (oneSummand (ComplexShape.up ℤ) d Y₀)) :
    stackEntry x x' y y' = stackMap (summandD X x x') (𝟙 Y₀) := by
  rw [stackEntry, summandD_oneSummand, summandId_oneSummand, stackMap_zero_right, smul_zero,
    add_zero]
  rfl

/-- The differential of a stack with one summand in any degree above has the sign of the
degree. -/
theorem stackEntry_summand_above {Y : CochainComplex (Mat_ (ShiftedDotted k (a + b))) ℤ} {d : ℤ}
    {X₀ : ShiftedDotted k (b + c)}
    (x x' : ComplexSummand (oneSummand (ComplexShape.up ℤ) d X₀))
    (y y' : ComplexSummand Y) :
    stackEntry x x' y y' = (d.negOnePow : ℤ) • stackMap (𝟙 X₀) (summandD Y y y') := by
  have h0 : ((x.1 : ℤ).negOnePow : ℤ) = (d.negOnePow : ℤ) :=
    congrArg (fun q : ℤ => (q.negOnePow : ℤ)) x.2.down
  rw [stackEntry, summandD_oneSummand, summandId_oneSummand, stackMap_zero_left, zero_add, h0]
  rfl

variable (X : TangleKom k (b + c)) (h q : ℤ)

/-- The summands of a complex moved up by `h`. -/
abbrev MovedSummand (r : ℤ) : Type := {t : Σ p, (X.1.X p).ι // t.1 + h = r}

/-- **Shifted straight strands pass a complex.** -/
def passShiftIso : (X.stack (shiftedStraightKom k b h q)).1 ≅
    ((shiftedStraightKom k c h q).stack X).1 :=
  HomologicalComplex.isoOfSummandCorrespondence
    (T := MovedSummand X h)
    (O := fun _ t => (ShiftedDotted.shiftBy k (b + c) q).obj ((X.1.X t.1.1).X t.1.2))
    (fun r z => ⟨⟨((upperSummand z.1).1 : ℤ), (upperSummand z.1).2⟩, by
      have h0 : ((lowerSummand z.1).1 : ℤ) = h := (lowerSummand z.1).2.down
      have := upperSummand_add_lowerSummand z
      change ((upperSummand z.1).1 : ℤ) + h = r
      omega⟩)
    (fun r z => ⟨⟨((lowerSummand z.1).1 : ℤ), (lowerSummand z.1).2⟩, by
      have h0 : ((upperSummand z.1).1 : ℤ) = h := (upperSummand z.1).2.down
      have := upperSummand_add_lowerSummand z
      change ((lowerSummand z.1).1 : ℤ) + h = r
      omega⟩)
    (fun r z w e => Subtype.ext (summands_ext (by
      obtain ⟨h1, h2⟩ := Sigma.mk.inj (congrArg Subtype.val e)
      exact Sigma.ext (Subtype.ext h1) h2) (eq_of_complexSummand_oneSummand _ _)))
    (fun r z w e => Subtype.ext (summands_ext (eq_of_complexSummand_oneSummand _ _) (by
      obtain ⟨h1, h2⟩ := Sigma.mk.inj (congrArg Subtype.val e)
      exact Sigma.ext (Subtype.ext h1) h2)))
    (fun r z => stackSummandIso z.1 ≪≫
      summandShiftBelow ((X.1.X (upperSummand z.1).1).X (upperSummand z.1).2) q)
    (fun r z => stackSummandIso z.1 ≪≫ signedIso (h * (lowerSummand z.1).1)
      (summandShiftAbove ((X.1.X (lowerSummand z.1).1).X (lowerSummand z.1).2) q))
    (fun r t ht => by
      obtain ⟨⟨p, w⟩, rfl⟩ := t
      by_cases hp : IsZero (X.1.X p)
      · exact (ShiftedDotted.shiftBy k (b + c) q).map_isZero (Mat_.isZero_summand hp w)
      by_cases h0 : IsZero ((shiftedStraightKom k b h q).1.X h)
      · exact IsZero.of_iso ((stackTop b ((X.1.X p).X w)).map_isZero
          ((IsZero.iff_id_eq_zero _).2 (id_eq_zero_of_isZero h
            (ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) q) h0)))
          (summandShiftBelow ((X.1.X p).X w) q).symm
      exact absurd rfl (ht ⟨pairSummand ⟨⟨p, hp⟩, w⟩ ⟨⟨h, h0⟩, ⟨rfl⟩⟩,
        Fin.sum_univ_two _⟩))
    (fun r t ht => by
      obtain ⟨⟨p, w⟩, rfl⟩ := t
      by_cases hp : IsZero (X.1.X p)
      · exact (ShiftedDotted.shiftBy k (b + c) q).map_isZero (Mat_.isZero_summand hp w)
      by_cases h0 : IsZero ((shiftedStraightKom k c h q).1.X h)
      · exact IsZero.of_iso ((stackBot c ((X.1.X p).X w)).map_isZero
          ((IsZero.iff_id_eq_zero _).2 (id_eq_zero_of_isZero h
            (ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id c)) q) h0)))
          (summandShiftAbove ((X.1.X p).X w) q).symm
      exact absurd rfl (ht ⟨pairSummand ⟨⟨h, h0⟩, ⟨rfl⟩⟩ ⟨⟨p, hp⟩, w⟩,
        (Fin.sum_univ_two _).trans (add_comm _ _)⟩))
    (fun r s t t' => (ShiftedDotted.shiftBy k (b + c) q).map (X.1.d t.1.1 t'.1.1 t.1.2 t'.1.2))
    (fun r s hrs z w => by
      refine comp_trans_hom_eq (stackComplex_d_apply (hc := Or.inl rfl) (hX := X.2)
        (hY := (shiftedStraightKom k b h q).2) z w) ?_
      exact (congrArg (· ≫ _) (stackEntry_summand_below (upperSummand z.1) (upperSummand w.1)
        (lowerSummand z.1) (lowerSummand w.1))).trans (summandShiftBelow_naturality _ q))
    (fun r s hrs z w => by
      refine comp_trans_hom_eq (stackComplex_d_apply (hc := Or.inl rfl)
        (hX := (shiftedStraightKom k c h q).2) (hY := X.2) z w) ?_
      have h₁ : ((upperSummand z.1).1 : ℤ) = h := (upperSummand z.1).2.down
      have h₂ : ((upperSummand w.1).1 : ℤ) = h := (upperSummand w.1).2.down
      have hp : ((lowerSummand w.1).1 : ℤ) = (lowerSummand z.1).1 + 1 := by
        have := upperSummand_add_lowerSummand z
        have := upperSummand_add_lowerSummand w
        have : r + 1 = s := hrs
        omega
      refine (congrArg (· ≫ _) (stackEntry_summand_above (upperSummand z.1) (upperSummand w.1)
        (lowerSummand z.1) (lowerSummand w.1))).trans ?_
      refine (Preadditive.zsmul_comp _ _ _).trans ?_
      refine Eq.trans ?_ (Preadditive.zsmul_comp _ _ _).symm
      refine (congrArg (_ • ·) (Preadditive.comp_zsmul _ _ _)).trans ?_
      refine (smul_smul _ _ _).trans ?_
      refine congrArg₂ (· • ·) ?_ (summandShiftAbove_naturality _ q)
      rw [hp, mul_add, mul_one, Int.negOnePow_add, Units.val_mul, mul_left_comm, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, mul_one])

/-- **Shifted straight strands pass a complex naturally.** -/
theorem passShiftIso_naturality {X' : TangleKom k (b + c)} (f : X.1 ⟶ X'.1) :
    stackHom f (𝟙 (shiftedStraightKom k b h q).1) ≫ (passShiftIso X' h q).hom =
      (passShiftIso X h q).hom ≫ stackHom (𝟙 (shiftedStraightKom k c h q).1) f := by
  symm
  unfold passShiftIso
  refine (isoOfSummandCorrespondence_naturality
    (T := MovedSummand X h) (T' := MovedSummand X' h)
    (O := fun _ t => (ShiftedDotted.shiftBy k (b + c) q).obj ((X.1.X t.1.1).X t.1.2))
    (O' := fun _ t => (ShiftedDotted.shiftBy k (b + c) q).obj ((X'.1.X t.1.1).X t.1.2))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun _ t t' => (ShiftedDotted.shiftBy k (b + c) q).map
      (slotHom f t.1.1 t'.1.1 t.1.2 t'.1.2)) _ _ (fun r z w => ?_) fun r z w => ?_)
  · refine comp_trans_hom_eq (stackHom_summand _ _ z w) ?_
    refine Eq.trans (congrArg (· ≫ _) (congrArg (stackMap _)
      ((summandId_eq_slotEntry _ _ _).symm.trans (summandId_oneSummand _ _ _ _)))) ?_
    exact summandShiftBelow_naturality _ q
  · refine comp_trans_hom_eq (stackHom_summand _ _ z w) ?_
    refine Eq.trans (congrArg (· ≫ _) (congrArg (stackMap · _)
      ((summandId_eq_slotEntry _ _ _).symm.trans (summandId_oneSummand _ _ _ _)))) ?_
    have hp : ((lowerSummand w.1).1 : ℤ) = (lowerSummand z.1).1 := by
      have h₁ : ((upperSummand z.1).1 : ℤ) = h := (upperSummand z.1).2.down
      have h₂ : ((upperSummand w.1).1 : ℤ) = h := (upperSummand w.1).2.down
      have := upperSummand_add_lowerSummand z
      have := upperSummand_add_lowerSummand w
      omega
    simp only [signedIso, Preadditive.comp_zsmul, Preadditive.zsmul_comp, hp]
    exact congrArg (_ • ·) (summandShiftAbove_naturality _ q)

/-- Shifted straight strands pass a class of maps. -/
theorem map_passShiftIso_naturality {X' : TangleKom k (b + c)}
    (f : toHtpy.obj X.1 ⟶ toHtpy.obj X'.1) :
    stackClass f (𝟙 (toHtpy.obj (shiftedStraightKom k b h q).1)) ≫
        toHtpy.map (passShiftIso X' h q).hom =
      toHtpy.map (passShiftIso X h q).hom ≫
        stackClass (𝟙 (toHtpy.obj (shiftedStraightKom k c h q).1)) f := by
  obtain ⟨f, rfl⟩ := toHtpy.map_surjective f
  simp only [classId_eq, stackClass_map, ← Functor.map_comp, passShiftIso_naturality]

end FoamCat

end
