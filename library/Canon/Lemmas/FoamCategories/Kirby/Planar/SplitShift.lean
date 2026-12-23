/-
The shift of a stack split between its two factors.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.ShiftedDot

/-!
# Shifts split between stacked factors

A shift of both degrees of a stack is shared between the two factors in any way; the signs of the
lower differential are absorbed.  Two ways of sharing are compared summand by summand.

## Main definitions

* `FoamCat.splitShiftIso`: shifted factors stack to the shifted stack.
* `FoamCat.reshareShiftIso`: two ways of sharing.
-/

open CategoryTheory Limits BarNatan HomologicalComplex

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {a b c : ℕ} (X : TangleKom k (b + c)) (Y : TangleKom k (a + b))
  {h h' H q q' Q : ℤ}

/-- The chosen summands of two factors, as those of a shifted stack. -/
abbrev SharedSummand (H r : ℤ) : Type := AboveIndex (stackFamily X.1 Y.1) (r - H)

/-- The stacked object of a shared summand. -/
abbrev sharedObj (H Q r : ℤ) (t : SharedSummand X Y H r) : ShiftedDotted k (a + c) :=
  ((X.stack Y).shift H Q).1.X r |>.X t

/-- The summand of the upper complex under one of the shifted upper factor. -/
abbrev baseUpper {r : ℤ} (z : AboveIndex (stackFamily (X.shift h q).1 (Y.shift h' q').1) r) :
    ComplexSummand X.1 :=
  unshiftSummand (Φ := ShiftedDotted.shiftBy k (b + c) q) (a := h) (hc := Or.inl rfl)
    (upperSummand (X := (X.shift h q).1) (Y := (Y.shift h' q').1) z.1)

/-- The summand of the lower complex under one of the shifted lower factor. -/
abbrev baseLower {r : ℤ} (z : AboveIndex (stackFamily (X.shift h q).1 (Y.shift h' q').1) r) :
    ComplexSummand Y.1 :=
  unshiftSummand (Φ := ShiftedDotted.shiftBy k (a + b) q') (a := h') (hc := Or.inl rfl)
    (lowerSummand (X := (X.shift h q).1) (Y := (Y.shift h' q').1) z.1)

/-- The summand of the stack under a summand of the shifted factors. -/
def splitLabel (eh : h + h' = H) (r : ℤ)
    (z : AboveIndex (stackFamily (X.shift h q).1 (Y.shift h' q').1) r) : SharedSummand X Y H r :=
  ⟨pairSummand (baseUpper X Y z) (baseLower X Y z),
    (Fin.sum_univ_two _).trans (by
      have := upperSummand_add_lowerSummand z
      change ((upperSummand z.1).1 : ℤ) - h + ((lowerSummand z.1).1 - h') = r - H
      omega)⟩

/-- Different summands come from different summands. -/
theorem splitLabel_injective (eh : h + h' = H) (r : ℤ) :
    Function.Injective (splitLabel X Y (q := q) (q' := q') eh r) := fun _ _ e =>
  Subtype.ext (summands_ext (unshiftSummand_injective (congrFun (congrArg Subtype.val e) 0))
    (unshiftSummand_injective (congrFun (congrArg Subtype.val e) 1)))

/-- Moved smoothings stack to the moved stack. -/
def splitObjIso (eq : q + q' = Q) (P : ShiftedDotted k (b + c)) (P' : ShiftedDotted k (a + b)) :
    stackObj ((ShiftedDotted.shiftBy k (b + c) q).obj P)
        ((ShiftedDotted.shiftBy k (a + b) q').obj P') ≅
      (ShiftedDotted.shiftBy k (a + c) Q).obj (stackObj P P') :=
  stackObjShiftByIso q q' P P' ≪≫
    (eqToIso (congrArg (ShiftedDotted.shiftBy k (a + c)) eq)).app _

/-- Moved smoothings stack naturally. -/
theorem splitObjIso_naturality (eq : q + q' = Q) {P R : ShiftedDotted k (b + c)}
    {P' R' : ShiftedDotted k (a + b)} (f : P ⟶ R) (g : P' ⟶ R') :
    stackMap ((ShiftedDotted.shiftBy k (b + c) q).map f)
        ((ShiftedDotted.shiftBy k (a + b) q').map g) ≫ (splitObjIso eq R R').hom =
      (splitObjIso eq P P').hom ≫ (ShiftedDotted.shiftBy k (a + c) Q).map (stackMap f g) := by
  subst eq
  have e : ∀ A B,
      (splitObjIso (k := k) (a := a) (b := b) (c := c) (q := q) (q' := q') rfl A B).hom =
      (stackObjShiftByIso q q' A B).hom := fun A B => Category.comp_id _
  rw [e, e]
  exact stackObjShiftByIso_naturality q q' f g

/-- Under the forgetful functor moved smoothings stack by a renaming. -/
theorem forget_splitObjIso (eq : q + q' = Q) (P : ShiftedDotted k (b + c))
    (P' : ShiftedDotted k (a + b)) :
    ∃ e, (ShiftedDotted.forget k (a + c)).map (splitObjIso eq P P').hom = eqToHom e := by
  subst eq
  obtain ⟨e, he⟩ := forget_stackObjShiftByIso (k := k) q q' P P'
  exact ⟨e, (congrArg (ShiftedDotted.forget k (a + c)).map (Category.comp_id _)).trans he⟩

/-- A summand of the shifted factors as one of the shifted stack. -/
def splitSummandIso (eh : h + h' = H) (eq : q + q' = Q) (r : ℤ)
    (z : AboveIndex (stackFamily (X.shift h q).1 (Y.shift h' q').1) r) :
    (((X.shift h q).stack (Y.shift h' q')).1.X r).X z ≅
      sharedObj X Y H Q r (splitLabel X Y eh r z) :=
  stackSummandIso z.1 ≪≫
    signedIso (h * (baseLower X Y z).1) (splitObjIso eq _ _) ≪≫
    (ShiftedDotted.shiftBy k (a + c) Q).mapIso (stackSummandIso (splitLabel X Y eh r z).1).symm

/-- A summand of the stack with no summand over it is zero. -/
theorem isZero_sharedObj (eh : h + h' = H) (eq : q + q' = Q) (r : ℤ) (t : SharedSummand X Y H r)
    (ht : ∀ z, splitLabel X Y (q := q) (q' := q') eh r z ≠ t) :
    IsZero (sharedObj X Y H Q r t) := by
  have := additive_mapMat (ShiftedDotted.shiftBy k (b + c) q)
  have := additive_mapMat (ShiftedDotted.shiftBy k (a + b) q')
  refine IsZero.of_iso ?_
    ((ShiftedDotted.shiftBy k (a + c) Q).mapIso (stackSummandIso t.1) ≪≫
      (splitObjIso eq _ _).symm)
  obtain ⟨⟨⟨p, hp⟩, x⟩, hx⟩ : ∃ x : ComplexSummand X.1, x = upperSummand t.1 := ⟨_, rfl⟩
  obtain ⟨⟨⟨l, hl⟩, y⟩, hy⟩ : ∃ y : ComplexSummand Y.1, y = lowerSummand t.1 := ⟨_, rfl⟩
  have hsum := upperSummand_add_lowerSummand t
  rw [← hx, ← hy] at hsum ⊢
  obtain ⟨p', rfl⟩ : ∃ p', p' - h = p := ⟨p + h, add_sub_cancel_right _ _⟩
  obtain ⟨l', rfl⟩ : ∃ l', l' - h' = l := ⟨l + h', add_sub_cancel_right _ _⟩
  by_cases h₁ : IsZero ((X.shift h q).1.X p')
  · exact (stackBot c _).map_isZero (Mat_.isZero_summand h₁ x)
  by_cases h₂ : IsZero ((Y.shift h' q').1.X l')
  · exact (stackTop a _).map_isZero (Mat_.isZero_summand h₂ y)
  refine absurd (Subtype.ext (summands_ext ?_ ?_))
    (ht ⟨pairSummand ⟨⟨p', h₁⟩, x⟩ ⟨⟨l', h₂⟩, y⟩, (Fin.sum_univ_two _).trans (by
      change p' + l' = r
      dsimp only at hsum
      omega)⟩)
  · exact hx.symm ▸ rfl
  · exact hy.symm ▸ rfl

/-- The differentials agree. -/
theorem splitSummandIso_d (eh : h + h' = H) (eq : q + q' = Q) {r s : ℤ} (hrs : r + 1 = s)
    (z : AboveIndex (stackFamily (X.shift h q).1 (Y.shift h' q').1) r)
    (w : AboveIndex (stackFamily (X.shift h q).1 (Y.shift h' q').1) s) :
    ((X.shift h q).stack (Y.shift h' q')).1.d r s z w ≫
        (splitSummandIso X Y eh eq s w).hom =
      (splitSummandIso X Y eh eq r z).hom ≫ ((X.stack Y).shift H Q).1.d r s
        (splitLabel X Y eh r z) (splitLabel X Y eh s w) := by
  refine comp_trans_hom_eq (stackComplex_d_apply (hc := Or.inl rfl) (hX := (X.shift h q).2)
    (hY := (Y.shift h' q').2) z w) ?_
  let x := baseUpper X Y z
  let x' := baseUpper X Y w
  let y := baseLower X Y z
  let y' := baseLower X Y w
  let F := ShiftedDotted.shiftBy k (a + c) Q
  have hD : F.map (stackEntry x x' y y') ≫
        F.map (stackSummandIso (splitLabel X Y eh s w).1).inv =
      F.map (stackSummandIso (splitLabel X Y eh r z).1).inv ≫ ((X.stack Y).shift H Q).1.d r s
        (splitLabel X Y eh r z) (splitLabel X Y eh s w) := by
    have inv_sq : ∀ {A A' B B' : ShiftedDotted k (a + c)} {e : A ≅ B} {e' : A' ≅ B'}
        {u : A ⟶ A'} {v : B ⟶ B'}, u ≫ e'.hom = e.hom ≫ v → v ≫ e'.inv = e.inv ≫ u := by
      intro A A' B B' e e' u v huv
      rw [Iso.eq_inv_comp, ← Category.assoc, ← huv, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    exact (F.map_comp _ _).symm.trans ((congrArg F.map (inv_sq (stackComplex_d_apply
      (hc := Or.inl rfl) (hX := X.2) (hY := Y.2) (splitLabel X Y eh r z)
      (splitLabel X Y eh s w)))).trans (F.map_comp _ _))
  refine comp_trans_hom_eq ?_ hD
  have e₁ : summandD (X.shift h q).1 (upperSummand z.1) (upperSummand w.1) =
    (ShiftedDotted.shiftBy k (b + c) q).map (summandD X.1 x x') := rfl
  have e₂ : summandD (Y.shift h' q').1 (lowerSummand z.1) (lowerSummand w.1) =
    (ShiftedDotted.shiftBy k (a + b) q').map (summandD Y.1 y y') := rfl
  have e₃ : summandId (X.shift h q).1 (upperSummand z.1) (upperSummand w.1) =
    (ShiftedDotted.shiftBy k (b + c) q).map (summandId X.1 x x') := summandId_shiftedComplex _ _
  have e₄ : summandId (Y.shift h' q').1 (lowerSummand z.1) (lowerSummand w.1) =
    (ShiftedDotted.shiftBy k (a + b) q').map (summandId Y.1 y y') := summandId_shiftedComplex _ _
  rw [stackEntry, stackEntry, e₁, e₂, e₃, e₄]
  have n₁ := splitObjIso_naturality eq (summandD X.1 x x') (summandId Y.1 y y')
  have n₂ := splitObjIso_naturality eq (summandId X.1 x x') (summandD Y.1 y y')
  simp only [signedIso, Preadditive.add_comp, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Functor.map_add, Functor.map_zsmul, smul_add]
  have sq : ∀ {A B C D : ShiftedDotted k (a + c)} {f : A ⟶ B} {g : B ⟶ D} {u : A ⟶ C}
      {v : C ⟶ D} (m n : ℤ), (m = n ∨ f = 0 ∧ v = 0) → f ≫ g = u ≫ v →
        m • (f ≫ g) = n • (u ≫ v) := by
    rintro A B C D f g u v m n (rfl | ⟨rfl, rfl⟩) hfg
    · rw [hfg]
    · simp
  refine (congrArg₂ (· + ·) ?_ ?_).trans (Preadditive.comp_add _ _ _ _ _ _).symm
  · refine Eq.trans (sq _ _ ?_ n₁) (Preadditive.zsmul_comp _ _ _).symm
    by_cases he : y = y'
    · exact Or.inl (congrArg (fun t : ComplexSummand Y.1 => ((h * (t.1 : ℤ)).negOnePow : ℤ))
        he.symm)
    · have h0 : summandId Y.1 y y' = 0 := dif_neg he
      exact Or.inr ⟨(congrArg (stackMap _) ((congrArg _ h0).trans (Functor.map_zero _ _ _))).trans
          (stackMap_zero_right _),
        (congrArg F.map ((congrArg (stackMap _) h0).trans (stackMap_zero_right _))).trans
          (F.map_zero _ _)⟩
  · refine ((smul_smul _ _ _).trans (sq _ _ ?_ n₂)).trans (zsmul_comp_zsmul _ _ _ _).symm
    by_cases he : x = x'
    · refine Or.inl ?_
      have hxy := upperSummand_add_lowerSummand z
      have hxy' := upperSummand_add_lowerSummand w
      have h₀ : (x.1 : ℤ) = x'.1 := by rw [he]
      have hy : (y'.1 : ℤ) = y.1 + 1 := by
        change ((lowerSummand w.1).1 : ℤ) - h' = (lowerSummand z.1).1 - h' + 1
        change ((upperSummand z.1).1 : ℤ) - h = (upperSummand w.1).1 - h at h₀
        omega
      have hx : ((upperSummand z.1).1 : ℤ) = x.1 + h := (sub_add_cancel _ _).symm
      change ((h * (y'.1 : ℤ)).negOnePow : ℤ) * ((upperSummand z.1).1 : ℤ).negOnePow =
        ((h * (y.1 : ℤ)).negOnePow : ℤ) * (x.1 : ℤ).negOnePow
      rw [hx, hy, ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
      exact congrArg Units.val ((Int.negOnePow_eq_iff _ _).2 ⟨h, by ring⟩)
    · have h0 : summandId X.1 x x' = 0 := dif_neg he
      exact Or.inr ⟨(congrArg (stackMap · _) ((congrArg _ h0).trans
          (Functor.map_zero _ _ _))).trans (stackMap_zero_left _),
        (congrArg F.map ((congrArg (stackMap · _) h0).trans (stackMap_zero_left _))).trans
          (F.map_zero _ _)⟩

/-- **Shifted factors stack to the shifted stack.** -/
def splitShiftIso (eh : h + h' = H) (eq : q + q' = Q) :
    ((X.shift h q).stack (Y.shift h' q')).1 ≅ ((X.stack Y).shift H Q).1 :=
  isoOfSummandCorrespondence (T := SharedSummand X Y H) (O := sharedObj X Y H Q)
    (splitLabel X Y eh) (fun _ t => t) (splitLabel_injective X Y eh)
    (fun _ => Function.injective_id) (splitSummandIso X Y eh eq) (fun _ _ => Iso.refl _)
    (isZero_sharedObj X Y eh eq) (fun _ t ht => absurd rfl (ht t))
    (fun r s t t' => ((X.stack Y).shift H Q).1.d r s t t')
    (fun _ _ hrs z w => splitSummandIso_d X Y eh eq hrs z w)
    (fun _ _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)

variable {g g' r r' : ℤ}

/-- **Two ways of sharing a shift.** -/
def reshareShiftIso (eh : h + h' = H) (eq : q + q' = Q) (eg : g + g' = H) (er : r + r' = Q) :
    ((X.shift h q).stack (Y.shift h' q')).1 ≅ ((X.shift g r).stack (Y.shift g' r')).1 :=
  isoOfSummandCorrespondence (T := SharedSummand X Y H) (O := sharedObj X Y H Q)
    (splitLabel X Y eh) (splitLabel X Y eg) (splitLabel_injective X Y eh)
    (splitLabel_injective X Y eg) (splitSummandIso X Y eh eq) (splitSummandIso X Y eg er)
    (isZero_sharedObj X Y eh eq) (isZero_sharedObj X Y eg er)
    (fun r s t t' => ((X.stack Y).shift H Q).1.d r s t t')
    (fun _ _ hrs z w => splitSummandIso_d X Y eh eq hrs z w)
    (fun _ _ hrs z w => splitSummandIso_d X Y eg er hrs z w)

/-- Sharing in two ways goes through the shifted stack. -/
theorem reshareShiftIso_eq (eh : h + h' = H) (eq : q + q' = Q) (eg : g + g' = H)
    (er : r + r' = Q) :
    (reshareShiftIso X Y eh eq eg er).hom =
      (splitShiftIso X Y eh eq).hom ≫ (splitShiftIso X Y eg er).inv := by
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  symm
  exact correspondenceMat_trans (T := SharedSummand X Y H) (O := sharedObj X Y H Q)
    _ _ _ _ _ _ (fun _ => Function.injective_id) (fun _ t ht => absurd rfl (ht t)) i

end FoamCat

end
