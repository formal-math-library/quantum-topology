/-
Words of crossings are invertible up to homotopy.
-/
import Canon.Lemmas.FoamCategories.Kirby.CableTyping
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.LetterMoves
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ShiftedClasses
import Canon.Lemmas.FoamCategories.Kirby.StackUnitNaturality

/-!
# Words of crossings

The bracket of a crossing is a unit for stacking up to homotopy equivalence: stacked with the
other crossing of the same strands it is the straight strands moved by one in both degrees.  So
the bracket of every word of crossings, shifted or not, has a stacking inverse, and stacked with
the reversed word it is the straight strands moved by the number of crossings.

## Main results

* `FoamCat.mk_crossing_mul_crossing`: the second move.
* `FoamCat.mk_wordComplex_mul_inverseWord`: a word and the reversed word.
* `FoamCat.exists_inverse_crossingWord`, `FoamCat.exists_inverse_balancedStage`: the inverses.
-/

open CategoryTheory Limits BarNatan

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

attribute [local instance] additive_mapMat

variable {k : Type} [CommRing k] {n : ℕ}

/-- A square turned round along isomorphisms of its corners. -/
theorem turned_square {C : Type*} [Category C] {X₀ X₁ Y₀ Y₁ Z₀ Z₁ : C} (u : X₀ ≅ Y₀)
    (v : X₁ ≅ Y₁) (α : Y₀ ≅ Z₀) (β : Y₁ ≅ Z₁) {μ : Y₀ ⟶ Y₁} {g : Z₀ ⟶ Z₁}
    (h : μ ≫ β.hom = α.hom ≫ g) :
    (α.inv ≫ u.inv) ≫ u.hom ≫ μ ≫ v.inv = g ≫ β.inv ≫ v.inv := by
  rw [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A two-term complex moved in both degrees is the two-term complex of the moved map. -/
theorem nonempty_shiftedComplex_twoTermOf {A B A' B' : ShiftedDotted k n}
    (Φ : ShiftedDotted k n ⥤ ShiftedDotted k n) [Φ.Additive] (f : A ⟶ B) (f' : A' ⟶ B')
    (α : Φ.obj A ≅ A') (β : Φ.obj B ≅ B') (h : Φ.map f ≫ β.hom = α.hom ≫ f') {p q a : ℤ}
    (hpq : (ComplexShape.up ℤ).Rel (p - a) (q - a)) (hpq' : (ComplexShape.up ℤ).Rel p q) :
    Nonempty (shiftedComplex Φ a (Or.inl rfl) (twoTermOf f hpq) ≅ twoTermOf f' hpq') := by
  have npq : p - a ≠ q - a := by intro e; simp [ComplexShape.up] at hpq; omega
  have npq' : p ≠ q := by intro e; exact npq (by rw [e])
  let E₀ : (shiftedComplex Φ a (Or.inl rfl) (twoTermOf f hpq)).X p ≅ (Mat_.embedding _).obj A' :=
    Φ.mapMat_.mapIso (HomologicalComplex.doubleXIso₀ _ hpq) ≪≫
      ((Mat_.embedding _).mapIso α : Φ.mapMat_.obj ((Mat_.embedding _).obj A) ≅ _)
  let E₁ : (shiftedComplex Φ a (Or.inl rfl) (twoTermOf f hpq)).X q ≅ (Mat_.embedding _).obj B' :=
    Φ.mapMat_.mapIso (HomologicalComplex.doubleXIso₁ _ hpq npq) ≪≫
      ((Mat_.embedding _).mapIso β : Φ.mapMat_.obj ((Mat_.embedding _).obj B) ≅ _)
  let φ : twoTermOf f' hpq' ⟶ shiftedComplex Φ a (Or.inl rfl) (twoTermOf f hpq) :=
    HomologicalComplex.mkHomFromDouble hpq' npq' E₀.inv E₁.inv
      ((congrArg (E₀.inv ≫ ·)
          ((congrArg Φ.mapMat_.map (HomologicalComplex.double_d _ hpq npq)).trans
            ((Φ.mapMat_.map_comp _ _).trans (congrArg (_ ≫ ·) (Φ.mapMat_.map_comp _ _))))).trans
        (turned_square (Y₀ := Φ.mapMat_.obj ((Mat_.embedding _).obj A))
          (Y₁ := Φ.mapMat_.obj ((Mat_.embedding _).obj B))
          (Φ.mapMat_.mapIso (HomologicalComplex.doubleXIso₀ ((Mat_.embedding _).map f) hpq))
          (Φ.mapMat_.mapIso (HomologicalComplex.doubleXIso₁ ((Mat_.embedding _).map f) hpq npq))
          ((Mat_.embedding _).mapIso α) ((Mat_.embedding _).mapIso β)
          (μ := Φ.mapMat_.map ((Mat_.embedding _).map f))
          (((Mat_.embedding _).map_comp (Φ.map f) β.hom).symm.trans
            ((congrArg _ h).trans ((Mat_.embedding _).map_comp _ _)))))
      fun j hj => by
        refine (congrArg (E₁.inv ≫ ·) ?_).trans comp_zero
        exact (congrArg Φ.mapMat_.map (HomologicalComplex.double_d_eq_zero₀ _ _ _ _ npq.symm)).trans
          (Φ.mapMat_.map_zero _ _)
  have hi : ∀ i, IsIso (φ.f i) := fun i => by
    by_cases h₀ : i = p
    · subst h₀
      have e : φ.f i = (HomologicalComplex.doubleXIso₀ ((Mat_.embedding _).map f') hpq').hom ≫
          E₀.inv := HomologicalComplex.mkHomFromDouble_f₀ _ _ _ _ _ _
      rw [e]
      infer_instance
    by_cases h₁ : i = q
    · subst h₁
      have e : φ.f i = (HomologicalComplex.doubleXIso₁ ((Mat_.embedding _).map f') hpq' npq').hom ≫
          E₁.inv := HomologicalComplex.mkHomFromDouble_f₁ _ _ _ _ _ _
      rw [e]
      infer_instance
    exact Limits.IsZero.isIso (HomologicalComplex.isZero_double_X _ _ i h₀ h₁)
      (Φ.mapMat_.map_isZero
        (HomologicalComplex.isZero_double_X _ _ (i - a) (by omega) (by omega))) _
  have := HomologicalComplex.Hom.isIso_of_components φ
  exact ⟨(asIso φ).symm⟩

/-- The bracket of a crossing among `n` strands, bottom and top. -/
def crossingKom (i : ℕ) (o : Bool) : TangleKom k (n + n) := pieceComplex k n (.cross i o)

/-- A crossing with the bit `true` has the bracket of an unshifted letter. -/
theorem mk_crossingKom_true {i : ℕ} (h : i + 1 < n) :
    StackClass.mk (crossingKom (k := k) (n := n) i true) =
      StackClass.mk (signedLetter k (⟨i, by omega⟩, false)) :=
  congrArg StackClass.mk (dif_pos h)

/-- A crossing with the bit `false` has the bracket of a letter moved by one. -/
theorem mk_crossingKom_false {i : ℕ} (h : i + 1 < n) :
    StackClass.mk (crossingKom (k := k) (n := n) i false) =
      shiftClass k n 1 * StackClass.mk (signedLetter k (⟨i, by omega⟩, true)) := by
  rw [← mk_shift]
  refine (congrArg StackClass.mk (dif_pos h)).trans (StackClass.mk_eq_mk.2 ?_)
  refine (nonempty_shiftedComplex_twoTermOf (n := n + n) (p := 0) (q := 1) (a := 1)
    (ShiftedDotted.shiftBy k (n + n) 1) (crossingEdge k i h true (-1)) (crossingEdge k i h true 0)
    (eqToIso (ShiftedDotted.eq_of_obj_eq rfl ?_)) (eqToIso (ShiftedDotted.eq_of_obj_eq rfl ?_))
    ?_ (by simp) (by simp)).map fun e => (HomotopyEquiv.ofIso e).symm
  · show (crossingObj k i h true false (-1)).shift + 1 = (crossingObj k i h true false 0).shift
    rw [shift_crossingObj, shift_crossingObj]
    rfl
  · show (crossingObj k i h true true (-1 + 1)).shift + 1 =
      (crossingObj k i h true true (0 + 1)).shift
    rw [shift_crossingObj, shift_crossingObj]
    rfl
  · simp only [eqToIso.hom]
    exact ShiftedDotted.eqToHom_square _ _ _ _ HEq.rfl

/-- **The second move**: the two crossings of the same strands are straight strands moved by
one. -/
theorem mk_crossing_mul_crossing {i : ℕ} (h : i + 1 < n) (o : Bool) :
    StackClass.mk (crossingKom (k := k) (n := n) i o) *
        StackClass.mk (crossingKom (k := k) (n := n) i (!o)) = shiftClass k n 1 := by
  cases o
  · rw [Bool.not_false, mk_crossingKom_false h, mk_crossingKom_true h, mul_assoc]
    exact (congrArg (_ * ·) (signedLetter_cancel _ true)).trans (mul_one _)
  · rw [Bool.not_true, mk_crossingKom_false h, mk_crossingKom_true h, ← mul_assoc,
      ← (shiftClass_commute 1 _).eq, mul_assoc]
    exact (congrArg (_ * ·) (signedLetter_cancel _ false)).trans (mul_one _)

/-- Moved straight strands are invertible. -/
theorem isUnit_shiftClass (d : ℤ) : IsUnit (shiftClass k n d) :=
  ⟨⟨shiftClass k n d, shiftClass k n (-d),
    by rw [← shiftClass_add, add_neg_cancel, shiftClass_zero],
    by rw [← shiftClass_add, neg_add_cancel, shiftClass_zero]⟩, rfl⟩

/-- A crossing is invertible. -/
theorem isUnit_mk_crossingKom {i : ℕ} (h : i + 1 < n) (o : Bool) :
    IsUnit (StackClass.mk (crossingKom (k := k) (n := n) i o)) := by
  obtain ⟨s, hs⟩ := isUnit_shiftClass (k := k) (n := n) 1
  have h₁ := mk_crossing_mul_crossing (k := k) h o
  have h₂ := mk_crossing_mul_crossing (k := k) h (!o)
  rw [Bool.not_not] at h₂
  have hc : Commute (↑s⁻¹ : StackClass k n) (StackClass.mk (crossingKom i (!o))) :=
    Commute.units_inv_left (by rw [hs]; exact shiftClass_commute 1 _)
  refine ⟨⟨StackClass.mk (crossingKom i o),
    StackClass.mk (crossingKom i (!o)) * (↑s⁻¹ : StackClass k n),
    by rw [← mul_assoc, h₁, ← hs, Units.mul_inv], ?_⟩, rfl⟩
  rw [← hc.eq, mul_assoc, h₂, ← hs, Units.inv_mul]

/-- The word has crossings with room among `n` strands, and nothing else. -/
def IsCrossingWord (n : ℕ) (w : List PlanarPiece) : Prop :=
  ∀ p ∈ w, ∃ i o, i + 1 < n ∧ p = .cross i o

/-- A word of crossings keeps the number of strands. -/
theorem IsCrossingWord.wordAfter_eq {w : List PlanarPiece} (hw : IsCrossingWord n w) :
    wordAfter n w = n :=
  wordAfter_of_crossings n w fun p hp =>
    let ⟨i, o, _, e⟩ := hw p hp
    ⟨i, o, e⟩

/-- The bracket of a word of crossings, from `n` strands to `n`. -/
def crossingWordKom {w : List PlanarPiece} (hw : IsCrossingWord n w) : TangleKom k (n + n) :=
  castTop hw.wordAfter_eq (wordComplex k n w)

/-- A renamed upper factor renames the stack. -/
theorem castTop_stack {a b c c' : ℕ} (h : c = c') (X : TangleKom k (b + c))
    (Y : TangleKom k (a + b)) : castTop h (X.stack Y) = (castTop h X).stack Y := by
  subst h
  rfl

/-- The class of a word is that of the rest times that of its first crossing. -/
theorem mk_crossingWordKom_cons {i : ℕ} {o : Bool} {w : List PlanarPiece}
    (hw : IsCrossingWord n (.cross i o :: w))
    (hw' : IsCrossingWord n w) :
    StackClass.mk (crossingWordKom (k := k) hw) =
      StackClass.mk (crossingWordKom (k := k) hw') * StackClass.mk (crossingKom i o) :=
  congrArg StackClass.mk (castTop_stack _ _ _)

/-- No crossing is straight strands. -/
theorem mk_crossingWordKom_nil (hw : IsCrossingWord n []) :
    StackClass.mk (crossingWordKom (k := k) hw) = 1 :=
  StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso (diagramIsoOneSummand _).symm⟩

/-- **A word of crossings is invertible.** -/
theorem isUnit_mk_crossingWordKom : ∀ {w : List PlanarPiece} (hw : IsCrossingWord n w),
    IsUnit (StackClass.mk (crossingWordKom (k := k) hw))
  | [], hw => by rw [mk_crossingWordKom_nil]; exact isUnit_one
  | p :: w, hw => by
    obtain ⟨i, o, hi, rfl⟩ := hw p List.mem_cons_self
    have hw' : IsCrossingWord n w := fun q hq => hw q (List.mem_cons_of_mem _ hq)
    rw [mk_crossingWordKom_cons hw hw']
    exact (isUnit_mk_crossingWordKom hw').mul (isUnit_mk_crossingKom hi o)

/-- The reversed word with all crossings changed. -/
def inverseWord (w : List PlanarPiece) : List PlanarPiece :=
  (w.map fun
    | .cross i o => .cross i (!o)
    | p => p).reverse

/-- The reversed word is a word of crossings. -/
theorem IsCrossingWord.inverseWord {w : List PlanarPiece} (hw : IsCrossingWord n w) :
    IsCrossingWord n (inverseWord w) := fun p hp => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
  obtain ⟨i, o, hi, rfl⟩ := hw q hq
  exact ⟨i, !o, hi, rfl⟩

/-- The class of a word followed by another. -/
theorem mk_crossingWordKom_append : ∀ {v w : List PlanarPiece} (hvw : IsCrossingWord n (v ++ w))
    (hv : IsCrossingWord n v) (hw : IsCrossingWord n w),
    StackClass.mk (crossingWordKom (k := k) hvw) =
      StackClass.mk (crossingWordKom (k := k) hw) * StackClass.mk (crossingWordKom (k := k) hv)
  | [], w, hvw, hv, hw => by rw [mk_crossingWordKom_nil hv, mul_one]
  | p :: v, w, hvw, hv, hw => by
    obtain ⟨i, o, hi, rfl⟩ := hv p List.mem_cons_self
    have hv' : IsCrossingWord n v := fun q hq => hv q (List.mem_cons_of_mem _ hq)
    have hvw' : IsCrossingWord n (v ++ w) := fun q hq => hvw q (List.mem_cons_of_mem _ hq)
    rw [mk_crossingWordKom_cons hv hv', mk_crossingWordKom_cons (w := v ++ w) hvw hvw',
      mk_crossingWordKom_append hvw' hv' hw, mul_assoc]

/-- **A word and the reversed word** are straight strands moved by the number of crossings. -/
theorem mk_wordComplex_mul_inverseWord : ∀ {w : List PlanarPiece} (hw : IsCrossingWord n w),
    StackClass.mk (crossingWordKom (k := k) hw.inverseWord) *
      StackClass.mk (crossingWordKom (k := k) hw) = shiftClass k n w.length
  | [], hw => by
    rw [mk_crossingWordKom_nil hw, mul_one, List.length_nil, Nat.cast_zero, shiftClass_zero]
    exact mk_crossingWordKom_nil _
  | p :: w, hw => by
    obtain ⟨i, o, hi, rfl⟩ := hw p List.mem_cons_self
    have hw' : IsCrossingWord n w := fun q hq => hw q (List.mem_cons_of_mem _ hq)
    have h₁ : IsCrossingWord n [PlanarPiece.cross i (!o)] :=
      fun q hq => ⟨i, !o, hi, List.mem_singleton.1 hq⟩
    have e : inverseWord (.cross i o :: w) = inverseWord w ++ [.cross i (!o)] := by
      simp [inverseWord]
    have hwe : IsCrossingWord n (inverseWord w ++ [.cross i (!o)]) := e ▸ hw.inverseWord
    have E : StackClass.mk (crossingWordKom (k := k) hw.inverseWord) =
        StackClass.mk (crossingWordKom (k := k) hwe) := by congr 2
    have h₂ : IsCrossingWord n ([] : List PlanarPiece) := fun q hq => by simp at hq
    rw [E, mk_crossingWordKom_append hwe hw'.inverseWord h₁, mk_crossingWordKom_cons h₁ h₂,
      mk_crossingWordKom_nil, one_mul, mk_crossingWordKom_cons hw hw', mul_assoc,
      ← mul_assoc (StackClass.mk (crossingWordKom (k := k) hw'.inverseWord)),
      mk_wordComplex_mul_inverseWord hw', ← mul_assoc, ← (shiftClass_commute _ _).eq, mul_assoc]
    have := mk_crossing_mul_crossing (k := k) hi (!o)
    rw [Bool.not_not] at this
    rw [this, ← shiftClass_add, List.length_cons, Nat.cast_succ]

/-- An invertible class has an inverse complex. -/
theorem exists_inverse_of_isUnit {X : TangleKom k (n + n)} (h : IsUnit (StackClass.mk X)) :
    ∃ X' : TangleKom k (n + n),
      Nonempty (HomotopyEquiv (X.stack X').1 (straightKom k n).1) ∧
        Nonempty (HomotopyEquiv (X'.stack X).1 (straightKom k n).1) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨X', hX'⟩ : ∃ X' : TangleKom k (n + n), StackClass.mk X' = ↑u⁻¹ :=
    Quotient.exists_rep _
  have one : (1 : StackClass k n) = StackClass.mk (straightKom k n) :=
    StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso (diagramIsoOneSummand _)⟩
  refine ⟨X', StackClass.mk_eq_mk.1 (Eq.trans ?_ one), StackClass.mk_eq_mk.1 (Eq.trans ?_ one)⟩
  · show StackClass.mk X * StackClass.mk X' = _
    rw [hX', ← hu, Units.mul_inv]
  · show StackClass.mk X' * StackClass.mk X = _
    rw [hX', ← hu, Units.inv_mul]

/-- **Words of crossings have stacking inverses.** -/
theorem exists_inverse_crossingWord {w : List PlanarPiece} (hw : IsCrossingWord n w) :
    ∃ X' : TangleKom k (n + n),
      Nonempty (HomotopyEquiv ((crossingWordKom hw).stack X').1 (straightKom k n).1) ∧
        Nonempty (HomotopyEquiv (X'.stack (crossingWordKom hw)).1 (straightKom k n).1) :=
  exists_inverse_of_isUnit (isUnit_mk_crossingWordKom hw)

/-- Renaming the top commutes with shifts. -/
theorem castTop_shift {a c c' : ℕ} (h : c = c') (X : TangleKom k (a + c)) (d e : ℤ) :
    castTop h (X.shift d e) = (castTop h X).shift d e := by
  subst h
  rfl

/-- The class of a balanced stage of crossings is that of its word, moved. -/
theorem mk_balancedStage {w : List PlanarPiece} (hw : IsCrossingWord n w) :
    StackClass.mk (castTop hw.wordAfter_eq ((TowerStage.balanced w).toKom k n)) =
      shiftClass k n (-(((w.map PlanarPiece.crossings).sum / 2 : ℕ) : ℤ)) *
        StackClass.mk (crossingWordKom (k := k) hw) := by
  obtain _ | ⟨p, w⟩ := w
  · rw [mk_crossingWordKom_nil hw, mul_one]
    exact (StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso (diagramIsoOneSummand _).symm⟩).trans
      (shiftClass_zero (R := k) (N := n)).symm
  · rw [← mk_shift]
    exact congrArg StackClass.mk (castTop_shift _ _ _ _)

/-- **Balanced stages of crossings have stacking inverses.** -/
theorem exists_inverse_balancedStage {w : List PlanarPiece} (hw : IsCrossingWord n w) :
    ∃ X' : TangleKom k (n + n),
      Nonempty (HomotopyEquiv
        ((castTop hw.wordAfter_eq ((TowerStage.balanced w).toKom k n)).stack X').1
        (straightKom k n).1) ∧
      Nonempty (HomotopyEquiv
        (X'.stack (castTop hw.wordAfter_eq ((TowerStage.balanced w).toKom k n))).1
        (straightKom k n).1) := by
  refine exists_inverse_of_isUnit ?_
  rw [mk_balancedStage hw]
  exact (isUnit_shiftClass _).mul (isUnit_mk_crossingWordKom hw)

end FoamCat
