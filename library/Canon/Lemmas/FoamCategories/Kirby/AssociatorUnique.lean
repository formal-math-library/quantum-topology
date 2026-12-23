/-
A natural planar rebracketing of stacked complexes is the associator.
-/
import Canon.Lemmas.FoamCategories.Kirby.StackRebracketing
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.NonzeroSummands
import Canon.Lemmas.FoamCategories.Kirby.AssociatorIsotopic
import Canon.Lemmas.FoamCategories.Kirby.BlockHoms
import Canon.Lemmas.FoamCategories.Kirby.IsotopyRigidity
import Canon.Lemmas.FoamCategories.Kirby.StackCalculus
import Canon.Lemmas.FoamCategories.Kirby.StackPentagon

/-!
# The rebracketing of local moves is unique

Followed by the inverse associator, a rebracketing that is natural and made of isotopies is an
automorphism of threefold stacks, natural in the three complexes.  On three complexes of one
summand it is an isotopy that commutes with the dots on all loops, so it is the identity.  Every
summand of a complex receives a chain map from the cone of the identity of its object, of which
it is the lower end, so the automorphism is the identity on every complex.

## Main results

* `FoamCat.eq_stackComplexAssocIso_symm`: the rebracketing is the inverse associator.
-/

open CategoryTheory Limits BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n a b c d : ℕ}

section Cone

/-- The cone of the identity of one object, whose lower end is in the degree `r`. -/
def coneKom (r : ℤ) (X : ShiftedDotted k n) : TangleKom k n :=
  ⟨{ X := fun i => ⟨PLift (i = r ∨ i = r + 1), fun _ => X⟩
     d := fun i j => fun _ _ => if i = r ∧ j = r + 1 then 𝟙 X else 0
     shape := fun i j h => funext fun _ => funext fun _ =>
      if_neg fun e => h (by rw [e.1, e.2]; rfl)
     d_comp_d' := fun i j l _ _ => funext fun p => funext fun q =>
      Finset.sum_eq_zero fun v _ => by
        dsimp only
        by_cases h : i = r ∧ j = r + 1
        · rw [if_neg (show ¬(j = r ∧ l = r + 1) by omega)]
          exact comp_zero
        · rw [if_neg h]
          exact zero_comp },
    r + 1, fun i hi =>
      haveI : IsEmpty (⟨PLift (i = r ∨ i = r + 1), fun _ => X⟩ : Mat_ (ShiftedDotted k n)).ι :=
        ⟨fun p => by rcases p.down with e | e <;> omega⟩
      isZero_mat_of_isEmpty _⟩

/-- The chain map of the cone of a summand to its complex. -/
def coneIncl (P : TangleKom k n) (x : ComplexSummand P.1) :
    (coneKom x.1 ((P.1.X x.1).X x.2)).1 ⟶ P.1 where
  f i := fun _ w =>
    if h : (x.1 : ℤ) = i then (P.1.XIsoOfEq h).hom x.2 w else P.1.d x.1 i x.2 w
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    funext p w
    refine Eq.trans (b := ((P.1.XIsoOfEq (rfl : (x.1 : ℤ) = x.1)).hom ≫
      if i = x.1 then P.1.d (x.1 : ℤ) (i + 1) else 0) x.2 w) ?_ ?_
    · by_cases h : (x.1 : ℤ) = i
      · subst h
        rw [if_pos rfl]
        exact Finset.sum_congr rfl fun v _ => congrArg (· ≫ _) (dif_pos rfl)
      · rw [if_neg (Ne.symm h), comp_zero]
        refine (Finset.sum_congr rfl fun v _ => congrArg (· ≫ _) (dif_neg h)).trans ?_
        exact congrFun (congrFun (P.1.d_comp_d (x.1 : ℤ) i (i + 1)) x.2) w
    · by_cases h : i = x.1
      · subst h
        rw [if_pos rfl]
        refine Eq.trans ?_ (Fintype.sum_subsingleton _ (⟨Or.inr rfl⟩ :
          PLift ((x.1 : ℤ) + 1 = x.1 ∨ (x.1 : ℤ) + 1 = x.1 + 1))).symm
        refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (if_pos ⟨rfl, rfl⟩) (dif_neg (by omega))).symm
        rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]
        exact (Category.id_comp _).symm
      · rw [if_neg h, comp_zero]
        refine (Finset.sum_eq_zero fun v _ => ?_).symm
        exact (congrArg (· ≫ _) (if_neg fun e => h e.1)).trans zero_comp

/-- The chain map of a cone to its lower end. -/
def coneProj (r : ℤ) (X : ShiftedDotted k n) : (coneKom r X).1 ⟶ (summandKom r X).1 where
  f _ := fun _ _ => 𝟙 X
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    funext p w
    exact absurd w.down fun e => by rcases p.down with e' | e' <;> omega

variable [Nontrivial k]

/-- The lower end of a cone. -/
def coneBot (r : ℤ) (X : ShiftedDotted k n) : ComplexSummand (coneKom r X).1 :=
  ⟨⟨r, not_isZero_of_summand (M := (coneKom r X).1.X r) ⟨Or.inl rfl⟩⟩, ⟨Or.inl rfl⟩⟩

/-- The summand of a complex with one summand. -/
def summandBot (r : ℤ) (X : ShiftedDotted k n) : ComplexSummand (summandKom r X).1 :=
  ⟨⟨r, not_isZero_of_summand (M := (summandKom r X).1.X r) ⟨rfl⟩⟩, ⟨rfl⟩⟩

/-- A summand of a cone lies at the degree of the lower end or above, and is the lower end in the
first case. -/
theorem coneBot_le {r : ℤ} {X : ShiftedDotted k n} (s : ComplexSummand (coneKom r X).1) :
    r ≤ s.1 ∧ ((s.1 : ℤ) = r → s = coneBot r X) := by
  obtain ⟨⟨p, hp⟩, ⟨e⟩⟩ := s
  change p = r ∨ p = r + 1 at e
  refine ⟨show r ≤ p by omega, fun h => ?_⟩
  obtain rfl : p = r := h
  rfl

/-- A complex with one summand has one summand. -/
theorem eq_summandBot {r : ℤ} {X : ShiftedDotted k n} (s : ComplexSummand (summandKom r X).1) :
    s = summandBot r X := by
  obtain ⟨⟨p, hp⟩, ⟨e⟩⟩ := s
  obtain rfl : p = r := e
  rfl

/-- The lower end of a cone goes to its summand, by the identity. -/
theorem slotEntry_coneIncl (P : TangleKom k n) (x y : ComplexSummand P.1) :
    slotEntry (slotHom (coneIncl P x)) (coneBot _ _) y = summandId P.1 x y := by
  obtain ⟨⟨p, hp⟩, i⟩ := x
  obtain ⟨⟨q, hq⟩, j⟩ := y
  unfold slotEntry summandId
  by_cases h : p = q
  · subst h
    refine (congrFun (congrFun (slotHom_self _ p) _) _).trans ?_
    change (if h : p = p then (P.1.XIsoOfEq h).hom i j else _) = _
    rw [dif_pos rfl]
    change (𝟙 (P.1.X p) : P.1.X p ⟶ P.1.X p) i j = _
    by_cases hij : i = j
    · subst hij
      rw [Mat_.id_apply_self, dif_pos rfl, eqToHom_refl]
    · rw [Mat_.id_apply_of_ne _ _ _ hij, dif_neg fun e => hij (by
        cases e; rfl)]
  · refine (congrFun (congrFun (slotHom_of_ne _ h) _) _).trans ?_
    rw [dif_neg fun e => h (congrArg (fun s : ComplexSummand P.1 => (s.1 : ℤ)) e)]
    rfl

/-- The lower end of a cone goes to itself, by the identity. -/
theorem slotEntry_coneProj (r : ℤ) (X : ShiftedDotted k n) :
    slotEntry (slotHom (coneProj r X)) (coneBot r X) (summandBot r X) = 𝟙 X :=
  congrFun (congrFun (slotHom_self _ r) _) _

end Cone

section Triple

variable {P P' : TangleKom k (c + d)} {Q Q' : TangleKom k (b + c)} {T T' : TangleKom k (a + b)}
  {r : ℤ}

/-- The summands of three stacked complexes in one degree. -/
abbrev UpperIndex (P : TangleKom k (c + d)) (Q : TangleKom k (b + c)) (T : TangleKom k (a + b))
    (r : ℤ) : Type :=
  (((P.stack Q).stack T).1.X r).ι

/-- The three summands of a summand of three stacked complexes. -/
abbrev upperTriple (z : UpperIndex P Q T r) :
    ComplexSummand P.1 × ComplexSummand Q.1 × ComplexSummand T.1 :=
  (upperSummand (upperSummand z.1).2.1, lowerSummand (upperSummand z.1).2.1, lowerSummand z.1)

/-- A summand of three stacked complexes as the stack of its three summands. -/
def upperTripleIso (z : UpperIndex P Q T r) :
    (((P.stack Q).stack T).1.X r).X z ≅
      stackObj (stackObj ((P.1.X (upperTriple z).1.1).X (upperTriple z).1.2)
          ((Q.1.X (upperTriple z).2.1.1).X (upperTriple z).2.1.2))
        ((T.1.X (upperTriple z).2.2.1).X (upperTriple z).2.2.2) :=
  stackSummandIso z.1 ≪≫ stackIso (stackSummandIso (upperSummand z.1).2.1) (Iso.refl _)

/-- A summand is determined by its three summands. -/
theorem upperTriple_injective : Function.Injective (upperTriple (P := P) (Q := Q) (T := T)
    (r := r)) := fun z w e => by
  simp only [upperTriple, Prod.mk.injEq] at e
  exact Subtype.ext (summands_ext (complexSummand_stack_ext (hc := Or.inl rfl) (hX := P.2)
    (hY := Q.2) e.1 e.2.1) e.2.2)

/-- The degrees of the three summands add up. -/
theorem upperTriple_sum (z : UpperIndex P Q T r) :
    ((upperTriple z).1.1 : ℤ) + (upperTriple z).2.1.1 + (upperTriple z).2.2.1 = r := by
  have e₁ := upperSummand_add_lowerSummand z
  have e₂ := upperSummand_add_lowerSummand (upperSummand z.1).2
  change ((upperSummand (upperSummand z.1).2.1).1 : ℤ) +
    (lowerSummand (upperSummand z.1).2.1).1 + (lowerSummand z.1).1 = r
  omega

/-- The entries of three stacked chain maps. -/
theorem stackHom_upperTriple (f : P.1 ⟶ P'.1) (g : Q.1 ⟶ Q'.1) (h : T.1 ⟶ T'.1)
    (z : UpperIndex P Q T r) (w : UpperIndex P' Q' T' r) :
    (stackHom (stackHom f g) h).f r z w ≫ (upperTripleIso w).hom =
      (upperTripleIso z).hom ≫ stackMap
        (stackMap (slotEntry (slotHom f) (upperTriple z).1 (upperTriple w).1)
          (slotEntry (slotHom g) (upperTriple z).2.1 (upperTriple w).2.1))
        (slotEntry (slotHom h) (upperTriple z).2.2 (upperTriple w).2.2) :=
  comp_trans_hom_eq (stackHom_summand (stackHom f g) h z w)
    ((stackMap_comp _ _ _ _).trans ((congrArg₂ stackMap (stackHom_slotEntry f g _ _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)).trans
        (stackMap_comp _ _ _ _).symm))

variable [Nontrivial k]

/-- The summand of three stacked complexes at three summands. -/
def mkUpper (x : ComplexSummand P.1) (y : ComplexSummand Q.1) (w : ComplexSummand T.1) :
    UpperIndex P Q T ((x.1 : ℤ) + y.1 + w.1) :=
  ⟨pairSummand ⟨⟨(x.1 : ℤ) + y.1,
      not_isZero_of_summand (M := (P.stack Q).1.X ((x.1 : ℤ) + y.1))
        (⟨pairSummand x y, Fin.sum_univ_two _⟩ : AboveIndex (stackFamily P.1 Q.1) _)⟩,
    ⟨pairSummand x y, Fin.sum_univ_two _⟩⟩ w, Fin.sum_univ_two _⟩

/-- Three cones have one summand in the degree of their lower ends. -/
theorem eq_mkUpper_coneBot {r₁ r₂ r₃ : ℤ} {X : ShiftedDotted k (c + d)}
    {Y : ShiftedDotted k (b + c)} {W : ShiftedDotted k (a + b)}
    (z : UpperIndex (coneKom r₁ X) (coneKom r₂ Y) (coneKom r₃ W) (r₁ + r₂ + r₃)) :
    z = mkUpper (coneBot r₁ X) (coneBot r₂ Y) (coneBot r₃ W) := by
  obtain ⟨h₁, e₁⟩ := coneBot_le (upperTriple z).1
  obtain ⟨h₂, e₂⟩ := coneBot_le (upperTriple z).2.1
  obtain ⟨h₃, e₃⟩ := coneBot_le (upperTriple z).2.2
  have h := upperTriple_sum z
  refine upperTriple_injective (Prod.ext (e₁ ?_) (Prod.ext (e₂ ?_) (e₃ ?_))) <;> omega

/-- Three complexes with one summand have one summand. -/
theorem eq_mkUpper_summandBot {r₁ r₂ r₃ : ℤ} {X : ShiftedDotted k (c + d)}
    {Y : ShiftedDotted k (b + c)} {W : ShiftedDotted k (a + b)}
    (z : UpperIndex (summandKom r₁ X) (summandKom r₂ Y) (summandKom r₃ W) (r₁ + r₂ + r₃)) :
    z = mkUpper (summandBot r₁ X) (summandBot r₂ Y) (summandBot r₃ W) :=
  upperTriple_injective
    (Prod.ext (eq_summandBot _) (Prod.ext (eq_summandBot _) (eq_summandBot _)))

/-- Three complexes with one summand have, bracketed to the right, one summand. -/
theorem subsingleton_lower {r₁ r₂ r₃ : ℤ} {X : ShiftedDotted k (c + d)}
    {Y : ShiftedDotted k (b + c)} {W : ShiftedDotted k (a + b)} (r : ℤ) :
    Subsingleton (AboveIndex
      (stackFamily (summandKom r₁ X).1 ((summandKom r₂ Y).stack (summandKom r₃ W)).1) r) :=
  ⟨fun _ _ => Subtype.ext (summands_ext ((eq_summandBot _).trans (eq_summandBot _).symm)
    (complexSummand_stack_ext (hc := Or.inl rfl) (hX := (summandKom r₂ Y).2)
      (hY := (summandKom r₃ W).2) ((eq_summandBot _).trans (eq_summandBot _).symm)
      ((eq_summandBot _).trans (eq_summandBot _).symm)))⟩

/-- The summand of three complexes with one summand, bracketed to the right. -/
def mkLower (r₁ r₂ r₃ : ℤ) (X : ShiftedDotted k (c + d)) (Y : ShiftedDotted k (b + c))
    (W : ShiftedDotted k (a + b)) :
    AboveIndex (stackFamily (summandKom r₁ X).1 ((summandKom r₂ Y).stack (summandKom r₃ W)).1)
      (r₁ + r₂ + r₃) :=
  ⟨pairSummand (summandBot r₁ X) ⟨⟨r₂ + r₃,
      not_isZero_of_summand (M := ((summandKom r₂ Y).stack (summandKom r₃ W)).1.X (r₂ + r₃))
        (⟨pairSummand (summandBot r₂ Y) (summandBot r₃ W), Fin.sum_univ_two _⟩ :
          AboveIndex (stackFamily (summandKom r₂ Y).1 (summandKom r₃ W).1) _)⟩,
    ⟨pairSummand (summandBot r₂ Y) (summandBot r₃ W), Fin.sum_univ_two _⟩⟩,
    (Fin.sum_univ_two _).trans (add_assoc _ _ _).symm⟩

end Triple

section Automorphism

/-- An isomorphism of formal direct sums of one summand each, as one of the summands. -/
def entryIso {C : Type*} [Category C] [Preadditive C] {M N : Mat_ C} (e : M ≅ N) (i : M.ι)
    (j : N.ι) (hi : ∀ i', i' = i) (hj : ∀ j', j' = j) : M.X i ≅ N.X j where
  hom := e.hom i j
  inv := e.inv j i
  hom_inv_id := by
    have h := congrFun (congrFun e.hom_inv_id i) i
    rw [Mat_.comp_apply, Mat_.id_apply_self,
      Finset.sum_eq_single j (fun j' _ hne => absurd (hj j') hne) (by simp)] at h
    exact h
  inv_hom_id := by
    have h := congrFun (congrFun e.inv_hom_id j) j
    rw [Mat_.comp_apply, Mat_.id_apply_self,
      Finset.sum_eq_single i (fun i' _ hne => absurd (hi i') hne) (by simp)] at h
    exact h

/-- Stacked dotted cobordisms depend only on the smoothings and the cobordisms. -/
theorem stackDot_heq {X₀ X X' : ShiftedDotted k (b + c)} {Y₀ Y Y' : ShiftedDotted k (a + b)}
    {C₀ : DottedCobordism X₀.smoothing X'.smoothing} {C : DottedCobordism X.smoothing X'.smoothing}
    {D₀ : DottedCobordism Y₀.smoothing Y'.smoothing} {D : DottedCobordism Y.smoothing Y'.smoothing}
    (hX : X₀.smoothing = X.smoothing) (hY : Y₀.smoothing = Y.smoothing) (hC : HEq C₀ C)
    (hD : HEq D₀ D) :
    (stackObj X₀ Y₀).smoothing = (stackObj X Y).smoothing ∧
      HEq (stackDot C₀ D₀) (stackDot C D) := by
  have h : (fun i => (stackSlots X₀ Y₀ i).smoothing) = fun i => (stackSlots X Y i).smoothing :=
    funext fun
      | ⟨0, _⟩ => hX
      | ⟨1, _⟩ => hY
  refine ⟨congrArg (stackArcs a b c).smoothing h, ?_⟩
  have gen : ∀ {F₀ F : ∀ i, Smoothing (stackSizes a b c i)}, F₀ = F →
      ∀ {F' : ∀ i, Smoothing (stackSizes a b c i)} (u : ∀ i, DottedCobordism (F₀ i) (F' i))
        (v : ∀ i, DottedCobordism (F i) (F' i)), (∀ i, HEq (u i) (v i)) →
        HEq ((stackArcs a b c).dotMap u) ((stackArcs a b c).dotMap v) := by
    rintro F₀ _ rfl F' u v huv
    exact heq_of_eq (congrArg _ (funext fun i => eq_of_heq (huv i)))
  exact gen h _ _ fun
    | ⟨0, _⟩ => hC
    | ⟨1, _⟩ => hD

/-- Commutation with a cobordism depends only on it and the smoothings. -/
theorem exists_comm_of_heq {m : ℕ} {S₀ S : Smoothing m} (hS : S₀ = S)
    {M : DottedCobordism S₀ S} {N : DottedCobordism S S} (hM : HEq M N) {D : Cobordism S S}
    (h : ∃ C C' : Cobordism S₀ S₀, C.comp C' = Cobordism.id _ ∧ C'.comp C = Cobordism.id _ ∧
      Cob3Dotl.homMk k ((DottedCobordism.ofCobordism C).comp M) =
        Cob3Dotl.homMk k (M.comp (DottedCobordism.ofCobordism D))) :
    ∃ C C' : Cobordism S S, C.comp C' = Cobordism.id _ ∧ C'.comp C = Cobordism.id _ ∧
      Cob3Dotl.homMk k ((DottedCobordism.ofCobordism C).comp N) =
        Cob3Dotl.homMk k (N.comp (DottedCobordism.ofCobordism D)) := by
  subst hS
  cases hM
  exact h

/-- Conjugates of two commuting endomorphisms commute. -/
theorem comm_of_isoConj {C : Type*} [Category C] {A B A' B' : C} (u : A ≅ B) (u' : A' ≅ B')
    {F : A ⟶ A'} {m : B ⟶ B'} {p : A ⟶ A} {p' : A' ⟶ A'} (hm : F ≫ u'.hom = u.hom ≫ m)
    (hp : F ≫ p' = p ≫ F) : (u.inv ≫ p ≫ u.hom) ≫ m = m ≫ u'.inv ≫ p' ≫ u'.hom := by
  obtain rfl : m = u.inv ≫ F ≫ u'.hom := by rw [hm, Iso.inv_hom_id_assoc]
  simp [reassoc_of% hp]

/-- An endomorphism with trivial conjugate is trivial. -/
theorem eq_id_of_isoConj {C : Type*} [Category C] {A B : C} (u : A ≅ B) {p : A ⟶ A}
    (h : u.inv ≫ p ≫ u.hom = 𝟙 B) : p = 𝟙 A := by
  simpa using congrArg (fun z => u.hom ≫ z ≫ u.inv) h

/-- An invertible entry of a nonzero object is not zero, so it is an isotopy if it is zero or
one. -/
theorem isIsotopy_of_or [Nontrivial k] {X Y : ShiftedDotted k n} (e : X ≅ Y)
    (h : e.hom = 0 ∨ IsIsotopy e.hom) : IsIsotopy e.hom :=
  h.resolve_left fun h0 => id_shiftedDotted_ne_zero X (by rw [← e.hom_inv_id, h0, zero_comp])

variable [Nontrivial k]

/-- **Natural isotopies of threefold stacks of smoothings are trivial.** -/
theorem tau_eq_id
    (τ : ∀ (X : ShiftedDotted k (c + d)) (Y : ShiftedDotted k (b + c))
      (W : ShiftedDotted k (a + b)), stackObj (stackObj X Y) W ⟶ stackObj (stackObj X Y) W)
    (hiso : ∀ X Y W, IsIsotopy (τ X Y W))
    (hnat : ∀ X X' Y Y' W W' (f : X ⟶ X') (g : Y ⟶ Y') (h : W ⟶ W'),
      τ X Y W ≫ stackMap (stackMap f g) h = stackMap (stackMap f g) h ≫ τ X' Y' W')
    (X : ShiftedDotted k (c + d)) (Y : ShiftedDotted k (b + c)) (W : ShiftedDotted k (a + b)) :
    τ X Y W = 𝟙 _ := by
  obtain ⟨D, D', k₁, k₂, hD⟩ := hiso X Y W
  have key : ∀ {X₀ : ShiftedDotted k (c + d)} {Y₀ : ShiftedDotted k (b + c)}
      {W₀ : ShiftedDotted k (a + b)} (f : X₀ ⟶ X) (g : Y₀ ⟶ Y) (h : W₀ ⟶ W)
      (M : DottedCobordism (stackObj (stackObj X₀ Y₀) W₀).smoothing
        (stackObj (stackObj X Y) W).smoothing),
      (stackMap (stackMap f g) h).hom = Cob3Dotl.homMk k M →
        ∃ C C', C.comp C' = Cobordism.id _ ∧ C'.comp C = Cobordism.id _ ∧
          Cob3Dotl.homMk k ((DottedCobordism.ofCobordism C).comp M) =
            Cob3Dotl.homMk k (M.comp (DottedCobordism.ofCobordism D)) := by
    intro X₀ Y₀ W₀ f g h M hM
    obtain ⟨C, C', h₁, h₂, hC⟩ := hiso X₀ Y₀ W₀
    refine ⟨C, C', h₁, h₂, ?_⟩
    rw [← Cob3Dotl.homMk_comp, ← Cob3Dotl.homMk_comp]
    refine ((congrArg₂ (· ≫ ·) hC hM).symm.trans
      (congrArg InducedWideCategory.Hom.hom (hnat X₀ X Y₀ Y W₀ W f g h))).trans ?_
    exact congrArg₂ (· ≫ ·) hM hD
  have hid : ∀ {m : ℕ} (V : ShiftedDotted k m),
      (𝟙 V : V ⟶ V).hom = Cob3Dotl.homMk k (DottedCobordism.id V.smoothing) := fun V =>
    (Cob3Dotl.homMk_id k _).symm
  suffices D = Cobordism.id _ by
    subst this
    exact WideSubcategory.hom_ext _ (hD.trans (Cob3Dotl.homMk_id k _))
  refine eq_id_of_comm_class k k₁ k₂ fun l => ?_
  rcases exists_stackDot_eq_dotAt (stackObj X Y) W (.inr (.inr l)) with ⟨p, hp⟩ | ⟨p, hp⟩
  · rcases exists_stackDot_eq_dotAt X Y p with ⟨q, hq⟩ | ⟨q, hq⟩
    · let f : ShiftedDotted.of k X.smoothing (X.shift - 2) ⟶ X :=
        ShiftedDotted.homMk k (Cob3Dotl.homMk k (dotAt X.smoothing q))
          (ShiftedDotted.homMk_mem_shiftedHom_of_deg _ ((deg_id_addDots _ _).trans
            (show (-2 : ℤ) = X.shift - 2 - X.shift by ring)))
      have e₁ := stackDot_heq (X₀ := ShiftedDotted.of k X.smoothing (X.shift - 2)) (X := X)
        (X' := X) (Y₀ := Y) (Y := Y) (Y' := Y) (C₀ := dotAt X.smoothing q)
        (C := dotAt X.smoothing q) rfl rfl HEq.rfl (HEq.refl (DottedCobordism.id Y.smoothing))
      have e₂ := stackDot_heq e₁.1 rfl (e₁.2.trans (heq_of_eq hq))
        (HEq.refl (DottedCobordism.id W.smoothing))
      exact exists_comm_of_heq e₂.1 (e₂.2.trans (heq_of_eq hp))
        (key f (𝟙 Y) (𝟙 W) _ (stackMap_hom_of_eq (stackMap_hom_of_eq rfl (hid Y)) (hid W)))
    · let g : ShiftedDotted.of k Y.smoothing (Y.shift - 2) ⟶ Y :=
        ShiftedDotted.homMk k (Cob3Dotl.homMk k (dotAt Y.smoothing q))
          (ShiftedDotted.homMk_mem_shiftedHom_of_deg _ ((deg_id_addDots _ _).trans
            (show (-2 : ℤ) = Y.shift - 2 - Y.shift by ring)))
      have e₁ := stackDot_heq (X₀ := X) (X := X)
        (X' := X) (Y₀ := ShiftedDotted.of k Y.smoothing (Y.shift - 2)) (Y := Y) (Y' := Y)
        (D₀ := dotAt Y.smoothing q) (D := dotAt Y.smoothing q) rfl rfl
        (HEq.refl (DottedCobordism.id X.smoothing)) HEq.rfl
      have e₂ := stackDot_heq e₁.1 rfl (e₁.2.trans (heq_of_eq hq))
        (HEq.refl (DottedCobordism.id W.smoothing))
      exact exists_comm_of_heq e₂.1 (e₂.2.trans (heq_of_eq hp))
        (key (𝟙 X) g (𝟙 W) _ (stackMap_hom_of_eq (stackMap_hom_of_eq (hid X) rfl) (hid W)))
  · let h : ShiftedDotted.of k W.smoothing (W.shift - 2) ⟶ W :=
      ShiftedDotted.homMk k (Cob3Dotl.homMk k (dotAt W.smoothing p))
        (ShiftedDotted.homMk_mem_shiftedHom_of_deg _ ((deg_id_addDots _ _).trans
          (show (-2 : ℤ) = W.shift - 2 - W.shift by ring)))
    have e := stackDot_heq (X₀ := stackObj X Y) (X := stackObj X Y) (X' := stackObj X Y)
      (Y₀ := ShiftedDotted.of k W.smoothing (W.shift - 2)) (Y := W) (Y' := W)
      (D₀ := dotAt W.smoothing p) (D := dotAt W.smoothing p) rfl rfl
      (HEq.refl (DottedCobordism.id (stackObj X Y).smoothing)) HEq.rfl
    exact exists_comm_of_heq e.1 (e.2.trans (heq_of_eq hp))
      (key (𝟙 X) (𝟙 Y) h _ (stackMap_hom_of_eq
        ((congrArg InducedWideCategory.Hom.hom (stackMap_id X Y)).trans (hid _)) rfl))

variable (δ : ∀ (P : TangleKom k (c + d)) (Q : TangleKom k (b + c)) (T : TangleKom k (a + b)),
    ((P.stack Q).stack T).1 ⟶ ((P.stack Q).stack T).1)
  (hnat : ∀ P P' Q Q' T T' (f : P.1 ⟶ P'.1) (g : Q.1 ⟶ Q'.1) (h : T.1 ⟶ T'.1),
    stackHom (stackHom f g) h ≫ δ P' Q' T' = δ P Q T ≫ stackHom (stackHom f g) h)

include hnat in
/-- A natural endomorphism of threefold stacks which is an isotopy on complexes of one summand is
the identity there. -/
theorem summand_entry_eq_id
    (hiso : ∀ r₁ r₂ r₃ X Y W, IsIsotopy ((δ (summandKom r₁ X) (summandKom r₂ Y)
      (summandKom r₃ W)).f (r₁ + r₂ + r₃) (mkUpper (summandBot r₁ X) (summandBot r₂ Y)
        (summandBot r₃ W)) (mkUpper (summandBot r₁ X) (summandBot r₂ Y) (summandBot r₃ W))))
    (r₁ r₂ r₃ : ℤ) (X : ShiftedDotted k (c + d)) (Y : ShiftedDotted k (b + c))
    (W : ShiftedDotted k (a + b)) :
    (δ (summandKom r₁ X) (summandKom r₂ Y) (summandKom r₃ W)).f (r₁ + r₂ + r₃)
      (mkUpper (summandBot r₁ X) (summandBot r₂ Y) (summandBot r₃ W))
      (mkUpper (summandBot r₁ X) (summandBot r₂ Y) (summandBot r₃ W)) = 𝟙 _ := by
  classical
  let s := fun (X : ShiftedDotted k (c + d)) (Y : ShiftedDotted k (b + c))
      (W : ShiftedDotted k (a + b)) =>
    (mkUpper (summandBot r₁ X) (summandBot r₂ Y) (summandBot r₃ W) :
      UpperIndex (summandKom r₁ X) (summandKom r₂ Y) (summandKom r₃ W) (r₁ + r₂ + r₃))
  let τ : ∀ (X : ShiftedDotted k (c + d)) (Y : ShiftedDotted k (b + c))
      (W : ShiftedDotted k (a + b)), stackObj (stackObj X Y) W ⟶ stackObj (stackObj X Y) W :=
    fun X Y W => (upperTripleIso (s X Y W)).inv ≫
      (δ (summandKom r₁ X) (summandKom r₂ Y) (summandKom r₃ W)).f (r₁ + r₂ + r₃) (s X Y W)
        (s X Y W) ≫ (upperTripleIso (s X Y W)).hom
  have hu : ∀ X Y W, IsIsotopy (upperTripleIso (s X Y W)).hom := fun X Y W =>
    (isIsotopy_stackSummandIso _).comp
      (isIsotopy_stackMap (isIsotopy_stackSummandIso _) (isIsotopy_id _))
  have key := tau_eq_id τ
    (fun X Y W => (IsIsotopy.inv (e := upperTripleIso (s X Y W)) (hu X Y W)).comp
      ((hiso r₁ r₂ r₃ X Y W).comp (hu X Y W)))
    (fun X X' Y Y' W W' f g h => by
      let F := stackHom (X := (summandKom r₁ X).stack (summandKom r₂ Y))
        (X' := (summandKom r₁ X').stack (summandKom r₂ Y'))
        (stackHom (X := summandKom r₁ X) (X' := summandKom r₁ X') (Y := summandKom r₂ Y)
          (Y' := summandKom r₂ Y') (oneSummandHom r₁ f) (oneSummandHom r₂ g))
        (Y := summandKom r₃ W) (Y' := summandKom r₃ W') (oneSummandHom r₃ h)
      have hF := congrFun (congrFun (HomologicalComplex.congr_hom
        (hnat _ _ _ _ _ _ (oneSummandHom r₁ f) (oneSummandHom r₂ g) (oneSummandHom r₃ h))
        (r₁ + r₂ + r₃)) (s X Y W)) (s X' Y' W')
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at hF
      replace hF := (Fintype.sum_eq_single (s X' Y' W')
        fun v hne => absurd (eq_mkUpper_summandBot v) hne).symm.trans (hF.trans
          (Fintype.sum_eq_single (s X Y W)
            fun v hne => absurd (eq_mkUpper_summandBot v) hne))
      have he : F.f (r₁ + r₂ + r₃) (s X Y W) (s X' Y' W') ≫ (upperTripleIso (s X' Y' W')).hom =
          (upperTripleIso (s X Y W)).hom ≫ stackMap (stackMap f g) h := by
        refine (stackHom_upperTriple _ _ _ _ _).trans ?_
        refine congrArg ((upperTripleIso (s X Y W)).hom ≫ ·) ?_
        exact congrArg₂ stackMap (congrArg₂ stackMap
          (congrFun (congrFun (slotHom_self _ r₁) _) _)
          (congrFun (congrFun (slotHom_self _ r₂) _) _))
          (congrFun (congrFun (slotHom_self _ r₃) _) _)
      exact comm_of_isoConj _ _ he hF) X Y W
  exact eq_id_of_isoConj _ key

include hnat in
/-- A natural endomorphism of threefold stacks which is an isotopy on complexes of one summand is
the identity. -/
theorem eq_id_of_summand_isotopy
    (hiso : ∀ r₁ r₂ r₃ X Y W, IsIsotopy ((δ (summandKom r₁ X) (summandKom r₂ Y)
      (summandKom r₃ W)).f (r₁ + r₂ + r₃) (mkUpper (summandBot r₁ X) (summandBot r₂ Y)
        (summandBot r₃ W)) (mkUpper (summandBot r₁ X) (summandBot r₂ Y) (summandBot r₃ W))))
    (P : TangleKom k (c + d)) (Q : TangleKom k (b + c)) (T : TangleKom k (a + b)) :
    δ P Q T = 𝟙 _ := by
  classical
  refine HomologicalComplex.hom_ext _ _ fun r => funext fun z => funext fun w => ?_
  obtain ⟨⟨x, y, t⟩, hz⟩ : ∃ t, upperTriple z = t := ⟨_, rfl⟩
  obtain rfl : (x.1 : ℤ) + y.1 + t.1 = r := by
    have h := upperTriple_sum z
    rw [hz] at h
    exact h
  obtain rfl : z = mkUpper x y t := upperTriple_injective hz
  let X := (P.1.X x.1).X x.2
  let Y := (Q.1.X y.1).X y.2
  let W := (T.1.X t.1).X t.2
  let z₀ : UpperIndex (coneKom (x.1 : ℤ) X) (coneKom (y.1 : ℤ) Y) (coneKom (t.1 : ℤ) W)
      ((x.1 : ℤ) + y.1 + t.1) :=
    mkUpper (coneBot (x.1 : ℤ) X) (coneBot (y.1 : ℤ) Y) (coneBot (t.1 : ℤ) W)
  let z₁ : UpperIndex (summandKom (x.1 : ℤ) X) (summandKom (y.1 : ℤ) Y) (summandKom (t.1 : ℤ) W)
      ((x.1 : ℤ) + y.1 + t.1) :=
    mkUpper (summandBot (x.1 : ℤ) X) (summandBot (y.1 : ℤ) Y) (summandBot (t.1 : ℤ) W)
  have he : (stackHom (stackHom (coneProj (x.1 : ℤ) X) (coneProj (y.1 : ℤ) Y))
      (coneProj (t.1 : ℤ) W)).f _ z₀ z₁ =
        (upperTripleIso z₀ ≪≫ (upperTripleIso z₁).symm).hom := by
    refine (Iso.eq_comp_inv _).2 ?_
    refine ((stackHom_upperTriple _ _ _ _ _).trans (congrArg _ ?_)).trans (Category.comp_id _)
    exact ((congrArg₂ stackMap ((congrArg₂ stackMap (slotEntry_coneProj _ _)
      (slotEntry_coneProj _ _)).trans (stackMap_id _ _)) (slotEntry_coneProj _ _)).trans
        (stackMap_id _ _))
  have hcone : (δ (coneKom (x.1 : ℤ) X) (coneKom (y.1 : ℤ) Y) (coneKom (t.1 : ℤ) W)).f
      ((x.1 : ℤ) + y.1 + t.1) z₀ z₀ = 𝟙 _ := by
    have h := congrFun (congrFun (HomologicalComplex.congr_hom (hnat _ _ _ _ _ _
      (coneProj (x.1 : ℤ) X) (coneProj (y.1 : ℤ) Y) (coneProj (t.1 : ℤ) W))
      ((x.1 : ℤ) + y.1 + t.1)) z₀) z₁
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at h
    replace h := (Fintype.sum_eq_single z₁
      fun v hne => absurd (eq_mkUpper_summandBot v) hne).symm.trans (h.trans
        (Fintype.sum_eq_single z₀ fun v hne => absurd (eq_mkUpper_coneBot v) hne))
    rw [summand_entry_eq_id δ hnat hiso, Category.comp_id, he] at h
    exact (cancel_mono (upperTripleIso z₀ ≪≫ (upperTripleIso z₁).symm).hom).1
      (h.symm.trans (Category.id_comp _).symm)
  have hrow : ∀ v : UpperIndex P Q T ((x.1 : ℤ) + y.1 + t.1),
      (stackHom (stackHom (coneIncl P x) (coneIncl Q y)) (coneIncl T t)).f _ z₀ v =
        (upperTripleIso z₀).hom ≫ stackMap (stackMap (summandId P.1 x (upperTriple v).1)
          (summandId Q.1 y (upperTriple v).2.1)) (summandId T.1 t (upperTriple v).2.2) ≫
            (upperTripleIso v).inv := fun v => by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact (stackHom_upperTriple _ _ _ _ _).trans (congrArg _ (congrArg₂ stackMap
      (congrArg₂ stackMap (slotEntry_coneIncl P x _) (slotEntry_coneIncl Q y _))
      (slotEntry_coneIncl T t _)))
  have hself : ∀ {m : ℕ} {K : TangleKom k m} (u : ComplexSummand K.1),
      summandId K.1 u u = 𝟙 _ := fun u => by
    rw [summandId, dif_pos rfl, eqToHom_refl]
  have hzero : ∀ v : UpperIndex P Q T ((x.1 : ℤ) + y.1 + t.1), v ≠ mkUpper x y t →
      (stackHom (stackHom (coneIncl P x) (coneIncl Q y)) (coneIncl T t)).f _ z₀ v = 0 := by
    intro v hv
    rw [hrow v]
    suffices stackMap (stackMap (summandId P.1 x (upperTriple v).1)
        (summandId Q.1 y (upperTriple v).2.1)) (summandId T.1 t (upperTriple v).2.2) = 0 by
      exact (congrArg (_ ≫ · ≫ _) this).trans ((congrArg (_ ≫ ·) zero_comp).trans comp_zero)
    by_cases h₁ : x = (upperTriple v).1
    · by_cases h₂ : y = (upperTriple v).2.1
      · have h₃ : summandId T.1 t (upperTriple v).2.2 = 0 :=
          dif_neg fun h₃ => hv (upperTriple_injective (Prod.ext h₁.symm (Prod.ext h₂.symm h₃.symm)))
        rw [h₃, stackMap_zero_right]
      · rw [show summandId Q.1 y (upperTriple v).2.1 = 0 from dif_neg h₂, stackMap_zero_right,
          stackMap_zero_left]
    · rw [show summandId P.1 x (upperTriple v).1 = 0 from dif_neg h₁, stackMap_zero_left,
        stackMap_zero_left]
  have hdiag : (stackHom (stackHom (coneIncl P x) (coneIncl Q y)) (coneIncl T t)).f _ z₀
      (mkUpper x y t) = (upperTripleIso z₀ ≪≫ (upperTripleIso (mkUpper x y t)).symm).hom := by
    refine (hrow _).trans (congrArg ((upperTripleIso z₀).hom ≫ ·) ?_)
    refine (congrArg (· ≫ (upperTripleIso (mkUpper x y t)).inv) ?_).trans (Category.id_comp _)
    exact ((congrArg₂ stackMap ((congrArg₂ stackMap (hself x) (hself y)).trans
      (stackMap_id _ _)) (hself t)).trans (stackMap_id _ _))
  have h := congrFun (congrFun (HomologicalComplex.congr_hom (hnat _ _ _ _ _ _
    (coneIncl P x) (coneIncl Q y) (coneIncl T t)) ((x.1 : ℤ) + y.1 + t.1)) z₀) w
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at h
  replace h := (Fintype.sum_eq_single (mkUpper x y t)
    fun v hne => (congrArg (· ≫ _) (hzero v hne)).trans zero_comp).symm.trans (h.trans
      (Fintype.sum_eq_single z₀ fun v hne => absurd (eq_mkUpper_coneBot v) hne))
  rw [hcone, Category.id_comp, hdiag] at h
  rw [← cancel_epi (upperTripleIso z₀ ≪≫ (upperTripleIso (mkUpper x y t)).symm).hom, h]
  change _ = _ ≫ (𝟙 (((P.stack Q).stack T).1.X _) : _ ⟶ _) (mkUpper x y t) w
  by_cases hw : mkUpper x y t = w
  · subst hw
    rw [hdiag, Mat_.id_apply_self, Category.comp_id]
  · rw [hzero w (Ne.symm hw), Mat_.id_apply_of_ne _ _ _ hw, comp_zero]

end Automorphism

/-- **A natural rebracketing by isotopies is the inverse associator.** -/
theorem eq_stackComplexAssocIso_symm {α : StackRebracketing k} (hn : α.IsNatural)
    (hp : α.IsPlanar) (P : TangleKom k (c + d)) (Q : TangleKom k (b + c))
    (T : TangleKom k (a + b)) :
    α a b c d P Q T = (stackComplexAssocIso (Or.inl rfl) P.2 Q.2 T.2).symm := by
  let δ := fun (P : TangleKom k (c + d)) (Q : TangleKom k (b + c)) (T : TangleKom k (a + b)) =>
    ((α a b c d P Q T).hom ≫ (stackComplexAssocIso (Or.inl rfl) P.2 Q.2 T.2).hom :
      ((P.stack Q).stack T).1 ⟶ ((P.stack Q).stack T).1)
  suffices δ P Q T = 𝟙 _ by
    refine Iso.ext ((cancel_mono (stackComplexAssocIso (Or.inl rfl) P.2 Q.2 T.2).hom).1 ?_)
    exact this.trans (stackComplexAssocIso (Or.inl rfl) P.2 Q.2 T.2).inv_hom_id.symm
  rcases subsingleton_or_nontrivial k with hk | hk
  · have h0 : ∀ f : ((P.stack Q).stack T).1 ⟶ ((P.stack Q).stack T).1, f = 0 := fun f => by
      rw [← one_smul k f, Subsingleton.elim (1 : k) 0, zero_smul]
    exact (h0 _).trans (h0 _).symm
  refine eq_id_of_summand_isotopy δ (fun P P' Q Q' T T' f g h => ?_)
    (fun r₁ r₂ r₃ X Y W => ?_) P Q T
  · exact (Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ (stackComplexAssocIso (Or.inl rfl) P'.2 Q'.2 T'.2).hom)
        (hn a b c d P P' Q Q' T T' f g h)).trans ((Category.assoc _ _ _).trans
          ((congrArg _ (stackComplexAssocIso_naturality f g h).symm).trans
            (Category.assoc _ _ _).symm)))
  · let u := mkUpper (a := a) (d := d) (summandBot r₁ X) (summandBot r₂ Y) (summandBot r₃ W)
    let v : (((summandKom r₁ X).stack ((summandKom r₂ Y).stack (summandKom r₃ W))).1.X
        (r₁ + r₂ + r₃)).ι := mkLower r₁ r₂ r₃ X Y W
    have hu : ∀ u', u' = u := eq_mkUpper_summandBot
    have hv : ∀ v', v' = v := fun v' => (subsingleton_lower _).elim v' v
    let φ := entryIso ((HomologicalComplex.eval _ _ (r₁ + r₂ + r₃)).mapIso
      (α a b c d (summandKom r₁ X) (summandKom r₂ Y) (summandKom r₃ W))) u v hu hv
    let ψ := entryIso ((HomologicalComplex.eval _ _ (r₁ + r₂ + r₃)).mapIso
      (stackComplexAssocIso (Or.inl rfl) (summandKom r₁ X).2 (summandKom r₂ Y).2
        (summandKom r₃ W).2).symm) u v hu hv
    have hφ : IsIsotopy φ.hom := isIsotopy_of_or φ (hp a b c d _ _ _ _ u v)
    have hψ : IsIsotopy ψ.hom := isIsotopy_of_or ψ
      (stackComplexAssocIso_inv_isotopic (Or.inl rfl) _ _ _ _ u v)
    have hδ : (δ (summandKom r₁ X) (summandKom r₂ Y) (summandKom r₃ W)).f (r₁ + r₂ + r₃) u u =
        φ.hom ≫ ψ.inv := by
      exact Finset.sum_eq_single v (fun v' _ hne => absurd (hv v') hne)
        fun h => absurd (Finset.mem_univ _) h
    exact hδ ▸ hφ.comp hψ.inv

end FoamCat

end
