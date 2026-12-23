/-
The isomorphism classes of the functors of slices.
-/
import Canon.Lemmas.FloerLinks.Webster.DiagramFunctor
import Canon.Lemmas.FloerLinks.Webster.Isotopy.SliceValue

/-!
# The functors of slices as values of slices

The rows of labels are the objects of a category whose morphisms are the isomorphism classes of
functors between the categories `𝒱^λ`.  Once every diagram has a functor and positive crossings
are equivalences, the functors of crossings, cups and caps give values of the slices there, whose
composite along a diagram is the class of the functor of the diagram.  So the local moves of these
values give the invariance of the functor under isotopy.

## Main definitions

* `FloerLinks.Webster.LabelRow`: rows of labels, with classes of functors as morphisms.
* `FloerLinks.Webster.functorSlices`: the classes of the functors of slices.

## Main results

* `FloerLinks.Webster.isDiagramFunctor_append`: composites of functors are functors of stacks.
* `FloerLinks.Webster.diagramValue_functorSlices`: the value of a diagram is the class of its
  functor.
* `FloerLinks.Webster.hasIsotopyInvariance_of_localMoves`: invariance from the local moves.
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR QuantumGroup

section Rows

variable {X : Type u}

/-- The row whose ends from right to left are the given list. -/
def rowOf (K : List X) {n : ℕ} (h : K.length = n) : Fin n → X := fun a =>
  K[(a.rev : ℕ)]'(h ▸ a.rev.isLt)

/-- The list of the row of a list. -/
theorem rowList_rowOf {P : Type u} (K : List (P × Bool)) {n : ℕ} (h : K.length = n) :
    rowList id (rowOf K h) = K :=
  List.ext_getElem (by simp [rowList, h]) fun c h₁ h₂ => by simp [rowList, rowOf, signed]

/-- A row is determined by its list of ends. -/
theorem eq_of_rowList_eq {P : Type u} {n : ℕ} {r r' : Fin n → P × Bool}
    (h : rowList id r = rowList id r') : r = r' := by
  have e : (fun a : Fin n => signed id (r a.rev)) = fun a => signed id (r' a.rev) :=
    List.ofFn_injective h
  exact funext fun a => by simpa [signed] using congrFun e a.rev

end Rows

variable {I : Type u}

/-- A row of labels, as an object of the category of classes of functors. -/
structure LabelRow (C : CartanDatum I) {k : Type v} [Field k]
    (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) where
  /-- The number of labels. -/
  {length : ℕ}
  /-- The labels, from left to right. -/
  labels : Fin length → I → ℕ

variable [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (w : List I) (D : ℕ)
  [NeZero D]

/-- Isomorphism classes of functors, composed. -/
instance LabelRow.category : Category (LabelRow C Q D) where
  Hom a b := Quotient (isIsomorphicSetoid (Cat C Q D a.labels ⥤ Cat C Q D b.labels))
  id a := Quotient.mk _ (𝟭 _)
  comp := Quotient.map₂ (· ⋙ ·) fun _ Φ' ⟨e⟩ Ψ _ ⟨e'⟩ =>
    ⟨Functor.isoWhiskerRight e Ψ ≪≫ Functor.isoWhiskerLeft Φ' e'⟩
  id_comp := by rintro _ _ ⟨Φ⟩; exact Quotient.sound ⟨Φ.leftUnitor⟩
  comp_id := by rintro _ _ ⟨Φ⟩; exact Quotient.sound ⟨Φ.rightUnitor⟩
  assoc := by rintro _ _ _ _ ⟨Φ⟩ ⟨Ψ⟩ ⟨Θ⟩; exact Quotient.sound ⟨Functor.associator Φ Ψ Θ⟩

variable {C Q D}

/-- The class of a functor. -/
def classOf {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ}
    (Φ : Cat C Q D ls ⥤ Cat C Q D ls') : (⟨ls⟩ : LabelRow C Q D) ⟶ ⟨ls'⟩ :=
  Quotient.mk _ Φ

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- The class of a composite is the composite of the classes. -/
theorem classOf_comp {l l' l'' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ}
    {ls'' : Fin l'' → I → ℕ} (Φ : Cat C Q D ls ⥤ Cat C Q D ls')
    (Ψ : Cat C Q D ls' ⥤ Cat C Q D ls'') : classOf Φ ≫ classOf Ψ = classOf (Φ ⋙ Ψ) :=
  rfl

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- Functors have one class exactly when they are isomorphic. -/
theorem classOf_eq_iff {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ}
    {Φ Ψ : Cat C Q D ls ⥤ Cat C Q D ls'} : classOf Φ = classOf Ψ ↔ Nonempty (Φ ≅ Ψ) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

variable {w}

/-- A functor isomorphic to that of a diagram is one of the diagram. -/
theorem isDiagramFunctor_of_iso {n m : ℕ} {r : Fin n → (I → ℕ) × Bool}
    {s : Fin m → (I → ℕ) × Bool} {T : Diagram r s}
    {Φ Φ' : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)}
    (h : IsDiagramFunctor C D Q w T Φ) (i : Φ' ≅ Φ) : IsDiagramFunctor C D Q w T Φ' := by
  cases h with
  | nil r Φ e => exact .nil r _ (i ≪≫ e)
  | positive j T Φ₁ Φ₂ Φ h₁ h₂ e => exact .positive j T Φ₁ Φ₂ _ h₁ h₂ (i ≪≫ e)
  | negative j T Φ₁ Φ₂ Φ h₁ h₂ e => exact .negative j T Φ₁ Φ₂ _ h₁ h₂ (i ≪≫ e)
  | cup j hj T Φ₁ Φ₂ Φ h₁ h₂ e => exact .cup j hj T Φ₁ Φ₂ _ h₁ h₂ (i ≪≫ e)
  | cap j hj T Φ₁ Φ₂ Φ h₁ h₂ e => exact .cap j hj T Φ₁ Φ₂ _ h₁ h₂ (i ≪≫ e)

/-- The composite of the functors of two diagrams is a functor of their stack. -/
theorem isDiagramFunctor_append {n m p : ℕ} {r : Fin n → (I → ℕ) × Bool}
    {s : Fin m → (I → ℕ) × Bool} {t : Fin p → (I → ℕ) × Bool} {T : Diagram r s}
    {T' : Diagram s t} {Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)}
    {Φ' : Cat C Q D (labels C w s) ⥤ Cat C Q D (labels C w t)}
    (h : IsDiagramFunctor C D Q w T Φ) (h' : IsDiagramFunctor C D Q w T' Φ') :
    IsDiagramFunctor C D Q w (T.append T') (Φ ⋙ Φ') := by
  induction h with
  | nil r Φ e =>
    exact isDiagramFunctor_of_iso h' (Functor.isoWhiskerRight e Φ' ≪≫ Φ'.leftUnitor)
  | positive j T Φ₁ Φ₂ Φ h₁ _ e ih =>
    exact .positive j _ Φ₁ _ _ h₁ (ih h')
      (Functor.isoWhiskerRight e Φ' ≪≫ Functor.associator _ _ _)
  | negative j T Φ₁ Φ₂ Φ h₁ _ e ih =>
    exact .negative j _ Φ₁ _ _ h₁ (ih h')
      (Functor.isoWhiskerRight e Φ' ≪≫ Functor.associator _ _ _)
  | cup j hj T Φ₁ Φ₂ Φ h₁ _ e ih =>
    exact .cup j hj _ Φ₁ _ _ h₁ (ih h')
      (Functor.isoWhiskerRight e Φ' ≪≫ Functor.associator _ _ _)
  | cap j hj T Φ₁ Φ₂ Φ h₁ _ e ih =>
    exact .cap j hj _ Φ₁ _ _ h₁ (ih h')
      (Functor.isoWhiskerRight e Φ' ≪≫ Functor.associator _ _ _)

variable (C Q w D)

/-- Stacking gives composition. -/
theorem hasStacking : HasStacking C k Q w D :=
  fun _ _ _ _ hΦ hΦ' => isDiagramFunctor_append hΦ hΦ'

/-- The labels of a list of ends. -/
abbrev labelObj (K : List ((I → ℕ) × Bool)) : LabelRow C Q D :=
  ⟨labels C w (rowOf K rfl)⟩

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] [NeZero D] in
/-- The labels of the list of a row are those of the row. -/
theorem labelObj_rowList {n : ℕ} (r : Fin n → (I → ℕ) × Bool) :
    labelObj C Q w D (rowList id r) = ⟨labels C w r⟩ := by
  have key : ∀ (K : List ((I → ℕ) × Bool)) (m : ℕ) (r : Fin m → (I → ℕ) × Bool),
      rowList id r = K → labelObj C Q w D K = ⟨labels C w r⟩ := by
    intro K m r hK
    obtain rfl : K.length = m := by rw [← hK]; simp [rowList]
    rw [eq_of_rowList_eq (hK.trans (rowList_rowOf K rfl).symm)]
  exact key _ n r rfl

variable {C Q w D} (hfun : HasDiagramFunctors C k Q w D)

/-- The class of the functors of a diagram, between the labels of the lists of its two rows. -/
def diagramClass {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
    (T : Diagram r s) : labelObj C Q w D (rowList id r) ⟶ labelObj C Q w D (rowList id s) :=
  eqToHom (labelObj_rowList C Q w D r) ≫ classOf (hfun T).1.choose ≫
    eqToHom (labelObj_rowList C Q w D s).symm

/-- Any functor of a diagram has the class of the diagram. -/
theorem diagramClass_eq {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
    {T : Diagram r s} {Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)}
    (hΦ : IsDiagramFunctor C D Q w T Φ) :
    diagramClass hfun T = eqToHom (labelObj_rowList C Q w D r) ≫ classOf Φ ≫
      eqToHom (labelObj_rowList C Q w D s).symm := by
  rw [diagramClass, classOf_eq_iff.2 (nonempty_iso_of_isDiagramFunctor (hfun T).1.choose_spec hΦ)]

/-- The class of no slice. -/
theorem diagramClass_nil {n : ℕ} (r : Fin n → (I → ℕ) × Bool) :
    diagramClass hfun (.nil r) = 𝟙 _ := by
  rw [diagramClass_eq hfun (.nil r (𝟭 _) (Iso.refl _))]
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)

/-- The class of a stack is the composite of the classes. -/
theorem diagramClass_append {n m p : ℕ} {r : Fin n → (I → ℕ) × Bool}
    {s : Fin m → (I → ℕ) × Bool} {t : Fin p → (I → ℕ) × Bool} (T : Diagram r s)
    (T' : Diagram s t) :
    diagramClass hfun (T.append T') = diagramClass hfun T ≫ diagramClass hfun T' := by
  rw [diagramClass_eq hfun
    (isDiagramFunctor_append (hfun T).1.choose_spec (hfun T').1.choose_spec), ← classOf_comp]
  simp [diagramClass]

/-- Equal positions of positive crossings have equal classes. -/
theorem diagramClass_positive_congr {n n' : ℕ} {r : Fin n → (I → ℕ) × Bool}
    {r' : Fin n' → (I → ℕ) × Bool} {i : Fin (n - 1)} {i' : Fin (n' - 1)}
    (hr : rowList id r' = rowList id r) (hi : (i' : ℕ) = i) (e e') :
    eqToHom e ≫ diagramClass hfun (.positive r' i' (.nil _)) ≫ eqToHom e' =
      diagramClass hfun (.positive r i (.nil _)) := by
  obtain rfl : n' = n := by simpa [rowList] using congrArg List.length hr
  obtain rfl := eq_of_rowList_eq hr
  obtain rfl : i' = i := Fin.ext hi
  simp

/-- Equal positions of negative crossings have equal classes. -/
theorem diagramClass_negative_congr {n n' : ℕ} {r : Fin n → (I → ℕ) × Bool}
    {r' : Fin n' → (I → ℕ) × Bool} {i : Fin (n - 1)} {i' : Fin (n' - 1)}
    (hr : rowList id r' = rowList id r) (hi : (i' : ℕ) = i) (e e') :
    eqToHom e ≫ diagramClass hfun (.negative r' i' (.nil _)) ≫ eqToHom e' =
      diagramClass hfun (.negative r i (.nil _)) := by
  obtain rfl : n' = n := by simpa [rowList] using congrArg List.length hr
  obtain rfl := eq_of_rowList_eq hr
  obtain rfl : i' = i := Fin.ext hi
  rw [eqToHom_refl, eqToHom_refl]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- Equal positions of cups have equal classes. -/
theorem diagramClass_cup_congr {n n' : ℕ} {r : Fin (n + 2) → (I → ℕ) × Bool}
    {r' : Fin (n' + 2) → (I → ℕ) × Bool} {j : Fin (n + 1)} {j' : Fin (n' + 1)}
    (hj) (hj') (hr : rowList id r' = rowList id r) (hi : (j' : ℕ) = j) (e e') :
    eqToHom e ≫ diagramClass hfun (.cup r' j' hj' (.nil _)) ≫ eqToHom e' =
      diagramClass hfun (.cup r j hj (.nil _)) := by
  obtain rfl : n' = n := by simpa [rowList] using congrArg List.length hr
  obtain rfl := eq_of_rowList_eq hr
  obtain rfl : j' = j := Fin.ext hi
  simp

/-- Equal positions of caps have equal classes. -/
theorem diagramClass_cap_congr {n n' : ℕ} {r : Fin (n + 2) → (I → ℕ) × Bool}
    {r' : Fin (n' + 2) → (I → ℕ) × Bool} {j : Fin (n + 1)} {j' : Fin (n' + 1)}
    (hj) (hj') (hr : rowList id r' = rowList id r) (hi : (j' : ℕ) = j) (e e') :
    eqToHom e ≫ diagramClass hfun (.cap r' j' hj' (.nil _)) ≫ eqToHom e' =
      diagramClass hfun (.cap r j hj (.nil _)) := by
  obtain rfl : n' = n := by simpa [rowList] using congrArg List.length hr
  obtain rfl := eq_of_rowList_eq hr
  obtain rfl : j' = j := Fin.ext hi
  simp

omit [Fintype I] [DecidableEq I] in
/-- Inverse morphisms stay inverse between renamed objects. -/
theorem conj_comp_conj {W : Type*} [Category W] {A B A' B' : W} (e : A = A') (e' : B = B')
    {f : A' ⟶ B'} {g : B' ⟶ A'} (h : f ≫ g = 𝟙 A') :
    (eqToHom e ≫ f ≫ eqToHom e'.symm) ≫ eqToHom e' ≫ g ≫ eqToHom e.symm = 𝟙 A := by
  subst e e'
  simpa using h

omit [Fintype I] [DecidableEq I] in
/-- Two renamings of the ends of a morphism are one. -/
theorem conj_conj {W : Type*} [Category W] {A B A₁ B₁ A₂ B₂ : W} (a : A₂ = A₁) (a' : A₁ = A)
    (b : B = B₁) (b' : B₁ = B₂) (f : A ⟶ B) :
    eqToHom a ≫ (eqToHom a' ≫ f ≫ eqToHom b) ≫ eqToHom b' =
      eqToHom (a.trans a') ≫ f ≫ eqToHom (b.trans b') := by
  subst a a' b b'
  simp

variable (hequiv : HasCrossingEquivalences C k Q w D)

include hequiv in
/-- The two crossings of the same strands have inverse classes. -/
theorem diagramClass_crossing_inverse {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1)) :
    diagramClass hfun (.positive r i (.nil _)) ≫ diagramClass hfun (.negative r i (.nil _)) = 𝟙 _ ∧
      diagramClass hfun (.negative r i (.nil _)) ≫ diagramClass hfun (.positive r i (.nil _)) =
        𝟙 _ := by
  obtain ⟨Ψ, _, hΨ, -, -⟩ := splitsFirst (hfun (.negative r i (.nil r))).1.choose_spec
  have hneg : IsNegativeCrossing C D Q (labels C w r) i Ψ := hΨ
  obtain ⟨Φ, hΦ, ⟨adj⟩⟩ := hneg
  have : Φ.IsEquivalence := hequiv r i Φ hΦ
  have : Ψ.IsEquivalence := adj.isEquivalence_right_of_isEquivalence_left
  have hp : IsDiagramFunctor C D Q w (.positive r i (.nil _)) Φ :=
    .positive i _ Φ (𝟭 _) _ hΦ (.nil _ _ (Iso.refl _)) Φ.rightUnitor.symm
  have hn : IsDiagramFunctor C D Q w (.negative r i (.nil _)) Ψ :=
    .negative i _ Ψ (𝟭 _) _ hΨ (.nil _ _ (Iso.refl _)) Ψ.rightUnitor.symm
  have h₁ : classOf Φ ≫ classOf Ψ = 𝟙 _ := classOf_eq_iff.2 ⟨(asIso adj.unit).symm⟩
  have h₂ : classOf Ψ ≫ classOf Φ = 𝟙 _ := classOf_eq_iff.2 ⟨asIso adj.counit⟩
  rw [diagramClass_eq hfun hp, diagramClass_eq hfun hn]
  exact ⟨conj_comp_conj _ _ h₁, conj_comp_conj _ _ h₂⟩

omit [Fintype I] [DecidableEq I] in
/-- The ends at a marked place of a list. -/
theorem take_drop_mark {L R M : List ((I → ℕ) × Bool)} {p : ℕ} (hp : L.length = p)
    (hM : M.length = 2) :
    (L ++ (M ++ R)).take p = L ∧ (L ++ (M ++ R)).drop (p + 2) = R := by
  subst hp
  constructor
  · simp
  · rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
      show L.length + 2 - L.length = M.length by omega, List.drop_left]

omit [Fintype I] [DecidableEq I] in
/-- The two ends at a marked place of a row. -/
theorem ends_rowOf {L R : List ((I → ℕ) × Bool)} {x y : (I → ℕ) × Bool} {n : ℕ}
    (hn : (L ++ ([x, y] ++ R)).length = n) (a b : Fin n) (ha : (a : ℕ) + L.length + 1 = n)
    (hb : (b : ℕ) + L.length + 2 = n) :
    rowOf (L ++ ([x, y] ++ R)) hn a = x ∧ rowOf (L ++ ([x, y] ++ R)) hn b = y := by
  obtain ⟨ht, hd⟩ := take_drop_mark (L := L) (R := R) (M := [x, y]) rfl rfl
  have e := rowList_eq_append id (rowOf (L ++ ([x, y] ++ R)) hn) L.length a b ha hb
  rw [rowList_rowOf, ht, hd] at e
  simpa [signed, eq_comm] using e

omit [Fintype I] [DecidableEq I] in
/-- The number of ends of the row around a slice. -/
theorem length_mark (L R : List ((I → ℕ) × Bool)) (x y : (I → ℕ) × Bool) :
    (L ++ ([x, y] ++ R)).length = L.length + R.length + 2 := by
  simp
  omega

/-- The row around a slice of two ends. -/
abbrev markRow (L R : List ((I → ℕ) × Bool)) (x y : (I → ℕ) × Bool) :
    Fin (L.length + R.length + 2) → (I → ℕ) × Bool :=
  rowOf (L ++ ([x, y] ++ R)) (length_mark L R x y)

/-- The place of a crossing with the strands `L` on its right and `R` on its left. -/
abbrev crossingPlace (L R : List ((I → ℕ) × Bool)) : Fin (L.length + R.length + 2 - 1) :=
  ⟨R.length, by omega⟩

/-- The place of a cup or cap with the strands `L` on its right and `R` on its left. -/
abbrev capPlace (L R : List ((I → ℕ) × Bool)) : Fin (L.length + R.length + 1) :=
  ⟨R.length, by omega⟩

omit [Fintype I] [DecidableEq I] in
/-- The row above a marked crossing. -/
theorem rowList_markRow_crossing (L R : List ((I → ℕ) × Bool)) (a b : (I → ℕ) × Bool) :
    rowList id (markRow L R a b ∘ ⇑(crossingPerm (crossingPlace L R))⁻¹) = L ++ ([b, a] ++ R) := by
  obtain ⟨ht, hd⟩ := take_drop_mark (L := L) (R := R) (M := [a, b])
    (p := L.length + R.length + 2 - 2 - R.length) (by omega) rfl
  have he := ends_rowOf (length_mark L R a b) (KLRAlgebra.hi (crossingPlace L R))
    (KLRAlgebra.lo (crossingPlace L R))
    (by show R.length + 1 + L.length + 1 = _; omega) (by show R.length + L.length + 2 = _; omega)
  rw [rowList_crossingPerm, rowList_rowOf, ht, hd,
    show markRow L R a b (KLRAlgebra.hi (crossingPlace L R)) = a from he.1,
    show markRow L R a b (KLRAlgebra.lo (crossingPlace L R)) = b from he.2]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The ends of a marked cup or cap. -/
theorem markRow_succ (L R : List ((I → ℕ) × Bool)) (c : I → ℕ) (b : Bool) :
    markRow L R (c, !b) (c, b) (capPlace L R).succ =
      ((markRow L R (c, !b) (c, b) (capPlace L R).castSucc).1,
        !(markRow L R (c, !b) (c, b) (capPlace L R).castSucc).2) := by
  have he := ends_rowOf (length_mark L R (c, !b) (c, b)) (capPlace L R).succ
    (capPlace L R).castSucc
    (by show R.length + 1 + L.length + 1 = _; omega) (by show R.length + L.length + 2 = _; omega)
  rw [show markRow L R (c, !b) (c, b) (capPlace L R).succ = (c, !b) from he.1,
    show markRow L R (c, !b) (c, b) (capPlace L R).castSucc = (c, b) from he.2]

omit [Fintype I] [DecidableEq I] in
/-- The row without a marked cup or cap. -/
theorem rowList_markRow_gapSkip (L R : List ((I → ℕ) × Bool)) (x y : (I → ℕ) × Bool) :
    rowList id (markRow L R x y ∘ gapSkip (capPlace L R)) = L ++ ([] ++ R) := by
  obtain ⟨ht, hd⟩ := take_drop_mark (L := L) (R := R) (M := [x, y])
    (p := L.length + R.length - R.length) (by omega) rfl
  rw [rowList_gapSkip, rowList_rowOf, ht, hd]
  rfl

/-- The classes of the functors of crossings, cups and caps, in every position. -/
def functorSlices : SliceValues (I → ℕ) (LabelRow C Q D) where
  obj := labelObj C Q w D
  crossing L R a b :=
    { hom := eqToHom (congrArg _ (rowList_rowOf _ (length_mark L R a b)).symm) ≫
        diagramClass hfun (.positive (markRow L R a b) (crossingPlace L R) (.nil _)) ≫
          eqToHom (congrArg _ (rowList_markRow_crossing L R a b))
      inv := eqToHom (congrArg _ (rowList_markRow_crossing L R a b).symm) ≫
        diagramClass hfun (.negative (markRow L R a b) (crossingPlace L R) (.nil _)) ≫
          eqToHom (congrArg _ (rowList_rowOf _ (length_mark L R a b)))
      hom_inv_id := conj_comp_conj _ (congrArg _ (rowList_markRow_crossing L R a b).symm)
        (diagramClass_crossing_inverse hfun hequiv (markRow L R a b) (crossingPlace L R)).1
      inv_hom_id := conj_comp_conj _ (congrArg _ (rowList_rowOf _ (length_mark L R a b)).symm)
        (diagramClass_crossing_inverse hfun hequiv (markRow L R a b) (crossingPlace L R)).2 }
  cup L R c b :=
    eqToHom (congrArg _ (rowList_markRow_gapSkip L R (c, !b) (c, b)).symm) ≫
      diagramClass hfun
        (.cup (markRow L R (c, !b) (c, b)) (capPlace L R) (markRow_succ L R c b) (.nil _)) ≫
        eqToHom (congrArg _ (rowList_rowOf _ (length_mark L R (c, !b) (c, b))))
  cap L R c b :=
    eqToHom (congrArg _ (rowList_rowOf _ (length_mark L R (c, !b) (c, b))).symm) ≫
      diagramClass hfun
        (.cap (markRow L R (c, !b) (c, b)) (capPlace L R) (markRow_succ L R c b) (.nil _)) ≫
        eqToHom (congrArg _ (rowList_markRow_gapSkip L R (c, !b) (c, b)))

section Members

variable {n : ℕ}

/-- A positive crossing at its place in a row is the class of its functor. -/
theorem between_crossingFam (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1))
    {L R : List ((I → ℕ) × Bool)} {a b : (I → ℕ) × Bool} (hR : R.length = i)
    (h : rowList id r = L ++ ([a, b] ++ R))
    (h' : rowList id (r ∘ ⇑(crossingPerm i)⁻¹) = L ++ ([b, a] ++ R)) :
    ((functorSlices hfun hequiv).crossingFam a b).between L R h h' =
      diagramClass hfun (.positive r i (.nil _)) := by
  exact (conj_conj (congrArg _ h) (congrArg _ (rowList_rowOf _ (length_mark L R a b)).symm)
    (congrArg _ (rowList_markRow_crossing L R a b)) (congrArg _ h'.symm) _).trans
    (diagramClass_positive_congr hfun ((rowList_rowOf _ _).trans h.symm) hR _ _)

/-- A negative crossing at its place in a row is the class of its functor. -/
theorem between_crossingInvFam (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1))
    {L R : List ((I → ℕ) × Bool)} {a b : (I → ℕ) × Bool} (hR : R.length = i)
    (h : rowList id r = L ++ ([a, b] ++ R))
    (h' : rowList id (r ∘ ⇑(crossingPerm i)⁻¹) = L ++ ([b, a] ++ R)) :
    ((functorSlices hfun hequiv).crossingInvFam a b).between L R h' h =
      diagramClass hfun (.negative r i (.nil _)) := by
  exact (conj_conj (congrArg _ h') (congrArg _ (rowList_markRow_crossing L R a b).symm)
    (congrArg _ (rowList_rowOf _ (length_mark L R a b))) (congrArg _ h.symm) _).trans
    (diagramClass_negative_congr hfun ((rowList_rowOf _ _).trans h.symm) hR _ _)

/-- A cup at its place in a row is the class of its functor. -/
theorem between_cupFam (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (hj : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
    {L R : List ((I → ℕ) × Bool)} {c : I → ℕ} {b : Bool} (hR : R.length = j)
    (h : rowList id (r ∘ gapSkip j) = L ++ ([] ++ R))
    (h' : rowList id r = L ++ ([(c, !b), (c, b)] ++ R)) :
    ((functorSlices hfun hequiv).cupFam c b).between L R h h' =
      diagramClass hfun (.cup r j hj (.nil _)) := by
  exact (conj_conj (congrArg _ h) (congrArg _ (rowList_markRow_gapSkip L R (c, !b) (c, b)).symm)
    (congrArg _ (rowList_rowOf _ (length_mark L R (c, !b) (c, b)))) (congrArg _ h'.symm) _).trans
    (diagramClass_cup_congr hfun hj _ ((rowList_rowOf _ _).trans h'.symm) hR _ _)

/-- A cap at its place in a row is the class of its functor. -/
theorem between_capFam (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (hj : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
    {L R : List ((I → ℕ) × Bool)} {c : I → ℕ} {b : Bool} (hR : R.length = j)
    (h : rowList id r = L ++ ([(c, !b), (c, b)] ++ R))
    (h' : rowList id (r ∘ gapSkip j) = L ++ ([] ++ R)) :
    ((functorSlices hfun hequiv).capFam c b).between L R h h' =
      diagramClass hfun (.cap r j hj (.nil _)) := by
  exact (conj_conj (congrArg _ h)
    (congrArg _ (rowList_rowOf _ (length_mark L R (c, !b) (c, b))).symm)
    (congrArg _ (rowList_markRow_gapSkip L R (c, !b) (c, b))) (congrArg _ h'.symm) _).trans
    (diagramClass_cap_congr hfun hj _ ((rowList_rowOf _ _).trans h.symm) hR _ _)

end Members

/-- **The value of a diagram is the class of its functor.** -/
theorem diagramValue_functorSlices {n m : ℕ} {r : Fin n → (I → ℕ) × Bool}
    {s : Fin m → (I → ℕ) × Bool} (T : Diagram r s) :
    (functorSlices hfun hequiv).diagramValue T = diagramClass hfun T := by
  induction T with
  | nil r => exact (diagramClass_nil hfun r).symm
  | positive r i T ih =>
    refine (congrArg₂ (· ≫ ·) (between_crossingFam hfun hequiv r i ?_ _ _) ih).trans
      (diagramClass_append hfun (.positive r i (.nil _)) T).symm
    have := i.isLt
    simp [rowList]
    omega
  | negative r i T ih =>
    refine (congrArg₂ (· ≫ ·) (between_crossingInvFam hfun hequiv r i ?_ _ _) ih).trans
      (diagramClass_append hfun (.negative r i (.nil _)) T).symm
    have := i.isLt
    simp [rowList]
    omega
  | cup r j h T ih =>
    refine (congrArg₂ (· ≫ ·) (between_cupFam hfun hequiv r j h ?_ _ _) ih).trans
      (diagramClass_append hfun (.cup r j h (.nil _)) T).symm
    have := j.isLt
    simp [rowList]
    omega
  | cap r j h T ih =>
    refine (congrArg₂ (· ≫ ·) (between_capFam hfun hequiv r j h ?_ _ _) ih).trans
      (diagramClass_append hfun (.cap r j h (.nil _)) T).symm
    have := j.isLt
    simp [rowList]
    omega

/-- **Invariance from the local moves.** -/
theorem hasIsotopyInvariance_of_localMoves
    (hmoves : (functorSlices hfun hequiv).HasLocalMoves) : HasIsotopyInvariance C k Q w D := by
  intro V _ _ _ obj hobj n m r s T T' Φ Φ' hΦ hΦ' h
  have e := (functorSlices hfun hequiv).diagramValue_eq_of_isotopic hmoves hobj h
  rw [diagramValue_functorSlices, diagramValue_functorSlices, diagramClass_eq hfun hΦ,
    diagramClass_eq hfun hΦ'] at e
  exact classOf_eq_iff.1 ((cancel_mono _).1 ((cancel_epi _).1 e))

end FloerLinks.Webster
