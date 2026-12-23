/-
The value of a diagram under values of the slices.
-/
import Canon.Lemmas.FloerLinks.Webster.Isotopy.SliceTwist
import Canon.Lemmas.FoamCategories.Webster.TangleColours

/-!
# Local moves imply invariance under isotopy

With the local moves the category of slices is balanced and every end has a dual, so expressions
of ribbon tangles have values in it, the same for isotopic expressions.  The value of the expression
of a slice beside parallel strands is the value of that slice, hence the composite of the values of
the slices of a diagram is an invariant of isotopy.

## Main definitions

* `FloerLinks.Webster.SliceValues.exprValue`: the value of an expression without coupons.
* `FloerLinks.Webster.SliceValues.diagramValue`: the composite of the values of the slices.

## Main results

* `FloerLinks.Webster.SliceValues.diagramValue_append`: stacked diagrams have composed values.
* `FloerLinks.Webster.SliceValues.diagramValue_eq_of_isotopic`: with the local moves, diagrams
  of isotopic tangles have equal values.
-/

universe v v' u u' w

open CategoryTheory MonoidalCategory RibbonDiagramB FoamCat.Webster

namespace FloerLinks.Webster.SliceValues

variable {P : Type w} {W : Type u} [Category.{v} W]

/-- The composite of the values of the slices of a diagram, from the bottom. -/
def diagramValue (S : SliceValues P W) : {n m : ℕ} → {r : Fin n → P × Bool} →
    {s : Fin m → P × Bool} → Diagram r s → (S.obj (rowList id r) ⟶ S.obj (rowList id s))
  | _, _, _, _, .nil _ => 𝟙 _
  | n, _, _, _, .positive r i T =>
    (S.crossingFam (r (KLRAlgebra.hi i)) (r (KLRAlgebra.lo i))).between _ _
      (rowList_eq_append id r (n - 2 - i) (KLRAlgebra.hi i) (KLRAlgebra.lo i)
        (by have := i.isLt; show (i : ℕ) + 1 + (n - 2 - i) + 1 = n; omega)
        (by have := i.isLt; show (i : ℕ) + (n - 2 - i) + 2 = n; omega))
      (rowList_crossingPerm id r i) ≫ S.diagramValue T
  | n, _, _, _, .negative r i T =>
    (S.crossingInvFam (r (KLRAlgebra.hi i)) (r (KLRAlgebra.lo i))).between _ _
      (rowList_crossingPerm id r i)
      (rowList_eq_append id r (n - 2 - i) (KLRAlgebra.hi i) (KLRAlgebra.lo i)
        (by have := i.isLt; show (i : ℕ) + 1 + (n - 2 - i) + 1 = n; omega)
        (by have := i.isLt; show (i : ℕ) + (n - 2 - i) + 2 = n; omega)) ≫ S.diagramValue T
  | _, _, _, _, .cup (n := n) r j h T =>
    (S.cupFam (r j.castSucc).1 (r j.castSucc).2).between _ _
      (rowList_gapSkip id r j)
      ((rowList_eq_append id r (n - j) j.succ j.castSucc (by have := j.isLt; simp; omega)
        (by have := j.isLt; simp; omega)).trans (by rw [h]; rfl)) ≫ S.diagramValue T
  | _, _, _, _, .cap (n := n) r j h T =>
    (S.capFam (r j.castSucc).1 (r j.castSucc).2).between _ _
      ((rowList_eq_append id r (n - j) j.succ j.castSucc (by have := j.isLt; simp; omega)
        (by have := j.isLt; simp; omega)).trans (by rw [h]; rfl))
      (rowList_gapSkip id r j) ≫ S.diagramValue T

/-- Stacked diagrams have composed values. -/
theorem diagramValue_append (S : SliceValues P W) {n m q : ℕ} {r : Fin n → P × Bool}
    {s : Fin m → P × Bool} {t : Fin q → P × Bool} (T : Diagram r s) (T' : Diagram s t) :
    S.diagramValue (T.append T') = S.diagramValue T ≫ S.diagramValue T' := by
  induction T with
  | nil r => simp [Diagram.append, diagramValue]
  | positive r i T ih =>
    show _ ≫ S.diagramValue (T.append T') = (_ ≫ _) ≫ _
    rw [Category.assoc]
    exact congrArg _ (ih T')
  | negative r i T ih =>
    show _ ≫ S.diagramValue (T.append T') = (_ ≫ _) ≫ _
    rw [Category.assoc]
    exact congrArg _ (ih T')
  | cup r j h T ih =>
    show _ ≫ S.diagramValue (T.append T') = (_ ≫ _) ≫ _
    rw [Category.assoc]
    exact congrArg _ (ih T')
  | cap r j h T ih =>
    show _ ≫ S.diagramValue (T.append T') = (_ ≫ _) ≫ _
    rw [Category.assoc]
    exact congrArg _ (ih T')

namespace SliceRow

variable {S : SliceValues P W} {hS : S.IsExchangeable} {X Y Z : SliceRow S hS}

/-- A morphism is the identification of two rows with the same ends. -/
def IsIdentification (m : X ⟶ Y) : Prop :=
  ∃ h : X.ends = Y.ends, m = (castIso h).hom

/-- Every member of an identification is an identification of rows. -/
theorem IsIdentification.between_eq {m : X ⟶ Y} (hm : IsIdentification m)
    {K K' : List (P × Bool)} (L R : List (P × Bool)) (h : K = L ++ (X.ends ++ R))
    (h' : K' = L ++ (Y.ends ++ R)) :
    m.1.between L R h h' = eqToHom (congrArg S.obj (by rw [h, h', hm.choose])) := by
  obtain ⟨e, rfl⟩ := hm
  exact between_castIso_hom e L R h h'

/-- Identities are identifications. -/
theorem isIdentification_id (X : SliceRow S hS) : IsIdentification (𝟙 X) :=
  ⟨rfl, rfl⟩

/-- Composites of identifications are identifications. -/
theorem IsIdentification.comp {m : X ⟶ Y} {m' : Y ⟶ Z} (hm : IsIdentification m)
    (hm' : IsIdentification m') : IsIdentification (m ≫ m') := by
  obtain ⟨e, rfl⟩ := hm
  obtain ⟨e', rfl⟩ := hm'
  refine ⟨e.trans e', hom_ext fun L R K K' h h' => ?_⟩
  rw [between_comp _ _ L R h (rfl : L ++ (Y.ends ++ R) = _) h', between_castIso_hom,
    between_castIso_hom, between_castIso_hom, eqToHom_trans]

/-- An identification with strands on its left is one. -/
theorem IsIdentification.whiskerLeft (A : SliceRow S hS) {m : X ⟶ Y} (hm : IsIdentification m) :
    IsIdentification (A ◁ m) := by
  obtain ⟨e, rfl⟩ := hm
  refine ⟨congrArg (A.ends ++ ·) e, hom_ext fun L R K K' h h' => ?_⟩
  rw [between_whiskerLeft, between_castIso_hom, between_castIso_hom]

/-- An identification with strands on its right is one. -/
theorem IsIdentification.whiskerRight {m : X ⟶ Y} (hm : IsIdentification m) (A : SliceRow S hS) :
    IsIdentification (m ▷ A) := by
  obtain ⟨e, rfl⟩ := hm
  refine ⟨congrArg (· ++ A.ends) e, hom_ext fun L R K K' h h' => ?_⟩
  rw [between_whiskerRight, between_castIso_hom, between_castIso_hom]

/-- Identifications side by side are one. -/
theorem IsIdentification.tensorHom {X' Y' : SliceRow S hS} {m : X ⟶ Y} {m' : X' ⟶ Y'}
    (hm : IsIdentification m) (hm' : IsIdentification m') : IsIdentification (m ⊗ₘ m') := by
  rw [tensorHom_def]
  exact (hm.whiskerRight _).comp (hm'.whiskerLeft _)

/-- Identifications before and after a morphism only change the names of the rows of a member. -/
theorem between_conj {X' Y' : SliceRow S hS} {a : X ⟶ X'} {c : Y' ⟶ Y} (ha : IsIdentification a)
    (hc : IsIdentification c) (m : X' ⟶ Y') {K K' : List (P × Bool)} (L R : List (P × Bool))
    (h : K = L ++ (X.ends ++ R)) (h' : K' = L ++ (Y.ends ++ R)) :
    (a ≫ m ≫ c).1.between L R h h' = m.1.between L R (h.trans (by rw [ha.choose]))
      (h'.trans (by rw [hc.choose])) := by
  rw [between_comp a _ L R h (h.trans (by rw [ha.choose])) h',
    between_comp m c L R _ (h'.trans (by rw [hc.choose])) h', ha.between_eq, hc.between_eq]
  simp

/-- The member of a morphism beside the identity of a row on its left. -/
theorem between_id_tensorHom (A : SliceRow S hS) (f : X ⟶ Y) {K K' : List (P × Bool)}
    (L R : List (P × Bool)) (h : K = L ++ ((A.ends ++ X.ends) ++ R))
    (h' : K' = L ++ ((A.ends ++ Y.ends) ++ R)) :
    (𝟙 A ⊗ₘ f).1.between L R h h' =
      f.1.between (L ++ A.ends) R (h.trans (by simp)) (h'.trans (by simp)) := by
  rw [id_tensorHom]
  exact between_whiskerLeft A f L R h h'

/-- The member of a morphism beside the identity of a row on its right. -/
theorem between_tensorHom_id (f : X ⟶ Y) (A : SliceRow S hS) {K K' : List (P × Bool)}
    (L R : List (P × Bool)) (h : K = L ++ ((X.ends ++ A.ends) ++ R))
    (h' : K' = L ++ ((Y.ends ++ A.ends) ++ R)) :
    (f ⊗ₘ 𝟙 A).1.between L R h h' =
      f.1.between L (A.ends ++ R) (h.trans (by simp)) (h'.trans (by simp)) := by
  rw [tensorHom_id]
  exact between_whiskerRight f A L R h h'

end SliceRow

section Expressions

variable (S : SliceValues P W) [hI : Fact S.HasLocalMoves] {V : Type u'} [Category.{v'} V]
  [MonoidalCategory V] [RightRigidCategory V] (g : V → P)

attribute [local instance] SliceRow.exactPairing

/-- The rows of signed objects as lists of ends of the colours `g`. -/
abbrev colourFunctor : FreeMonoidalCategory (V × Bool) ⥤ SliceRow S hI.out.exchange :=
  FreeMonoidalCategory.project fun e : V × Bool => SliceRow.one (g e.1, e.2)

omit [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- A right bracketed row has the listed ends. -/
theorem colourFunctor_listRow : ∀ L : List (V × Bool),
    ((colourFunctor S g).obj (listRow L)).ends = L.map fun e => (g e.1, e.2)
  | [] => rfl
  | [_] => rfl
  | a :: b :: L => congrArg ([(g a.1, a.2)] ++ ·) (colourFunctor_listRow (b :: L))

omit [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- Rebracketings of rows are sent to identifications. -/
theorem isIdentification_map {X Y : FreeMonoidalCategory (V × Bool)} (s : X ⟶ Y) :
    SliceRow.IsIdentification ((colourFunctor S g).map s) := by
  induction s using Quotient.inductionOn with
  | h f =>
    induction f with
    | id X => exact SliceRow.isIdentification_id _
    | α_hom X Y Z => exact ⟨List.append_assoc _ _ _, rfl⟩
    | α_inv X Y Z => exact ⟨(List.append_assoc _ _ _).symm, rfl⟩
    | l_hom X => exact ⟨List.nil_append _, rfl⟩
    | l_inv X => exact ⟨(List.nil_append _).symm, rfl⟩
    | ρ_hom X => exact ⟨List.append_nil _, rfl⟩
    | ρ_inv X => exact ⟨(List.append_nil _).symm, rfl⟩
    | comp f f' ih ih' => exact ih.comp ih'
    | whiskerLeft X f ih => exact ih.whiskerLeft _
    | whiskerRight f X ih => exact ih.whiskerRight _
    | tensor f f' ih ih' => exact ih.tensorHom ih'

/-- The value of an expression of ribbon tangles. -/
def exprValue : {X Y : FreeMonoidalCategory (V × Bool)} → (T : RibbonDiagramB V X Y) → T.IsTangle →
    ((colourFunctor S g).obj X ⟶ (colourFunctor S g).obj Y)
  | _, _, RibbonDiagramB.id _, _ => 𝟙 _
  | _, _, RibbonDiagramB.comp f f', h => exprValue f h.1 ≫ exprValue f' h.2
  | _, _, RibbonDiagramB.tensor f f', h => exprValue f h.1 ⊗ₘ exprValue f' h.2
  | _, _, RibbonDiagramB.struct s, _ => (colourFunctor S g).map s
  | _, _, RibbonDiagramB.crossing _ _, _ => (β_ _ _).hom
  | _, _, RibbonDiagramB.crossingInv _ _, _ => (β_ _ _).inv
  | _, _, RibbonDiagramB.twist _, _ => (SliceRow.twist _).hom
  | _, _, RibbonDiagramB.twistInv _, _ => (SliceRow.twist _).inv
  | _, _, RibbonDiagramB.cup c, _ => SliceRow.cupHom (g c)
  | _, _, RibbonDiagramB.cap c, _ => SliceRow.capHom (g c)
  | _, _, RibbonDiagramB.coupon _ _ _, h => h.elim

/-- **Isotopic expressions have equal values.** -/
theorem exprValue_eq_of_isotopic {X Y : FreeMonoidalCategory (V × Bool)}
    {T T' : RibbonDiagramB V X Y} (h : IsotopicB T T') (hT : T.IsTangle) (hT' : T'.IsTangle) :
    exprValue S g T hT = exprValue S g T' hT' := by
  induction h with
  | refl => rfl
  | symm _ ih => exact (ih hT' hT).symm
  | trans h₁ _ ih₁ ih₂ =>
    exact (ih₁ hT ((isTangle_congr h₁).1 hT)).trans (ih₂ ((isTangle_congr h₁).1 hT) hT')
  | comp _ _ ih₁ ih₂ => exact congrArg₂ (· ≫ ·) (ih₁ hT.1 hT'.1) (ih₂ hT.2 hT'.2)
  | tensor _ _ ih₁ ih₂ => exact congrArg₂ (· ⊗ₘ ·) (ih₁ hT.1 hT'.1) (ih₂ hT.2 hT'.2)
  | id_comp => exact Category.id_comp _
  | comp_id => exact Category.comp_id _
  | assoc => exact Category.assoc _ _ _
  | tensor_id => exact id_tensorHom_id _ _
  | tensor_comp => exact (tensorHom_comp_tensorHom _ _ _ _).symm
  | struct_id => exact (colourFunctor S g).map_id _
  | struct_comp => exact (colourFunctor S g).map_comp _ _
  | struct_tensor s s' =>
    obtain ⟨s⟩ := s
    obtain ⟨s'⟩ := s'
    rfl
  | alpha_naturality => exact associator_naturality _ _ _
  | lambda_naturality =>
    exact (congrArg (· ≫ (λ_ _).hom) (id_tensorHom _ _)).trans (leftUnitor_naturality _)
  | rho_naturality =>
    exact (congrArg (· ≫ (ρ_ _).hom) (tensorHom_id _ _)).trans (rightUnitor_naturality _)
  | coupon_struct => exact hT'.elim
  | crossing_crossingInv => exact Iso.hom_inv_id _
  | crossingInv_crossing => exact Iso.inv_hom_id _
  | crossing_naturality => exact BraidedCategory.braiding_naturality _ _
  | hexagon_forward X Y Z =>
    have h := BraidedCategory.hexagon_forward ((colourFunctor S g).obj X)
      ((colourFunctor S g).obj Y) ((colourFunctor S g).obj Z)
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | hexagon_reverse X Y Z =>
    have h := BraidedCategory.hexagon_reverse ((colourFunctor S g).obj X)
      ((colourFunctor S g).obj Y) ((colourFunctor S g).obj Z)
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | twist_twistInv => exact Iso.hom_inv_id _
  | twistInv_twist => exact Iso.inv_hom_id _
  | twist_naturality => exact SliceRow.twist_natural _
  | twist_tensor => exact SliceRow.twist_tensor _ _
  | cup_cap c =>
    have h := ExactPairing.evaluation_coevaluation
      (SliceRow.one (g c, true) : SliceRow S hI.out.exchange) (SliceRow.one (g c, false))
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | cap_cup c =>
    have h := ExactPairing.coevaluation_evaluation
      (SliceRow.one (g c, true) : SliceRow S hI.out.exchange) (SliceRow.one (g c, false))
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | twist_cup c => exact SliceRow.cupHom_comp_twist (g c)

/-- The morphism `m` is the member with no strands beside it of the value of a class of ribbon
tangles. -/
def Presents {X Y : GraphCat V} (f : X ⟶ Y) {A A' : List (P × Bool)}
    (m : S.obj A ⟶ S.obj A') : Prop :=
  ∃ (T : RibbonDiagramB V X Y) (hT : T.IsTangle)
    (h : A = [] ++ (((colourFunctor S g).obj X).ends ++ []))
    (h' : A' = [] ++ (((colourFunctor S g).obj Y).ends ++ [])),
    GraphCat.homMk T = f ∧ (exprValue S g T hT).1.between [] [] h h' = m

variable {S g}

/-- A class of tangles presents one morphism. -/
theorem Presents.unique {X Y : GraphCat V} {f : X ⟶ Y} {A A' : List (P × Bool)}
    {m₁ m₂ : S.obj A ⟶ S.obj A'} (h₁ : Presents S g f m₁) (h₂ : Presents S g f m₂) : m₁ = m₂ := by
  obtain ⟨T₁, hT₁, h, h', e₁, rfl⟩ := h₁
  obtain ⟨T₂, hT₂, -, -, e₂, rfl⟩ := h₂
  rw [exprValue_eq_of_isotopic S g
    (Quotient.exact (s := GraphCat.isotopy X Y) (e₁.trans e₂.symm)) hT₁ hT₂]

/-- Composites of tangles present composites. -/
theorem Presents.comp {X Y Z : GraphCat V} {f : X ⟶ Y} {f' : Y ⟶ Z} {A B C : List (P × Bool)}
    {m : S.obj A ⟶ S.obj B} {m' : S.obj B ⟶ S.obj C} (hf : Presents S g f m)
    (hf' : Presents S g f' m') : Presents S g (f ≫ f') (m ≫ m') := by
  obtain ⟨T, hT, h, h', rfl, rfl⟩ := hf
  obtain ⟨T', hT', _, h'', rfl, rfl⟩ := hf'
  exact ⟨T.comp T', ⟨hT, hT'⟩, h, h'', rfl, SliceRow.between_comp _ _ [] [] h h' h''⟩

/-- The identity of a row presents the identity. -/
theorem presents_id {X : GraphCat V} {A : List (P × Bool)}
    (h : A = ((colourFunctor S g).obj X).ends) : Presents S g (𝟙 X) (𝟙 (S.obj A)) := by
  refine ⟨RibbonDiagramB.id X, trivial, h.trans (List.append_nil _).symm,
    h.trans (List.append_nil _).symm, rfl, ?_⟩
  exact SliceRow.between_id _ _ _ _

/-- A graph beside parallel strands presents the member of its value beside their ends. -/
theorem presents_slice {K K' L R M M' : List (V × Bool)}
    (T : RibbonDiagramB V (listRow M) (listRow M')) (hT : T.IsTangle)
    (hK : K = L ++ (M ++ R)) (hK' : K' = L ++ (M' ++ R)) {A A' L₁ R₁ M₁ M₁' : List (P × Bool)}
    {f : S.Fam M₁ M₁'}
    (hM : M.map (fun e => (g e.1, e.2)) = M₁) (hM' : M'.map (fun e => (g e.1, e.2)) = M₁')
    (hL : L.map (fun e => (g e.1, e.2)) = L₁) (hR : R.map (fun e => (g e.1, e.2)) = R₁)
    (hf : ∀ (B B' L₀ R₀ : List (P × Bool))
      (b : B = L₀ ++ (((colourFunctor S g).obj (listRow M)).ends ++ R₀))
      (b' : B' = L₀ ++ (((colourFunctor S g).obj (listRow M')).ends ++ R₀))
      (c : B = L₀ ++ (M₁ ++ R₀)) (c' : B' = L₀ ++ (M₁' ++ R₀)),
      (exprValue S g T hT).1.between L₀ R₀ b b' = f.between L₀ R₀ c c')
    (h : A = L₁ ++ (M₁ ++ R₁)) (h' : A' = L₁ ++ (M₁' ++ R₁)) :
    Presents S g (FoamCat.Webster.slice (GraphCat.homMk T) hK hK') (f.between L₁ R₁ h h') := by
  subst hK hK' hM hM' hL hR
  have row : ∀ B : List (V × Bool), ((colourFunctor S g).obj (listRow B)).ends =
      B.map fun e => (g e.1, e.2) := colourFunctor_listRow S g
  have hA : A = [] ++ (((colourFunctor S g).obj (listRow (L ++ (M ++ R)))).ends ++ []) := by
    simp [h, row]
  have hA' : A' = [] ++ (((colourFunctor S g).obj (listRow (L ++ (M' ++ R)))).ends ++ []) := by
    simp [h', row]
  simp only [FoamCat.Webster.slice, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine ⟨(RibbonDiagramB.struct (splitRow L (M ++ R))).comp
      (((RibbonDiagramB.id (listRow L)).tensor ((RibbonDiagramB.struct (splitRow M R)).comp
        ((T.tensor (RibbonDiagramB.id (listRow R))).comp
          (RibbonDiagramB.struct (joinRow M' R))))).comp
        (RibbonDiagramB.struct (joinRow L (M' ++ R)))),
    ⟨trivial, ⟨trivial, trivial, ⟨hT, trivial⟩, trivial⟩, trivial⟩, hA, hA', rfl, ?_⟩
  refine (SliceRow.between_conj (isIdentification_map S g _) (isIdentification_map S g _) _
    [] [] hA hA').trans ?_
  refine (SliceRow.between_id_tensorHom _ _ [] [] _ _).trans ?_
  refine (SliceRow.between_conj (isIdentification_map S g _) (isIdentification_map S g _) _
    _ [] _ _).trans ?_
  refine (SliceRow.between_tensorHom_id _ _ _ [] _ _).trans ?_
  refine (Fam.between_congr _ (show [] ++ ((colourFunctor S g).obj (listRow L)).ends =
      L.map (fun e => (g e.1, e.2)) by simp [row])
    (show ((colourFunctor S g).obj (listRow R)).ends ++ [] =
      R.map (fun e => (g e.1, e.2)) by simp [row]) _ _).trans ?_
  exact hf _ _ _ _ _ _ _ _

variable (S) (g)

/-- The value of a crossing of two ends. -/
theorem between_exprValue_crossing (x y : V × Bool) {a b : P × Bool} (ha : (g x.1, x.2) = a)
    (hb : (g y.1, y.2) = b) (hT : (RibbonDiagramB.crossing (.of x) (.of y)).IsTangle)
    {K K' : List (P × Bool)} (L R : List (P × Bool))
    (h : K = L ++ (((colourFunctor S g).obj (listRow [x, y])).ends ++ R))
    (h' : K' = L ++ (((colourFunctor S g).obj (listRow [y, x])).ends ++ R))
    (c : K = L ++ ([a, b] ++ R)) (c' : K' = L ++ ([b, a] ++ R)) :
    (exprValue S g (RibbonDiagramB.crossing (.of x) (.of y)) hT).1.between L R h h' =
      (S.crossingFam a b).between L R c c' := by
  subst ha hb
  show (β_ (SliceRow.one (g x.1, x.2) : SliceRow S hI.out.exchange)
    (SliceRow.one (g y.1, y.2))).hom.1.between L R c c' = _
  rw [SliceRow.braiding_one_one]
  rfl

/-- The value of an opposite crossing of two ends. -/
theorem between_exprValue_crossingInv (x y : V × Bool) {a b : P × Bool} (ha : (g x.1, x.2) = a)
    (hb : (g y.1, y.2) = b) (hT : (RibbonDiagramB.crossingInv (.of x) (.of y)).IsTangle)
    {K K' : List (P × Bool)} (L R : List (P × Bool))
    (h : K = L ++ (((colourFunctor S g).obj (listRow [y, x])).ends ++ R))
    (h' : K' = L ++ (((colourFunctor S g).obj (listRow [x, y])).ends ++ R))
    (c : K = L ++ ([b, a] ++ R)) (c' : K' = L ++ ([a, b] ++ R)) :
    (exprValue S g (RibbonDiagramB.crossingInv (.of x) (.of y)) hT).1.between L R h h' =
      (S.crossingInvFam a b).between L R c c' := by
  subst ha hb
  show (β_ (SliceRow.one (g x.1, x.2) : SliceRow S hI.out.exchange)
    (SliceRow.one (g y.1, y.2))).inv.1.between L R c c' = _
  rw [show β_ (SliceRow.one (g x.1, x.2) : SliceRow S hI.out.exchange) (SliceRow.one (g y.1, y.2)) =
    SliceRow.cross (g x.1, x.2) (g y.1, y.2) from Iso.ext (SliceRow.braiding_one_one _ _)]
  rfl

/-- The cups of ribbon graphs present the cups. -/
theorem exists_exprValue_cupClass (c : V) (b : Bool) :
    ∃ (T : RibbonDiagramB V (listRow []) (listRow [(c, !b), (c, b)])) (hT : T.IsTangle),
      GraphCat.homMk T = cupClass c b ∧ (exprValue S g T hT).1 = S.cupFam (g c) b := by
  cases b with
  | false => exact ⟨RibbonDiagramB.cup c, trivial, rfl, rfl⟩
  | true =>
    refine ⟨(RibbonDiagramB.cup c).comp
      ((RibbonDiagramB.crossingInv (.of (c, false)) (.of (c, true))).comp
        ((RibbonDiagramB.id (.of (c, false))).tensor (RibbonDiagramB.twistInv (.of (c, true))))),
      ⟨trivial, trivial, trivial, trivial⟩, rfl, ?_⟩
    show (SliceRow.cupHom (g c) ≫ (β_ (SliceRow.one (g c, false) : SliceRow S hI.out.exchange)
      (SliceRow.one (g c, true))).inv ≫ (𝟙 _ ⊗ₘ (SliceRow.twist _).inv)).1 = _
    rw [id_tensorHom, show β_ (SliceRow.one (g c, false) : SliceRow S hI.out.exchange)
        (SliceRow.one (g c, true)) = SliceRow.cross _ _ from
          Iso.ext (SliceRow.braiding_one_one _ _),
      show SliceRow.twist (SliceRow.one (g c, true) : SliceRow S hI.out.exchange) =
        SliceRow.curlIso (g c) from Iso.ext (SliceRow.twist_one _)]
    exact (hI.out.cupRev_eq (g c)).symm

/-- The caps of ribbon graphs present the caps. -/
theorem exists_exprValue_capClass (c : V) (b : Bool) :
    ∃ (T : RibbonDiagramB V (listRow [(c, !b), (c, b)]) (listRow [])) (hT : T.IsTangle),
      GraphCat.homMk T = capClass c b ∧ (exprValue S g T hT).1 = S.capFam (g c) b := by
  cases b with
  | true => exact ⟨RibbonDiagramB.cap c, trivial, rfl, rfl⟩
  | false =>
    refine ⟨((RibbonDiagramB.twist (.of (c, true))).tensor
      (RibbonDiagramB.id (.of (c, false)))).comp
        ((RibbonDiagramB.crossing (.of (c, true)) (.of (c, false))).comp (RibbonDiagramB.cap c)),
      ⟨⟨trivial, trivial⟩, trivial, trivial⟩, rfl, ?_⟩
    show (((SliceRow.twist (SliceRow.one (g c, true) : SliceRow S hI.out.exchange)).hom ⊗ₘ 𝟙 _) ≫
      (β_ _ (SliceRow.one (g c, false) : SliceRow S hI.out.exchange)).hom ≫
        SliceRow.capHom (g c)).1 = _
    rw [tensorHom_id, SliceRow.twist_one, SliceRow.braiding_one_one]
    exact (hI.out.capRev_eq (g c)).symm

/-- The tangle of a diagram presents the value of the diagram. -/
theorem presents_tangleClass {obj : P → V} (hg : ∀ c, g (obj c) = c) {n m : ℕ}
    {r : Fin n → P × Bool} {s : Fin m → P × Bool} (T : Diagram r s) :
    Presents S g (T.tangleClass obj) (S.diagramValue T) := by
  have hmap : ∀ {n : ℕ} (r : Fin n → P × Bool),
      (rowList obj r).map (fun e => (g e.1, e.2)) = rowList id r := fun r => by
    simp [rowList, signed, List.map_ofFn, Function.comp_def, hg]
  induction T with
  | nil r => exact presents_id ((hmap r).symm.trans (colourFunctor_listRow S g _).symm)
  | positive r i T ih =>
    refine Presents.comp (presents_slice
      (M := [signed obj (r (KLRAlgebra.hi i)), signed obj (r (KLRAlgebra.lo i))])
      (M' := [signed obj (r (KLRAlgebra.lo i)), signed obj (r (KLRAlgebra.hi i))])
      (RibbonDiagramB.crossing (.of (signed obj (r (KLRAlgebra.hi i))))
        (.of (signed obj (r (KLRAlgebra.lo i))))) trivial _ _ ?_ ?_ ?_ ?_ ?_ _ _) ih
    · simp [signed, hg]
    · simp [signed, hg]
    · rw [List.map_take, hmap]
    · rw [List.map_drop, hmap]
    · intro B B' L₀ R₀ b b' c c'
      exact between_exprValue_crossing S g _ _ (by simp [hg]) (by simp [hg]) _ L₀ R₀
        b b' c c'
  | negative r i T ih =>
    refine Presents.comp (presents_slice
      (M := [signed obj (r (KLRAlgebra.lo i)), signed obj (r (KLRAlgebra.hi i))])
      (M' := [signed obj (r (KLRAlgebra.hi i)), signed obj (r (KLRAlgebra.lo i))])
      (RibbonDiagramB.crossingInv (.of (signed obj (r (KLRAlgebra.hi i))))
        (.of (signed obj (r (KLRAlgebra.lo i))))) trivial _ _ ?_ ?_ ?_ ?_ ?_ _ _) ih
    · simp [signed, hg]
    · simp [signed, hg]
    · rw [List.map_take, hmap]
    · rw [List.map_drop, hmap]
    · intro B B' L₀ R₀ b b' c c'
      exact between_exprValue_crossingInv S g _ _ (by simp [hg]) (by simp [hg]) _ L₀ R₀
        b b' c c'
  | cup r j h T ih =>
    obtain ⟨E, hE, hclass, hval⟩ := exists_exprValue_cupClass S g (obj (r j.castSucc).1)
      (r j.castSucc).2
    refine Presents.comp ?_ ih
    rw [← hclass]
    refine presents_slice E hE _ _ (by simp) (by simp [hg]) (by rw [List.map_take, hmap])
      (by rw [List.map_drop, hmap]) ?_ _ _
    intro B B' L₀ R₀ b b' c c'
    refine (congrArg (fun F => Fam.between F L₀ R₀ b b') hval).trans ?_
    have e : ∀ p, p = (r j.castSucc).1 →
        ∀ x : B' = L₀ ++ ([(p, !(r j.castSucc).2), (p, (r j.castSucc).2)] ++ R₀),
        (S.cupFam p (r j.castSucc).2).between L₀ R₀ c x =
          (S.cupFam (r j.castSucc).1 (r j.castSucc).2).between L₀ R₀ c c' := by
      rintro p rfl x
      rfl
    exact e _ (hg _) b'
  | cap r j h T ih =>
    obtain ⟨E, hE, hclass, hval⟩ := exists_exprValue_capClass S g (obj (r j.castSucc).1)
      (r j.castSucc).2
    refine Presents.comp ?_ ih
    rw [← hclass]
    refine presents_slice E hE _ _ (by simp [hg]) (by simp) (by rw [List.map_take, hmap])
      (by rw [List.map_drop, hmap]) ?_ _ _
    intro B B' L₀ R₀ b b' c c'
    refine (congrArg (fun F => Fam.between F L₀ R₀ b b') hval).trans ?_
    have e : ∀ p, p = (r j.castSucc).1 →
        ∀ x : B = L₀ ++ ([(p, !(r j.castSucc).2), (p, (r j.castSucc).2)] ++ R₀),
        (S.capFam p (r j.castSucc).2).between L₀ R₀ x c' =
          (S.capFam (r j.castSucc).1 (r j.castSucc).2).between L₀ R₀ c c' := by
      rintro p rfl x
      rfl
    exact e _ (hg _) b

end Expressions

/-- **Local moves imply invariance.** With the local moves, diagrams of isotopic tangles have
equal values. -/
theorem diagramValue_eq_of_isotopic (S : SliceValues P W) (hS : S.HasLocalMoves) {V : Type u'}
    [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V] {obj : P → V}
    (hobj : Function.Bijective obj) {n m : ℕ} {r : Fin n → P × Bool} {s : Fin m → P × Bool}
    {T T' : Diagram r s} (h : T.Isotopic obj T') : S.diagramValue T = S.diagramValue T' := by
  have : Fact S.HasLocalMoves := ⟨hS⟩
  have hg : ∀ c, (Equiv.ofBijective obj hobj).symm (obj c) = c :=
    (Equiv.ofBijective obj hobj).symm_apply_apply
  have h₁ := presents_tangleClass S _ hg T
  rw [show T.tangleClass obj = T'.tangleClass obj from h] at h₁
  exact h₁.unique (presents_tangleClass S _ hg T')

end FloerLinks.Webster.SliceValues
