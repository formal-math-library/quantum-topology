import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.ActionWords

/-!
# Brackets in relative tensor products of three factors

Moving the brackets of a relative tensor product of three factors on objects, 1-morphisms and
2-morphisms.  A 2-morphism of such a product is given by two coefficients and three elements, one of
each factor, and this determines the 2-morphism with the other brackets.

## Main definitions

* `leftProduct X D D'`, `rightProduct X D D'`: the products with the two brackets.
* `assocObj`, `assocHom`, `assocMap`: the passage from the first to the second.

## Main results

* `IsLeft.assocMap`: the passage preserves the coefficients and the elements.
* `assocMap_comp`, `assocMap_whiskerLeft`, `assocMap_whiskerRight`: it respects the operations.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MonoidalCategory (tensorObj tensorUnit)

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X D D' : CentralCat.{w, u} k ι E} {i j l : ι}

namespace IsTensorWord

variable {P Q : (relativeProduct X D).hom i j} {p q : P ⟶ Q}
  {w : Cells ((relativeProduct X D).hom i j)} {e : E} {x : Cells (X.toGrayCat.hom i j)}
  {y : Cells (D.toGrayCat.hom i j)}

theorem right_fst (h : IsTensorWord p q w e x y) {f : Pair.fst Q ⟶ Pair.fst Q} (hf : f = 𝟙 _) :
    right f x = x := by
  obtain ⟨_, _, a, _, _, rfl, _⟩ := h
  rw [hf, right_id_cell]

theorem left_snd (h : IsTensorWord p q w e x y) {f : Pair.snd P ⟶ Pair.snd P} (hf : f = 𝟙 _) :
    left f y = y := by
  obtain ⟨_, _, _, b, _, _, rfl⟩ := h
  rw [hf, left_id_cell]

end IsTensorWord

omit [IsAlgClosed k] in
theorem comp_of_eq_id {B : LinearTwoCat.{w, u} k} {a b : B} {f : a ⟶ b} {g h : b ⟶ b}
    (hg : g = 𝟙 b) (hh : h = 𝟙 b) : (f ≫ g) ≫ h = f := by
  rw [hg, hh, Bicategory.Strict.comp_id, Bicategory.Strict.comp_id]

/-- A 2-morphism between equal 1-morphisms. -/
def castHom {B : LinearTwoCat.{w, u} k} {a b : B} {f f' g g' : a ⟶ b} (hf : f' = f) (η : f ⟶ g)
    (hg : g = g') : f' ⟶ g' := eqToHom hf ≫ η ≫ eqToHom hg

omit [IsAlgClosed k] in
theorem cell_castHom {B : LinearTwoCat.{w, u} k} {a b : B} {f f' g g' : a ⟶ b} (hf : f' = f)
    (η : f ⟶ g) (hg : g = g') : cell (castHom hf η hg) = cell η := by
  subst hf hg
  exact congrArg cell ((Category.id_comp _).trans (Category.comp_id _))

omit [IsAlgClosed k] in
theorem comp_id_of_eq_id {B : LinearTwoCat.{w, u} k} {a b : B} {f : a ⟶ b} {g : b ⟶ b}
    (hg : g = 𝟙 b) : f ≫ g = f := by
  rw [hg, Bicategory.Strict.comp_id]

omit [IsAlgClosed k] in
theorem id_comp_of_eq_id {B : LinearTwoCat.{w, u} k} {a b : B} {f : a ⟶ b} {g : a ⟶ a}
    (hg : g = 𝟙 a) : g ≫ f = f := by
  rw [hg, Bicategory.Strict.id_comp]

omit [IsAlgClosed k] in
theorem comp_comp_of_eq_id {B : LinearTwoCat.{w, u} k} {a b : B} {f : a ⟶ b} {g h : a ⟶ a}
    (hg : g = 𝟙 a) (hh : h = 𝟙 a) : g ≫ h ≫ f = f := by
  rw [hg, hh, Bicategory.Strict.id_comp, Bicategory.Strict.id_comp]

omit [IsAlgClosed k] [IsMultifusion k E] in
theorem pass_of_eq_id (X : CentralCat.{w, u} k ι E) (e : E) {x : X.toGrayCat.hom i j} {f : x ⟶ x}
    (hf : f = 𝟙 _) : cell (pass X e f).hom = 1 := by
  rw [hf, pass_id]

section

variable (X D D') in
/-- The product of three factors, bracketed on the left. -/
noncomputable abbrev leftProduct : LinearGrayCat.{w, u} k ι :=
  relativeProduct (secondProduct X D) D'

variable (X D D') in
/-- The product of three factors, bracketed on the right. -/
noncomputable abbrev rightProduct : LinearGrayCat.{w, u} k ι :=
  relativeProduct X (firstProduct D D')

section

variable (P : (leftProduct X D D').hom i j)

/-- The first object of three. -/
abbrev obj₁ : X.toGrayCat.hom i j :=
  Pair.fst (X := X) (D := D) (Pair.fst (X := secondProduct X D) (D := D') P)

/-- The second object of three. -/
abbrev obj₂ : D.toGrayCat.hom i j :=
  Pair.snd (X := X) (D := D) (Pair.fst (X := secondProduct X D) (D := D') P)

/-- The third object of three. -/
abbrev obj₃ : D'.toGrayCat.hom i j := Pair.snd (X := secondProduct X D) (D := D') P

/-- The last two objects of three. -/
abbrev obj₂₃ : (relativeProduct D D').hom i j := Pair.mk (X := D) (D := D') (obj₂ P) (obj₃ P)

/-- The object with the other brackets. -/
def assocObj (i j : ι) (P : (leftProduct X D D').hom i j) : (rightProduct X D D').hom i j :=
  Pair.mk (X := X) (D := firstProduct D D') (obj₁ P) (obj₂₃ P)

end

variable {O P Q R : (leftProduct X D D').hom i j}

section

variable (p : P ⟶ Q)

/-- The first 1-morphism of three. -/
abbrev hom₁ : obj₁ P ⟶ obj₁ Q :=
  PairHom.fst (X := X) (D := D) (PairHom.fst (X := secondProduct X D) (D := D') p)

/-- The second 1-morphism of three. -/
abbrev hom₂ : obj₂ P ⟶ obj₂ Q :=
  PairHom.snd (X := X) (D := D) (PairHom.fst (X := secondProduct X D) (D := D') p)

/-- The third 1-morphism of three. -/
abbrev hom₃ : obj₃ P ⟶ obj₃ Q := PairHom.snd (X := secondProduct X D) (D := D') p

/-- The last two 1-morphisms of three. -/
abbrev hom₂₃ : obj₂₃ P ⟶ obj₂₃ Q :=
  PairHom.mk (X := D) (D := D') (P := obj₂₃ P) (Q := obj₂₃ Q) (hom₂ p) (hom₃ p)

/-- The 1-morphism with the other brackets. -/
def assocHom (p : P ⟶ Q) : assocObj i j P ⟶ assocObj i j Q :=
  PairHom.mk (P := assocObj i j P) (Q := assocObj i j Q) (hom₁ p) (hom₂₃ p)

end

theorem assocHom_id (P : (leftProduct X D D').hom i j) : assocHom (𝟙 P) = 𝟙 (assocObj i j P) := rfl

theorem assocHom_comp (p : P ⟶ Q) (q : Q ⟶ R) : assocHom (p ≫ q) = assocHom p ≫ assocHom q := rfl

/-- A 2-morphism of the product bracketed on the left given by two coefficients and three
elements. -/
def IsLeft {p q : P ⟶ Q} (u : p ⟶ q) (e e' : E) (x : Cells (X.toGrayCat.hom i j))
    (y : Cells (D.toGrayCat.hom i j)) (z : Cells (D'.toGrayCat.hom i j)) : Prop :=
  ∃ w, IsTensorWord (X := X) (D := D) (PairHom.fst p)
    (PairHom.fst q ≫ act (secondProduct X D) (Pair.fst Q) e') w e x y ∧ IsTensor u e' w z

/-- A 2-morphism of the product bracketed on the right given by two coefficients and three
elements. -/
def IsRight {P Q : (rightProduct X D D').hom i j} {p q : P ⟶ Q} (v : p ⟶ q) (e e' : E)
    (x : Cells (X.toGrayCat.hom i j)) (y : Cells (D.toGrayCat.hom i j))
    (z : Cells (D'.toGrayCat.hom i j)) : Prop :=
  ∃ w, IsTensorWord (X := D) (D := D') (act (firstProduct D D') (Pair.snd P) e ≫ PairHom.snd p)
    (PairHom.snd q) w e' y z ∧ IsTensor (X := X) (D := firstProduct D D') v e x w

variable {p q r : P ⟶ Q} {e e' e₁ e₁' : E} {x x₁ : Cells (X.toGrayCat.hom i j)}
  {y y₁ : Cells (D.toGrayCat.hom i j)} {z z₁ : Cells (D'.toGrayCat.hom i j)}

theorem IsLeft.comp {u : p ⟶ q} {v : q ⟶ r} (h : IsLeft u e e' x y z)
    (h' : IsLeft v e₁ e₁' x₁ y₁ z₁) : IsLeft (u ≫ v) (tensorObj e₁ e) (tensorObj e₁' e')
      (x * right (act X (obj₁ Q) e) x₁ * left (hom₁ r) (cell (actTensor X (obj₁ Q) e₁ e).hom))
      (right (hom₂ p) (cell (actTensor D (obj₂ P) e₁ e).inv) * left (act D (obj₂ P) e₁) y *
        right (act D (obj₂ Q) e') y₁ * left (hom₂ r) (cell (actTensor D (obj₂ Q) e₁' e').hom))
      (right (hom₃ p) (cell (actTensor D' (obj₃ P) e₁' e').inv) * left (act D' (obj₃ P) e₁') z *
        z₁) := by
  obtain ⟨w, hw, hu⟩ := h
  obtain ⟨w', hw', hv⟩ := h'
  refine ⟨_, ?_, hu.comp_tensor hv⟩
  refine (((hw.comp_tensor (hw'.whiskerRight (act (secondProduct X D) (Pair.fst Q) e'))).cast rfl
    (Bicategory.Strict.assoc _ _ _)).comp ((word_actTensor_second (X := X) (D := D) (Pair.fst Q)
      e₁' e').whiskerLeft (PairHom.fst r))).congr rfl ?_ ?_
  · rw [map_one, map_one, mul_one, hw'.right_fst (fst_act_second _ _),
      pass_of_eq_id X e₁ (fst_act_second _ _), map_one, mul_one]
    exact congrArg (fun f => _ * left f _) (comp_of_eq_id (fst_act_second _ _) (fst_act_second _ _))
  · exact congrArg (fun f => _ * right f y₁ * _) (snd_act_second _ _)

theorem IsRight.comp {u : assocHom p ⟶ assocHom q} {v : assocHom q ⟶ assocHom r}
    (h : IsRight u e e' x y z) (h' : IsRight v e₁ e₁' x₁ y₁ z₁) :
    IsRight (p := assocHom p) (q := assocHom r) (u ≫ v) (tensorObj e₁ e) (tensorObj e₁' e')
      (x * right (act X (obj₁ Q) e) x₁ * left (hom₁ r) (cell (actTensor X (obj₁ Q) e₁ e).hom))
      (right (hom₂ p) (cell (actTensor D (obj₂ P) e₁ e).inv) * left (act D (obj₂ P) e₁) y *
        right (act D (obj₂ Q) e') y₁ * left (hom₂ r) (cell (actTensor D (obj₂ Q) e₁' e').hom))
      (right (hom₃ p) (cell (actTensor D' (obj₃ P) e₁' e').inv) * left (act D' (obj₃ P) e₁') z *
        z₁) := by
  obtain ⟨w, hw, hu⟩ := h
  replace hw : IsTensorWord (act (firstProduct D D') (obj₂₃ P) e ≫ hom₂₃ p) (hom₂₃ q) w e' y z := hw
  obtain ⟨w', hw', hv⟩ := h'
  refine ⟨_, ?_, hu.comp_tensor hv⟩
  refine (((word_actTensor_first_inv (X := D) (D := D') (obj₂₃ P) e₁ e).whiskerRight
    (hom₂₃ p)).cast rfl (Bicategory.Strict.assoc _ _ _)).comp_tensor
      ((hw.whiskerLeft (act (firstProduct D D') (obj₂₃ P) e₁)).comp_tensor hw') |>.congr
        (mul_assoc _ _ _).symm ?_ ?_
  · simp only [mul_assoc]
    exact congrArg (fun f => _ * (left f y * _)) (fst_act_first _ _)
  · rw [map_one, map_one, one_mul, hw.left_snd (snd_act_first _ _),
      pass_of_eq_id D' e' (snd_act_first _ _), map_one, one_mul]
    exact congrArg (fun f => right f _ * _ * _)
      (comp_comp_of_eq_id (snd_act_first _ _) (snd_act_first _ _))

theorem IsLeft.whiskerLeft {u : p ⟶ q} (h : IsLeft u e e' x y z) (o : O ⟶ P) :
    IsLeft (o ◁ u) e e' (left (hom₁ o) x)
      (right (hom₂ p) (cell (pass D e (hom₂ o)).hom) * left (hom₂ o) y)
      (right (hom₃ p) (cell (pass D' e' (hom₃ o)).hom) * left (hom₃ o) z) :=
  let ⟨_, hw, hu⟩ := h
  ⟨_, (hw.whiskerLeft (PairHom.fst o)).cast rfl (Bicategory.Strict.assoc _ _ _).symm,
    hu.whiskerLeft o⟩

theorem IsRight.whiskerLeft {u : assocHom p ⟶ assocHom q} (h : IsRight u e e' x y z) (o : O ⟶ P) :
    IsRight (p := assocHom (o ≫ p)) (q := assocHom (o ≫ q)) (assocHom o ◁ u) e e' (left (hom₁ o) x)
      (right (hom₂ p) (cell (pass D e (hom₂ o)).hom) * left (hom₂ o) y)
      (right (hom₃ p) (cell (pass D' e' (hom₃ o)).hom) * left (hom₃ o) z) := by
  obtain ⟨w, hw, hu⟩ := h
  refine ⟨_, ?_, hu.whiskerLeft (assocHom o)⟩
  refine (((word_pass_first (X := D) (D := D') e (hom₂₃ o)).whiskerRight (hom₂₃ p)).cast
    (Bicategory.Strict.assoc _ _ _) (Bicategory.Strict.assoc _ _ _)).comp_tensor
      (hw.whiskerLeft (hom₂₃ o)) |>.congr rfl rfl ?_
  rw [map_one, map_one, one_mul]
  exact congrArg (fun f => right f _ * _) (id_comp_of_eq_id (snd_act_first _ _))

theorem IsLeft.whiskerRight {u : p ⟶ q} (h : IsLeft u e e' x y z) (o : Q ⟶ R) :
    IsLeft (u ▷ o) e e' (right (hom₁ o) x * left (hom₁ q) (cell (pass X e (hom₁ o)).hom))
      (right (hom₂ o) y * left (hom₂ q) (cell (pass D e' (hom₂ o)).hom)) (right (hom₃ o) z) := by
  obtain ⟨w, hw, hu⟩ := h
  refine ⟨_, ?_, hu.whiskerRight o⟩
  refine (((hw.whiskerRight (PairHom.fst o)).cast rfl (Bicategory.Strict.assoc _ _ _)).comp
    ((word_pass_second (X := X) (D := D) e' (PairHom.fst o)).whiskerLeft (PairHom.fst q))).cast rfl
      (Bicategory.Strict.assoc _ _ _).symm |>.congr rfl ?_ rfl
  rw [map_one, map_one, mul_one]
  exact congrArg (fun f => _ * left f _) (comp_id_of_eq_id (fst_act_second _ _))

theorem IsRight.whiskerRight {u : assocHom p ⟶ assocHom q} (h : IsRight u e e' x y z) (o : Q ⟶ R) :
    IsRight (p := assocHom (p ≫ o)) (q := assocHom (q ≫ o)) (u ▷ assocHom o) e e'
      (right (hom₁ o) x * left (hom₁ q) (cell (pass X e (hom₁ o)).hom))
      (right (hom₂ o) y * left (hom₂ q) (cell (pass D e' (hom₂ o)).hom)) (right (hom₃ o) z) :=
  let ⟨_, hw, hu⟩ := h
  ⟨_, (hw.whiskerRight (hom₂₃ o)).cast (Bicategory.Strict.assoc _ _ _) rfl,
    hu.whiskerRight (assocHom o)⟩

/-! ### The ends of the two factors -/

section

variable (p q) (e e')

theorem fst_innerTarget : PairHom.fst (X := X) (D := D)
    (PairHom.fst q ≫ act (secondProduct X D) (Pair.fst Q) e') = hom₁ q :=
  comp_id_of_eq_id (fst_act_second _ _)

theorem snd_innerTarget : PairHom.snd (X := X) (D := D)
    (PairHom.fst q ≫ act (secondProduct X D) (Pair.fst Q) e') = hom₂ q ≫ act D (obj₂ Q) e' :=
  congrArg (hom₂ q ≫ ·) (snd_act_second _ _)

theorem fst_innerSource : PairHom.fst (X := D) (D := D')
    (act (firstProduct D D') (obj₂₃ P) e ≫ hom₂₃ p) = act D (obj₂ P) e ≫ hom₂ p :=
  congrArg (· ≫ hom₂ p) (fst_act_first _ _)

theorem snd_innerSource : PairHom.snd (X := D) (D := D')
    (act (firstProduct D D') (obj₂₃ P) e ≫ hom₂₃ p) = hom₃ p :=
  id_comp_of_eq_id (snd_act_first _ _)

end

/-! ### The 2-morphisms with the other brackets -/

section

variable (p q)

/-- The coefficient of the last two factors of the universal 2-morphism. -/
noncomputable abbrev innerCoeff : E := homObject D' (hom₃ p) (hom₃ q)

/-- The target of the universal 2-morphism of the first two factors. -/
noncomputable abbrev innerHom : Pair.fst P ⟶ Pair.fst Q :=
  PairHom.fst q ≫ act (secondProduct X D) (Pair.fst Q) (innerCoeff p q)

/-- The coefficient of the first two factors of the universal 2-morphism. -/
noncomputable abbrev outerCoeff : E :=
  homObject D (hom₂ p) (PairHom.snd (X := X) (D := D) (innerHom p q))

/-- The universal 2-morphism of the last two factors. -/
noncomputable def evalTwo :
    act (firstProduct D D') (obj₂₃ P) (outerCoeff p q) ≫ hom₂₃ p ⟶ hom₂₃ q :=
  (PureTensor.mk (X := D) (D := D')
    (p := act (firstProduct D D') (obj₂₃ P) (outerCoeff p q) ≫ hom₂₃ p) (q := hom₂₃ q)
    (innerCoeff p q) (castHom (fst_innerSource p _) (eval D _ _) (snd_innerTarget q _))
      (castHom (congrArg (act D' (obj₃ P) (innerCoeff p q) ≫ ·) (snd_innerSource p _))
        (eval D' _ _) rfl)).toHom

end

/-- The first component of a 2-morphism. -/
noncomputable abbrev assocFst (u : p ⟶ q) : hom₁ p ⟶
    PairHom.fst (X := X) (D := D) (innerHom p q) ≫ act X (obj₁ Q) (outerCoeff p q) := u

/-- The 2-morphism with the other brackets. -/
noncomputable def assocMap (u : p ⟶ q) : assocHom p ⟶ assocHom q :=
  (PureTensor.mk (p := assocHom p) (q := assocHom q) (outerCoeff p q)
    (castHom rfl (assocFst u) (congrArg (· ≫ act X (obj₁ Q) (outerCoeff p q))
      (fst_innerTarget q _))) (evalTwo p q)).toHom

theorem exists_isTensor_cell {X D : CentralCat.{w, u} k ι E} {P Q : (homCore X D i j).toTwoCat}
    {p q : P ⟶ Q} {f f' : Pair.fst P ⟶ Pair.fst Q} {g g' : Pair.snd P ⟶ Pair.snd Q} (a : f ⟶ f')
    (b : g ⟶ g') (hf : f = PairHom.fst p) (hf' : f' = PairHom.fst q ≫ act X (Pair.fst Q) e)
    (hg : g = act D (Pair.snd P) e ≫ PairHom.snd p) (hg' : g' = PairHom.snd q) :
    ∃ u : p ⟶ q, IsTensor u e (cell a) (cell b) := by
  subst hf hf' hg hg'
  exact ⟨_, a, b, rfl, rfl, rfl⟩

/-- A 2-morphism and the coefficients of the universal one. -/
theorem IsTensor.exists_eval {X D : CentralCat.{w, u} k ι E} {P Q : (homCore X D i j).toTwoCat}
    {p q : P ⟶ Q} {u : p ⟶ q} {x : Cells (X.toGrayCat.hom i j)} {y : Cells (D.toGrayCat.hom i j)}
    (h : IsTensor u e x y) : ∃ s : e ⟶ homObject D (PairHom.snd p) (PairHom.snd q),
      x * left (PairHom.fst q) (actMap X (Pair.fst Q) s) = cell (B := X.toGrayCat.hom i j)
        (f := PairHom.fst p) (g := PairHom.fst q ≫ act X (Pair.fst Q) _) u ∧
      right (PairHom.snd p) (actMap D (Pair.snd P) s) *
        cell (eval D (PairHom.snd p) (PairHom.snd q)) = y := by
  obtain ⟨a, b, rfl, rfl, rfl⟩ := h
  exact ⟨classify D b, (congrArg (_ * ·) (left_cell _ _)).trans (cell_comp _ _).symm,
    classify_eval D b⟩

theorem isRight_assocMap (u : p ⟶ q) : IsRight (assocMap u) (outerCoeff p q) (innerCoeff p q)
    (cell (assocFst u)) (cell (eval D (hom₂ p) (PairHom.snd (X := X) (D := D) (innerHom p q))))
    (cell (eval D' (hom₃ p) (hom₃ q))) :=
  ⟨_, ⟨evalTwo p q, rfl, _, _, rfl, cell_castHom _ _ _, cell_castHom _ _ _⟩, _, _, rfl,
    cell_castHom _ _ _, rfl⟩

theorem IsLeft.assocMap {u : p ⟶ q} (h : IsLeft u e e' x y z) :
    IsRight (assocMap u) e e' x y z := by
  obtain ⟨w, hw, hu⟩ := h
  obtain ⟨s', h₁, h₂⟩ := hu.exists_eval
  have hU := (hw.comp ((word_actMap_second (X := X) (D := D) _ s').whiskerLeft
    (PairHom.fst q))).congr h₁ rfl rfl |>.isTensor
  obtain ⟨s, h₃, h₄⟩ := hU.exists_eval
  rw [map_one, map_one, mul_one] at h₃
  obtain ⟨-, -, a, b, -, rfl, rfl⟩ := hw
  obtain ⟨-, c, -, -, rfl⟩ := hu
  obtain ⟨v, hv⟩ := exists_isTensor_cell (X := D) (D := D') (e := e')
    (p := act (firstProduct D D') (obj₂₃ P) e ≫ hom₂₃ p) (q := hom₂₃ q) b c
      (fst_innerSource p e).symm (snd_innerTarget q e')
      (congrArg (act D' (obj₃ P) e' ≫ ·) (snd_innerSource p e).symm) rfl
  obtain ⟨v', hv'⟩ := exists_isTensor_cell (X := X) (D := firstProduct D D') (e := e)
    (p := assocHom p) (q := assocHom q) a v rfl (congrArg (· ≫ act X (obj₁ Q) e)
      (fst_innerTarget q e')) rfl rfl
  obtain ⟨w, hw, hu⟩ := isRight_assocMap u
  have e : v' = RelativeProduct.assocMap u := hv'.eq_of_moves hu s ?_ ?_
  · exact ⟨_, ⟨v, rfl, hv⟩, e ▸ hv'⟩
  · exact (congrArg (fun f => cell a * left f (actMap X (obj₁ Q) s))
      (fst_innerTarget q _).symm).trans h₃
  · refine (IsTensorWord.eq_of_moves (X := D) (D := D') ⟨v, rfl, hv⟩
      (((word_actMap_first (X := D) (D := D') (obj₂₃ P) s).whiskerRight (hom₂₃ p)).comp_tensor hw)
        s' h₄.symm ?_).symm
    rw [map_one, map_one, one_mul]
    exact (congrArg (fun f => right f (actMap D' (obj₃ P) s') * _) (snd_innerSource p e)).trans h₂

theorem IsRight.eq {u v : assocHom p ⟶ assocHom q} (h : IsRight u e e' x y z)
    (h' : IsRight v e e' x y z) : u = v := by
  obtain ⟨w, hw, hu⟩ := h
  obtain ⟨w', hw', hv⟩ := h'
  obtain rfl := hw.eq hw' rfl rfl
  exact hu.eq hv

theorem exists_isLeft (u : p ⟶ q) : ∃ e e' x y z, IsLeft u e e' x y z := by
  obtain ⟨e', w, z, h⟩ := exists_isTensor u
  obtain ⟨a, b, -, rfl, -⟩ := id h
  obtain ⟨e, x, y, h'⟩ := exists_isTensor (X := X) (D := D) a
  exact ⟨e, e', x, y, z, _, ⟨a, rfl, h'⟩, h⟩

/-! ### Pairs -/

theorem IsLeft.of_pair {u : p ⟶ q} {w : Cells ((relativeProduct X D).hom i j)}
    (hu : IsPair u w z) (hw : IsPairWord (X := X) (D := D) (PairHom.fst p) (PairHom.fst q) w x y) :
    IsLeft u (tensorUnit E) (tensorUnit E) (x * left (hom₁ q) (cell (actUnit X (obj₁ Q)).hom))
      (right (hom₂ p) (cell (actUnit D (obj₂ P)).inv) * y *
        left (hom₂ q) (cell (actUnit D (obj₂ Q)).hom))
      (right (hom₃ p) (cell (actUnit D' (obj₃ P)).inv) * z) := by
  refine ⟨_, ?_, hu.isTensor⟩
  refine ((hw.cast rfl (Bicategory.Strict.comp_id _).symm).comp ((word_actUnit_second (X := X)
    (D := D) (Pair.fst Q)).whiskerLeft (PairHom.fst q))).isTensorWord.congr rfl ?_
      (mul_assoc _ _ _).symm
  rw [map_one, mul_one]
  exact congrArg (fun f => x * left f _) (fst_innerTarget q _)

theorem IsRight.of_pair {u : assocHom p ⟶ assocHom q} {w : Cells ((relativeProduct D D').hom i j)}
    (hu : IsPair (X := X) (D := firstProduct D D') u x w)
    (hw : IsPairWord (X := D) (D := D') (hom₂₃ p) (hom₂₃ q) w y z) :
    IsRight u (tensorUnit E) (tensorUnit E) (x * left (hom₁ q) (cell (actUnit X (obj₁ Q)).hom))
      (right (hom₂ p) (cell (actUnit D (obj₂ P)).inv) * y *
        left (hom₂ q) (cell (actUnit D (obj₂ Q)).hom))
      (right (hom₃ p) (cell (actUnit D' (obj₃ P)).inv) * z) := by
  refine ⟨_, ?_, hu.isTensor⟩
  refine ((((word_actUnit_first_inv (X := D) (D := D') (obj₂₃ P)).whiskerRight (hom₂₃ p)).cast rfl
    (Bicategory.Strict.id_comp _)).comp hw).isTensorWord.congr rfl rfl ?_
  rw [map_one, one_mul]
  exact congrArg (fun f => right f _ * z) (snd_innerSource p _)

theorem assocMap_of_pair {u : p ⟶ q} {v : assocHom p ⟶ assocHom q}
    {w : Cells ((relativeProduct X D).hom i j)} {w' : Cells ((relativeProduct D D').hom i j)}
    (hu : IsPair u w z) (hw : IsPairWord (X := X) (D := D) (PairHom.fst p) (PairHom.fst q) w x y)
    (hv : IsPair (X := X) (D := firstProduct D D') v x w')
    (hw' : IsPairWord (X := D) (D := D') (hom₂₃ p) (hom₂₃ q) w' y z) : assocMap u = v :=
  (IsLeft.of_pair hu hw).assocMap.eq (IsRight.of_pair hv hw')

/-! ### The strict 2-functor -/

theorem assocMap_id (p : P ⟶ Q) : assocMap (𝟙 p) = 𝟙 (assocHom p) :=
  assocMap_of_pair (isPair_id p) (.one rfl) (isPair_id (X := X) (D := firstProduct D D') _)
    (.one rfl)

theorem assocMap_comp (u : p ⟶ q) (v : q ⟶ r) : assocMap (u ≫ v) = assocMap u ≫ assocMap v := by
  obtain ⟨_, _, _, _, _, h⟩ := exists_isLeft u
  obtain ⟨_, _, _, _, _, h'⟩ := exists_isLeft v
  exact (h.comp h').assocMap.eq (h.assocMap.comp h'.assocMap)

theorem assocMap_whiskerLeft (o : O ⟶ P) (u : p ⟶ q) :
    assocMap (o ◁ u) = assocHom o ◁ assocMap u := by
  obtain ⟨_, _, _, _, _, h⟩ := exists_isLeft u
  exact (h.whiskerLeft o).assocMap.eq (h.assocMap.whiskerLeft o)

theorem assocMap_whiskerRight (u : p ⟶ q) (o : Q ⟶ R) :
    assocMap (u ▷ o) = assocMap u ▷ assocHom o := by
  obtain ⟨_, _, _, _, _, h⟩ := exists_isLeft u
  exact (h.whiskerRight o).assocMap.eq (h.assocMap.whiskerRight o)

end

end FurtherProofs.RelativeProduct
