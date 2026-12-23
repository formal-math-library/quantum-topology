/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FloerLinks.Webster.SliceMap

/-!
# The value of a diagram is natural in the colours

Two ways of reading the colours of a tangle as objects of a ribbon category, with an isomorphism
between the two objects of each colour, give two values to a diagram. The isomorphisms of the ends
take one value to the other. For a link there are no ends, and the two values are equal.

## Main results

* `FoamCat.Webster.Diagram.map_tangleClass_comp_endsChange`
* `FoamCat.Webster.Diagram.map_tangleClass_eq`
-/

universe v u w

open CategoryTheory MonoidalCategory RibbonDiagramB FloerLinks.Webster

noncomputable section

namespace FoamCat.Webster

variable {P : Type w} {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B : P → V} (g : ∀ p, A p ≅ B p)

/-- The change of the object at an end. -/
def endChange : ∀ e : P × Bool, signedObj (signed A e) ⟶ signedObj (signed B e)
  | (p, true) => (g p).hom
  | (p, false) => (g p).invᘁ

/-- The change of the objects at the ends of a list. -/
def listChange : ∀ K : List (P × Bool),
    RibbonDiagramB.obj (listRow (K.map (signed A))) ⟶
      RibbonDiagramB.obj (listRow (K.map (signed B)))
  | [] => 𝟙 (𝟙_ V)
  | [a] => endChange g a
  | a :: b :: K => endChange g a ⊗ₘ listChange (b :: K)

/-- Lists with the same objects have the same row. -/
abbrev castRow {K K' : List (V × Bool)} (h : K = K') :
    RibbonDiagramB.obj (listRow K) ⟶ RibbonDiagramB.obj (listRow K') :=
  eqToHom (congrArg (fun J => RibbonDiagramB.obj (listRow J)) h)

theorem castRow_cons {a b b' : V × Bool} {K K' : List (V × Bool)} (h : b :: K = b' :: K') :
    castRow (congrArg (a :: ·) h) = signedObj a ◁ castRow h := by
  obtain ⟨rfl, rfl⟩ := List.cons.inj h
  exact (whiskerLeft_id _ _).symm

/-- The rebracketing of a row with two ends or more beside another row. -/
theorem rowJoin_cons_cons (a b : V × Bool) (L M : List (V × Bool)) :
    rowJoin (a :: b :: L) M = (α_ (signedObj a) (RibbonDiagramB.obj (listRow (b :: L)))
      (RibbonDiagramB.obj (listRow M))).hom ≫ signedObj a ◁ rowJoin (b :: L) M := by
  refine ((FreeMonoidalCategory.project signedObj).map_comp _ _).trans ?_
  have h {Y Z : FreeMonoidalCategory (V × Bool)} (f : Y ⟶ Z) :
      (FreeMonoidalCategory.project signedObj).map (.of a ◁ f) =
        signedObj a ◁ (FreeMonoidalCategory.project signedObj).map f := by
    induction f using Quotient.inductionOn with | _ f
    rfl
  exact congrArg ((α_ (signedObj a) (RibbonDiagramB.obj (listRow (b :: L)))
    (RibbonDiagramB.obj (listRow M))).hom ≫ ·) (h (joinRow (b :: L) M))

omit [RightRigidCategory V] in
private theorem whisker_aux {X X' Y Z W Y' Z' W' : V} (a : X ⟶ X') {j : Y ⟶ Z} {c : Z ⟶ W}
    {k : W ⟶ W'} {l : Y ⟶ Y'} {j' : Y' ⟶ Z'} {c' : Z' ⟶ W'} (h : j ≫ c ≫ k = l ≫ j' ≫ c') :
    X ◁ j ≫ X ◁ c ≫ (a ⊗ₘ k) = (a ⊗ₘ l) ≫ X' ◁ j' ≫ X' ◁ c' := by
  rw [← id_tensorHom, ← id_tensorHom, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h]
  simp

/-- The change of the ends respects the juxtaposition of rows. -/
theorem rowJoin_comp_listChange : ∀ L M : List (P × Bool),
    rowJoin (L.map (signed A)) (M.map (signed A)) ≫ castRow List.map_append.symm ≫
        listChange g (L ++ M) =
      (listChange g L ⊗ₘ listChange g M) ≫ rowJoin (L.map (signed B)) (M.map (signed B)) ≫
        castRow List.map_append.symm
  | [], M => by
    change (λ_ _).hom ≫ 𝟙 _ ≫ listChange g M = (𝟙 (𝟙_ V) ⊗ₘ listChange g M) ≫ (λ_ _).hom ≫ 𝟙 _
    simp
  | [a], [] => by
    change (ρ_ _).hom ≫ 𝟙 _ ≫ endChange g a = (endChange g a ⊗ₘ 𝟙 (𝟙_ V)) ≫ (ρ_ _).hom ≫ 𝟙 _
    simp
  | [a], b :: M => by
    change 𝟙 _ ≫ 𝟙 _ ≫ (endChange g a ⊗ₘ listChange g (b :: M)) =
      (endChange g a ⊗ₘ listChange g (b :: M)) ≫ 𝟙 _ ≫ 𝟙 _
    simp
  | a :: b :: L, M => by
    have hcast (C : P → V) : castRow (List.map_append (f := signed C) (l₁ := a :: b :: L)
        (l₂ := M)).symm = signedObj (signed C a) ◁ castRow (List.map_append (f := signed C)
          (l₁ := b :: L) (l₂ := M)).symm := castRow_cons _
    rw [hcast, hcast]
    change rowJoin (signed A a :: signed A b :: L.map (signed A)) (M.map (signed A)) ≫
        signedObj (signed A a) ◁ castRow _ ≫ (endChange g a ⊗ₘ listChange g (b :: L ++ M)) =
      ((endChange g a ⊗ₘ listChange g (b :: L)) ⊗ₘ listChange g M) ≫
        rowJoin (signed B a :: signed B b :: L.map (signed B)) (M.map (signed B)) ≫
          signedObj (signed B a) ◁ castRow _
    rw [rowJoin_cons_cons, rowJoin_cons_cons]
    have h := whisker_aux (endChange g a) (rowJoin_comp_listChange (b :: L) M)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
    exact (associator_naturality_assoc _ _ _ _).symm.trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)

theorem whiskerLeft_castRow_comp_rowJoin (L : List (V × Bool)) {K K' : List (V × Bool)}
    (h : K = K') : RibbonDiagramB.obj (listRow L) ◁ castRow h ≫ rowJoin L K' =
      rowJoin L K ≫ castRow (congrArg (L ++ ·) h) := by
  subst h
  simp

/-- The change of the ends of three rows side by side. -/
theorem rowJoin_rowJoin_comp_listChange (L M R : List (P × Bool)) :
    RibbonDiagramB.obj (listRow (L.map (signed A))) ◁
          rowJoin (M.map (signed A)) (R.map (signed A)) ≫
        rowJoin (L.map (signed A)) (M.map (signed A) ++ R.map (signed A)) ≫
          castRow (by simp) ≫ listChange g (L ++ (M ++ R)) =
      (listChange g L ⊗ₘ (listChange g M ⊗ₘ listChange g R)) ≫
        RibbonDiagramB.obj (listRow (L.map (signed B))) ◁
            rowJoin (M.map (signed B)) (R.map (signed B)) ≫
          rowJoin (L.map (signed B)) (M.map (signed B) ++ R.map (signed B)) ≫
            castRow (by simp) := by
  have split (C : P → V) : rowJoin (L.map (signed C)) (M.map (signed C) ++ R.map (signed C)) ≫
      castRow (K' := (L ++ (M ++ R)).map (signed C)) (by simp) =
        RibbonDiagramB.obj (listRow (L.map (signed C))) ◁ castRow List.map_append.symm ≫
          rowJoin (L.map (signed C)) ((M ++ R).map (signed C)) ≫
            castRow List.map_append.symm := by
    rw [reassoc_of% whiskerLeft_castRow_comp_rowJoin (L.map (signed C))
      (List.map_append (f := signed C) (l₁ := M) (l₂ := R)).symm, eqToHom_trans]
  rw [reassoc_of% split A, rowJoin_comp_listChange, split B]
  simpa only [Category.assoc] using congrArg (· ≫ rowJoin (L.map (signed B))
    ((M ++ R).map (signed B)) ≫ castRow List.map_append.symm)
      (whisker_aux (listChange g L) (rowJoin_comp_listChange g M R))

/-- The change of the ends of a row whose entries are those of a list. -/
def rowChange (K : List (P × Bool)) {KA KB : List (V × Bool)} (hA : KA = K.map (signed A))
    (hB : KB = K.map (signed B)) :
    RibbonDiagramB.obj (listRow KA) ⟶ RibbonDiagramB.obj (listRow KB) :=
  castRow hA ≫ listChange g K ≫ castRow hB.symm

/-- The coevaluation is natural in isomorphisms. -/
theorem coevaluation_comp_change (p : P) :
    η_ (A p) (A p)ᘁ ≫ ((g p).hom ⊗ₘ (g p).invᘁ) = η_ (B p) (B p)ᘁ := by
  rw [tensorHom_def', coevaluation_comp_rightAdjointMate_assoc, ← comp_whiskerRight]
  simp

/-- The evaluation is natural in isomorphisms. -/
theorem change_comp_evaluation (p : P) :
    ((g p).invᘁ ⊗ₘ (g p).hom) ≫ ε_ (B p) (B p)ᘁ = ε_ (A p) (A p)ᘁ := by
  rw [tensorHom_def', Category.assoc, rightAdjointMate_comp_evaluation, ← whiskerLeft_comp_assoc]
  simp

variable [BraidedCategory V] (θ : TensorCat.RibbonStructure V)

/-- The value of a ribbon graph between two rows. -/
def rowValue {K K' : List (V × Bool)} (f : graphRow K ⟶ graphRow K') :
    RibbonDiagramB.obj (listRow K) ⟶ RibbonDiagramB.obj (listRow K') :=
  θ.tangleCalculus.map f

theorem rowValue_slice {K K' L R M M' : List (V × Bool)} (f : graphRow M ⟶ graphRow M')
    (hK : K = L ++ (M ++ R)) (hK' : K' = L ++ (M' ++ R)) :
    RibbonDiagramB.obj (listRow L) ◁ rowJoin M R ≫ rowJoin L (M ++ R) ≫ castRow hK.symm ≫
        rowValue θ (slice f hK hK') =
      RibbonDiagramB.obj (listRow L) ◁ (rowValue θ f ▷ RibbonDiagramB.obj (listRow R)) ≫
        RibbonDiagramB.obj (listRow L) ◁ rowJoin M' R ≫ rowJoin L (M' ++ R) ≫
          castRow hK'.symm := by
  obtain ⟨T, rfl⟩ := GraphCat.Hom.mk_surjective f
  exact map_slice θ T hK hK'

instance isIso_rowJoin (X Y : List (V × Bool)) : IsIso (rowJoin X Y) := by
  have : IsIso (joinRow X Y) := IsIso.of_groupoid _
  exact inferInstanceAs (IsIso ((FreeMonoidalCategory.project signedObj).map (joinRow X Y)))

/-- A slice is natural in the colours if its crossing, cup or cap is. -/
theorem rowValue_slice_comp_rowChange {L M M' R K K' : List (P × Bool)}
    {fA : graphRow (M.map (signed A)) ⟶ graphRow (M'.map (signed A))}
    {fB : graphRow (M.map (signed B)) ⟶ graphRow (M'.map (signed B))}
    (hf : rowValue θ fA ≫ listChange g M' = listChange g M ≫ rowValue θ fB)
    {KA KA' LA RA KB KB' LB RB : List (V × Bool)} (h : K = L ++ (M ++ R))
    (h' : K' = L ++ (M' ++ R)) (hLA : LA = L.map (signed A)) (hRA : RA = R.map (signed A))
    (hLB : LB = L.map (signed B)) (hRB : RB = R.map (signed B)) (hA : KA = K.map (signed A))
    (hA' : KA' = K'.map (signed A)) (hB : KB = K.map (signed B)) (hB' : KB' = K'.map (signed B))
    (hKA : KA = LA ++ (M.map (signed A) ++ RA)) (hKA' : KA' = LA ++ (M'.map (signed A) ++ RA))
    (hKB : KB = LB ++ (M.map (signed B) ++ RB)) (hKB' : KB' = LB ++ (M'.map (signed B) ++ RB)) :
    rowValue θ (slice fA hKA hKA') ≫ rowChange g K' hA' hB' =
      rowChange g K hA hB ≫ rowValue θ (slice fB hKB hKB') := by
  subst hLA hRA hLB hRB h h'
  have eA := rowValue_slice θ fA hKA hKA'
  have eB := rowValue_slice θ fB hKB hKB'
  have cM := rowJoin_rowJoin_comp_listChange g L M R
  have cM' := rowJoin_rowJoin_comp_listChange g L M' R
  rw [← cancel_epi (castRow hKA.symm), ← cancel_epi (rowJoin (L.map (signed A))
    (M.map (signed A) ++ R.map (signed A))), ← cancel_epi (RibbonDiagramB.obj (listRow
      (L.map (signed A))) ◁ rowJoin (M.map (signed A)) (R.map (signed A)))]
  have hf' : RibbonDiagramB.obj (listRow (L.map (signed A))) ◁
        (rowValue θ fA ▷ RibbonDiagramB.obj (listRow (R.map (signed A)))) ≫
          (listChange g L ⊗ₘ (listChange g M' ⊗ₘ listChange g R)) =
      (listChange g L ⊗ₘ (listChange g M ⊗ₘ listChange g R)) ≫
        RibbonDiagramB.obj (listRow (L.map (signed B))) ◁
          (rowValue θ fB ▷ RibbonDiagramB.obj (listRow (R.map (signed B)))) := by
    simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, hf, Category.id_comp,
      Category.comp_id]
  simp only [rowChange, Category.assoc, eqToHom_trans_assoc]
  rw [reassoc_of% eA, eqToHom_trans_assoc, reassoc_of% cM', reassoc_of% hf', reassoc_of% cM,
    eqToHom_trans, eqToHom_trans_assoc, eB]

/-- A cup is natural in the colours. -/
theorem rowValue_cupClass (p : P) (b : Bool) :
    rowValue θ (cupClass (A p) b) ≫ listChange g [(p, !b), (p, b)] =
      listChange g [] ≫ rowValue θ (cupClass (B p) b) := by
  cases b with
  | false =>
    change η_ (A p) (A p)ᘁ ≫ ((g p).hom ⊗ₘ (g p).invᘁ) = 𝟙 (𝟙_ V) ≫ η_ (B p) (B p)ᘁ
    rw [coevaluation_comp_change, Category.id_comp]
  | true =>
    change (η_ (A p) (A p)ᘁ ≫ (β_ (A p)ᘁ (A p)).inv ≫ (𝟙 (A p)ᘁ ⊗ₘ θ.twist.inv.app (A p))) ≫
        ((g p).invᘁ ⊗ₘ (g p).hom) =
      𝟙 (𝟙_ V) ≫ η_ (B p) (B p)ᘁ ≫ (β_ (B p)ᘁ (B p)).inv ≫
        (𝟙 (B p)ᘁ ⊗ₘ θ.twist.inv.app (B p))
    have h : θ.twist.inv.app (A p) ≫ (g p).hom = (g p).hom ≫ θ.twist.inv.app (B p) :=
      (θ.twist.inv.naturality (g p).hom).symm
    rw [← coevaluation_comp_change g p]
    simp only [Category.assoc, Category.id_comp, tensorHom_comp_tensorHom, h]
    rw [BraidedCategory.braiding_inv_naturality_assoc, tensorHom_comp_tensorHom, Category.comp_id]

/-- A cap is natural in the colours. -/
theorem rowValue_capClass (p : P) (b : Bool) :
    rowValue θ (capClass (A p) b) ≫ listChange g [] =
      listChange g [(p, !b), (p, b)] ≫ rowValue θ (capClass (B p) b) := by
  cases b with
  | true =>
    change ε_ (A p) (A p)ᘁ ≫ 𝟙 (𝟙_ V) = ((g p).invᘁ ⊗ₘ (g p).hom) ≫ ε_ (B p) (B p)ᘁ
    rw [change_comp_evaluation, Category.comp_id]
  | false =>
    change ((θ.twist.hom.app (A p) ⊗ₘ 𝟙 (A p)ᘁ) ≫ (β_ (A p) (A p)ᘁ).hom ≫ ε_ (A p) (A p)ᘁ) ≫
        𝟙 (𝟙_ V) =
      ((g p).hom ⊗ₘ (g p).invᘁ) ≫ (θ.twist.hom.app (B p) ⊗ₘ 𝟙 (B p)ᘁ) ≫
        (β_ (B p) (B p)ᘁ).hom ≫ ε_ (B p) (B p)ᘁ
    have h : (g p).hom ≫ θ.twist.hom.app (B p) = θ.twist.hom.app (A p) ≫ (g p).hom :=
      θ.twist.hom.naturality (g p).hom
    rw [← change_comp_evaluation g p, ← BraidedCategory.braiding_naturality_assoc]
    simp only [tensorHom_comp_tensorHom_assoc, h, Category.assoc]
    simp

/-- A crossing is natural in the colours. -/
theorem rowValue_crossing (x y : P × Bool) :
    rowValue θ (K := [signed A x, signed A y]) (K' := [signed A y, signed A x])
        (GraphCat.homMk (crossing (.of (signed A x)) (.of (signed A y)))) ≫
          listChange g [y, x] =
      listChange g [x, y] ≫ rowValue θ (K := [signed B x, signed B y])
        (K' := [signed B y, signed B x])
          (GraphCat.homMk (crossing (.of (signed B x)) (.of (signed B y)))) :=
  (BraidedCategory.braiding_naturality (endChange g x) (endChange g y)).symm

/-- An inverse crossing is natural in the colours. -/
theorem rowValue_crossingInv (x y : P × Bool) :
    rowValue θ (K := [signed A y, signed A x]) (K' := [signed A x, signed A y])
        (GraphCat.homMk (crossingInv (.of (signed A x)) (.of (signed A y)))) ≫
          listChange g [x, y] =
      listChange g [y, x] ≫ rowValue θ (K := [signed B y, signed B x])
        (K' := [signed B x, signed B y])
          (GraphCat.homMk (crossingInv (.of (signed B x)) (.of (signed B y)))) :=
  (BraidedCategory.braiding_inv_naturality (endChange g y) (endChange g x)).symm

variable {n m : ℕ}

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V] in
theorem rowList_eq_map_signed (C : P → V) (r : Fin n → P × Bool) :
    rowList C r = (rowList id r).map (signed C) :=
  (List.map_ofFn (f := fun a => signed id (r (Fin.rev a))) (g := signed C)).symm

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V] in
theorem take_rowList (C : P → V) (r : Fin n → P × Bool) (p : ℕ) :
    (rowList C r).take p = ((rowList id r).take p).map (signed C) := by
  rw [rowList_eq_map_signed, List.map_take]

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V] in
theorem drop_rowList (C : P → V) (r : Fin n → P × Bool) (p : ℕ) :
    (rowList C r).drop p = ((rowList id r).drop p).map (signed C) := by
  rw [rowList_eq_map_signed, List.map_drop]

/-- A row around the two strands of a crossing. -/
private theorem rowList_eq_append_crossing (r : Fin n → P × Bool) (i : Fin (n - 1)) :
    rowList id r = (rowList id r).take (n - 2 - i) ++
      ([r (KLRAlgebra.hi i), r (KLRAlgebra.lo i)] ++ (rowList id r).drop (n - 2 - i + 2)) := by
  have := i.isLt
  refine rowList_eq_append id r (n - 2 - i) _ _ ?_ ?_
  · change (i : ℕ) + 1 + (n - 2 - i) + 1 = n
    omega
  · change (i : ℕ) + (n - 2 - i) + 2 = n
    omega

/-- A row around the two ends of a cup or a cap. -/
private theorem rowList_eq_append_arc (r : Fin (n + 2) → P × Bool) (j : Fin (n + 1))
    (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) :
    rowList id r = (rowList id r).take (n - j) ++
      ([((r j.castSucc).1, !(r j.castSucc).2), ((r j.castSucc).1, (r j.castSucc).2)] ++
        (rowList id r).drop (n - j + 2)) := by
  have := j.isLt
  refine (rowList_eq_append id r (n - j) j.succ j.castSucc ?_ ?_).trans (by rw [h]; rfl) <;>
    simp <;> omega

/-- The change of the ends of a row. -/
def endsChange (r : Fin n → P × Bool) :
    θ.tangleCalculus.obj (rowObj A r) ⟶ θ.tangleCalculus.obj (rowObj B r) :=
  rowChange g (rowList id r) (rowList_eq_map_signed A r) (rowList_eq_map_signed B r)

/-- A diagram is natural in the colours if its first slice and the rest are. -/
theorem map_comp_comp_endsChange {q : ℕ} {r : Fin n → P × Bool} {s : Fin m → P × Bool}
    {t : Fin q → P × Bool} {fA : rowObj A r ⟶ rowObj A s} {hA : rowObj A s ⟶ rowObj A t}
    {fB : rowObj B r ⟶ rowObj B s} {hB : rowObj B s ⟶ rowObj B t}
    (hf : θ.tangleCalculus.map fA ≫ endsChange g θ s = endsChange g θ r ≫ θ.tangleCalculus.map fB)
    (hh : θ.tangleCalculus.map hA ≫ endsChange g θ t =
      endsChange g θ s ≫ θ.tangleCalculus.map hB) :
    θ.tangleCalculus.map (fA ≫ hA) ≫ endsChange g θ t =
      endsChange g θ r ≫ θ.tangleCalculus.map (fB ≫ hB) := by
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, hh, reassoc_of% hf]

/-- **The value of a diagram is natural in the colours.** -/
theorem Diagram.map_tangleClass_comp_endsChange {r : Fin n → P × Bool} {s : Fin m → P × Bool}
    (T : Diagram r s) :
    θ.tangleCalculus.map (T.tangleClass A) ≫ endsChange g θ s =
      endsChange g θ r ≫ θ.tangleCalculus.map (T.tangleClass B) := by
  induction T with
  | nil r =>
    rw [tangleClass, tangleClass, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
  | @positive n m r s i T ih =>
    exact map_comp_comp_endsChange g θ (rowValue_slice_comp_rowChange g θ
      (M := [r (KLRAlgebra.hi i), r (KLRAlgebra.lo i)])
      (M' := [r (KLRAlgebra.lo i), r (KLRAlgebra.hi i)]) (rowValue_crossing g θ _ _)
      (rowList_eq_append_crossing r i) (rowList_crossingPerm id r i)
      (take_rowList ..) (drop_rowList ..) (take_rowList ..) (drop_rowList ..) _ _ _ _ _ _ _ _) ih
  | @negative n m r s i T ih =>
    exact map_comp_comp_endsChange g θ (rowValue_slice_comp_rowChange g θ
      (M := [r (KLRAlgebra.lo i), r (KLRAlgebra.hi i)])
      (M' := [r (KLRAlgebra.hi i), r (KLRAlgebra.lo i)]) (rowValue_crossingInv g θ _ _)
      (rowList_crossingPerm id r i) (rowList_eq_append_crossing r i)
      (take_rowList ..) (drop_rowList ..) (take_rowList ..) (drop_rowList ..) _ _ _ _ _ _ _ _) ih
  | @cup n m r s j h T ih =>
    exact map_comp_comp_endsChange g θ (rowValue_slice_comp_rowChange g θ (M := [])
      (M' := [((r j.castSucc).1, !(r j.castSucc).2), ((r j.castSucc).1, (r j.castSucc).2)])
      (rowValue_cupClass g θ _ _) (rowList_gapSkip id r j) (rowList_eq_append_arc r j h)
      (take_rowList ..) (drop_rowList ..) (take_rowList ..) (drop_rowList ..) _ _ _ _ _ _ _ _) ih
  | @cap n m r s j h T ih =>
    exact map_comp_comp_endsChange g θ (rowValue_slice_comp_rowChange g θ
      (M := [((r j.castSucc).1, !(r j.castSucc).2), ((r j.castSucc).1, (r j.castSucc).2)])
      (M' := []) (rowValue_capClass g θ _ _) (rowList_eq_append_arc r j h) (rowList_gapSkip id r j)
      (take_rowList ..) (drop_rowList ..) (take_rowList ..) (drop_rowList ..) _ _ _ _ _ _ _ _) ih

/-- **The value of a link depends on the objects of its colours only up to isomorphism.** -/
theorem Diagram.map_tangleClass_eq (hAB : ∀ p, Nonempty (A p ≅ B p)) {r s : Fin 0 → P × Bool}
    (L : Diagram r s) :
    (θ.tangleCalculus.map (L.tangleClass A) : 𝟙_ V ⟶ 𝟙_ V) =
      θ.tangleCalculus.map (L.tangleClass B) := by
  have h (r : Fin 0 → P × Bool) : endsChange (fun p => (hAB p).some) θ r = 𝟙 (𝟙_ V) := by
    change 𝟙 (𝟙_ V) ≫ 𝟙 (𝟙_ V) ≫ 𝟙 (𝟙_ V) = 𝟙 (𝟙_ V)
    simp
  have h' := L.map_tangleClass_comp_endsChange (fun p => (hAB p).some) θ
  rw [h, h] at h'
  exact (Category.comp_id _).symm.trans (h'.trans (Category.id_comp _))

end FoamCat.Webster
