/-
The value of a coloured tangle is dinatural in a string with both ends on the lower line.
-/
import Canon.Lemmas.Khovanov.TensorHom
import Canon.Lemmas.Tangle.Coloured.Naturality

/-!
# Morphisms slide along a string with both ends below

Let a string of a coloured tangle have both of its ends on the lower line.  A morphism between two
colours may be put at the first or at the last point of the string: the value of the tangle after
it is the same.  The ends of the string may be anywhere in the row of all end points.

## Main definitions

* `FurtherNotions.KirbyPair.rowMap`: a row of morphisms between the letters of two words.

## Main results

* `FurtherNotions.KirbyPair.rowMap_comp_cval`: a morphism slides along a string.
-/

universe v u w

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat TangleB TangleB.RibbonCat

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon

noncomputable section

namespace FurtherNotions.KirbyPair

/-- A row of morphisms between the letters of two words that are read off one list. -/
def rowMap {ι L : Type*} {D : Type u} [Category.{v} D] [MonoidalCategory D] (o : L → D)
    {g g' : ι → L} (f : ∀ i, o (g i) ⟶ o (g' i)) :
    ∀ l : List ι, listObj o (l.map g) ⟶ listObj o (l.map g')
  | [] => 𝟙 _
  | i :: l => f i ⊗ₘ rowMap o f l

/-- Families of morphisms that agree on the letters of a list give the same row of morphisms. -/
theorem rowMap_congr {ι L : Type*} {D : Type u} [Category.{v} D] [MonoidalCategory D] (o : L → D)
    {g g' : ι → L} {f f' : ∀ i, o (g i) ⟶ o (g' i)} {l : List ι} (h : ∀ i ∈ l, f i = f' i) :
    rowMap o f l = rowMap o f' l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact congrArg₂ (· ⊗ₘ ·) (h i List.mem_cons_self)
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- The sign of one morphism of a row is the sign of the row. -/
theorem rowMap_neg {ι L : Type*} {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D]
    [MonoidalPreadditive D] (o : L → D) {g g' : ι → L} {f f' : ∀ i, o (g i) ⟶ o (g' i)} {i₀ : ι}
    (h₀ : f i₀ = -f' i₀) {l : List ι} (hl : l.Nodup) (hi : i₀ ∈ l) (h : ∀ i, i ≠ i₀ → f i = f' i) :
    rowMap o f l = -rowMap o f' l := by
  induction l with
  | nil => simp at hi
  | cons i l ih =>
    obtain ⟨hil, hl⟩ := List.nodup_cons.1 hl
    by_cases hii : i = i₀
    · subst hii
      have e : rowMap o f l = rowMap o f' l := rowMap_congr o fun j hj => h j fun e => hil (e ▸ hj)
      change f i ⊗ₘ _ = -(f' i ⊗ₘ _)
      rw [h₀, e, KhovanovB.neg_tensorHom]
    · change f i ⊗ₘ _ = -(f' i ⊗ₘ _)
      rw [h i hii, ih hl ((List.mem_cons.1 hi).resolve_left (Ne.symm hii)), KhovanovB.tensorHom_neg]

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C]

section Member

variable {ι : Type*} (U : Mat_ C) (γ : ι → U.ι) (s : ι → Bool)

/-- The member of the image of a sign word that is given by a choice of a member of `U` for every
letter. -/
def member : ∀ l : List ι, (listObj (valuationObj U) (l.map s)).ι
  | [] => PUnit.unit
  | i :: l => (letterOf U (s i) (γ i), member l)

/-- The colours of the chosen member of a sign word are the chosen colours of its letters. -/
theorem memberColours_member (l : List ι) :
    memberColours U (l.map s) (member U γ s l) = l.map γ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact (memberColours_cons U (s i) (l.map s) _).trans
      (congrArg₂ (· :: ·) (letterColour_letterOf U (s i) (γ i)) ih)

/-- The word of the chosen member of a sign word has the chosen colours and the given signs. -/
theorem memberWord_member (l : List ι) :
    memberWord U (l.map s) (member U γ s l) = l.map fun i => (U.X (γ i), s i) := by
  refine (memberWord_eq_iff U).2 ⟨?_, ?_⟩
  · rw [memberColours_member, List.map_map, List.map_map]
    rfl
  · rw [List.map_map]
    rfl

variable {U γ s}

/-- The entry of a row of matrices of morphisms between two chosen members is the row of the entries
at its letters. -/
theorem listMap_member_heq {γ' : ι → U.ι} (E : ∀ s : Bool, valuationObj U s ⟶ valuationObj U s)
    {g g' : ι → C × Bool} (f : ∀ i, signedObj (g i) ⟶ signedObj (g' i)) {l : List ι}
    (hg : ∀ i ∈ l, (U.X (γ i), s i) = g i) (hg' : ∀ i ∈ l, (U.X (γ' i), s i) = g' i)
    (h : ∀ i ∈ l, HEq (E (s i) (letterOf U (s i) (γ i)) (letterOf U (s i) (γ' i))) (f i)) :
    HEq (listMap E (l.map s) (member U γ s l) (member U γ' s l)) (rowMap signedObj f l) := by
  induction l with
  | nil => exact heq_of_eq (Mat_.id_apply_self _ _)
  | cons i l ih =>
    have hl : ∀ (δ : ι → U.ι) (k : ι → C × Bool), (∀ j ∈ i :: l, (U.X (δ j), s j) = k j) →
        (listObj (valuationObj U) (l.map s)).X (member U δ s l) = listObj signedObj (l.map k) :=
      fun δ k hk => (listObj_X_eq_listObj_memberWord U _ _).trans (congrArg (listObj signedObj)
        ((memberWord_member U δ s l).trans
          (List.map_congr_left fun j hj => hk j (List.mem_cons_of_mem _ hj))))
    have hi : ∀ (c : U.ι) (x : C × Bool), (U.X c, s i) = x →
        (valuationObj U (s i)).X (letterOf U (s i) c) = signedObj x := by
      rintro c _ rfl
      cases s i <;> rfl
    exact tensorHom_heq (hi _ _ (hg i List.mem_cons_self)) (hi _ _ (hg' i List.mem_cons_self))
      (hl _ _ hg) (hl _ _ hg') (h i List.mem_cons_self)
      (ih (fun j hj => hg j (List.mem_cons_of_mem _ hj))
        (fun j hj => hg' j (List.mem_cons_of_mem _ hj))
        fun j hj => h j (List.mem_cons_of_mem _ hj))

end Member

omit [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C] in
/-- A sum of two composites that is zero stays zero when objects and morphisms are replaced by equal
ones. -/
theorem comp_add_comp_eq_zero_of_heq {P Q Q' R P₁ Q₁ Q₁' R₁ : C} (hP : P = P₁) (hQ : Q = Q₁)
    (hQ' : Q' = Q₁') (hR : R = R₁) {p : P ⟶ Q} {q : Q ⟶ R} {p' : P ⟶ Q'} {q' : Q' ⟶ R}
    {p₁ : P₁ ⟶ Q₁} {q₁ : Q₁ ⟶ R₁} {p₁' : P₁ ⟶ Q₁'} {q₁' : Q₁' ⟶ R₁} (hp : HEq p p₁) (hq : HEq q q₁)
    (hp' : HEq p' p₁') (hq' : HEq q' q₁') (h : p ≫ q + p' ≫ q' = 0) :
    p₁ ≫ q₁ + p₁' ≫ q₁' = 0 := by
  subst hP hQ hQ' hR hp hq hp' hq'
  exact h

section Letters

variable {X Y : C} (h : X ⟶ Y)

/-- At a letter with the colour `X` for the sign `true` and the colour `Y` for the sign `false`: the
morphism `h : X ⟶ Y`, so that the colour becomes `Y` for both signs. -/
def toTarget : ∀ s : Bool, signedObj (cond s X Y, s) ⟶ signedObj (Y, s)
  | true => h
  | false => 𝟙 _

/-- At a letter with the colour `X` for the sign `true` and the colour `Y` for the sign `false`: the
dual of the morphism `h : X ⟶ Y`, so that the colour becomes `X` for both signs. -/
def toSource : ∀ s : Bool, signedObj (cond s X Y, s) ⟶ signedObj (X, s)
  | true => 𝟙 _
  | false => rightAdjointMate h

omit [Preadditive C] [MonoidalPreadditive C] in
/-- For an equality of colours `toTarget` is an identity. -/
theorem toTarget_eqToHom_heq (e : X = Y) (s : Bool) :
    HEq (toTarget (eqToHom e) s) (𝟙 (signedObj (X, s))) := by
  subst e
  cases s <;> rfl

omit [Preadditive C] [MonoidalPreadditive C] in
/-- For an equality of colours `toSource` is an identity. -/
theorem toSource_eqToHom_heq (e : X = Y) (s : Bool) :
    HEq (toSource (eqToHom e) s) (𝟙 (signedObj (X, s))) := by
  subst e
  cases s
  · exact heq_of_eq rightAdjointMate_id
  · rfl

/-- The dual of the negative of a morphism is the negative of its dual. -/
theorem rightAdjointMate_neg :
    (rightAdjointMate (-h) : (Yᘁ : C) ⟶ (Xᘁ : C)) = -rightAdjointMate h := by
  have hl : ∀ {A B : C} (P : C) (a : A ⟶ B), P ◁ (-a) = -(P ◁ a) := fun P a =>
    (tensorLeft P).map_neg
  have hr : ∀ {A B : C} (P : C) (a : A ⟶ B), (-a) ▷ P = -(a ▷ P) := fun P a =>
    (tensorRight P).map_neg
  simp [rightAdjointMate, hl, hr]

end Letters

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {v w : List Bool}
  {f : FramedHom v w} {a c : ℕ} {T : FramedTangleB a c}

/-- **A morphism slides along a string** with both ends on the lower line. -/
theorem rowMap_comp_cval (hc : f.NoCircles) (hT : f.IsClassOf T) {X Y : Fin a → C}
    (h : ∀ i, X i ⟶ Y i) {β : Fin a}
    (hβ : ∀ e, (β, e) ∈ T.toTangleB.faceEnds false)
    (hne : ∀ i, i ≠ β → ∃ e : X i = Y i, h i = eqToHom e) {r : List (C × Bool)}
    (hr : T.toTangleB.colWord X true = r) :
    rowMap signedObj (g := fun e => (cond (T.toTangleB.endSign e) (X e.1) (Y e.1),
        T.toTangleB.endSign e)) (g' := fun e => (Y e.1, T.toTangleB.endSign e))
        (fun e => toTarget (h e.1) (T.toTangleB.endSign e)) (T.toTangleB.faceEnds false) ≫
          f.cval hθ (T.toTangleB.colWord Y false) r =
      rowMap signedObj (g := fun e => (cond (T.toTangleB.endSign e) (X e.1) (Y e.1),
        T.toTangleB.endSign e)) (g' := fun e => (X e.1, T.toTangleB.endSign e))
        (fun e => toSource (h e.1) (T.toTangleB.endSign e)) (T.toTangleB.faceEnds false) ≫
          f.cval hθ (T.toTangleB.colWord X false) r := by
  classical
  have hv : v = (T.toTangleB.faceEnds false).map T.toTangleB.endSign := by
    have := T.toTangleB.colWord_map_snd X false
    rw [TangleB.colWord, List.map_map] at this
    exact hT.1.1.symm.trans this.symm
  have hw : w = (T.toTangleB.faceEnds true).map T.toTangleB.endSign := by
    have := T.toTangleB.colWord_map_snd X true
    rw [TangleB.colWord, List.map_map] at this
    exact hT.1.2.symm.trans this.symm
  subst hv hw hr
  let U : Mat_ C := ⟨Option (Fin a), fun o => o.elim (Y β) X⟩
  let x : U.ι := some β
  let y : U.ι := none
  have hxy : x ≠ y := Option.some_ne_none β
  let g : U.X x ⟶ U.X y := h β
  let φ := Mat_.unipotent U hxy g
  let s := T.toTangleB.endSign
  let L := T.toTangleB.faceEnds false
  let K := T.toTangleB.faceEnds true
  have hs : ∀ e, s (β, e) = e := fun e => by
    have ht : ¬ T.toTangleB.IsTopEnd (β, e) := fun h' =>
      Bool.noConfusion (((T.toTangleB.mem_faceEnds false _).1 (hβ e)).1 h')
    simp [s, TangleB.endSign, ht]
  have hK : ∀ e ∈ K, e.1 ≠ β := by
    rintro ⟨i, e⟩ he rfl
    exact Bool.noConfusion (((T.toTangleB.mem_faceEnds false _).1 (hβ e)).1
      (((T.toTangleB.mem_faceEnds true _).1 he).2 rfl))
  let γ : Fin a × Bool → U.ι := fun e => if e.1 = β ∧ s e = false then y else some e.1
  let γX : Fin a × Bool → U.ι := fun e => some e.1
  let γY : Fin a × Bool → U.ι := fun e => if e.1 = β then y else some e.1
  let k := member U γX s K
  obtain ⟨m, hm⟩ : ∃ m, m = FT.wordHom (v := ofList (L.map s)) (w := ofList (K.map s)) f :=
    ⟨_, rfl⟩
  have hreal : FramedHom.stacking.real m = f := hm ▸ FramedHom.real_wordHom f
  have nat : evalMat hθ U m ≫ listMap (autLetter φ) _ = listMap (autLetter φ) _ ≫ evalMat hθ U m :=
    eval_map_comp_listMap_autLetter (Mat_.isRibbon_twist hθ) U φ m
  have hadm : ∀ {i : (listObj (valuationObj U) (L.map s)).ι}
      {k : (listObj (valuationObj U) (K.map s)).ι}, evalMat hθ U m i k ≠ 0 →
      ∃ col : Fin a → U.ι, L.map (fun e => col e.1) = memberColours U _ i ∧
        K.map (fun e => col e.1) = memberColours U _ k := fun h' => by
    have h₁ := evalMat_apply_ne_zero FramedHom.stacking U hθ m h'
    rw [hreal] at h₁
    obtain ⟨col, h₁, h₂⟩ := (hT.admits_iff.1 h₁).exists_colWord
    rw [TangleB.colWord_map_fst] at h₁ h₂
    exact ⟨col, h₁, h₂⟩
  have hk : ∀ {j : (listObj (valuationObj U) (K.map s)).ι}, listMap (autLetter φ) _ j k ≠ 0 →
      j = k := fun {j} h' => by
    have h₁ := listMap_autLetter_unipotent_apply_ne_zero hxy g _ h'
    rw [memberColours_member] at h₁
    refine memberColours_injective U _ ?_
    rw [memberColours_member]
    generalize memberColours U _ j = c at h₁
    rw [List.forall₂_map_right_iff] at h₁
    refine List.ext_getElem (by rw [h₁.length_eq, List.length_map]) fun n h₂ h₃ => ?_
    rw [List.getElem_map]
    rw [List.length_map] at h₃
    have h₄ := h₁.get h₂ h₃
    have h₅ := hK _ (List.getElem_mem h₃)
    rcases h₄ with h₄ | ⟨-, h₄⟩ | ⟨-, h₄⟩
    · exact h₄
    · exact absurd h₄ (Option.some_ne_none _)
    · exact absurd (Option.some_injective _ h₄) h₅
  have hL : evalMat hθ U m (member U γ s L) k = 0 := by
    by_contra h'
    obtain ⟨col, h₁, -⟩ := hadm h'
    rw [memberColours_member] at h₁
    have h₂ := fun e => List.map_inj_left.1 h₁ (β, e) (hβ e)
    have h₃ := (h₂ true).symm.trans (h₂ false)
    simp only [γ, hs] at h₃
    exact hxy h₃
  have hj : ∀ {j : (listObj (valuationObj U) (L.map s)).ι},
      listMap (autLetter φ) _ (member U γ s L) j ≠ 0 → evalMat hθ U m j k ≠ 0 →
      j = member U γX s L ∨ j = member U γY s L := fun {j} h₁ h₂ => by
    obtain ⟨col, h₂, h₃⟩ := hadm h₂
    replace h₁ := listMap_autLetter_unipotent_apply_ne_zero hxy g _ h₁
    rw [memberColours_member, ← h₂, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
      List.forall₂_same] at h₁
    have h₄ : ∀ e ∈ L, e.1 ≠ β → col e.1 = some e.1 := fun e he hne => by
      have h₄ := h₁ e he
      simp only [γ, hne, false_and, if_false] at h₄
      rcases h₄ with h₄ | ⟨h₄, -⟩ | ⟨h₄, -⟩
      · exact h₄.symm
      · exact absurd (Option.some_injective _ h₄) hne
      · exact absurd h₄ (Option.some_ne_none _)
    have h₅ : col β = x ∨ col β = y := by
      have h₅ := h₁ (β, true) (hβ true)
      simp only [γ, hs] at h₅
      rcases h₅ with h₅ | ⟨-, h₅⟩ | ⟨-, h₅⟩
      · exact Or.inl h₅.symm
      · exact Or.inr h₅
      · exact Or.inl h₅
    rcases h₅ with h₅ | h₅
    · refine Or.inl (memberColours_injective U _ ?_)
      rw [memberColours_member, ← h₂]
      refine List.map_congr_left fun e he => ?_
      by_cases heβ : e.1 = β
      · rw [heβ, h₅]
        exact congrArg some heβ.symm
      · exact h₄ e he heβ
    · refine Or.inr (memberColours_injective U _ ?_)
      rw [memberColours_member, ← h₂]
      refine List.map_congr_left fun e he => ?_
      by_cases heβ : e.1 = β
      · simp only [γY, heβ, h₅, if_true]
      · simp only [γY, heβ, if_false]
        exact h₄ e he heβ
  have hsum : listMap (autLetter φ) _ (member U γ s L) (member U γX s L) ≫
        evalMat hθ U m (member U γX s L) k +
      listMap (autLetter φ) _ (member U γ s L) (member U γY s L) ≫
        evalMat hθ U m (member U γY s L) k = 0 := by
    have hne' : member U γX s L ≠ member U γY s L := fun e => by
      have := congrArg (memberColours U _) e
      rw [memberColours_member, memberColours_member] at this
      have := List.map_inj_left.1 this (β, true) (hβ true)
      simp only [γX, γY, if_true] at this
      exact hxy this
    have e₁ : (evalMat hθ U m ≫ listMap (autLetter φ) _) (member U γ s L) k = 0 := by
      refine (Mat_.comp_apply_eq_of_forall_ne _ _ _ k k fun j hj' => ?_).trans ?_
      · by_contra h'
        exact hj' (hk fun e => h' (by rw [e, Limits.comp_zero]))
      · rw [hL, Limits.zero_comp]
    have e₂ : (listMap (autLetter φ) _ ≫ evalMat hθ U m) (member U γ s L) k =
        listMap (autLetter φ) _ (member U γ s L) (member U γX s L) ≫
            evalMat hθ U m (member U γX s L) k +
          listMap (autLetter φ) _ (member U γ s L) (member U γY s L) ≫
            evalMat hθ U m (member U γY s L) k := by
      rw [Mat_.comp_apply]
      refine Finset.sum_eq_add (member U γX s L) (member U γY s L) hne' (fun j _ hj' => ?_)
        (fun h => absurd (Finset.mem_univ _) h) fun h => absurd (Finset.mem_univ _) h
      by_contra h'
      rcases hj (fun e => h' (by rw [e, Limits.zero_comp]))
        (fun e => h' (by rw [e, Limits.comp_zero])) with e | e
      · exact hj'.1 e
      · exact hj'.2 e
    exact e₂.symm.trans ((congrArg (fun F => F (member U γ s L) k) nat).symm.trans e₁)
  have hwK : memberWord U _ k = T.toTangleB.colWord X true := memberWord_member U γX s K
  have hwX : memberWord U _ (member U γX s L) = T.toTangleB.colWord X false :=
    memberWord_member U γX s L
  have hYe : ∀ e : Fin a × Bool, (U.X (γY e), s e) = (Y e.1, s e) := fun e => by
    by_cases he : e.1 = β
    · simp only [γY, he, if_true]
      rfl
    · obtain ⟨h', -⟩ := hne e.1 he
      simp only [γY, he, if_false]
      exact congrArg (·, s e) h'
  have hwY : memberWord U _ (member U γY s L) = T.toTangleB.colWord Y false :=
    (memberWord_member U γY s L).trans (List.map_congr_left fun e _ => hYe e)
  have hU : Nonempty U.ι := ⟨x⟩
  have hval : ∀ {δ : Fin a × Bool → U.ι} {Z : List (C × Bool)} (col : Fin a → U.ι),
      (∀ e, col e.1 = δ e) → (∀ e ∈ K, col e.1 = γX e) → memberWord U _ (member U δ s L) = Z →
      HEq (f.cval hθ Z (T.toTangleB.colWord X true)) (evalMat hθ U m (member U δ s L) k) := by
    intro δ Z col hδ hδ' hZ
    have hA : f.Admits (memberColours U _ (member U δ s L)) (memberColours U _ k) := by
      have h' := hT.admits_iff.2 (T.toTangleB.admits_colWord col)
      rw [TangleB.colWord_map_fst, TangleB.colWord_map_fst] at h'
      rw [memberColours_member, memberColours_member]
      rw [List.map_congr_left hδ'] at h'
      rw [List.map_congr_left fun e _ => hδ e] at h'
      exact h'
    subst hm
    exact (heq_of_eq (FramedHom.cval_eq_entry hθ hc
      ⟨U, hU, member U δ s L, k, hZ, hwK, hA⟩)).trans (FramedHom.ColourSystem.entry_heq hθ _)
  have hmix : ∀ e ∈ L, (U.X (γ e), s e) = (cond (s e) (X e.1) (Y e.1), s e) := by
    rintro ⟨i, e⟩ -
    by_cases hi : i = β
    · subst hi
      simp only [γ, hs]
      cases e <;> rfl
    · obtain ⟨h', -⟩ := hne i hi
      simp only [γ, hi, false_and, if_false]
      refine congrArg (·, s (i, e)) ?_
      cases s (i, e)
      · exact h'
      · rfl
  have hid : ∀ (t : Bool) (c : U.ι), HEq (autLetter φ t (letterOf U t c) (letterOf U t c))
      (𝟙 (signedObj (U.X c, t))) := fun t c => by
    rw [autLetter_unipotent_apply_self hxy g]
    cases t <;> rfl
  have h₂ : HEq (listMap (autLetter φ) _ (member U γ s L) (member U γY s L))
      (rowMap signedObj (g := fun e => (cond (s e) (X e.1) (Y e.1), s e))
        (g' := fun e => (Y e.1, s e)) (fun e => toTarget (h e.1) (s e)) L) := by
    refine listMap_member_heq _ _ hmix (fun e _ => hYe e) ?_
    rintro ⟨i, e⟩ -
    by_cases hi : i = β
    · subst hi
      rw [show γY (i, e) = y from if_pos rfl]
      cases e
      · rw [show γ (i, false) = y from if_pos ⟨rfl, hs false⟩, hs false]
        exact hid false y
      · rw [show γ (i, true) = x from if_neg fun h => Bool.noConfusion ((hs true).symm.trans h.2),
          hs true]
        exact heq_of_eq (Mat_.unipotent_hom_apply U hxy g)
    · obtain ⟨h', h''⟩ := hne i hi
      rw [show γY (i, e) = some i from if_neg hi,
        show γ (i, e) = some i from if_neg fun h => hi h.1, h'']
      exact (hid _ (some i)).trans (toTarget_eqToHom_heq h' _).symm
  let f₁ : ∀ e : Fin a × Bool, signedObj (cond (s e) (X e.1) (Y e.1), s e) ⟶
    signedObj (X e.1, s e) := fun e =>
      if e = (β, false) then -toSource (h e.1) (s e) else toSource (h e.1) (s e)
  have h₁ : HEq (listMap (autLetter φ) _ (member U γ s L) (member U γX s L))
      (rowMap signedObj (g := fun e => (cond (s e) (X e.1) (Y e.1), s e))
        (g' := fun e => (X e.1, s e)) f₁ L) := by
    refine listMap_member_heq _ _ hmix (fun e _ => rfl) ?_
    rintro ⟨i, e⟩ -
    by_cases hi : i = β
    · subst hi
      cases e
      · rw [show γ (i, false) = y from if_pos ⟨rfl, hs false⟩,
          show f₁ (i, false) = -toSource (h i) (s (i, false)) from if_pos rfl, hs false]
        have hinv : φ.inv x y = -g := by
          change (𝟙 U : U ⟶ U) x y - Mat_.elementary U g x y = _
          rw [Mat_.id_apply_of_ne U x y hxy, Mat_.elementary_apply_self, zero_sub]
        exact heq_of_eq ((Mat_.rightAdjointMate_apply φ.inv y x).trans
          ((congrArg rightAdjointMate hinv).trans (rightAdjointMate_neg g)))
      · rw [show γ (i, true) = x from if_neg fun h => Bool.noConfusion ((hs true).symm.trans h.2),
          show f₁ (i, true) = toSource (h i) (s (i, true)) from if_neg fun h =>
            Bool.noConfusion (congrArg Prod.snd h), hs true]
        exact hid true x
    · obtain ⟨h', h''⟩ := hne i hi
      rw [show f₁ (i, e) = toSource (h i) (s (i, e)) from if_neg fun h =>
        hi (congrArg Prod.fst h), show γ (i, e) = some i from if_neg fun h => hi h.1, h'']
      exact (hid _ (some i)).trans (toSource_eqToHom_heq h' _).symm
  have hobj : ∀ {u : List Bool} {i : (listObj (valuationObj U) u).ι} {Z : List (C × Bool)},
      memberWord U u i = Z → (listObj (valuationObj U) u).X i = listObj signedObj Z :=
    fun h' => (listObj_X_eq_listObj_memberWord U _ _).trans (congrArg (listObj signedObj) h')
  have key := comp_add_comp_eq_zero_of_heq
    (hobj ((memberWord_member U γ s L).trans (List.map_congr_left hmix))) (hobj hwX) (hobj hwY)
    (hobj hwK) h₁ (hval some (fun _ => rfl) (fun _ _ => rfl) hwX).symm h₂
    (hval (fun i => if i = β then y else some i) (fun _ => rfl) (fun e he => if_neg (hK e he))
      hwY).symm hsum
  have hneg := rowMap_neg signedObj (f := f₁) (if_pos rfl) (T.toTangleB.nodup_faceEnds false)
    (hβ false) fun e he => if_neg he
  have fin : ∀ {P Q Q' R : C} {p p₁ : P ⟶ Q} {q : Q ⟶ R} {p' : P ⟶ Q'} {q' : Q' ⟶ R},
      p₁ = -p → p₁ ≫ q + p' ≫ q' = 0 → p' ≫ q' = p ≫ q := by
    rintro P Q Q' R p _ q p' q' rfl h'
    rw [Preadditive.neg_comp] at h'
    exact (neg_add_eq_zero.1 h').symm
  exact fin hneg key

end FurtherNotions.KirbyPair
