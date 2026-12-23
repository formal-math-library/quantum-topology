import Canon.Lemmas.RootSystem.BraidRelation
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# Words of the Weyl group on a set of vertices

A Cartan datum restricts to every set of vertices.  Let the vertices of the set have no edges to the
other vertices.  The letters of a word in this set form a word for the restricted datum; it acts on
the roots of the set as the whole word does, and it is a longest word when the whole word is one.

## Main definitions

* `FurtherTheorems.PointedHopf.restrictCartan`: the restricted Cartan datum.
* `FurtherTheorems.PointedHopf.subword`: the letters with a property.
* `FurtherTheorems.PointedHopf.subPos`: the position of a letter with the property among them.

## Main statements

* `FurtherTheorems.PointedHopf.isLongestWord_subword`: the letters of a longest word.
* `FurtherTheorems.PointedHopf.wordRoot_eq_mapDomain`: the roots of a word.
-/

noncomputable section

open QuantumGroup

namespace FurtherTheorems.PointedHopf

variable {ι : Type*}

section Restriction

variable (C : CartanDatum ι) (p : ι → Prop)

/-- The restriction of a Cartan datum to the vertices with a property. -/
@[simps] def restrictCartan : CartanDatum {i // p i} where
  cartan i j := C.cartan i j
  d i := C.d i
  cartan_diag i := C.cartan_diag i
  cartan_nonpos i j h := C.cartan_nonpos i j (Subtype.coe_injective.ne h)
  d_pos i := C.d_pos i
  symm i j := C.symm i j

/-- The restriction of a datum of finite type. -/
theorem isFiniteType_restrictCartan [Fintype ι] [DecidablePred p] (hC : C.IsFiniteType) :
    (restrictCartan C p).IsFiniteType := fun β hβ => by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ
  set γ : ι → ℤ := fun a => if h : p a then β ⟨a, h⟩ else 0 with hγ
  have hval : ∀ a : {i // p i}, γ a = β a := fun a => dif_pos a.2
  have hne : γ ≠ 0 := fun e => hβ (funext fun a => by rw [← hval a, e]; rfl)
  have hout : ∀ a, ¬p a → γ a = 0 := fun a ha => dif_neg ha
  have hsum : ∀ f : ι → ℤ, (∀ a, ¬p a → f a = 0) → ∑ a, f a = ∑ a : {i // p i}, f a :=
    fun f hf => by
      rw [← Finset.sum_filter_of_ne (p := p) fun a _ ha => of_not_not fun h' => ha (hf a h')]
      exact Finset.sum_subtype _ (by simp) f
  refine (hC γ hne).trans_le (le_of_eq ?_)
  rw [C.rootNorm_eq_sum, (restrictCartan C p).rootNorm_eq_sum,
    hsum _ fun a ha => Finset.sum_eq_zero fun b _ => by rw [hout a ha]; ring]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hsum _ fun b hb => by rw [hout b hb]; ring]
  exact Finset.sum_congr rfl fun b _ => by rw [hval, hval]; rfl

end Restriction

variable (p : ι → Prop) [DecidablePred p]

/-- The letters of a word with a property. -/
def subword (w : List ι) : List {i // p i} :=
  w.filterMap fun i => if h : p i then some ⟨i, h⟩ else none

@[simp]
theorem subword_nil : subword p [] = [] := rfl

/-- A first letter with the property stays. -/
theorem subword_cons_of_pos {i : ι} (h : p i) (w : List ι) :
    subword p (i :: w) = ⟨i, h⟩ :: subword p w :=
  List.filterMap_cons_some (dif_pos h)

/-- A first letter without the property is dropped. -/
theorem subword_cons_of_neg {i : ι} (h : ¬p i) (w : List ι) : subword p (i :: w) = subword p w :=
  List.filterMap_cons_none (dif_neg h)

/-- The letters of a concatenation. -/
theorem subword_append (u w : List ι) : subword p (u ++ w) = subword p u ++ subword p w :=
  List.filterMap_append

/-- The letters of a word in the letters with the property. -/
theorem subword_map_val (u : List {i // p i}) : subword p (u.map Subtype.val) = u := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.map_cons, subword_cons_of_pos p i.2, ih]

/-- The letters of a word without the property. -/
theorem subword_map_val_of_not {p' : ι → Prop} (h : ∀ i, p' i → ¬p i) (u : List {i // p' i}) :
    subword p (u.map Subtype.val) = [] := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.map_cons, subword_cons_of_neg p (h i i.2), ih]

/-- Every letter has the property or has it not. -/
theorem length_subword_add (w : List ι) :
    (subword p w).length + (subword (fun i => ¬p i) w).length = w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    by_cases h : p i
    · rw [subword_cons_of_pos p h, subword_cons_of_neg (fun i => ¬p i) (not_not.2 h),
        List.length_cons, List.length_cons]
      omega
    · rw [subword_cons_of_neg p h, subword_cons_of_pos (fun i => ¬p i) h, List.length_cons,
        List.length_cons]
      omega

variable {p} {w : List ι}

/-- A word splits at a letter with the property. -/
theorem subword_eq_append {r : Fin w.length} (h : p (w.get r)) :
    subword p w = subword p (w.take r) ++ ⟨w.get r, h⟩ :: subword p (w.drop (r + 1)) := by
  conv_lhs => rw [← List.take_append_drop r w, List.drop_eq_getElem_cons r.2, subword_append]
  exact congrArg _ (subword_cons_of_pos p h _)

/-- The position of a letter with the property among such letters. -/
def subPos (r : Fin w.length) (h : p (w.get r)) : Fin (subword p w).length :=
  ⟨(subword p (w.take r)).length, by
    rw [subword_eq_append h, List.length_append, List.length_cons]
    omega⟩

/-- The letter at the position. -/
theorem get_subPos (r : Fin w.length) (h : p (w.get r)) :
    (subword p w).get (subPos r h) = ⟨w.get r, h⟩ := by
  have e := subword_eq_append h
  rw [List.get_eq_getElem]
  simp only [subPos]
  rw [List.getElem_of_eq e, List.getElem_append_right le_rfl]
  simp

/-- The letters before the position. -/
theorem take_subPos (r : Fin w.length) (h : p (w.get r)) :
    (subword p w).take (subPos r h) = subword p (w.take r) :=
  (congrArg (List.take _) (subword_eq_append h)).trans List.take_left

/-- The positions of different letters are different. -/
theorem subPos_inj {r r' : Fin w.length} {h : p (w.get r)} {h' : p (w.get r')}
    (e : subPos r h = subPos r' h') : r = r' := by
  have key : ∀ {r r' : Fin w.length} (h : p (w.get r)), r < r' →
      (subword p (w.take r)).length < (subword p (w.take r')).length := by
    intro r r' h hr
    have h1 := ((List.take_prefix_take_left (l := w) (Nat.succ_le_of_lt hr)).filterMap
      fun i => if h : p i then some (⟨i, h⟩ : {i // p i}) else none).length_le
    refine Nat.lt_of_lt_of_le ?_ h1
    change _ < (subword p (w.take (r + 1))).length
    rw [List.take_succ_eq_append_getElem r.2, subword_append, List.length_append]
    exact Nat.lt_add_of_pos_right
      (Nat.lt_of_lt_of_eq Nat.one_pos (congrArg List.length (subword_cons_of_pos p h [])).symm)
  obtain hr | hr | hr := lt_trichotomy r r'
  · exact absurd (congrArg Fin.val e) (key h hr).ne
  · exact hr
  · exact absurd (congrArg Fin.val e) (key h' hr).ne'

/-- Every letter among those with the property has a position in the word. -/
theorem exists_subPos_eq (s : Fin (subword p w).length) :
    ∃ (r : Fin w.length) (h : p (w.get r)), subPos r h = s := by
  have key : ∀ (w : List ι) (s : ℕ), s < (subword p w).length →
      ∃ (r : ℕ) (hr : r < w.length), p w[r] ∧ (subword p (w.take r)).length = s := by
    intro w
    induction w with
    | nil => exact fun s hs => absurd hs (Nat.not_lt_zero s)
    | cons i w ih =>
      intro s hs
      by_cases hi : p i
      · obtain _ | s := s
        · exact ⟨0, Nat.succ_pos _, hi, rfl⟩
        · rw [subword_cons_of_pos p hi, List.length_cons, Nat.succ_lt_succ_iff] at hs
          obtain ⟨r, hr, h, e⟩ := ih s hs
          exact ⟨r + 1, Nat.succ_lt_succ hr, h, by
            rw [List.take_succ_cons, subword_cons_of_pos p hi, List.length_cons, e]⟩
      · rw [subword_cons_of_neg p hi] at hs
        obtain ⟨r, hr, h, e⟩ := ih s hs
        exact ⟨r + 1, Nat.succ_lt_succ hr, h, by
          rw [List.take_succ_cons, subword_cons_of_neg p hi, e]⟩
  obtain ⟨r, hr, h, e⟩ := key w s s.2
  exact ⟨⟨r, hr⟩, h, Fin.ext e⟩

section Weyl

variable {C : CartanDatum ι} (hp : ∀ i j, p i → ¬p j → C.cartan i j = 0)
include hp

omit [DecidablePred p] in
/-- The vertices without the property have no edges to the others. -/
theorem cartan_eq_zero_of_not (i j : ι) (hi : ¬p i) (hj : ¬¬p j) : C.cartan i j = 0 :=
  C.cartan_eq_zero_symm (hp j i (not_not.1 hj) hi)

/-- A word acts on the lattice of the vertices with the property by its letters there. -/
theorem wordProd_mapDomain (w : List ι) (μ : {i // p i} →₀ ℤ) :
    C.wordProd w (μ.mapDomain Subtype.val) =
      ((restrictCartan C p).wordProd (subword p w) μ).mapDomain Subtype.val := by
  have hs : ∀ (i : ι) (μ : {i // p i} →₀ ℤ), C.simpleCoroot i (μ.mapDomain Subtype.val) =
      if h : p i then (restrictCartan C p).simpleCoroot ⟨i, h⟩ μ else 0 := fun i μ => by
    induction μ using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [Finsupp.mapDomain_add, map_add, ha, hb]
      split_ifs <;> simp
    | single j n =>
      rw [Finsupp.mapDomain_single, C.simpleCoroot_single]
      split_ifs with h
      · rw [CartanDatum.simpleCoroot_single, restrictCartan_cartan]
      · rw [C.cartan_eq_zero_symm (hp j i j.2 h), mul_zero]
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [C.wordProd_cons, AddMonoidHom.comp_apply, ih, C.rootLatticeReflection_apply, hs]
    by_cases h : p i
    · rw [dif_pos h, subword_cons_of_pos p h, CartanDatum.wordProd_cons, AddMonoidHom.comp_apply,
        CartanDatum.rootLatticeReflection_apply, sub_eq_add_neg, sub_eq_add_neg,
        Finsupp.mapDomain_add, ← Finsupp.single_neg, ← Finsupp.single_neg,
        Finsupp.mapDomain_single]
    · rw [dif_neg h, subword_cons_of_neg p h, Finsupp.single_zero, sub_zero]

/-- The root at a position of a word. -/
theorem wordRoot_eq_mapDomain (r : Fin w.length) (h : p (w.get r)) : C.wordRoot w r =
    ((restrictCartan C p).wordRoot (subword p w) (subPos r h)).mapDomain Subtype.val := by
  rw [CartanDatum.wordRoot, CartanDatum.wordRoot, take_subPos, get_subPos,
    ← wordProd_mapDomain hp, Finsupp.mapDomain_single]

/-- Two words have the same product when their letters with the property and their letters without
it have. -/
theorem wordProd_eq_iff {w w' : List ι} : C.wordProd w = C.wordProd w' ↔
    (restrictCartan C p).wordProd (subword p w) = (restrictCartan C p).wordProd (subword p w') ∧
      (restrictCartan C fun i => ¬p i).wordProd (subword (fun i => ¬p i) w) =
        (restrictCartan C fun i => ¬p i).wordProd (subword (fun i => ¬p i) w') := by
  have h1 := wordProd_mapDomain hp
  have h2 := wordProd_mapDomain (p := fun i => ¬p i) (cartan_eq_zero_of_not hp)
  refine ⟨fun h => ⟨AddMonoidHom.ext fun μ => ?_, AddMonoidHom.ext fun μ => ?_⟩, fun h => ?_⟩
  · exact Finsupp.mapDomain_injective Subtype.val_injective (by rw [← h1, ← h1, h])
  · exact Finsupp.mapDomain_injective Subtype.val_injective (by rw [← h2, ← h2, h])
  · refine Finsupp.addHom_ext fun i n => ?_
    by_cases hi : p i
    · have e := h1 w (Finsupp.single ⟨i, hi⟩ n)
      rw [h.1, ← h1, Finsupp.mapDomain_single] at e
      exact e
    · have e := h2 w (Finsupp.single ⟨i, hi⟩ n)
      rw [h.2, ← h2, Finsupp.mapDomain_single] at e
      exact e

/-- The product of a word in the letters with the property and a word in the others. -/
theorem wordProd_eq_append_iff {w : List ι} {u : List {i // p i}} {v : List {i // ¬p i}} :
    C.wordProd w = C.wordProd (u.map Subtype.val ++ v.map Subtype.val) ↔
      (restrictCartan C p).wordProd (subword p w) = (restrictCartan C p).wordProd u ∧
        (restrictCartan C fun i => ¬p i).wordProd (subword (fun i => ¬p i) w) =
          (restrictCartan C fun i => ¬p i).wordProd v := by
  rw [wordProd_eq_iff hp, subword_append, subword_append, subword_map_val, subword_map_val,
    subword_map_val_of_not p (p' := fun i => ¬p i) fun _ h => h,
    subword_map_val_of_not (fun i => ¬p i) fun _ h => not_not.2 h, List.append_nil, List.nil_append]

/-- The letters with the property of a reduced word form a reduced word. -/
theorem isReducedWord_subword (hw : C.IsReducedWord w) :
    (restrictCartan C p).IsReducedWord (subword p w) := fun u hu => by
  have h := hw (u.map Subtype.val ++ (subword (fun i => ¬p i) w).map Subtype.val)
    ((wordProd_eq_append_iff hp).2 ⟨hu.symm, rfl⟩).symm
  rw [List.length_append, List.length_map, List.length_map, ← length_subword_add p w] at h
  omega

/-- **The letters with the property of a longest word form a longest word.** -/
theorem isLongestWord_subword (hw : C.IsLongestWord w) :
    (restrictCartan C p).IsLongestWord (subword p w) := by
  refine ⟨isReducedWord_subword hp hw.1, fun u hu => ?_⟩
  have hw' := isReducedWord_subword (p := fun i => ¬p i) (cartan_eq_zero_of_not hp) hw.1
  have h := hw.2 (u.map Subtype.val ++ (subword (fun i => ¬p i) w).map Subtype.val) fun x hx => by
    have hx' := (wordProd_eq_append_iff hp).1 hx
    rw [List.length_append, List.length_map, List.length_map, ← length_subword_add p x]
    exact add_le_add (hu _ hx'.1) (hw' _ hx'.2)
  rw [List.length_append, List.length_map, List.length_map, ← length_subword_add p w] at h
  omega

end Weyl

end FurtherTheorems.PointedHopf
