/-
Places of the letters in the words of buildings.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.BuildingWord
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.WordClass

/-!
# Places of the letters in the words of buildings

A function of the coordinates of the torus changes along the arcs of a disc.  The changes up to a
puncture are its place.  In a building the places of the letters of a disc that hangs at a puncture
are counted from there on, so what holds for the letters of a disc and their places can be proved
for buildings by induction, although a word tells nothing of the discs it is made of.

## Main definitions

* `KnotContact.arcChange`: the change along an arc.

## Main result

* `KnotContact.IsBuildingWord.changes_induction`: induction on buildings.
-/

open Finset
open Multiplicative (ofAdd toAdd)

noncomputable section

namespace KnotContact

variable {X : Type} {G : Type*} [AddCommGroup G]

/-- The change of `f` along the arc `j` of a disc with the top `c`, the letters `e` and the classes
`A`.  The arc goes from the right end of one letter to the left end of the next one. -/
def arcChange (f : (Fin 3 → ℝ) → G) (left right : X → Fin 3 → ℝ) (c : X) {k : ℕ} (e : Fin k → X)
    (A : Fin (k + 1) → Fin 3 → ℤ) (j : Fin (k + 1)) : G :=
  f ((Fin.snoc (fun i => left (e i)) (right c) : Fin (k + 1) → Fin 3 → ℝ) j + turns (A j)) -
    f ((Fin.cons (left c) fun i => right (e i) : Fin (k + 1) → Fin 3 → ℝ) j)

/-- Letters at their places, and the place where the word ends. -/
@[ext]
structure Trail (G X : Type*) where
  /-- The letters with their places. -/
  letters : List (G × X)
  /-- The place where the word ends. -/
  finish : G

namespace Trail

/-- One word after the other. -/
instance : Monoid (Trail G X) where
  mul a b := ⟨a.letters ++ b.letters.map (Prod.map (a.finish + ·) id), a.finish + b.finish⟩
  one := ⟨[], 0⟩
  mul_assoc a b c := by
    refine Trail.ext ?_ (add_assoc _ _ _)
    change (_ ++ _) ++ _ = _ ++ List.map _ (_ ++ _)
    simp only [List.map_append, List.map_map, List.append_assoc]
    congr 3
    funext q
    exact Prod.ext (add_assoc _ _ _) rfl
  one_mul a := by
    refine Trail.ext ?_ (zero_add _)
    change [] ++ List.map (Prod.map ((0 : G) + ·) id) a.letters = a.letters
    simp only [List.nil_append, zero_add]
    exact List.map_id _
  mul_one a := Trail.ext (List.append_nil _) (add_zero _)

theorem letters_mul (a b : Trail G X) :
    (a * b).letters = a.letters ++ b.letters.map (Prod.map (a.finish + ·) id) :=
  rfl

theorem finish_mul (a b : Trail G X) : (a * b).finish = a.finish + b.finish :=
  rfl

theorem finish_prod {k : ℕ} (a : Fin k → Trail G X) :
    (List.ofFn a).prod.finish = ∑ i, (a i).finish := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.ofFn_succ, List.prod_cons, finish_mul, ih, Fin.sum_univ_succ]

theorem letters_prod {k : ℕ} (a : Fin k → Trail G X) : (List.ofFn a).prod.letters =
    (List.ofFn fun i => (a i).letters.map
      (Prod.map (∑ j ∈ Iio i, (a j).finish + ·) id)).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton, letters_mul,
      ih, finish_prod, List.ofFn_succ', List.concat_eq_append, List.flatten_append,
      List.flatten_singleton]
    congr 4
    · funext i
      rw [← Fin.map_castSuccEmb_Iio, sum_map]
      rfl
    · have : Iio (Fin.last k) = univ.map Fin.castSuccEmb := by
        ext i
        simp [Fin.exists_castSucc_eq]
      rw [this, sum_map]
      rfl

/-- The trail of a word, by the trails of its letters and the changes of its classes. -/
def ofWord (φ : ℤ × ℤ →+ G) (a b : X → G) : ChordWord X →* Trail G X :=
  Monoid.Coprod.lift
    { toFun := fun n => ⟨[], φ (toAdd n)⟩
      map_one' := Trail.ext rfl (map_zero φ)
      map_mul' := fun _ _ => Trail.ext rfl (map_add φ _ _) }
    (FreeMonoid.lift fun x => ⟨[(a x, x)], a x - b x⟩)

theorem ofWord_chordLetter (φ : ℤ × ℤ →+ G) (a b : X → G) (x : X) :
    ofWord φ a b (chordLetter x) = ⟨[(a x, x)], a x - b x⟩ := by
  rw [ofWord, chordLetter, Monoid.Coprod.lift_apply_inr, FreeMonoid.lift_eval_of]

variable (φ : ℤ × ℤ →+ G) (a b : X → G) {k : ℕ} (A : Fin (k + 1) → Fin 3 → ℤ)
  (v : Fin k → ChordWord X × Multiplicative ℤ)

theorem ofWord_arcWord : ofWord φ a b (arcWord (wordClass X) A v).1 =
    ⟨[], φ (A 0 0, A 0 1)⟩ * (List.ofFn fun i =>
      ofWord φ a b (v i).1 * ⟨[], φ (A i.succ 0, A i.succ 1)⟩).prod := by
  have h (n : Fin 3 → ℤ) : ofWord φ a b (wordClass X (ofAdd n)).1 = ⟨[], φ (n 0, n 1)⟩ :=
    Monoid.Coprod.lift_apply_inl _ _ _
  rw [arcWord, Prod.fst_mul, map_mul, h, ← MonoidHom.coe_fst, map_list_prod, map_list_prod,
    List.map_ofFn, List.map_ofFn]
  congr 3
  funext i
  rw [← h]
  exact map_mul _ _ _

theorem finish_arcWord : (ofWord φ a b (arcWord (wordClass X) A v).1).finish =
    φ (A 0 0, A 0 1) +
      ∑ i, ((ofWord φ a b (v i).1).finish + φ (A i.succ 0, A i.succ 1)) := by
  rw [ofWord_arcWord, finish_mul, finish_prod]
  rfl

theorem letters_arcWord : (ofWord φ a b (arcWord (wordClass X) A v).1).letters =
    (List.ofFn fun i => (ofWord φ a b (v i).1).letters.map (Prod.map (φ (A 0 0, A 0 1) +
      ∑ j ∈ Iio i, ((ofWord φ a b (v j).1).finish + φ (A j.succ 0, A j.succ 1)) + ·)
        id)).flatten := by
  rw [ofWord_arcWord, letters_mul, letters_prod, List.nil_append, List.map_flatten, List.map_ofFn]
  congr 2
  funext i
  simp only [Function.comp_apply, letters_mul, List.map_nil, List.append_nil, List.map_map]
  refine List.map_congr_left fun q _ => Prod.ext ?_ rfl
  exact (add_assoc _ _ _).symm

end Trail

section Changes

variable {k : ℕ} (F : Fin (k + 1) → G) (i : Fin k)

private theorem sum_Iic_castSucc :
    ∑ j ∈ Iic i.castSucc, F j = ∑ j ∈ Iio i, F j.castSucc + F i.castSucc := by
  rw [← Fin.map_castSuccEmb_Iic, sum_map, ← Iio_insert, sum_insert (by simp), add_comm]
  rfl

private theorem sum_Iic_succ : ∑ j ∈ Iic i.castSucc, F j = F 0 + ∑ j ∈ Iio i, F j.succ := by
  have : Iic i.castSucc = insert 0 ((Iio i).map (Fin.succEmb k)) := by
    ext j
    cases j using Fin.cases <;> simp [Fin.succ_le_castSucc_iff]
  rw [this, sum_insert (by simp), sum_map]
  rfl

variable {f : (Fin 3 → ℝ) → G} {φ : ℤ × ℤ →+ G}
  (hf : ∀ v n, f (v + turns n) = f v + φ (n 0, n 1)) (left right : X → Fin 3 → ℝ) (c : X)
  (e : Fin k → X) (A : Fin (k + 1) → Fin 3 → ℤ)

include hf

/-- The place of a puncture. -/
theorem sum_Iic_arcChange : ∑ j ∈ Iic i.castSucc, arcChange f left right c e A j =
    φ (A 0 0, A 0 1) +
      ∑ j ∈ Iio i, (f (left (e j)) - f (right (e j)) + φ (A j.succ 0, A j.succ 1)) +
        f (left (e i)) - f (left c) := by
  simp only [arcChange, hf, sum_sub_distrib, sum_add_distrib]
  rw [sum_Iic_castSucc, sum_Iic_succ, sum_Iic_succ]
  simp only [Fin.snoc_castSucc, Fin.cons_zero, Fin.cons_succ]
  abel

/-- The whole change. -/
theorem sum_arcChange : ∑ j, arcChange f left right c e A j = φ (A 0 0, A 0 1) +
    ∑ j, (f (left (e j)) - f (right (e j)) + φ (A j.succ 0, A j.succ 1)) -
      (f (left c) - f (right c)) := by
  simp only [arcChange, hf, sum_sub_distrib, sum_add_distrib]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ fun j => φ (A j 0, A j 1), Fin.sum_univ_succ]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ]
  abel

end Changes

/-- **Induction on buildings.**  Let `P c l g` say something of a word over the chord `c` with the
letters `l`, at their places, and the whole change `g` of `f`.  If it holds for the letter `c`, and
for a disc with buildings at its punctures if it holds for these, then it holds for all of them. -/
theorem IsBuildingWord.changes_induction
    {discs : X → ∀ k, (Fin k → X) → (Fin (k + 1) → Fin 3 → ℤ) → Prop} {f : (Fin 3 → ℝ) → G}
    {φ : ℤ × ℤ →+ G} (hf : ∀ v n, f (v + turns n) = f v + φ (n 0, n 1))
    {left right : X → Fin 3 → ℝ} {P : X → List (G × X) → G → Prop} (letter : ∀ c, P c [(0, c)] 0)
    (disc : ∀ (c : X) (k : ℕ) (e : Fin k → X) (A : Fin (k + 1) → Fin 3 → ℤ), discs c k e A →
      ∀ (l : Fin k → List (G × X)) (g : Fin k → G), (∀ i, P (e i) (l i) (g i)) →
      P c (List.ofFn fun i => (l i).map (Prod.map
        (∑ j ∈ Iic i.castSucc, arcChange f left right c e A j + ∑ j ∈ Iio i, g j + ·) id)).flatten
        (∑ j, arcChange f left right c e A j + ∑ i, g i))
    {c : X} {k : ℕ} {e : Fin k → X} {A : Fin (k + 1) → Fin 3 → ℤ}
    (h : IsBuildingWord (wordClass X) (fun x => (chordLetter x, 1)) discs c
      (arcWord (wordClass X) A fun i => (chordLetter (e i), 1))) :
    P c (List.ofFn fun i => (∑ j ∈ Iic i.castSucc, arcChange f left right c e A j, e i))
      (∑ j, arcChange f left right c e A j) := by
  set a : X → G := fun x => f (left x) with ha
  set b : X → G := fun x => f (right x) with hb
  have key : ∀ c w, IsBuildingWord (wordClass X) (fun x => (chordLetter x, 1)) discs c w →
      P c ((Trail.ofWord φ a b w.1).letters.map (Prod.map (· - a c) id))
        ((Trail.ofWord φ a b w.1).finish - (a c - b c)) := by
    intro c w hw
    induction hw with
    | letter c =>
      simpa only [Trail.ofWord_chordLetter, List.map_cons, List.map_nil, Prod.map_apply, sub_self,
        id_eq] using letter c
    | @disc c k e A v mem word ih =>
      convert disc c k e A mem _ _ ih using 1
      · rw [Trail.letters_arcWord, List.map_flatten, List.map_ofFn]
        congr 2
        funext i
        simp only [Function.comp_apply, List.map_map]
        refine List.map_congr_left fun q _ => Prod.ext ?_ rfl
        simp only [Function.comp_apply, Prod.map_fst, sum_Iic_arcChange i hf, sum_add_distrib,
          sum_sub_distrib, ha, hb]
        abel
      · rw [Trail.finish_arcWord, sum_arcChange hf]
        simp only [sum_add_distrib, sum_sub_distrib, ha, hb]
        abel
  convert key c _ h using 1
  · rw [Trail.letters_arcWord, List.map_flatten, List.map_ofFn,
      ← List.flatMap_singleton' (List.ofFn _), List.flatMap_def, List.map_ofFn]
    congr 2
    funext i
    simp only [Function.comp_apply, Trail.ofWord_chordLetter, List.map_cons, List.map_nil,
      Prod.map_apply, id_eq, sum_Iic_arcChange i hf, ha, hb]
  · rw [Trail.finish_arcWord, sum_arcChange hf]
    simp only [Trail.ofWord_chordLetter, ha, hb]

end KnotContact
