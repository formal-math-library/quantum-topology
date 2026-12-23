/-
Circles of chord diagrams run backwards.
-/
import Canon.Lemmas.ChordDiagram.Functional
import Canon.Lemmas.StrandChord.ClosuresIsolated
import Canon.Lemmas.StrandChord.GlueLinear
import Canon.Lemmas.StrandChord.RationalPart

/-!
# Circles run backwards

Running some of the circles of a chord diagram backwards, with the sign `-1` for every end of a
chord on them, is a linear map of the space of chord diagrams.  It is what becomes of a closure of
strands when the strands of these circles are turned over and listed in the opposite order.

## Main results

* `FurtherTheory.ReverseCircles.exists_reverse`: the linear map.
* `FurtherTheory.ReverseCircles.closures_turn_reverse`: the closure of turned strands.
-/

namespace FurtherTheory.ReverseCircles

open ChordDiagram StrandChord StrandChord.Diagram

variable {k : ℕ}

/-- The words of the circles in `A` read backwards. -/
def reverseWords (A : Fin k → Bool) (w : Fin k → List ℕ) : Fin k → List ℕ :=
  fun c => if A c then (w c).reverse else w c

/-- The number of feet on the circles in `A`. -/
def feetOn (A : Fin k → Bool) (w : Fin k → List ℕ) : ℕ :=
  ∑ c, if A c then (w c).length else 0

variable (A : Fin k → Bool)

/-- Reading words backwards rearranges their letters. -/
theorem reverseWords_perm (w : Fin k → List ℕ) (c : Fin k) : (reverseWords A w c).Perm (w c) := by
  unfold reverseWords
  split_ifs
  · exact List.reverse_perm _
  · exact List.Perm.refl _

/-- Words read backwards are a Gauss code when they are one read forwards. -/
theorem isCode_reverseWords_iff {w : Fin k → List ℕ} : IsCode (reverseWords A w) ↔ IsCode w := by
  unfold IsCode
  simp only [(reverseWords_perm A w _).count_eq, (reverseWords_perm A w _).mem_iff]

/-- A letter put into a word, read backwards. -/
theorem reverse_insertIdx {α : Type*} (b : α) :
    ∀ (l : List α) {i : ℕ}, i ≤ l.length →
      (l.insertIdx i b).reverse = l.reverse.insertIdx (l.length - i) b
  | l, 0, _ => by
    rw [List.insertIdx_zero, List.reverse_cons, Nat.sub_zero, ← List.length_reverse,
      List.insertIdx_length_self]
  | a :: l, i + 1, h => by
    have h' : i ≤ l.length := Nat.le_of_succ_le_succ h
    rw [List.insertIdx_succ_cons, List.reverse_cons, reverse_insertIdx b l h', List.reverse_cons,
      List.length_cons, Nat.add_sub_add_right]
    refine List.ext_getElem? fun j => ?_
    grind

/-- A letter put into one of the words, read backwards. -/
theorem reverseWords_insertAt (w : Fin k → List ℕ) (c : Fin k) {i : ℕ} (h : i ≤ (w c).length)
    (b : ℕ) : reverseWords A (insertAt w c i b) =
      insertAt (reverseWords A w) c (if A c then (w c).length - i else i) b := by
  funext d
  by_cases hd : d = c
  · subst hd
    simp only [reverseWords, insertAt, Function.update_self]
    split_ifs
    · exact reverse_insertIdx b _ h
    · rfl
  · simp only [reverseWords, insertAt, Function.update_of_ne hd]

/-- One more foot on a circle. -/
theorem feetOn_insertAt (w : Fin k → List ℕ) (c : Fin k) {i : ℕ} (h : i ≤ (w c).length) (b : ℕ) :
    feetOn A (insertAt w c i b) = feetOn A w + if A c then 1 else 0 := by
  unfold feetOn
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ c), Finset.sum_congr rfl fun d hd => by
      rw [show insertAt w c i b d = w d from Function.update_of_ne (Finset.ne_of_mem_erase hd) _ _]]
  have : (insertAt w c i b c).length = (w c).length + 1 := by
    unfold insertAt
    rw [Function.update_self, List.length_insertIdx_of_le_length h]
  rw [this]
  split_ifs <;> omega

variable (R : Type*) [CommRing R]

/-- **Circles run backwards**: reading the words of some circles backwards, with the sign `-1` for
every foot on them, is a linear map of the space of chord diagrams. -/
theorem exists_reverse : ∃ S : Space R k →ₗ[R] Space R k, ∀ w : Fin k → List ℕ, IsCode w →
    S (Space.ofWords R w) = (-1 : R) ^ feetOn A w • Space.ofWords R (reverseWords A w) := by
  set f : (Fin k → List ℕ) → Space R k := fun w =>
    (-1 : R) ^ feetOn A w • Space.ofWords R (reverseWords A w) with hf
  have hlift : ∀ {w : Fin k → List ℕ} (hw : IsCode w),
      OnCircles.lift f (OnCircles.mk w hw) = f w := by
    refine fun {w} hw => OnCircles.lift_mk f (fun w r _ => ?_) (fun w g _ hg => ?_) hw
    · simp only [hf, feetOn, List.length_rotate]
      congr 1
      refine Space.ofWords_of_isRotated R fun c => ?_
      unfold reverseWords
      split_ifs
      · exact List.IsRotated.reverse ⟨r c, rfl⟩
      · exact ⟨r c, rfl⟩
    · simp only [hf, feetOn, List.length_map]
      congr 1
      rw [← Space.ofWords_map R (reverseWords A w) g fun a ha b hb => hg a ?_ b ?_]
      · congr 1
        funext c
        unfold reverseWords
        split_ifs
        · exact (List.map_reverse).symm
        · rfl
      · obtain ⟨c, hc⟩ := mem_flat.1 ha
        exact mem_flat.2 ⟨c, (reverseWords_perm A w c).mem_iff.1 hc⟩
      · obtain ⟨c, hc⟩ := mem_flat.1 hb
        exact mem_flat.2 ⟨c, (reverseWords_perm A w c).mem_iff.1 hc⟩
  -- the two diagrams with the moving foot next to one foot of the other chord
  have hpair : ∀ (w : Fin k → List ℕ) (a b : ℕ) (c : Fin k) (i : ℕ), (w c)[i]? = some a →
      ∀ j, j = (if A c then (w c).length - 1 - i else i) →
        f (insertAt w c i b) - f (insertAfter w c i b) = (-1 : R) ^ feetOn A w •
          (Space.ofWords R (insertAt (reverseWords A w) c j b) -
            Space.ofWords R (insertAt (reverseWords A w) c (j + 1) b)) := by
    rintro w a b c i ha _ rfl
    have hi : i < (w c).length := (List.getElem?_eq_some_iff.1 ha).1
    have e : insertAfter w c i b = insertAt w c (i + 1) b := rfl
    simp only [hf, e]
    rw [feetOn_insertAt A w c hi.le, feetOn_insertAt A w c hi, reverseWords_insertAt A w c hi.le,
      reverseWords_insertAt A w c hi]
    by_cases hc : A c
    · simp only [if_pos hc]
      rw [show (w c).length - 1 - i + 1 = (w c).length - i by omega,
        show (w c).length - (i + 1) = (w c).length - 1 - i by omega, pow_succ]
      module
    · simp only [if_neg hc, add_zero]
      module
  have h4 : ∀ (w : Fin k → List ℕ) (a b : ℕ) (c₁ c₂ : Fin k) (i₁ i₂ : ℕ)
      (h₁ : IsCode (insertAt w c₁ i₁ b)) (h₂ : IsCode (insertAfter w c₁ i₁ b))
      (h₃ : IsCode (insertAt w c₂ i₂ b)) (h₄ : IsCode (insertAfter w c₂ i₂ b)),
      (w c₁)[i₁]? = some a → (w c₂)[i₂]? = some a → (c₁, i₁) ≠ (c₂, i₂) →
        OnCircles.lift f (OnCircles.mk _ h₁) - OnCircles.lift f (OnCircles.mk _ h₂) +
          OnCircles.lift f (OnCircles.mk _ h₃) - OnCircles.lift f (OnCircles.mk _ h₄) = 0 := by
    intro w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne
    have hlt : ∀ {c : Fin k} {i : ℕ}, (w c)[i]? = some a → i < (w c).length := fun h =>
      (List.getElem?_eq_some_iff.1 h).1
    have hget : ∀ {c : Fin k} {i : ℕ}, (w c)[i]? = some a →
        (reverseWords A w c)[if A c then (w c).length - 1 - i else i]? = some a := by
      intro c i h
      have hi := hlt h
      unfold reverseWords
      split_ifs
      · rw [List.getElem?_reverse (by omega), ← h]
        congr 1
        omega
      · exact h
    have hmiss : IsCodeMissing (reverseWords A w) b := by
      have h := (isCode_reverseWords_iff A).2 h₁
      rw [reverseWords_insertAt A w c₁ (hlt ha₁).le] at h
      refine IsCodeMissing.of_isCode_insertAt ?_ h
      rw [(reverseWords_perm A w c₁).length_eq]
      have := hlt ha₁
      split_ifs <;> omega
    rw [hlift, hlift, hlift, hlift, hpair w a b c₁ i₁ ha₁ _ rfl, add_sub_assoc,
      hpair w a b c₂ i₂ ha₂ _ rfl, ← smul_add, ← add_sub_assoc,
      Space.fourTerm_relation R hmiss (hget ha₁) (hget ha₂) fun h => hne ?_, smul_zero]
    obtain ⟨rfl, h'⟩ := Prod.mk.inj h
    have l₁ := hlt ha₁
    have l₂ := hlt ha₂
    refine Prod.ext rfl ?_
    simp only
    split_ifs at h' <;> omega
  obtain ⟨S, hS⟩ := Space.exists_linearMap_of_diagram R (OnCircles.lift f) h4
  exact ⟨S, fun w hw => by rw [Space.ofWords_of_isCode R hw, hS, hlift hw]⟩

/-! ### Closures of turned strands -/

variable {ι : Type*} [DecidableEq ι]

/-- The signs of turning strands multiply. -/
theorem glueSign_xor (r q : ι → Bool) (D : Diagram ι) :
    D.glueSign (fun s => r s ^^ q s) = D.glueSign q * D.glueSign r := by
  have h : ∀ r : ι → Bool, D.glueSign r =
      ∏ z ∈ Raw.points D.chords, if r z.1 = true then (-1 : ℤ) else 1 := fun r => by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rfl
  rw [h, h, h, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun z _ => ?_
  cases r z.1 <;> cases q z.1 <;> rfl

/-- The words of the closure of a diagram with turned strands have one letter for every end point,
so turning whole circles has the sign of the feet on them. -/
theorem neg_one_pow_feetOn {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) (A : Fin k → Bool) (r : ι → Bool)
    (D : Diagram ι) (a : Finset (Sym2 (ι × ℕ)) → ℕ) :
    D.glueSign (fun s => A (comp s)) = (-1 : ℤ) ^ feetOn A fun i => ((o i).flatMap fun x =>
      if r x then (D.strandLetters x).reverse else D.strandLetters x).map a := by
  have hlen : ∀ i, (((o i).flatMap fun x =>
      if r x then (D.strandLetters x).reverse else D.strandLetters x).map a).length =
      ((Raw.points D.chords).filter fun z => comp z.1 = i).card := by
    intro i
    rw [List.length_map, List.length_flatMap, List.map_congr_left (g := D.count) fun x _ => by
      split_ifs <;> simp [strandLetters], ← List.sum_toFinset _ (hnd i)]
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := (o i).toFinset) fun z hz =>
      List.mem_toFinset.2 ((ho _ i).2 (Finset.mem_filter.1 hz).2)]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.filter_filter, count]
    refine congrArg _ (Finset.filter_congr fun z _ => ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩)
    rw [h]
    exact (ho x i).1 (List.mem_toFinset.1 hx)
  unfold glueSign feetOn
  congr 1
  simp only [hlen]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun z => comp z.1) (t := Finset.univ) fun _ _ =>
    Finset.mem_coe.2 (Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.filter_filter]
  split_ifs with hi
  · exact congrArg _ (Finset.filter_congr fun z _ => ⟨fun h => h.2, fun h => ⟨h ▸ hi, h⟩⟩)
  · exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun z _ h => hi (h.2 ▸ h.1))

open ChordAlgebra in
/-- **Circles run backwards in a closure**: when the strands of the circles in `A` are listed in the
opposite order and each of them is turned over once more, the words of these circles are read
backwards, with the sign `-1` for every foot on them. -/
theorem closures_turn_reverse {comp : ι → Fin k} {o o' : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) (A : Fin k → Bool)
    (ho' : ∀ i, (if A i then (o i).reverse else o i) ~r o' i) {r r' : ι → Bool}
    (hr : ∀ s, r' s = (r s ^^ A (comp s))) {S : Space R k →ₗ[R] Space R k}
    (hS : ∀ w, IsCode w →
      S (Space.ofWords R w) = (-1 : R) ^ feetOn A w • Space.ofWords R (reverseWords A w))
    (x : ChordAlgebra R ι) :
    closures R comp o' (glue R (fun s => (s, 0)) r' x) =
      S (closures R comp o (glue R (fun s => (s, 0)) r x)) := by
  have hp : Function.Injective fun s : ι => (s, 0) := fun a b h => (Prod.mk.inj h).1
  have hS' : ∀ w, S (Space.ofWords R w) =
      (-1 : R) ^ feetOn A w • Space.ofWords R (reverseWords A w) := fun w => by
    by_cases hw : IsCode w
    · exact hS w hw
    · have hw' : ¬ IsCode (reverseWords A w) := fun h => hw ((isCode_reverseWords_iff A).1 h)
      unfold Space.ofWords
      rw [dif_neg hw, dif_neg hw', map_zero, smul_zero]
  have hmem : ∀ s i, s ∈ o' i ↔ comp s = i := fun s i => by
    rw [← (ho' i).mem_iff, ← ho s i]
    split_ifs
    · exact List.mem_reverse
    · rfl
  have hnd' : ∀ i, (o' i).Nodup := fun i => (ho' i).nodup_iff.1 (by
    split_ifs
    · exact List.nodup_reverse.2 (hnd i)
    · exact hnd i)
  obtain rfl : r' = fun s => r s ^^ A (comp s) := funext hr
  induction x using induction_smul_of with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul_of c D =>
    obtain ⟨a, ha⟩ : ∃ a : Finset (Sym2 (ι × ℕ)) → ℕ, Set.InjOn a
        ((chordPoints D.chords).image (chordsAt D.chords) : Finset (Finset (Sym2 (ι × ℕ)))) :=
      ⟨((chordPoints D.chords).image (chordsAt D.chords)).toList.idxOf, fun x hx y _ h =>
        (List.idxOf_inj (Finset.mem_toList.2 hx)).1 h⟩
    have ha' : ∀ x ∈ chordPoints D.chords, ∀ y ∈ chordPoints D.chords,
        a (chordsAt D.chords x) = a (chordsAt D.chords y) →
          chordsAt D.chords x = chordsAt D.chords y := fun x hx y hy h =>
      ha (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy) h
    simp only [map_smul]
    congr 1
    rw [glue_of R hp, glue_of R hp, map_zsmul, map_zsmul, map_zsmul,
      closures_of R fun s => (hmem s _).2 rfl, closures_of R fun s => (ho s _).2 rfl,
      closuresClass_glue_turn R hmem hnd' _ D a ha', closuresClass_glue_turn R ho hnd r D a ha',
      hS', glueSign_xor, neg_one_pow_feetOn ho hnd A r D a, mul_comm, mul_smul,
      ← Int.cast_smul_eq_zsmul R ((-1 : ℤ) ^ _), Int.cast_pow, Int.cast_neg, Int.cast_one]
    congr 2
    refine Space.ofWords_of_isRotated R fun i => ?_
    refine List.IsRotated.trans ?_ ((List.isRotated_flatMap_of_isRotated (ho' i) _).map a)
    have hcomp : ∀ x ∈ o i, comp x = i := fun x hx => (ho x i).1 hx
    have of_eq : ∀ {l l' : List ℕ}, l = l' → l ~r l' := fun h => h ▸ List.IsRotated.refl _
    refine of_eq ?_
    unfold reverseWords
    split_ifs with hi
    · rw [← List.map_reverse, List.reverse_flatMap]
      refine congrArg _ (List.flatMap_congr fun x hx => ?_)
      rw [hcomp x (List.mem_reverse.1 hx), hi]
      by_cases hx : r x = true <;> simp [hx]
    · refine congrArg _ (List.flatMap_congr fun x hx => ?_)
      rw [hcomp x hx, Bool.eq_false_of_not_eq_true hi, Bool.xor_false]

end FurtherTheory.ReverseCircles
