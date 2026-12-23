/-
Shifted words of the 2-category of Khovanov and Lauda: their adjoints and their decomposition into
words with the letters `E` in front.
-/
import Canon.Lemmas.Bicategory.Hcomp
import Canon.Lemmas.CategoryTheory.SumRetract
import Canon.Lemmas.KacMoody.Canonical.SortRetracts
import Canon.Lemmas.KacMoody.Lowest.Sort

/-!
# Sorted words

* `Supplements.IsSortedWord`: words with the letters `E` in front of the letters `F`.
* `Supplements.isSumRetract_sorted`: every shifted word is a summand of a sum of sorted ones.
* `Supplements.exists_adjoints_replicate`: a shifted power of a letter has adjoints on both sides.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody KacMoody.U

namespace Supplements

section

universe w' v' u'

variable {B : Type u'} [Bicategory.{w', v'} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [LocallyPreadditive B] {a b c : B} {ι : Type*}

/-- Composition with a 1-morphism on the right keeps retracts of sums. -/
theorem isSumRetract_comp_right {Z : ι → (a ⟶ b)} {f : a ⟶ b} (h : IsSumRetract Z f) (g : b ⟶ c) :
    IsSumRetract (fun i => Z i ≫ g) (f ≫ g) := by
  obtain ⟨τ, _, σ, u, v, huv⟩ := h
  refine ⟨τ, inferInstance, σ, fun t => u t ▷ g, fun t => v t ▷ g, ?_⟩
  simp only [← comp_whiskerRight]
  rw [← Bicategory.sum_whiskerRight, huv, id_whiskerRight]

end

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- A word with the letters `E` in front of the letters `F`, all of them of colours in `S`. -/
def IsSortedWord (S : Set I) (w : List (Letter I)) : Prop :=
  ∃ p q : List I, (∀ i ∈ p, i ∈ S) ∧ (∀ i ∈ q, i ∈ S) ∧
    w = p.map (fun i => ((1 : ℤˣ), i)) ++ q.map fun i => ((-1 : ℤˣ), i)

variable (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

include hα in
/-- A sorted word in one colour that returns to its weight is empty, or begins with `E` and ends
with `F`. -/
theorem eq_nil_or_of_isSortedWord {i : I} {w : List (Letter I)} (hw : IsSortedWord {i} w) {lam : X}
    (hlam : wordAct (act α) w lam = lam) :
    w = [] ∨ (∃ w', w = (1, i) :: w') ∧ ∃ w', w = w' ++ [(-1, i)] := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hw
  obtain ⟨a, rfl⟩ : ∃ a, p = List.replicate a i := ⟨_, List.eq_replicate_of_mem hp⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = List.replicate b i := ⟨_, List.eq_replicate_of_mem hq⟩
  rw [List.map_replicate, List.map_replicate] at hlam ⊢
  have h1 := coroot_wordAct_replicate_append C hα i 1 a (List.replicate b (-1, i)) lam
  have h2 := coroot_wordAct_replicate_append C hα i (-1) b [] lam
  rw [List.append_nil, wordAct_nil] at h2
  rw [hlam, h2] at h1
  push_cast at h1
  obtain rfl : a = b := by omega
  cases a with
  | zero => exact Or.inl rfl
  | succ a =>
    refine Or.inr ⟨⟨_, by rw [List.replicate_succ, List.cons_append]⟩, ?_⟩
    refine ⟨List.replicate (a + 1) (1, i) ++ List.replicate a (-1, i), ?_⟩
    rw [List.replicate_succ' (n := a) (a := ((-1 : ℤˣ), i)), List.append_assoc]

variable [Fact (IsBubbleCompatible α h Q c)]

/-- The last letter of a shifted word, the one in front, splits off as a 1-morphism. -/
theorem exists_eq_comp_letter :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ {a b : Shifted (U k α h Q c)} (f : a ⟶ b) (x : Letter I) (w : List (Letter I)),
      f.1.1 = x :: w →
      ∃ (m : Shifted (U k α h Q c)) (f' : a ⟶ m) (l : m ⟶ b), f = f' ≫ l ∧ f'.1.1 = w ∧
        l.1.1 = [x] := by
  let _ := grading k α h Q c C hα hQ0 hQ
  rintro ⟨a⟩ ⟨b⟩ ⟨⟨fw, hf⟩, t⟩ x w rfl
  exact ⟨⟨obj k α h Q c (wordAct (act α) w a.as)⟩, Shifted.shift (homMk w rfl) t,
    Shifted.shift (homMk [x] hf) 0, Prod.ext rfl (add_zero t).symm, rfl, rfl⟩

/-- Every shifted word of `U` is a retract of a sum of shifted words in which the letters `E` stand
in front of the letters `F`, with letters of the same colours. -/
theorem isSumRetract_sorted (S : Set I) {lam : X} :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ {b : Shifted (U k α h Q c)}
      (f : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶ b),
      (∀ x ∈ f.1.1, x.2 ∈ S) → IsSumRetract
        (fun z : {z : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶ b //
          IsSortedWord S z.1.1} => z.1) f := by
  let _ := grading k α h Q c C hα hQ0 hQ
  -- a letter `E` in front of a word
  have hE : ∀ {m b : Shifted (U k α h Q c)}
      (f : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶ m) (l : m ⟶ b) (i : I),
      l.1.1 = [(1, i)] → i ∈ S →
      IsSumRetract (fun z : {z : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶ m //
          IsSortedWord S z.1.1} => z.1) f →
      IsSumRetract (fun z : {z : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶ b //
          IsSortedWord S z.1.1} => z.1) (f ≫ l) := by
    intro m b f l i hl hi hf
    refine (isSumRetract_comp_right hf l).mono fun z => ?_
    obtain ⟨p, q, hp, hq, hz⟩ := z.2
    refine IsSumRetract.of_mem (fun z : {z : (Shifted.mk (obj k α h Q c lam) :
      Shifted (U k α h Q c)) ⟶ b // IsSortedWord S z.1.1} => z.1) ⟨z.1 ≫ l, i :: p, q, ?_, hq, ?_⟩
    · intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · exact hi
      · exact hp j hj
    · change l.1.1 ++ z.1.1.1 = _
      rw [hl, hz]
      rfl
  -- a letter `F` in front of a sorted word
  have hF : ∀ (p q : List I), (∀ i ∈ p, i ∈ S) → (∀ i ∈ q, i ∈ S) → ∀ j ∈ S,
      ∀ {b : Shifted (U k α h Q c)}
        (f : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶ b),
        f.1.1 = (-1, j) :: (p.map (fun i => ((1 : ℤˣ), i)) ++ q.map fun i => ((-1 : ℤˣ), i)) →
        IsSumRetract (fun z : {z : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶ b //
          IsSortedWord S z.1.1} => z.1) f := by
    intro p
    induction p with
    | nil =>
      intro q _ hq j hj b f hf
      exact IsSumRetract.of_mem (fun z : {z : (Shifted.mk (obj k α h Q c lam) :
        Shifted (U k α h Q c)) ⟶ b // IsSortedWord S z.1.1} => z.1)
        ⟨f, [], j :: q, by simp, by simpa using ⟨hj, hq⟩, by simpa using hf⟩
    | cons i p ih =>
      intro q hp hq j hj b f hf
      have hp' := List.forall_mem_cons.1 hp
      obtain ⟨⟨mu⟩⟩ := b
      refine of_swap C hα hQ0 hQ (fun f => IsSumRetract (fun z : {z :
        (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶ Shifted.mk (obj k α h Q c mu) //
          IsSortedWord S z.1.1} => z.1) f)
        (fun f T _ v p q h1 h2 => IsSumRetract.of_sum v p q h1 h2) [] _ i j (fun f' hf' => ?_)
        (fun _ f' hf' => ?_) f hf
      · obtain ⟨m, f'', l, rfl, h1, h2⟩ := exists_eq_comp_letter C hα hQ0 hQ f' _ _ hf'
        exact hE f'' l i h2 hp'.1 (ih q hp'.2 hq j hj f'' h1)
      · exact IsSumRetract.of_mem (fun z : {z : (Shifted.mk (obj k α h Q c lam) :
          Shifted (U k α h Q c)) ⟶ Shifted.mk (obj k α h Q c mu) // IsSortedWord S z.1.1} => z.1)
          ⟨f', p, q, hp'.2, hq, hf'⟩
  intro b f hf
  obtain ⟨w, hw⟩ : ∃ w, f.1.1 = w := ⟨_, rfl⟩
  rw [hw] at hf
  induction w generalizing b with
  | nil =>
    exact IsSumRetract.of_mem (fun z : {z : (Shifted.mk (obj k α h Q c lam) :
        Shifted (U k α h Q c)) ⟶ b // IsSortedWord S z.1.1} => z.1)
        ⟨f, [], [], by simp, by simp, by simpa using hw⟩
  | cons x w ih =>
    have hf' := List.forall_mem_cons.1 hf
    obtain ⟨m, f', l, rfl, h1, h2⟩ := exists_eq_comp_letter C hα hQ0 hQ f _ _ hw
    obtain ⟨s, i⟩ := x
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact hE f' l i h2 hf'.1 (ih f' hf'.2 h1)
    · refine (isSumRetract_comp_right (ih f' hf'.2 h1) l).mono fun z => ?_
      obtain ⟨p, q, hp, hq, hz⟩ := z.2
      refine hF p q hp hq i hf'.1 _ ?_
      change l.1.1 ++ z.1.1.1 = _
      rw [h2, hz]
      rfl

/-- A shifted power of a letter has adjoints on both sides, shifted powers of the opposite
letter. -/
theorem exists_adjoints_replicate (s : ℤˣ) (i : I) (r : ℕ) :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ {a b : Shifted (U k α h Q c)} (f : a ⟶ b), f.1.1 = List.replicate r (s, i) →
      (∃ q : b ⟶ a, q.1.1 = List.replicate r (-s, i) ∧ Nonempty (f ⊣ q)) ∧
        ∃ q : b ⟶ a, q.1.1 = List.replicate r (-s, i) ∧ Nonempty (q ⊣ f) := by
  let _ := grading k α h Q c C hα hQ0 hQ
  induction r with
  | zero =>
    rintro ⟨a⟩ ⟨b⟩ ⟨⟨fw, hf⟩, t⟩ hw
    obtain rfl : fw = [] := hw
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    obtain rfl : a = b := hf
    have e : ∀ s t : ℤ, s + t = 0 → Nonempty
        (Shifted.shift (𝟙 (obj k α h Q c a)) s ⊣ Shifted.shift (𝟙 (obj k α h Q c a)) t) :=
      fun s t hst => ⟨Shifted.adjunction (Adjunction.id _) (n := 0)
        (Grading.leftUnitor_inv_mem _)
        (Grading.mem_of_eq neg_zero.symm (Grading.leftUnitor_hom_mem _)) (by omega)⟩
    exact ⟨⟨Shifted.shift (𝟙 _) (-t), rfl, e t (-t) (by omega)⟩,
      ⟨Shifted.shift (𝟙 _) (-t), rfl, e (-t) t (by omega)⟩⟩
  | succ r ih =>
    intro a b f hf
    obtain ⟨m, f', l, rfl, h1, h2⟩ := exists_eq_comp_letter C hα hQ0 hQ f _ _ hf
    obtain ⟨⟨q, hq, ⟨adj⟩⟩, q', hq', ⟨adj'⟩⟩ := ih f' h1
    obtain ⟨x, hx, ⟨adjx⟩⟩ := exists_shifted_rightAdjoint C hα hQ0 hQ s i l h2
    obtain ⟨x', hx', ⟨adjx'⟩⟩ := exists_shifted_leftAdjoint C hα hQ0 hQ s i l h2
    refine ⟨⟨x ≫ q, ?_, ⟨adj.comp adjx⟩⟩, x' ≫ q', ?_, ⟨adjx'.comp adj'⟩⟩
    · change q.1.1 ++ x.1.1 = _
      rw [hq, hx, List.replicate_succ']
    · change q'.1.1 ++ x'.1.1 = _
      rw [hq', hx', List.replicate_succ']

end Supplements
