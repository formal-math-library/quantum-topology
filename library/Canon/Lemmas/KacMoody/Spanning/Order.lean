/-
The order on words used for the induction, and the closure properties of the normal forms.
-/
import Canon.Lemmas.KacMoody.Spanning.Basic

/-!
# The induction on words for the closure of the normal forms

The closure of the normal forms under the generating 2-morphisms is proved by induction on the
word where a normal form starts: first on its length, then on the number
`KacMoody.Spanning.inv w` of pairs of a letter `E_i` standing before a letter `F_j`.

* `KacMoody.Spanning.Lt`, `KacMoody.Spanning.lt_wf`: the order and its well-foundedness.
* `KacMoody.Spanning.Closed a w'`: the normal forms at the word `w'` are stable under the dots
  on its letters and under the bubbles in its regions, and give normal forms by a crossing of
  two strands `E` or two strands `F`, or by a cup, that ends at `w'`.
* `KacMoody.Spanning.NF.of_spanOp_of_closed`: to show that the normal forms are stable under a
  family of operators of spans of diagrams, standing between any two words, it is enough to
  treat the normal forms at the words `F_b E_x` and the sideways crossings and caps that meet
  the operator, the others being moved past it by the interchange law; in each of the cases to
  treat, the closure properties hold at all words smaller than the word where the normal form
  starts.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

namespace Spanning

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

/-- The number of letters `E_i` of a word. -/
def countE (w : List (Letter I)) : ℕ :=
  w.countP fun l => l.1 = 1

/-- The number of letters `F_j` of a word. -/
def countF (w : List (Letter I)) : ℕ :=
  w.countP fun l => l.1 = -1

/-- The number of pairs of a letter `E_i` of a word and a letter `F_j` further right. -/
def inv : List (Letter I) → ℕ
  | [] => 0
  | l :: w => (if l.1 = 1 then countF w else 0) + inv w

/-- The empty word has no letter `E_i`. -/
@[simp]
theorem countE_nil : countE ([] : List (Letter I)) = 0 :=
  rfl

/-- A letter `E_i` in front of a word adds one to the number of letters `E`. -/
@[simp]
theorem countE_cons_E (i : I) (w : List (Letter I)) : countE ((1, i) :: w) = countE w + 1 := by
  simp [countE]

/-- A letter `F_i` in front of a word does not change the number of letters `E`. -/
@[simp]
theorem countE_cons_F (i : I) (w : List (Letter I)) : countE ((-1, i) :: w) = countE w := by
  have h : ¬((-1 : ℤˣ) = 1) := by decide
  simp [countE, h]

/-- A letter `E_i` in front of a word does not change the number of letters `F`. -/
@[simp]
theorem countF_cons_E (i : I) (w : List (Letter I)) : countF ((1, i) :: w) = countF w := by
  have h : ¬((1 : ℤˣ) = -1) := by decide
  simp [countF, h]

/-- A letter `F_i` in front of a word adds one to the number of letters `F`. -/
@[simp]
theorem countF_cons_F (i : I) (w : List (Letter I)) : countF ((-1, i) :: w) = countF w + 1 := by
  simp [countF]

/-- The number of letters `F` of a concatenation is the sum of the numbers of the two words. -/
@[simp]
theorem countF_append (p q : List (Letter I)) : countF (p ++ q) = countF p + countF q := by
  simp [countF]

/-- The empty word has no pair of a letter `E` before a letter `F`. -/
@[simp]
theorem inv_nil : inv ([] : List (Letter I)) = 0 :=
  rfl

/-- A letter `E_i` in front of a word adds the number of letters `F` of the word to the number of
pairs of a letter `E` before a letter `F`. -/
@[simp]
theorem inv_cons_E (i : I) (w : List (Letter I)) : inv ((1, i) :: w) = countF w + inv w := by
  simp [inv]

/-- A letter `F_i` in front of a word does not change the number of pairs of a letter `E` before a
letter `F`. -/
@[simp]
theorem inv_cons_F (i : I) (w : List (Letter I)) : inv ((-1, i) :: w) = inv w := by
  have h : ¬((-1 : ℤˣ) = 1) := by decide
  simp [inv, h]

/-- The pairs `E` before `F` of a concatenation: those of the two words, and a letter `E` of
the first with a letter `F` of the second. -/
theorem inv_append (p q : List (Letter I)) :
    inv (p ++ q) = inv p + inv q + countE p * countF q := by
  induction p with
  | nil => simp
  | cons l p ih =>
    obtain ⟨s, i⟩ := l
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp only [List.cons_append, inv_cons_E, ih, countF_append, countE_cons_E]
      ring
    · simp only [List.cons_append, inv_cons_F, ih, countE_cons_F]

/-- `Lt w w'`: the word `w` is shorter than `w'`, or has the same length and fewer pairs of a
letter `E` before a letter `F`. -/
def Lt (w w' : List (Letter I)) : Prop :=
  w.length < w'.length ∨ (w.length = w'.length ∧ inv w < inv w')

/-- The order `Lt` on words is well founded. -/
theorem lt_wf : WellFounded (Lt : List (Letter I) → List (Letter I) → Prop) := by
  have h : (Lt : List (Letter I) → List (Letter I) → Prop) =
      InvImage (Prod.Lex (· < ·) (· < ·)) fun w => (w.length, inv w) := by
    funext w w'
    simp only [Lt, InvImage, Prod.lex_def]
  rw [h]
  exact InvImage.wf _ (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)

/-- A shorter word is smaller. -/
theorem Lt.of_length {w w' : List (Letter I)} (h : w.length < w'.length) : Lt w w' :=
  Or.inl h

/-- Moving a letter `F_j` before the letter `E_i` on its left makes a word smaller. -/
theorem lt_swap (p : List (Letter I)) (i j : I) (q : List (Letter I)) :
    Lt (p ++ (-1, j) :: (1, i) :: q) (p ++ (1, i) :: (-1, j) :: q) := by
  refine Or.inr ⟨by simp, ?_⟩
  simp only [inv_append, inv_cons_E, inv_cons_F, countF_cons_E, countF_cons_F]
  omega

/-- Removing two letters makes a word smaller. -/
theorem lt_remove (p : List (Letter I)) (l l' : Letter I) (q : List (Letter I)) :
    Lt (p ++ q) (p ++ l :: l' :: q) :=
  Or.inl (by simp)

variable (k α R) in
/-- `Closed a w'`: the closure properties of the normal forms at the word `w'`: they are stable
under the dot on every letter of `w'` and under the bubbles in every region of `w'`, and a
crossing of two strands `E` or of two strands `F`, a cup `η_i` or a cup `η'_i` that ends at the
word `w'`, followed by a normal form at `w'`, is a normal form at the word where it starts. -/
structure Closed (a : X) (w' : List (Letter I)) : Prop where
  /-- Stability under a dot on a letter `E_i`. -/
  dot : ∀ (ur : List (Letter I)) (i : I) (v : List (Letter I)),
    ur.reverse ++ (1, i) :: v = w' → ∀ f : UFam k α R a, NF a w' f → NF a w' (Zdot a ur i v f)
  /-- Stability under a dot on a letter `F_i`. -/
  dotF : ∀ (ur : List (Letter I)) (i : I) (v : List (Letter I)),
    ur.reverse ++ (-1, i) :: v = w' → ∀ f : UFam k α R a, NF a w' f → NF a w' (ZdotF a ur i v f)
  /-- A crossing of two strands `E` that ends at `w'`. -/
  cross : ∀ (ur : List (Letter I)) (i j : I) (v : List (Letter I)),
    ur.reverse ++ (1, j) :: (1, i) :: v = w' → ∀ f : UFam k α R a, NF a w' f →
      NF a (ur.reverse ++ (1, i) :: (1, j) :: v) (Zcross a ur i j v f)
  /-- A crossing of two strands `F` that ends at `w'`. -/
  crossF : ∀ (ur : List (Letter I)) (i j : I) (v : List (Letter I)),
    ur.reverse ++ (-1, j) :: (-1, i) :: v = w' → ∀ f : UFam k α R a, NF a w' f →
      NF a (ur.reverse ++ (-1, i) :: (-1, j) :: v) (ZcrossF a ur i j v f)
  /-- A cup `η_i` that ends at `w'`. -/
  unit : ∀ (ur : List (Letter I)) (i : I) (v : List (Letter I)),
    ur.reverse ++ (-1, i) :: (1, i) :: v = w' → ∀ f : UFam k α R a, NF a w' f →
      NF a (ur.reverse ++ v) (Zunit a ur i v f)
  /-- A cup `η'_i` that ends at `w'`. -/
  lunit : ∀ (ur : List (Letter I)) (i : I) (v : List (Letter I)),
    ur.reverse ++ (1, i) :: (-1, i) :: v = w' → ∀ f : UFam k α R a, NF a w' f →
      NF a (ur.reverse ++ v) (Zlunit a ur i v f)
  /-- Stability under the bubbles in a region of `w'`. -/
  bub : ∀ (ur : List (Letter I)) (i : I) (m : ℕ) (v : List (Letter I)),
    ur.reverse ++ v = w' → ∀ f : UFam k α R a, NF a w' f →
      NF a w' (ZbubCW a ur i m v f) ∧ NF a w' (ZbubCCW a ur i m v f)

/-- The order `Lt` on words is transitive. -/
theorem Lt.trans {w w' w'' : List (Letter I)} (h : Lt w w') (h' : Lt w' w'') : Lt w w'' := by
  unfold Lt at h h' ⊢
  omega

section OfSpanOp

variable {a : X}

/-- To show that the normal forms are stable under a family of operators of spans of diagrams
from a word `d` to a word `c`, standing between any two words, it is enough to treat the normal
forms at the words `F_b E_x` and the sideways crossings and caps at two letters that meet the
word `c`. If the word where the normal form starts satisfies a property `C` that is kept when
two adjacent letters `E_i F_j` are exchanged or two adjacent letters `E_i F_i` are removed, the
property is available in each of the cases to treat. -/
theorem NF.of_spanOp_of_invariant
    {Z : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)}
    {d c : List (Letter I)} (hZ : IsSpanOp a Z d c) (C : List (Letter I) → Prop)
    (hswap : ∀ (p : List (Letter I)) (i j : I) (q : List (Letter I)),
      C (p ++ (1, i) :: (-1, j) :: q) → C (p ++ (-1, j) :: (1, i) :: q))
    (hremove : ∀ (p : List (Letter I)) (i : I) (q : List (Letter I)),
      C (p ++ (1, i) :: (-1, i) :: q) → C (p ++ q))
    (hbase : ∀ (ur v : List (Letter I)) (br x : List I) (T B : Module.End k (UFam k α R a)),
      C (ur.reverse ++ c ++ v) →
      ur.reverse ++ c ++ v = (Fword br).reverse ++ Eword x → PosOp a (Fword br) x br T →
      B ∈ Algebra.adjoin k (farBub k α R a) →
      NF a (ur.reverse ++ d ++ v) (Z ur v (T (capsOp a br (B (seed k α R a))))))
    (hsigma : ∀ (ur v ur' : List (Letter I)) (i j : I) (v' : List (Letter I))
      (f : UFam k α R a), C (ur.reverse ++ c ++ v) →
      ur.reverse ++ c ++ v = ur'.reverse ++ (1, i) :: (-1, j) :: v' →
      ur'.length < ur.length + c.length → ur.length < ur'.length + 2 →
      NF a (ur'.reverse ++ (-1, j) :: (1, i) :: v') f →
      NF a (ur.reverse ++ d ++ v) (Z ur v (Zsigma a ur' i j v' f)))
    (hcap : ∀ (ur v ur' : List (Letter I)) (i : I) (v' : List (Letter I)) (t : ℕ)
      (f : UFam k α R a), C (ur.reverse ++ c ++ v) →
      ur.reverse ++ c ++ v = ur'.reverse ++ (1, i) :: (-1, i) :: v' →
      ur'.length < ur.length + c.length → ur.length < ur'.length + 2 →
      NF a (ur'.reverse ++ v') f →
      NF a (ur.reverse ++ d ++ v) (Z ur v (Zcap a ur' i t v' f)))
    (ur v : List (Letter I)) (f : UFam k α R a) (hC : C (ur.reverse ++ c ++ v))
    (hf : NF a (ur.reverse ++ c ++ v) f) : NF a (ur.reverse ++ d ++ v) (Z ur v f) := by
  generalize hw : ur.reverse ++ c ++ v = w at hf
  induction hf generalizing ur v with
  | base br x T B hT hB => exact hbase ur v br x T B hC hw hT hB
  | sigma ur' i j v' f hf ih =>
    by_cases h1 : ur.length + c.length ≤ ur'.length ∨ ur'.length + 2 ≤ ur.length
    · exact NF.step_of_disjoint hZ (isCellOp_sigma a i j).isSpanOp
        (fun ur₀ v₀ g hg => (NF.sigma ur₀ i j v₀ g (hg.congr (by simp))).congr (by simp))
        ur v ur' v' f (by simpa using hw)
        (fun ur₁ v₁ h => ih ur₁ v₁ (by
          rw [h]
          have := hswap ur'.reverse i j v' (hw ▸ hC)
          simpa using this) (by simpa using h)) h1
    · exact hsigma ur v ur' i j v' f hC hw (by omega) (by omega) hf
  | cap ur' i v' t f hf ih =>
    by_cases h1 : ur.length + c.length ≤ ur'.length ∨ ur'.length + 2 ≤ ur.length
    · exact NF.step_of_disjoint hZ (isCellOp_cap a i t).isSpanOp
        (fun ur₀ v₀ g hg => (NF.cap ur₀ i v₀ t g (hg.congr (by simp))).congr (by simp))
        ur v ur' v' f (by simpa using hw)
        (fun ur₁ v₁ h => ih ur₁ v₁ (by
          rw [h]
          have := hremove ur'.reverse i v' (hw ▸ hC)
          simpa using this) (by simpa using h)) h1
    · exact hcap ur v ur' i v' t f hC hw (by omega) (by omega) hf
  | add w f g _ _ ihf ihg =>
    rw [map_add]
    exact NF.add _ _ _ (ihf ur v hC hw) (ihg ur v hC hw)
  | smul w r f _ ih =>
    rw [map_smul]
    exact NF.smul _ r _ (ih ur v hC hw)
  | zero w =>
    rw [map_zero]
    exact NF.zero _

/-- `KacMoody.Spanning.NF.of_spanOp_of_invariant` for the induction on words: in each of the
cases to treat, the closure properties are available at all words smaller than the word where
the normal form starts. -/
theorem NF.of_spanOp_of_closed
    {Z : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)}
    {d c : List (Letter I)} (hZ : IsSpanOp a Z d c)
    (hbase : ∀ (ur v : List (Letter I)) (br x : List I) (T B : Module.End k (UFam k α R a)),
      ur.reverse ++ c ++ v = (Fword br).reverse ++ Eword x → PosOp a (Fword br) x br T →
      B ∈ Algebra.adjoin k (farBub k α R a) →
      NF a (ur.reverse ++ d ++ v) (Z ur v (T (capsOp a br (B (seed k α R a))))))
    (hsigma : ∀ (ur v ur' : List (Letter I)) (i j : I) (v' : List (Letter I))
      (f : UFam k α R a), (∀ w'', Lt w'' (ur.reverse ++ c ++ v) → Closed k α R a w'') →
      ur.reverse ++ c ++ v = ur'.reverse ++ (1, i) :: (-1, j) :: v' →
      ur'.length < ur.length + c.length → ur.length < ur'.length + 2 →
      NF a (ur'.reverse ++ (-1, j) :: (1, i) :: v') f →
      NF a (ur.reverse ++ d ++ v) (Z ur v (Zsigma a ur' i j v' f)))
    (hcap : ∀ (ur v ur' : List (Letter I)) (i : I) (v' : List (Letter I)) (t : ℕ)
      (f : UFam k α R a), (∀ w'', Lt w'' (ur.reverse ++ c ++ v) → Closed k α R a w'') →
      ur.reverse ++ c ++ v = ur'.reverse ++ (1, i) :: (-1, i) :: v' →
      ur'.length < ur.length + c.length → ur.length < ur'.length + 2 →
      NF a (ur'.reverse ++ v') f →
      NF a (ur.reverse ++ d ++ v) (Z ur v (Zcap a ur' i t v' f)))
    (ur v : List (Letter I)) (f : UFam k α R a)
    (ih : ∀ w'', Lt w'' (ur.reverse ++ c ++ v) → Closed k α R a w'')
    (hf : NF a (ur.reverse ++ c ++ v) f) : NF a (ur.reverse ++ d ++ v) (Z ur v f) :=
  NF.of_spanOp_of_invariant hZ (fun w => ∀ w'', Lt w'' w → Closed k α R a w'')
    (fun p i j q hC w'' hw'' => hC w'' (hw''.trans (lt_swap p i j q)))
    (fun p i q hC w'' hw'' => hC w'' (hw''.trans (lt_remove p (1, i) (-1, i) q)))
    (fun ur v br x T B _ => hbase ur v br x T B) hsigma hcap ur v f ih hf

end OfSpanOp

end Spanning

end KacMoody
