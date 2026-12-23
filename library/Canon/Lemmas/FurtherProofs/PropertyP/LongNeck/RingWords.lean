/-
Rings which consist of two halves and of words of further halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetParts
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.WordSigns

/-!
# Rings of two halves

Two halves with two ends each are joined by two words of further halves to a ring.  If both halves
are regarded as one half, then there is a word in each of its two necks.  If only one of them is
singled out, then the other one belongs to a longer word.

Therefore parts of such rings may be exchanged.  If each of two halves closes up to a ring with a
copy of itself, then the signs of these rings are the same, provided that there are words which lead
from one half to the other one and back.

## Main definitions

* `FurtherProofs.PropertyP.ringJoint`: the ends of the halves and of the necks between them.
* `FurtherProofs.PropertyP.LabelledHalf.IsPair`: two halves as one half.

## Main results

* `FurtherProofs.PropertyP.HasNetSign.of_isPair`
* `FurtherProofs.PropertyP.mul_eq_mul_self_of_isPair`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {ϑ N C Q E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

/-- The joints of a ring of two halves: the neck `a` leads from the late end of the half `a` to the
early end of the other one. -/
def ringJoint : (Σ _ : Bool, ℤˣ) ≃ Bool × ℤˣ where
  toFun a := (if a.2 = 1 then !a.1 else a.1, -a.2)
  invFun a := ⟨if a.2 = 1 then a.1 else !a.1, -a.2⟩
  left_inv := by decide
  right_inv := by decide

namespace LabelledHalf

/-- The half `O` with two necks consists of the halves `h i` with two ends each. -/
def IsPair (O : LabelledHalf ϑ N (Bool × ℤˣ) J) (h : Bool → LabelledHalf ϑ N ℤˣ J) : Prop :=
  ∃ (φ : ∀ i, (h i).slices → O.slices) (j : ∀ i, (h i).half.toPiece → O.half.toPiece) (g : _),
    O.half.IsSum (fun i => (h i).half) φ j g ∧
      ∀ i x, ∃ x', O.label x' = ringJoint ⟨i, (h i).label x⟩ ∧
        ∀ y, φ i ((h i).copy x y) = O.copy x' y

variable {letter : C → LabelledHalf ϑ N ℤˣ J} {tube : Q → LabelledHalf ϑ N ℤˣ J}
  {point : C → ℤˣ → Q} {w : Bool → List C} {Λ : Type} {ν : ℕ → Q → ℤˣ → Λ}

/-- The label in the ring of two halves. -/
private def pairLabel (w : Bool → List C) (i : Bool) (z : (Q × ℤˣ) × Unit × ℕ) :
    (Q × ℤˣ) × Bool × ℕ :=
  (z.1, if z.2.2 ≤ (w i).length then (i, z.2.2) else (!i, z.2.2 - (w i).length - 1))

private theorem pairLabel_of_le {i : Bool} {k : ℕ} (hk : k ≤ (w i).length) (q : Q) (s : ℤˣ) :
    pairLabel w i (wordLabel () k q s) = wordLabel i k q s := by
  simp [pairLabel, wordLabel, hk]

private theorem pairLabel_add (i : Bool) (k : ℕ) (q : Q) (s : ℤˣ) :
    pairLabel w i (wordLabel () (k + ((w i).length + 1)) q s) = wordLabel (!i) k q s := by
  have h1 : ¬ k + ((w i).length + 1) ≤ (w i).length := by omega
  have h2 : k + ((w i).length + 1) - (w i).length - 1 = k := by omega
  simp only [pairLabel, wordLabel, if_neg h1, h2]

private theorem letters_singleton (c : C) : letters letter point ν [c] =
    {(letter c).map fun s => ν (if s = 1 then 0 else 1) (point c s) (-s)} :=
  rfl

private theorem tubes_singleton {start : C → Q} (c : C) :
    tubes tube start ν [c] = {(tube (start c)).map (ν 0 (start c))} :=
  rfl

end LabelledHalf

open LabelledHalf

variable [Fintype ϑ] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  {U : Ultrafilter ℝ} {letter : C → LabelledHalf ϑ N ℤˣ J} {tube : Q → LabelledHalf ϑ N ℤˣ J}
  {point : C → ℤˣ → Q} {a : Bool → C} {w : Bool → List C}

/-- **A ring of two halves** `a i`, which form the half `O`, and of the words `w i`, is a ring of
the half `a i` and one word. -/
theorem HasNetSign.of_isPair {O : LabelledHalf ϑ N (Bool × ℤˣ) J}
    (hO : O.IsPair fun i => letter (a i)) {p : Bool × ℤˣ → Q}
    (hp : ∀ i s, p (ringJoint ⟨i, s⟩) = point (a i) s) {s : ℤ}
    (hs : HasNetSign U (wordLeft letter point O p wordLabel w) (wordRight tube point p wordLabel w)
      s) (i : Bool) :
    HasNetSign U (wordLeft letter point ((letter (a i)).map fun s => ((), -s))
        (fun e => point (a i) (-e.2)) wordLabel fun _ => w i ++ a (!i) :: w (!i))
      (wordRight tube point (fun e => point (a i) (-e.2)) wordLabel
        fun _ => w i ++ a (!i) :: w (!i)) s := by
  have h0 : (-1 : ℤˣ) ≠ 1 := by decide
  obtain ⟨φ, j, g, hO, ha⟩ := hO
  let F : Bool × ℤˣ → (Q × ℤˣ) × Bool × ℕ := fun e =>
    wordLabel e.1 (if e.2 = 1 then 0 else (w e.1).length) (p e) e.2
  refine HasNetSign.of_map (u := pairLabel w i) ?_
  rw [wordLeft, Multiset.singleton_add] at hs
  replace hs := hs.of_isSum (q := fun i => (letter (a i)).map fun s => F (ringJoint ⟨i, s⟩)) hO
    fun i x => by
      obtain ⟨x', hx, hx'⟩ := ha i x
      exact ⟨x', congrArg F hx, hx'⟩
  have h1 : ∀ f : Bool → Multiset (LabelledHalf ϑ N ((Q × ℤˣ) × Bool × ℕ) J),
      ∑ k, f k = f i + f (!i) := fun f => by
    cases i
    · simp [add_comm]
    · simp
  have h2 : ∀ u : Bool → LabelledHalf ϑ N ((Q × ℤˣ) × Bool × ℕ) J,
      Finset.univ.val.map u = {u i} + {u (!i)} := fun u => by
    rw [← h1 fun k => {u k}, ← Multiset.sum_map_singleton (Finset.univ.val.map u), Multiset.map_map]
    rfl
  have h3 : ∀ k : Bool, ringJoint ⟨k, -1⟩ = (k, 1) := by decide
  have h4 : ∀ k, p (k, 1) = point (a k) (-1) := fun k => by rw [← hp, h3]
  have h5 : ∀ k, F (ringJoint ⟨k, 1⟩) = wordLabel (!k) (w (!k)).length (point (a k) 1) (-1) :=
    fun k => by rw [← hp]; rfl
  have h6 : ∀ k, F (ringJoint ⟨k, -1⟩) = wordLabel k 0 (point (a k) (-1)) 1 :=
    fun k => by rw [← hp, h3]; rfl
  refine (iff_of_eq (congrArg₂ (fun m n => HasNetSign U m n s) ?_ ?_)).2 hs
  · rw [h2, h1, wordLeft, Multiset.map_add, Multiset.map_singleton, Fintype.sum_unique, letters_map,
      letters_append, ← List.singleton_append, letters_append]
    rw [letters_congr (w := w i) (ν' := wordLabel i) (fun k hk q => pairLabel_of_le hk.le q _)
      fun k hk q => pairLabel_of_le hk q _,
      letters_congr (w := w (!i)) (ν' := wordLabel (!i)) (fun k hk q => ?_) fun k hk q => ?_]
    · rw [show ∀ x y z t : Multiset (LabelledHalf ϑ N ((Q × ℤˣ) × Bool × ℕ) J),
        x + y + (z + t) = x + (z + (y + t)) from fun x y z t => by abel]
      refine congrArg₂ _ (congrArg ({(letter (a i)).map ·}) (funext fun s => ?_ :
        (fun s => pairLabel w i (wordLabel () (if -s = 1 then 0 else
          (w i ++ a (!i) :: w (!i)).length) (point (a i) (- -s)) (-s))) =
            fun s => F (ringJoint ⟨i, s⟩))) (congrArg _ (congrArg₂ _ ((letters_singleton _).trans
          (congrArg ({(letter (a (!i))).map ·}) (funext fun s => ?_))) rfl))
      · rcases Int.units_eq_one_or s with rfl | rfl
        · rw [h5, neg_neg, if_neg h0, List.length_append, List.length_cons, add_comm,
            show ∀ m n : ℕ, m + 1 + n = m + (n + 1) by omega, pairLabel_add]
        · rw [h6, neg_neg, if_pos rfl, pairLabel_of_le (Nat.zero_le _)]
      · rcases Int.units_eq_one_or s with rfl | rfl
        · rw [h5, Bool.not_not, if_pos rfl, zero_add]
          exact pairLabel_of_le le_rfl _ _
        · rw [h6, if_neg h0, neg_neg, ← zero_add (1 + _), add_comm 1]
          exact pairLabel_add i 0 _ _
    · exact (congrArg (fun k => pairLabel w i (wordLabel () k q (-1))) (by simp; omega)).trans
        (pairLabel_add i k q _)
    · exact (congrArg (fun k => pairLabel w i (wordLabel () k q 1)) (by simp; omega)).trans
        (pairLabel_add i (k + 1) q _)
  · rw [wordRight, wordRight, h1, Fintype.sum_unique, allTubes, allTubes, allTubes,
      Multiset.map_add, tubes_map, tubes_append, ← List.singleton_append, tubes_append, h4, h4,
      tubes_congr (w := w i) (ν' := fun k => wordLabel i (k + 1)) fun k hk => ?_,
      tubes_congr (w := w (!i)) (ν' := fun k => wordLabel (!i) (k + 1)) fun k hk => ?_,
      add_assoc]
    · refine congrArg₂ _ (congrArg ({(tube (point (a i) (-1))).map ·}) (funext fun s => ?_ :
        (fun s => pairLabel w i (wordLabel () 0 (point (a i) (-1)) s)) =
          wordLabel i 0 (point (a i) (-1)))) (congrArg _ (congrArg₂ _ ((tubes_singleton _).trans
            (congrArg ({(tube (point (a (!i)) (-1))).map ·}) (funext fun s => ?_))) rfl))
      · exact pairLabel_of_le (Nat.zero_le _) _ _
      · exact (congrArg (fun k => pairLabel w i (wordLabel () k _ s)) (by omega)).trans
          (pairLabel_add i 0 _ _)
    · exact funext₂ fun q s => (congrArg (fun k => pairLabel w i (wordLabel () k q s))
        (by simp; omega)).trans (pairLabel_add i (k + 1) q s)
    · exact funext₂ fun q s => pairLabel_of_le hk q s

variable [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [J.Boundaryless] [T2Space N] [CompactSpace N] [Nonempty N]
  {f : Fin 3 → (y : N) → TangentSpace J y} (hf : IsLocalFrameOn J E' ∞ f univ)
  (ht : IsTwist f pairTwist) {σ : Q × ℤˣ → ℤˣ}
  {he : ∀ l, IsLocalFrameOn J E' ∞ (fun k y => ((σ l : ℤ) : ℝ) • f k y) univ}
  {he' : ∀ l, IsLocalFrameOn J E' ∞ (fun k y => -(((σ l : ℤ) : ℝ) • f k y)) univ}
  {B : Q × ℤˣ → N → Matrix (Fin 4) (Fin 4) ℝ} {b : Q × ℤˣ → N → ℍ[ℝ]}
  {T : ∀ l, SliceTerm (he l) pairTwist} {V : Set N}
  {ht' : ∀ l, IsTwist (fun k y => ((σ l : ℤ) : ℝ) • f k y) pairTwist}
  (hT : ∀ l, (T l).IsLoopSum (ht' l) V)
  (hC : ∀ c, Finset.univ.val.map (letter c).label = Finset.univ.val)
  (hQ : ∀ q, Finset.univ.val.map (tube q).label = Finset.univ.val)
  (hC' : ∀ c, ((letter c).map fun s => (point c s, -s)).IsAt B b T V)
  (hQ' : ∀ q, ((tube q).map fun s => (q, s)).IsAt (fun l y => -B l y) b
    (fun l => (T l).reverse (he' l)) V)
include hf ht hT hC hQ hC' hQ'

/-- **The signs of rings of two equal halves.**  The words `w` lead from the half `a true` to the
half `a false` and back. -/
theorem mul_eq_mul_self_of_isPair (hU : (U : Filter ℝ) ≤ atTop)
    (ha : point (a false) 1 = point (a false) (-1)) {O O' : LabelledHalf ϑ N (Bool × ℤˣ) J}
    (hO : O.IsPair fun i => letter (a i)) (hO' : O'.IsPair fun _ => letter (a true))
    {p p' : Bool × ℤˣ → Q} (hp : ∀ i s, p (ringJoint ⟨i, s⟩) = point (a i) s)
    (hp' : ∀ i s, p' (ringJoint ⟨i, s⟩) = point (a true) s)
    (hw : ∀ i, Leads point (point (a i) (-1)) (w i) (point (a (!i)) 1)) {s₁ s₂ s₃ : ℤ}
    (h₁ : HasNetSign U (wordLeft letter point ((letter (a false)).map fun s => ((), -s))
        (fun e => point (a false) (-e.2)) wordLabel fun _ => [a false])
      (wordRight tube point (fun e => point (a false) (-e.2)) wordLabel fun _ => [a false]) s₁)
    (h₂ : HasNetSign U (wordLeft letter point O p wordLabel w) (wordRight tube point p wordLabel w)
      s₂)
    (h₃ : HasNetSign U (wordLeft letter point O' p' wordLabel fun _ => w true ++ w false)
      (wordRight tube point p' wordLabel fun _ => w true ++ w false) s₃) : s₁ * s₃ = s₂ * s₂ := by
  have h1 := exchange_words hf ht hT hC hQ hC' hQ' (A := Bool) (ι := fun _ => Unit)
    (r := fun i => (letter (a i)).map fun s => ((), -s)) (q := fun i e => point (a i) (-e.2))
    (fun i => ?_) (fun i => ?_) hU (a := id) (i₀ := fun _ => ()) (w := fun _ _ => [])
    (x := fun i => cond i (w true) []) (y := fun j => cond j (w false ++ a true :: w true)
      [a false]) (z := fun i => cond i (w false) []) (p := point (a false) 1)
    (p' := point (a false) (-1)) (s := fun i j => cond i (cond j s₃ s₂) (cond j s₂ s₁))
    (fun i j hj => (hj rfl).elim) ?_ ?_ ?_ ?_
  · exact h1
  · have h2 := congrArg (Multiset.map fun s : ℤˣ => ((), -s)) (hC (a i))
    rw [Multiset.map_map] at h2
    exact h2.trans (by decide)
  · have h2 := hC' (a i)
    rw [show (fun s => (point (a i) s, -s)) = fun s => (point (a i) (- -s), -s) by
      simp only [neg_neg]] at h2
    exact ⟨h2.bijective, h2.exists_isRegular⟩
  · rintro (_ | _)
    exacts [ha.symm, hw true]
  · rintro (_ | _)
    · exact (isWalk_singleton _)
    · rw [ha]
      refine (hw false).append ⟨rfl, ?_⟩
      rw [← ha]
      exact hw true
  · rintro (_ | _)
    · exact ha.symm
    · exact hw false
  · have h2 : ∀ v : List C, update (fun _ : Unit => ([] : List C)) () v = fun _ => v :=
      fun v => funext fun _ => rfl
    rintro (_ | _) (_ | _) <;> rw [h2]
    · exact h₁
    · simp only [cond_true, cond_false, List.append_nil]
      exact h₂.of_isPair hO hp false
    · exact h₂.of_isPair hO hp true
    · have h3 := h₃.of_isPair (a := fun _ => a true) hO' hp' true
      simp only [cond_true, List.append_assoc, List.cons_append] at h3 ⊢
      exact h3

end FurtherProofs.PropertyP
