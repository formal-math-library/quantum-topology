/-
A word of letters and classes determines them.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.WordAlgebra
import Mathlib.Data.List.OfFn

/-!
# The letters of a word

The words of discs have the classes of the torus and the chords as letters.  A word determines its
letters, and the classes between them.  When words are put into a word, so are their letters.

## Main results

* `KnotContact.exists_eq_alternatingWord`, `KnotContact.alternatingWord_injective`.
* `KnotContact.snd_alternatingWord`, `KnotContact.snd_substWord`: the letters of a word.
-/

open Monoid.Coprod (inl inr)

namespace KnotContact

/-- Each word consists of letters with classes between them. -/
theorem exists_eq_alternatingWord {Y : Type} (w : ChordWord Y) :
    ∃ (k : ℕ) (β : Fin (k + 1) → Multiplicative (ℤ × ℤ)) (e : Fin k → Y),
      w = alternatingWord β e := by
  suffices h : ∀ (k : ℕ) (β : Fin (k + 1) → Multiplicative (ℤ × ℤ)) (e : Fin k → Y),
      ∃ (l : ℕ) (β' : Fin (l + 1) → Multiplicative (ℤ × ℤ)) (e' : Fin l → Y),
        w * alternatingWord β e = alternatingWord β' e' by
    simpa [alternatingWord] using h 0 1 Fin.elim0
  induction w using Monoid.Coprod.induction_on with
  | inl g =>
    refine fun k β e => ⟨k, Fin.cons (g * β 0) (Fin.tail β), e, ?_⟩
    simp [alternatingWord, ← mul_assoc, Fin.tail]
  | inr l =>
    induction l using FreeMonoid.inductionOn' with
    | one => exact fun k β e => ⟨k, β, e, by simp⟩
    | of_mul y l ih =>
      intro k β e
      obtain ⟨l', β', e', h⟩ := ih k β e
      refine ⟨l' + 1, Fin.cons 1 β', Fin.cons y e', ?_⟩
      rw [map_mul, mul_assoc, h]
      simp [alternatingWord, List.ofFn_succ, mul_assoc]
  | mul v v' hv hv' =>
    intro k β e
    obtain ⟨l, β', e', h⟩ := hv' k β e
    rw [mul_assoc, h]
    exact hv l β' e'

/-- The word of a disc determines its letters and classes. -/
theorem alternatingWord_injective {Y : Type} {k l : ℕ} {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)}
    {b : Fin k → Y} {β' : Fin (l + 1) → Multiplicative (ℤ × ℤ)} {b' : Fin l → Y}
    (h : alternatingWord β b = alternatingWord β' b') :
    (⟨k, β, b⟩ : Σ k, (Fin (k + 1) → Multiplicative (ℤ × ℤ)) × (Fin k → Y)) = ⟨l, β', b'⟩ := by
  -- words act on the pairs of a class and a list of letters and classes
  let B := Multiplicative (ℤ × ℤ) × List (Y × Multiplicative (ℤ × ℤ))
  let Φ : ChordWord Y →* Function.End B := Monoid.Coprod.lift
    { toFun g q := (g * q.1, q.2)
      map_one' := funext fun q => Prod.ext (one_mul _) rfl
      map_mul' g h := funext fun q => Prod.ext (mul_assoc _ _ _) rfl }
    (FreeMonoid.lift fun y q => (1, (y, q.1) :: q.2))
  have hl (g : Multiplicative (ℤ × ℤ)) (q : B) : Φ (inl g) • q = (g * q.1, q.2) :=
    congrArg (fun f : Function.End B => f q) (Monoid.Coprod.lift_apply_inl _ _ g)
  have hr (y : Y) (q : B) : Φ (inr (FreeMonoid.of y)) • q = (1, (y, q.1) :: q.2) :=
    congrArg (fun f : Function.End B => f q)
      ((Monoid.Coprod.lift_apply_inr _ _ _).trans (FreeMonoid.lift_eval_of _ y))
  have h1 (s : List (Y × Multiplicative (ℤ × ℤ))) :
      Φ (s.map fun q => inr (FreeMonoid.of q.1) * inl q.2).prod • ((1, []) : B) = (1, s) := by
    induction s with
    | nil => simp
    | cons q s ih => rw [List.map_cons, List.prod_cons, map_mul, mul_smul, ih, map_mul, mul_smul,
        hl, hr, mul_one]
  have h2 {m : ℕ} (β : Fin (m + 1) → Multiplicative (ℤ × ℤ)) (b : Fin m → Y) :
      Φ (alternatingWord β b) • ((1, []) : B) = (β 0, List.ofFn fun i => (b i, β i.succ)) := by
    have h3 := h1 (List.ofFn fun i => (b i, β i.succ))
    rw [List.map_ofFn] at h3
    rw [alternatingWord, map_mul, mul_smul]
    refine (congrArg _ h3).trans ?_
    rw [hl, mul_one]
  obtain ⟨h3, h4⟩ := Prod.mk.inj ((h2 β b).symm.trans
    ((congrArg (Φ · • ((1, []) : B)) h).trans (h2 β' b')))
  obtain ⟨rfl, h5⟩ := Sigma.mk.inj (List.ofFn_inj'.1 h4)
  have h6 := congrFun (eq_of_heq h5)
  obtain rfl : b = b' := funext fun i => (Prod.mk.inj (h6 i)).1
  obtain rfl : β = β' := funext fun i => Fin.cases h3 (fun i => (Prod.mk.inj (h6 i)).2) i
  rfl

/-- The letters of a word in which words are put. -/
theorem snd_substWord {Y : Type} {m : ℕ} (β : Fin (m + 1) → Multiplicative (ℤ × ℤ))
    (v : Fin m → ChordWord Y) : Monoid.Coprod.snd (substWord β v) =
      (List.ofFn fun i => Monoid.Coprod.snd (v i)).prod := by
  rw [substWord, map_mul, map_list_prod, List.map_ofFn, Monoid.Coprod.snd_apply_inl, one_mul]
  congr 2
  funext i
  simp

/-- The letters of a word. -/
theorem snd_alternatingWord {Y : Type} {m : ℕ} (β : Fin (m + 1) → Multiplicative (ℤ × ℤ))
    (b : Fin m → Y) : Monoid.Coprod.snd (alternatingWord β b) =
      (List.ofFn fun i => FreeMonoid.of (b i)).prod := by
  rw [← substWord_chordLetter, snd_substWord]
  simp [chordLetter]

/-- Products of letters are lists. -/
theorem prod_ofFn_of {Y : Type} {m : ℕ} (b : Fin m → Y) :
    (List.ofFn fun i => FreeMonoid.of (b i)).prod = FreeMonoid.ofList (List.ofFn b) := by
  refine FreeMonoid.toList.injective ?_
  rw [FreeMonoid.toList_prod, List.map_ofFn, List.ofFn_eq_map, List.ofFn_eq_map]
  exact List.flatMap_pure_eq_map b _

end KnotContact
