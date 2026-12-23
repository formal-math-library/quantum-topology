/-
The two forms of the lantern relation of Wajnryb's presentation.
-/
import Canon.Lemmas.Links2.Proofs.Wajnryb.Reversing
import Canon.Published2.Wajnryb
import Canon.Surface.Wajnryb.Proofs.Words

/-!
# The lantern relation

The proof of Wajnryb's presentation and its official version write the lantern relation with
different conjugates of `x 0`. If the elements satisfy the braid relations of Humphries' curves, the
products of the three twists inside the lantern agree; the twists about the outer boundary circle
agree if the relation of the two-holed torus and one of the lantern relations hold.

## Main definition

* `Published2.Links.Wajnryb.pattern n`: the crossings of the curves `0, …, n` of Humphries.

## Main results

* `Published2.Links.Wajnryb.otherWord_eq`: the twists about the second boundary circle agree.
* `Published2.Links.Wajnryb.lantern_iff`: the two forms of the lantern relation are equivalent.
-/

open Surface.Wajnryb Published2.Wajnryb

namespace Published2.Links.Wajnryb

variable {G : Type*} [Group G] {x : ℕ → G}

private instance : DecidableRel Surface.humphriesMeets := fun i j =>
  inferInstanceAs (Decidable ((1 ≤ i ∧ j = i + 1) ∨ (1 ≤ j ∧ i = j + 1) ∨ (i = 0 ∧ j = 4) ∨
    (i = 4 ∧ j = 0)))

/-- The crossings of the curves `0, …, n` of Humphries' system. -/
def pattern (n i j : ℕ) : Option Bool :=
  if i ≤ n ∧ j ≤ n then some (decide (Surface.humphriesMeets i j)) else none

/-- The elements `x 0, …, x n` have the relations of the pattern if those of two curves that cross
satisfy the braid relation and those of two others commute. -/
theorem hasPattern_iff {n : ℕ} : HasPattern (pattern n) x ↔ ∀ i ≤ n, ∀ j ≤ n,
    (Surface.humphriesMeets i j → x i * x j * x i = x j * x i * x j) ∧
      (¬ Surface.humphriesMeets i j → Commute (x i) (x j)) := by
  refine forall_congr' fun i => ?_
  simp only [pattern]
  refine ⟨fun h hi j hj => ?_, fun h j => ?_⟩
  · simpa [hi, hj] using h j
  · by_cases hij : i ≤ n ∧ j ≤ n
    · simpa [hij] using h hij.1 j hij.2
    · simp [hij]

/-- The twist about the second boundary circle of the neighbourhood of the first three curves is the
first of the words `v i`. -/
theorem otherWord_eq (x : ℕ → G) : otherWord x = boundaryTwist x 1 := by
  simp [otherWord, otherMover, boundaryTwist, palindrome, mul_assoc]

section Map

variable {H : Type*} [Group H] (f : H →* G) (y : ℕ → H)

/-- The words up and down the chain are natural. -/
theorem map_palindrome (n : ℕ) : f (palindrome y n) = palindrome (f ∘ y) n := by
  induction n with
  | zero => simp [palindrome]
  | succ n ih => simp [palindrome, ih]

/-- The words `v i` are natural. -/
theorem map_boundaryTwist (i : ℕ) : f (boundaryTwist y i) = boundaryTwist (f ∘ y) i := by
  induction i with
  | zero => simp [boundaryTwist]
  | succ i ih =>
    cases i with
    | zero => simp [boundaryTwist, map_palindrome]
    | succ i => simp [boundaryTwist, ih]

/-- The word for the twist about the last curve of the chain is natural. -/
theorem map_closingTwist (i : ℕ) : f (closingTwist y i) = closingTwist (f ∘ y) i := by
  induction i with
  | zero => simp [closingTwist]
  | succ i ih =>
    cases i with
    | zero => simp [closingTwist]
    | succ i => simp [closingTwist, ih, map_boundaryTwist]

/-- The words of the lantern are natural. -/
theorem map_lanternTwist (k : Fin 3) : f (lanternTwist y k) = lanternTwist (f ∘ y) k := by
  fin_cases k <;> simp [lanternTwist]

end Map

/-- The homomorphism of the free group with given values takes them on its generators. -/
theorem lift_comp_of (x : ℕ → G) : FreeGroup.lift x ∘ FreeGroup.of = x :=
  funext fun _ => FreeGroup.lift_apply_of

/-- The products of the twists inside the lantern agree. -/
theorem lanternTwist_mul (hx : HasPattern (pattern 6) x) :
    lanternTwist x 1 * lanternTwist x 0 * x 0 = x 0 * lanternWord x 1 * lanternWord x 0 := by
  have h := hx.lift_eq (k := 100)
    (w := lanternTwist FreeGroup.of 1 * lanternTwist FreeGroup.of 0 * FreeGroup.of 0)
    (w' := FreeGroup.of 0 * lanternWord FreeGroup.of 1 * lanternWord FreeGroup.of 0)
    (by decide +kernel)
  simpa [lanternTwist, lanternWord, shiftMover, skipMover] using h

/-- The twists about the outer boundary circle are conjugate by what the lantern relation says that
they are, if the relation of the two-holed torus holds. -/
theorem lanternTwist_two_mul (hx : HasPattern (pattern 6) x)
    (hc : (x 1 * x 2 * x 3) ^ 4 = x 0 * otherWord x) :
    lanternTwist x 2 * ((x 1 * x 3 * x 5)⁻¹ * (x 0 * lanternWord x 1 * lanternWord x 0)) =
      (x 1 * x 3 * x 5)⁻¹ * (x 0 * lanternWord x 1 * lanternWord x 0) * lanternWord x 2 := by
  let y : ℕ → FreeGroup ℕ := FreeGroup.of
  let d := (y 1 * y 3 * y 5)⁻¹ * (y 0 * lanternWord y 1 * lanternWord y 0)
  let a := y 1 * y 2 * y 3 * y 4 * y 5
  let c := a * ((y 1 * y 2 * y 3) ^ 4 * (y 0 * otherWord y)⁻¹) * a⁻¹
  have h := hx.lift_eq (k := 200) (w := lanternTwist y 2 * (d * c)) (w' := d * c * lanternWord y 2)
    (by decide +kernel)
  have e : FreeGroup.lift x ∘ y = x := lift_comp_of x
  simpa only [a, c, d, map_mul, map_inv, map_pow, map_lanternWord, map_otherWord, map_lanternTwist,
    e, show ∀ i, FreeGroup.lift x (y i) = x i from congrFun e, hc, mul_inv_cancel, mul_one] using h

/-- **The two forms of the lantern relation are equivalent** if the relation of the two-holed torus
holds. -/
theorem lantern_iff (hx : HasPattern (pattern 6) x)
    (hc : (x 1 * x 2 * x 3) ^ 4 = x 0 * otherWord x) :
    x 1 * x 3 * x 5 * lanternTwist x 2 = lanternTwist x 1 * lanternTwist x 0 * x 0 ↔
      x 0 * lanternWord x 1 * lanternWord x 0 = x 1 * x 3 * x 5 * lanternWord x 2 := by
  have h := lanternTwist_two_mul hx hc
  rw [lanternTwist_mul hx]
  constructor <;> intro e
  · rw [← e, inv_mul_cancel_left] at h
    rw [← e, mul_left_cancel h]
  · rw [e, inv_mul_cancel_left] at h
    rw [e, mul_right_cancel h]

end Published2.Links.Wajnryb
