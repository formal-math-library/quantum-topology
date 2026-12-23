/-
Degrees and label flips on an abstract cube of resolutions.
-/
import Canon.Lemmas.Khovanov.CubeCommutes
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-!
# Degrees on the abstract cube of resolutions

Setting of `Canon.Lemmas.Khovanov.CubeCommutes`: points `X` of a diagram, for every state `s` a
map `circleOf s` from the points onto the circles of the smoothing, and two points `p c`, `q c`
on the two strands at every crossing `c`, such that every edge of the cube is a merge or a split.

* `Refines.sum_label`: a sum over the circles of a smoothing, compared along an edge of the cube.
* `labelSum_of_cubeIncidence_ne_zero`: along a nonzero entry of the incidence matrix, the sum of
  the weights of the labels changes by the weights of the two or three labels involved.
* `qDegree_of_cubeIncidence_ne_zero`: for structure constants supported where the product of
  `a` and `b` is `a + b` modulo two (Khovanov's, Lee's), the degree
  `#(circles labelled 1) - #(circles labelled x) + #(crossings smoothed by 1)` is preserved or
  raised by four; `qDegree_of_cubeIncidence_mulCoeff_ne_zero`: it is preserved by Khovanov's.
* `cubeIncidence_flip`: changing the label of the circle through a fixed point in both
  enhanced states does not change the incidence number, for structure constants invariant under
  such changes (Lee's).
-/

namespace KhovanovB

namespace CubeDegree

open CubeCommutes Finset

section Local

variable {X A B : Type*} [Fintype A] [Fintype B]

/-- **Sums over circles along an edge of the cube.** If `ψ` merges the two circles of `φ` through
`p` and `q`, and two functions on the circles agree away from these, then their sums differ by
the three values on the circles involved. -/
theorem Refines.sum_label {M : Type*} [AddCommGroup M] {φ : X → A} {ψ : X → B} {p q : X}
    (h : Refines φ ψ p q) (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (F : A → M) (G : B → M) (hFG : ∀ z, φ z ≠ φ p → φ z ≠ φ q → G (ψ z) = F (φ z)) :
    ∑ b, G b + F (φ p) + F (φ q) = ∑ a, F a + G (ψ p) := by
  classical
  have hpq : φ p ≠ φ q := h.1
  obtain ⟨σ, hσ⟩ := hφ.hasRightInverse
  have key : ∑ b, G b = ∑ a ∈ univ.erase (φ q), G (ψ (σ a)) := by
    symm
    apply Finset.sum_bij (fun a _ => ψ (σ a))
    · intros
      exact mem_univ _
    · intro a ha a' ha' hEq
      have ha1 : a ≠ φ q := (mem_erase.1 ha).1
      have ha2 : a' ≠ φ q := (mem_erase.1 ha').1
      rcases (h.2.2 _ _).1 hEq with h1 | ⟨h1, h2⟩
      · rw [hσ a, hσ a'] at h1
        exact h1
      · rw [hσ a] at h1
        rw [hσ a'] at h2
        rw [h1.resolve_right ha1, h2.resolve_right ha2]
    · intro b _
      obtain ⟨z, rfl⟩ := hψ b
      by_cases hz : φ z = φ q
      · refine ⟨φ p, mem_erase.2 ⟨hpq, mem_univ _⟩, ?_⟩
        have e1 : ψ (σ (φ p)) = ψ p := h.of_fine_eq (hσ _)
        have e2 : ψ z = ψ q := h.of_fine_eq hz
        rw [e1, e2, h.2.1]
      · exact ⟨φ z, mem_erase.2 ⟨hz, mem_univ _⟩, h.of_fine_eq (hσ _)⟩
    · intros
      rfl
  have hmem : φ p ∈ univ.erase (φ q) := mem_erase.2 ⟨hpq, mem_univ _⟩
  rw [key, ← Finset.add_sum_erase (univ.erase (φ q)) _ hmem,
    ← Finset.add_sum_erase univ F (mem_univ (φ q)),
    ← Finset.add_sum_erase (univ.erase (φ q)) F hmem]
  have e1 : G (ψ (σ (φ p))) = G (ψ p) := congrArg G (h.of_fine_eq (hσ _))
  have e2 : ∑ a ∈ (univ.erase (φ q)).erase (φ p), G (ψ (σ a)) =
      ∑ a ∈ (univ.erase (φ q)).erase (φ p), F a := by
    apply Finset.sum_congr rfl
    intro a ha
    have ha1 : a ≠ φ p := (mem_erase.1 ha).1
    have ha2 : a ≠ φ q := (mem_erase.1 (mem_erase.1 ha).2).1
    have := hFG (σ a) (by rw [hσ a]; exact ha1) (by rw [hσ a]; exact ha2)
    rw [this, hσ a]
  rw [e1, e2]
  abel

omit [Fintype A] [Fintype B] in
/-- **Changing the label of a marked circle along an edge of the cube.** Let `φ` and `ψ` be the
circle maps of the two ends of an edge, a merge or a split at the points `p`, `q`, and change
the labels of the circles through a point `pt` at both ends.  Then the labels away from the
circles through `p` and `q` agree after the change exactly when they did before, and the
structure constant of the edge is the same, provided the structure constants do not change when
the label of one factor and the label of the product are changed together. -/
theorem edge_flip [DecidableEq A] [DecidableEq B] {φ : X → A} {ψ : X → B} {p q : X}
    (hms : MergeOrSplit φ ψ p q) (m Δ : Bool → Bool → Bool → ℤ)
    (hm1 : ∀ a b c, m (!a) b (!c) = m a b c) (hm2 : ∀ a b c, m a (!b) (!c) = m a b c)
    (hΔ1 : ∀ a b c, Δ (!a) (!b) c = Δ a b c) (hΔ2 : ∀ a b c, Δ (!a) b (!c) = Δ a b c)
    (pt : X) (ℓ : A → Bool) (ℓ' : B → Bool) :
    ((∀ z, φ z ≠ φ p → φ z ≠ φ q →
        Function.update ℓ' (ψ pt) (!ℓ' (ψ pt)) (ψ z) = Function.update ℓ (φ pt) (!ℓ (φ pt)) (φ z)) ↔
      ∀ z, φ z ≠ φ p → φ z ≠ φ q → ℓ' (ψ z) = ℓ (φ z)) ∧
    (if φ p = φ q then
        Δ (Function.update ℓ (φ pt) (!ℓ (φ pt)) (φ p))
          (Function.update ℓ' (ψ pt) (!ℓ' (ψ pt)) (ψ p))
          (Function.update ℓ' (ψ pt) (!ℓ' (ψ pt)) (ψ q))
      else
        m (Function.update ℓ (φ pt) (!ℓ (φ pt)) (φ p))
          (Function.update ℓ (φ pt) (!ℓ (φ pt)) (φ q))
          (Function.update ℓ' (ψ pt) (!ℓ' (ψ pt)) (ψ p))) =
      (if φ p = φ q then Δ (ℓ (φ p)) (ℓ' (ψ p)) (ℓ' (ψ q))
        else m (ℓ (φ p)) (ℓ (φ q)) (ℓ' (ψ p))) := by
  have hiff : ∀ z, (ψ z = ψ pt ↔ φ z = φ pt) →
      (Function.update ℓ' (ψ pt) (!ℓ' (ψ pt)) (ψ z) = Function.update ℓ (φ pt) (!ℓ (φ pt)) (φ z) ↔
        ℓ' (ψ z) = ℓ (φ z)) := by
    intro z hz
    by_cases h1 : φ z = φ pt
    · have h2 : ψ z = ψ pt := hz.2 h1
      rw [h1, h2, Function.update_self, Function.update_self]
      cases ℓ' (ψ pt) <;> cases ℓ (φ pt) <;> simp
    · have h2 : ψ z ≠ ψ pt := fun h => h1 (hz.1 h)
      rw [Function.update_of_ne h1, Function.update_of_ne h2]
  by_cases hPQ : φ p = φ q
  · -- a split
    have hr := hms.split hPQ
    rw [if_pos hPQ, if_pos hPQ]
    by_cases hpt : φ pt = φ p
    · have hoff : ∀ z, φ z ≠ φ p → (ψ z = ψ pt ↔ φ z = φ pt) := by
        intro z hz
        constructor
        · intro h
          exact absurd ((hr.of_fine_eq h).trans hpt) hz
        · intro h
          exact absurd (h.trans hpt) hz
      refine ⟨forall_congr' fun z => imp_congr_right fun hz => imp_congr_right fun _ =>
        hiff z (hoff z hz), ?_⟩
      rcases (hr.coarse_eq_iff pt).1 hpt with h1 | h1
      · have h2 : ψ q ≠ ψ pt := fun h => hr.1 (h1.symm ▸ h.symm)
        rw [← hpt, ← h1, Function.update_self, Function.update_self,
          Function.update_of_ne h2, hΔ1]
      · have h2 : ψ p ≠ ψ pt := fun h => hr.1 (h1 ▸ h)
        rw [← hpt, ← h1, Function.update_self, Function.update_self,
          Function.update_of_ne h2, hΔ2]
    · have hpt' : ¬ (ψ pt = ψ p ∨ ψ pt = ψ q) := fun h => hpt ((hr.coarse_eq_iff pt).2 h)
      have hoff : ∀ z, (ψ z = ψ pt ↔ φ z = φ pt) := by
        intro z
        constructor
        · exact hr.of_fine_eq
        · intro h
          rcases (hr.2.2 z pt).1 h with h1 | ⟨-, h1⟩
          · exact h1
          · exact absurd h1 hpt'
      refine ⟨forall_congr' fun z => imp_congr_right fun _ => imp_congr_right fun _ =>
        hiff z (hoff z), ?_⟩
      rw [Function.update_of_ne (Ne.symm hpt),
        Function.update_of_ne (fun h => hpt' (Or.inl h.symm)),
        Function.update_of_ne (fun h => hpt' (Or.inr h.symm))]
  · -- a merge
    have hr := hms.merge hPQ
    rw [if_neg hPQ, if_neg hPQ]
    by_cases hpt : φ pt = φ p ∨ φ pt = φ q
    · have hpt' : ψ pt = ψ p := (hr.coarse_eq_iff pt).2 hpt
      have hoff : ∀ z, φ z ≠ φ p → φ z ≠ φ q → (ψ z = ψ pt ↔ φ z = φ pt) := by
        intro z hz1 hz2
        constructor
        · intro h
          rcases (hr.coarse_eq_iff z).1 (h.trans hpt') with h1 | h1
          · exact absurd h1 hz1
          · exact absurd h1 hz2
        · intro h
          rcases hpt with h1 | h1
          · exact absurd (h.trans h1) hz1
          · exact absurd (h.trans h1) hz2
      refine ⟨forall_congr' fun z => imp_congr_right fun hz1 => imp_congr_right fun hz2 =>
        hiff z (hoff z hz1 hz2), ?_⟩
      rcases hpt with h1 | h1
      · have h2 : φ q ≠ φ pt := fun h => hPQ (h1.symm ▸ h.symm)
        rw [← h1, ← hpt', Function.update_self, Function.update_self,
          Function.update_of_ne h2, hm1]
      · have h2 : φ p ≠ φ pt := fun h => hPQ (h1 ▸ h)
        rw [← h1, ← hpt', Function.update_self, Function.update_self,
          Function.update_of_ne h2, hm2]
    · have hpt' : ψ pt ≠ ψ p := fun h => hpt ((hr.coarse_eq_iff pt).1 h)
      have hoff : ∀ z, φ z ≠ φ p → φ z ≠ φ q → (ψ z = ψ pt ↔ φ z = φ pt) := by
        intro z hz1 hz2
        constructor
        · intro h
          rcases (hr.2.2 z pt).1 h with h1 | ⟨h1, -⟩
          · exact h1
          · rcases h1 with h1 | h1
            · exact absurd h1 hz1
            · exact absurd h1 hz2
        · exact hr.of_fine_eq
      refine ⟨forall_congr' fun z => imp_congr_right fun hz1 => imp_congr_right fun hz2 =>
        hiff z (hoff z hz1 hz2), ?_⟩
      rw [Function.update_of_ne (fun h => hpt (Or.inl h.symm)),
        Function.update_of_ne (fun h => hpt (Or.inr h.symm)),
        Function.update_of_ne (Ne.symm hpt')]

end Local

section Global

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)]

/-- A nonzero entry of the incidence matrix comes from one edge of the cube: a crossing `c` that
changes from the `0`- to the `1`-smoothing, labels that agree away from the circles through
`p c` and `q c`, and a nonzero structure constant. -/
theorem exists_of_cubeIncidence_ne_zero (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (m Δ : Bool → Bool → Bool → ℤ) {x y : Σ s : Fin n → Bool, Circ s → Bool}
    (h : cubeIncidence circleOf p q m Δ x y ≠ 0) :
    ∃ c, x.1 c = false ∧ y.1 = Function.update x.1 c true ∧
      (∀ z : X, circleOf x.1 z ≠ circleOf x.1 (p c) → circleOf x.1 z ≠ circleOf x.1 (q c) →
        y.2 (circleOf y.1 z) = x.2 (circleOf x.1 z)) ∧
      (if circleOf x.1 (p c) = circleOf x.1 (q c) then
        Δ (x.2 (circleOf x.1 (p c))) (y.2 (circleOf y.1 (p c))) (y.2 (circleOf y.1 (q c)))
      else
        m (x.2 (circleOf x.1 (p c))) (x.2 (circleOf x.1 (q c))) (y.2 (circleOf y.1 (p c)))) ≠ 0 := by
  unfold cubeIncidence at h
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨c, ?_⟩
  by_cases hcond : x.1 c = false ∧ y.1 = Function.update x.1 c true ∧
      ∀ z : X, circleOf x.1 z ≠ circleOf x.1 (p c) → circleOf x.1 z ≠ circleOf x.1 (q c) →
        y.2 (circleOf y.1 z) = x.2 (circleOf x.1 z)
  · rw [if_pos hcond] at hc
    exact ⟨hcond.1, hcond.2.1, hcond.2.2, right_ne_zero_of_mul hc⟩
  · rw [if_neg hcond] at hc
    exact absurd rfl hc

variable [∀ s, Fintype (Circ s)]

/-- The sum of the weights `w` of the labels of an enhanced state. -/
def labelSum (w : Bool → ℤ) (x : Σ s : Fin n → Bool, Circ s → Bool) : ℤ :=
  ∑ C : Circ x.1, w (x.2 C)

/-- The number of crossings that a state smooths by `1`. -/
def height (x : Σ s : Fin n → Bool, Circ s → Bool) : ℤ :=
  ((univ.filter fun k => x.1 k = true).card : ℤ)

omit [Fintype X] [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)] in
theorem height_of_update {x y : Σ s : Fin n → Bool, Circ s → Bool} {c : Fin n}
    (hc : x.1 c = false) (hy : y.1 = Function.update x.1 c true) : height y = height x + 1 := by
  classical
  unfold height
  have : (univ.filter fun k => y.1 k = true) = insert c (univ.filter fun k => x.1 k = true) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    rw [hy]
    by_cases hk : k = c
    · subst hk
      simp
    · simp [hk]
  rw [this, card_insert_of_notMem (by simp [hc])]
  push_cast
  ring

/-- **Weights along a nonzero entry.** Along a nonzero entry of the incidence matrix one crossing
`c` changes; either the circles through `p c` and `q c` are merged, or their common circle is
split, and the sum of the weights of the labels changes by the weights of the labels of these
circles. -/
theorem labelSum_of_cubeIncidence_ne_zero (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (m Δ : Bool → Bool → Bool → ℤ) (w : Bool → ℤ) {x y : Σ s : Fin n → Bool, Circ s → Bool}
    (h : cubeIncidence circleOf p q m Δ x y ≠ 0) :
    ∃ c, x.1 c = false ∧ y.1 = Function.update x.1 c true ∧
      ((m (x.2 (circleOf x.1 (p c))) (x.2 (circleOf x.1 (q c))) (y.2 (circleOf y.1 (p c))) ≠ 0 ∧
          labelSum w y + w (x.2 (circleOf x.1 (p c))) + w (x.2 (circleOf x.1 (q c))) =
            labelSum w x + w (y.2 (circleOf y.1 (p c)))) ∨
        (Δ (x.2 (circleOf x.1 (p c))) (y.2 (circleOf y.1 (p c))) (y.2 (circleOf y.1 (q c))) ≠ 0 ∧
          labelSum w x + w (y.2 (circleOf y.1 (p c))) + w (y.2 (circleOf y.1 (q c))) =
            labelSum w y + w (x.2 (circleOf x.1 (p c))))) := by
  obtain ⟨c, hc, hy, hoff, hcoef⟩ := exists_of_cubeIncidence_ne_zero circleOf p q m Δ h
  refine ⟨c, hc, hy, ?_⟩
  have hms := hMS x.1 y.1 c hc hy
  by_cases hPQ : circleOf x.1 (p c) = circleOf x.1 (q c)
  · rw [if_pos hPQ] at hcoef
    refine Or.inr ⟨hcoef, ?_⟩
    have hr := hms.split hPQ
    refine Refines.sum_label hr (hsurj y.1) (hsurj x.1) (fun C => w (y.2 C)) (fun C => w (x.2 C))
      ?_
    intro z hz1 hz2
    have hz : circleOf x.1 z ≠ circleOf x.1 (p c) := by
      intro hz
      rcases (hr.coarse_eq_iff z).1 hz with h1 | h1
      · exact hz1 h1
      · exact hz2 h1
    rw [hoff z hz (hPQ ▸ hz)]
  · rw [if_neg hPQ] at hcoef
    refine Or.inl ⟨hcoef, ?_⟩
    have hr := hms.merge hPQ
    refine Refines.sum_label hr (hsurj x.1) (hsurj y.1) (fun C => w (x.2 C)) (fun C => w (y.2 C))
      ?_
    intro z hz1 hz2
    rw [hoff z hz1 hz2]

/-- The degree of an enhanced state: the number of circles labelled `1 = false`, minus the
number of circles labelled `x = true`, plus the number of crossings smoothed by `1`. -/
def qDegree (x : Σ s : Fin n → Bool, Circ s → Bool) : ℤ :=
  labelSum (fun b => if b then -1 else 1) x + height x

/-- **The degree along a nonzero entry, for structure constants of Lee type.** If the structure
constants of the multiplication vanish unless the label of the product is the sum modulo two of
the labels of the factors, and those of the comultiplication vanish unless the three labels add
up to one modulo two, then a nonzero entry of the incidence matrix preserves the degree or raises
it by four. -/
theorem qDegree_of_cubeIncidence_ne_zero (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (m Δ : Bool → Bool → Bool → ℤ) (hm : ∀ a b c, m a b c ≠ 0 → c = xor a b)
    (hΔ : ∀ a b c, Δ a b c ≠ 0 → xor a (xor b c) = true)
    {x y : Σ s : Fin n → Bool, Circ s → Bool} (h : cubeIncidence circleOf p q m Δ x y ≠ 0) :
    height y = height x + 1 ∧ (qDegree y = qDegree x ∨ qDegree y = qDegree x + 4) := by
  obtain ⟨c, hc, hy, hcase⟩ := labelSum_of_cubeIncidence_ne_zero circleOf p q hsurj hMS m Δ
    (fun b => if b then -1 else 1) h
  have hh := height_of_update hc hy
  refine ⟨hh, ?_⟩
  unfold qDegree
  rcases hcase with ⟨hne, hsum⟩ | ⟨hne, hsum⟩
  · have := hm _ _ _ hne
    revert hsum this
    cases x.2 (circleOf x.1 (p c)) <;> cases x.2 (circleOf x.1 (q c)) <;>
      cases y.2 (circleOf y.1 (p c)) <;> simp <;> intro hsum <;> omega
  · have := hΔ _ _ _ hne
    revert hsum this
    cases x.2 (circleOf x.1 (p c)) <;> cases y.2 (circleOf y.1 (p c)) <;>
      cases y.2 (circleOf y.1 (q c)) <;> simp <;> intro hsum <;> omega

/-- **Khovanov's differential preserves the degree**: a nonzero entry of the incidence matrix
built from the structure constants of `ℤ[x]/(x²)` raises the number of `1`-smoothings by one and
preserves the degree. -/
theorem qDegree_of_cubeIncidence_mulCoeff_ne_zero (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    {x y : Σ s : Fin n → Bool, Circ s → Bool}
    (h : cubeIncidence circleOf p q mulCoeff comulCoeff x y ≠ 0) :
    height y = height x + 1 ∧ qDegree y = qDegree x := by
  obtain ⟨c, hc, hy, hcase⟩ := labelSum_of_cubeIncidence_ne_zero circleOf p q hsurj hMS
    mulCoeff comulCoeff (fun b => if b then -1 else 1) h
  have hh := height_of_update hc hy
  refine ⟨hh, ?_⟩
  unfold qDegree
  rcases hcase with ⟨hne, hsum⟩ | ⟨hne, hsum⟩
  · revert hsum hne
    cases x.2 (circleOf x.1 (p c)) <;> cases x.2 (circleOf x.1 (q c)) <;>
      cases y.2 (circleOf y.1 (p c)) <;> simp [mulCoeff] <;> intro hsum <;> omega
  · revert hsum hne
    cases x.2 (circleOf x.1 (p c)) <;> cases y.2 (circleOf y.1 (p c)) <;>
      cases y.2 (circleOf y.1 (q c)) <;> simp [comulCoeff] <;> intro hsum <;> omega

omit [∀ s, Fintype (Circ s)] in
/-- The enhanced state `x` with the label of its circle through the point `pt` changed. -/
def flip (circleOf : ∀ s, X → Circ s) (pt : X) (x : Σ s : Fin n → Bool, Circ s → Bool) :
    Σ s : Fin n → Bool, Circ s → Bool :=
  ⟨x.1, Function.update x.2 (circleOf x.1 pt) (!x.2 (circleOf x.1 pt))⟩

omit [Fintype X] [∀ s, Fintype (Circ s)] in
theorem flip_flip (circleOf : ∀ s, X → Circ s) (pt : X)
    (x : Σ s : Fin n → Bool, Circ s → Bool) : flip circleOf pt (flip circleOf pt x) = x := by
  obtain ⟨s, ℓ⟩ := x
  unfold flip
  simp

omit [Fintype X] in
/-- Changing the label of one circle changes the degree by two, up or down. -/
theorem qDegree_flip (circleOf : ∀ s, X → Circ s) (pt : X)
    (x : Σ s : Fin n → Bool, Circ s → Bool) :
    qDegree (flip circleOf pt x) = qDegree x + 2 ∨ qDegree (flip circleOf pt x) = qDegree x - 2 := by
  obtain ⟨s, ℓ⟩ := x
  have hh : height (flip circleOf pt ⟨s, ℓ⟩) = height (⟨s, ℓ⟩ : Σ s : Fin n → Bool, Circ s → Bool) :=
    rfl
  have h1 : labelSum (fun b => if b then -1 else 1) (flip circleOf pt ⟨s, ℓ⟩) =
      (if (!ℓ (circleOf s pt)) = true then -1 else 1) +
        ∑ C ∈ univ.erase (circleOf s pt), (if ℓ C = true then (-1 : ℤ) else 1) := by
    unfold labelSum flip
    rw [← Finset.add_sum_erase univ _ (mem_univ (circleOf s pt))]
    simp only [Function.update_self]
    congr 1
    apply Finset.sum_congr rfl
    intro C hC
    simp only [Function.update_of_ne (mem_erase.1 hC).1]
  have h2 : labelSum (fun b => if b then -1 else 1)
      (⟨s, ℓ⟩ : Σ s : Fin n → Bool, Circ s → Bool) =
      (if ℓ (circleOf s pt) = true then -1 else 1) +
        ∑ C ∈ univ.erase (circleOf s pt), (if ℓ C = true then (-1 : ℤ) else 1) := by
    unfold labelSum
    rw [← Finset.add_sum_erase univ _ (mem_univ (circleOf s pt))]
  unfold qDegree
  rw [hh, h1, h2]
  cases ℓ (circleOf s pt) <;> simp <;> omega

omit [∀ s, Fintype (Circ s)] in
/-- **The label of a marked circle and the incidence matrix.** If the structure constants do not
change when the label of one factor and the label of the product are changed together (as for
Lee's deformation), then changing the label of the circle through a fixed point in both enhanced
states does not change the incidence number: the map that changes this label commutes with the
differential. -/
theorem cubeIncidence_flip (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (m Δ : Bool → Bool → Bool → ℤ)
    (hm1 : ∀ a b c, m (!a) b (!c) = m a b c) (hm2 : ∀ a b c, m a (!b) (!c) = m a b c)
    (hΔ1 : ∀ a b c, Δ (!a) (!b) c = Δ a b c) (hΔ2 : ∀ a b c, Δ (!a) b (!c) = Δ a b c)
    (pt : X) (x y : Σ s : Fin n → Bool, Circ s → Bool) :
    cubeIncidence circleOf p q m Δ (flip circleOf pt x) (flip circleOf pt y) =
      cubeIncidence circleOf p q m Δ x y := by
  obtain ⟨s, ℓ⟩ := x
  obtain ⟨s', ℓ'⟩ := y
  unfold cubeIncidence flip
  apply Finset.sum_congr rfl
  intro c _
  dsimp only
  by_cases h1 : s c = false ∧ s' = Function.update s c true
  · have hms := hMS s s' c h1.1 h1.2
    obtain ⟨e1, e2⟩ := edge_flip hms m Δ hm1 hm2 hΔ1 hΔ2 pt ℓ ℓ'
    refine if_congr (and_congr_right fun _ => and_congr_right fun _ => e1) ?_ rfl
    rw [e2]
  · rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg (fun h => h1 ⟨h.1, h.2.1⟩)]

end Global

end CubeDegree

end KhovanovB
