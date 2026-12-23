import Canon.Lemmas.Khovanov.CubeCommutes
import Canon.Lemmas.Homology.Matching
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Lee's deformation on an abstract cube of resolutions

The cube is given as in `Canon/Lemmas/Khovanov/CubeCommutes.lean`: a finite set `X` of points of a
diagram, for every state `s : Fin n → Bool` a surjection `circleOf s` from the points to the
circles of the smoothing `s`, and two points `p c`, `q c` on the two strands at every crossing
`c`, such that changing one crossing merges the two circles through `p c` and `q c` or cuts their
common circle in two.

Lee's differential uses the algebra `ℚ[x]/(x² - 1)` with `Δ 1 = 1 ⊗ x + x ⊗ 1` and
`Δ x = x ⊗ x + 1 ⊗ 1`.  The monomial basis of the chain module is replaced by the basis of the
points of `{1, -1}^circles`: a labelling of the circles of a state by `1` and `x` is a monomial,
and its value at a colouring of the circles by `1` and `-1` is the entry of the character table.
In the new basis a merge is the identity on colourings that agree on the two circles and a split
multiplies by `2` times the colour, so the differential preserves the colouring of the points.
For a fixed colouring of the points the crossings whose two strands carry the same colour can be
changed freely, and changing the first of them is a matching of the basis; what is left are the
enhanced states whose two strands carry different colours at every crossing.

## Main results

* `KhovanovB.LeeCube.leeMatrix_mul_self`: Lee's incidence matrix squares to zero.
* `KhovanovB.LeeCube.finrank_homology`: the dimension of the homology of Lee's differential is the
  number of enhanced states whose two strands at every crossing carry different labels.
-/

namespace KhovanovB

namespace LeeCube

open Finset CubeCommutes

/-- Structure constants of the multiplication of `ℤ[x]/(x² - 1)` on the basis `1 = false`,
`x = true`: `leeMul a b c` is the coefficient of `c` in `a * b`. -/
def leeMul (a b c : Bool) : ℤ :=
  if c = xor a b then 1 else 0

/-- Structure constants of Lee's comultiplication: `leeComul a b c` is the coefficient of `b ⊗ c`
in `Δ a`, with `Δ 1 = 1 ⊗ x + x ⊗ 1` and `Δ x = x ⊗ x + 1 ⊗ 1`. -/
def leeComul (a b c : Bool) : ℤ :=
  if xor b c = !a then 1 else 0

/-- The sign of a colour: `1` for `false`, `-1` for `true`. -/
def sg (b : Bool) : ℚ :=
  if b then -1 else 1

theorem sg_ne_zero (b : Bool) : sg b ≠ 0 := by
  cases b <;> norm_num [sg]

section Local

variable {X A B : Type*}

/-- Under a merge of the circles through `p` and `q`, a product over the fine circles is the
product of the factors of the two merged circles and of the factors of the other coarse
circles. -/
theorem prod_fine {M : Type*} [CommMonoid M] [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] {φ : X → A} {ψ : X → B} {p q : X} (h : Refines φ ψ p q)
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) (G : A → M) (F : B → M)
    (hFG : ∀ z, ψ z ≠ ψ p → F (ψ z) = G (φ z)) :
    ∏ a, G a = G (φ p) * G (φ q) * ∏ b ∈ univ.erase (ψ p), F b := by
  rw [← Finset.mul_prod_erase univ G (mem_univ (φ p)),
    ← Finset.mul_prod_erase (univ.erase (φ p)) G (a := φ q) (by simp [Ne.symm h.1]), mul_assoc]
  congr 2
  have hσ : ∀ a, φ (Function.surjInv hφ a) = a := Function.surjInv_eq hφ
  have hτ : ∀ b, ψ (Function.surjInv hψ b) = b := Function.surjInv_eq hψ
  have key : ∀ a, a ≠ φ p → a ≠ φ q → ψ (Function.surjInv hφ a) ≠ ψ p := by
    intro a h1 h2 h3
    rcases (h.coarse_eq_iff _).1 h3 with h4 | h4
    · exact h1 ((hσ a).symm.trans h4)
    · exact h2 ((hσ a).symm.trans h4)
  refine Finset.prod_nbij' (fun a => ψ (Function.surjInv hφ a))
    (fun b => φ (Function.surjInv hψ b)) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_erase, mem_univ, and_true, ne_eq] at ha ⊢
    exact key a ha.2 ha.1
  · intro b hb
    simp only [mem_erase, mem_univ, and_true, ne_eq] at hb ⊢
    constructor
    · intro h1
      apply hb
      rw [← hτ b, h.of_fine_eq h1, h.2.1]
    · intro h1
      apply hb
      rw [← hτ b, h.of_fine_eq h1]
  · intro a ha
    simp only [mem_erase, mem_univ, and_true, ne_eq] at ha
    have h1 := hτ (ψ (Function.surjInv hφ a))
    rcases (h.2.2 _ _).1 h1 with h2 | ⟨-, h2⟩
    · exact h2.trans (hσ a)
    · rw [hσ a] at h2
      rcases h2 with h2 | h2
      · exact absurd h2 ha.2
      · exact absurd h2 ha.1
  · intro b _
    have h1 := hσ (φ (Function.surjInv hψ b))
    exact (h.of_fine_eq h1).trans (hτ b)
  · intro a ha
    simp only [mem_erase, mem_univ, and_true, ne_eq] at ha
    rw [hFG _ (key a ha.2 ha.1), hσ a]


variable [Fintype X] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The value of the monomial `ε` (the product of the variables of the circles labelled `x`) at
the point `κ` of `{1, -1}^A` (`true` is `-1`): an entry of the character table. -/
def chi (ε κ : A → Bool) : ℚ :=
  ∏ a, sg (ε a && κ a)

/-- The coefficient of the colouring `κ'` of the circles of the smoothing `g` in the image of the
colouring `κ` of the circles of the smoothing `f` under an edge map, in the basis of colourings:
the two colourings must colour the points in the same way; a merge has weight `1` and a split of
a circle of colour `±1` has weight `±2`. -/
def wCoeff (f : X → A) (g : X → B) (p q : X) (κ : A → Bool) (κ' : B → Bool) : ℚ :=
  if ∀ z, κ' (g z) = κ (f z) then (if f p = f q then 2 * sg (κ (f p)) else 1) else 0

/-- The character table intertwines a merge with its weight. -/
theorem sum_edgeCoeff_mul_chi_merge {f : X → A} {g : X → B} {p q : X} (h : Refines f g p q)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (ε : A → Bool) (κ' : B → Bool) :
    ∑ ε' : B → Bool, (edgeCoeff f g p q leeMul leeComul ε ε' : ℚ) * chi ε' κ' =
      ∑ κ : A → Bool, chi ε κ * wCoeff f g p q κ κ' := by
  classical
  have hσ : ∀ a, f (Function.surjInv hf a) = a := Function.surjInv_eq hf
  have hτ : ∀ b, g (Function.surjInv hg b) = b := Function.surjInv_eq hg
  -- the only colouring of the fine circles compatible with `κ'`
  set κ₀ : A → Bool := fun a => κ' (g (Function.surjInv hf a)) with hκ₀
  have hκ₀' : ∀ z, κ' (g z) = κ₀ (f z) := by
    intro z
    show κ' (g z) = κ' (g (Function.surjInv hf (f z)))
    rw [h.of_fine_eq (hσ (f z))]
  have hR : ∑ κ : A → Bool, chi ε κ * wCoeff f g p q κ κ' = chi ε κ₀ := by
    rw [Finset.sum_eq_single κ₀]
    · unfold wCoeff
      rw [if_pos hκ₀', if_neg h.1, mul_one]
    · intro κ _ hne
      unfold wCoeff
      rw [if_neg, mul_zero]
      intro hc
      apply hne
      funext a
      rw [← hσ a, ← hc, ← hκ₀']
    · intro h'
      exact absurd (mem_univ _) h'
  -- the only labelling of the coarse circles in the image of `ε`
  set ε₀ : B → Bool := fun b =>
    if b = g p then xor (ε (f p)) (ε (f q)) else ε (f (Function.surjInv hg b)) with hε₀
  have hoff : ∀ z, f z ≠ f p → f z ≠ f q → g z ≠ g p := by
    intro z h1 h2 h3
    rcases (h.coarse_eq_iff z).1 h3 with h4 | h4
    exacts [h1 h4, h2 h4]
  have hε₀' : ∀ z, f z ≠ f p → f z ≠ f q → ε₀ (g z) = ε (f z) := by
    intro z h1 h2
    have h3 := hoff z h1 h2
    simp only [hε₀, if_neg h3]
    rcases (h.2.2 _ _).1 (hτ (g z)) with h4 | ⟨-, h4⟩
    · rw [h4]
    · rcases h4 with h4 | h4
      exacts [absurd h4 h1, absurd h4 h2]
  have hL : ∑ ε' : B → Bool, (edgeCoeff f g p q leeMul leeComul ε ε' : ℚ) * chi ε' κ' =
      chi ε₀ κ' := by
    rw [Finset.sum_eq_single ε₀]
    · unfold edgeCoeff
      rw [if_pos hε₀', if_neg h.1]
      simp [leeMul, hε₀]
    · intro ε' _ hne
      have h0 : edgeCoeff f g p q leeMul leeComul ε ε' = 0 := by
        unfold edgeCoeff
        by_cases hc : ∀ z : X, f z ≠ f p → f z ≠ f q → ε' (g z) = ε (f z)
        · rw [if_pos hc, if_neg h.1]
          unfold leeMul
          rw [if_neg]
          intro hv
          apply hne
          funext b
          by_cases hb : b = g p
          · subst hb
            simp [hε₀, hv]
          · simp only [hε₀, if_neg hb]
            have h1 : f (Function.surjInv hg b) ≠ f p := fun h1 =>
              hb (by rw [← hτ b, h.of_fine_eq h1])
            have h2 : f (Function.surjInv hg b) ≠ f q := fun h2 =>
              hb (by rw [← hτ b, h.of_fine_eq h2, h.2.1])
            rw [← hc _ h1 h2, hτ b]
        · rw [if_neg hc]
      rw [h0]
      simp
    · intro h'
      exact absurd (mem_univ _) h'
  rw [hL, hR]
  unfold chi
  rw [prod_fine h hf hg (fun a => sg (ε a && κ₀ a)) (fun b => sg (ε₀ b && κ' b)),
    ← Finset.mul_prod_erase univ _ (mem_univ (g p))]
  · congr 1
    rw [← hκ₀' p, ← hκ₀' q, ← h.2.1]
    simp only [hε₀, if_true]
    cases ε (f p) <;> cases ε (f q) <;> cases κ' (g p) <;> norm_num [sg]
  · intro z hz
    have h1 : f z ≠ f p := fun h1 => hz (h.of_fine_eq h1)
    have h2 : f z ≠ f q := fun h2 => hz ((h.of_fine_eq h2).trans h.2.1.symm)
    show sg (ε₀ (g z) && κ' (g z)) = sg (ε (f z) && κ₀ (f z))
    rw [hε₀' z h1 h2, hκ₀' z]

/-- The character table intertwines a split with its weight. -/
theorem sum_edgeCoeff_mul_chi_split {f : X → A} {g : X → B} {p q : X} (h : Refines g f p q)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (ε : A → Bool) (κ' : B → Bool) :
    ∑ ε' : B → Bool, (edgeCoeff f g p q leeMul leeComul ε ε' : ℚ) * chi ε' κ' =
      ∑ κ : A → Bool, chi ε κ * wCoeff f g p q κ κ' := by
  classical
  have hσ : ∀ a, f (Function.surjInv hf a) = a := Function.surjInv_eq hf
  have hτ : ∀ b, g (Function.surjInv hg b) = b := Function.surjInv_eq hg
  have hpq : f p = f q := h.2.1
  -- the common factor: the circles away from the crossing
  set T : ℚ := ∏ a ∈ univ.erase (f p), sg (ε a && κ' (g (Function.surjInv hf a))) with hT
  have hchi : ∀ ε' : B → Bool, (∀ z, f z ≠ f p → f z ≠ f q → ε' (g z) = ε (f z)) →
      chi ε' κ' = sg (ε' (g p) && κ' (g p)) * sg (ε' (g q) && κ' (g q)) * T := by
    intro ε' hc
    unfold chi
    rw [prod_fine h hg hf (fun b => sg (ε' b && κ' b))
      (fun a => sg (ε a && κ' (g (Function.surjInv hf a))))]
    intro z hz
    have h1 : f z ≠ f q := fun h1 => hz (h1.trans hpq.symm)
    show sg (ε (f z) && κ' (g (Function.surjInv hf (f z)))) = sg (ε' (g z) && κ' (g z))
    rw [hc z hz h1]
    rcases (h.2.2 _ _).1 (hσ (f z)) with h2 | ⟨-, h2⟩
    · rw [h2]
    · exact absurd ((h.coarse_eq_iff z).2 h2) hz
  have hR : ∑ κ : A → Bool, chi ε κ * wCoeff f g p q κ κ' =
      if κ' (g p) = κ' (g q) then 2 * sg (κ' (g p)) * sg (ε (f p) && κ' (g p)) * T else 0 := by
    by_cases hk : κ' (g p) = κ' (g q)
    · rw [if_pos hk]
      set κ₀ : A → Bool := fun a => κ' (g (Function.surjInv hf a)) with hκ₀
      have hκ₀' : ∀ z, κ' (g z) = κ₀ (f z) := by
        intro z
        show κ' (g z) = κ' (g (Function.surjInv hf (f z)))
        rcases (h.2.2 _ _).1 (hσ (f z)) with h2 | ⟨h2, h3⟩
        · rw [h2]
        · rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> simp [h2, h3, hk]
      rw [Finset.sum_eq_single κ₀]
      · unfold wCoeff
        rw [if_pos hκ₀', if_pos hpq, ← hκ₀' p]
        unfold chi
        rw [← Finset.mul_prod_erase univ _ (mem_univ (f p)), ← hκ₀' p]
        ring
      · intro κ _ hne
        unfold wCoeff
        rw [if_neg, mul_zero]
        intro hc
        apply hne
        funext a
        rw [← hσ a, ← hc, ← hκ₀']
      · intro h'
        exact absurd (mem_univ _) h'
    · rw [if_neg hk]
      apply Finset.sum_eq_zero
      intro κ _
      unfold wCoeff
      rw [if_neg, mul_zero]
      intro hc
      apply hk
      rw [hc p, hc q, hpq]
  -- the two labellings of the fine circles in the image of `ε`
  set εβ : Bool → B → Bool := fun β b =>
    if b = g p then β else if b = g q then xor β (!ε (f p))
      else ε (f (Function.surjInv hg b)) with hεβ
  have hεβ_p : ∀ β, εβ β (g p) = β := fun β => by simp [hεβ]
  have hεβ_q : ∀ β, εβ β (g q) = xor β (!ε (f p)) := fun β => by simp [hεβ, Ne.symm h.1]
  have hεβ_off : ∀ β z, f z ≠ f p → f z ≠ f q → εβ β (g z) = ε (f z) := by
    intro β z h1 h2
    have h3 : g z ≠ g p := fun h3 => h1 (h.of_fine_eq h3)
    have h4 : g z ≠ g q := fun h4 => h2 (h.of_fine_eq h4)
    simp only [hεβ, if_neg h3, if_neg h4]
    rw [h.of_fine_eq (hτ (g z))]
  have hcoef : ∀ β, edgeCoeff f g p q leeMul leeComul ε (εβ β) = 1 := by
    intro β
    unfold edgeCoeff
    rw [if_pos (hεβ_off β), if_pos hpq, hεβ_p, hεβ_q]
    unfold leeComul
    cases β <;> cases ε (f p) <;> rfl
  have hL : ∑ ε' : B → Bool, (edgeCoeff f g p q leeMul leeComul ε ε' : ℚ) * chi ε' κ' =
      chi (εβ false) κ' + chi (εβ true) κ' := by
    rw [Finset.sum_eq_add (εβ false) (εβ true)]
    · rw [hcoef, hcoef]
      simp
    · intro hft
      have := congrFun hft (g p)
      rw [hεβ_p, hεβ_p] at this
      exact Bool.noConfusion this
    · intro ε' _ hne
      have h0 : edgeCoeff f g p q leeMul leeComul ε ε' = 0 := by
        unfold edgeCoeff
        by_cases hc : ∀ z : X, f z ≠ f p → f z ≠ f q → ε' (g z) = ε (f z)
        · rw [if_pos hc, if_pos hpq]
          unfold leeComul
          rw [if_neg]
          intro hv
          have hε' : ε' = εβ (ε' (g p)) := by
            funext b
            by_cases hb : b = g p
            · subst hb
              rw [hεβ_p]
            · by_cases hb' : b = g q
              · subst hb'
                rw [hεβ_q]
                revert hv
                cases ε' (g p) <;> cases ε' (g q) <;> cases ε (f p) <;> simp
              · simp only [hεβ, if_neg hb, if_neg hb']
                have h1 : f (Function.surjInv hg b) ≠ f p := by
                  intro h1
                  rcases (h.coarse_eq_iff _).1 h1 with h2 | h2
                  · exact hb ((hτ b).symm.trans h2)
                  · exact hb' ((hτ b).symm.trans h2)
                have h2 : f (Function.surjInv hg b) ≠ f q := fun h2 => h1 (h2.trans hpq.symm)
                rw [← hc _ h1 h2, hτ b]
          rcases hb : ε' (g p) with _ | _
          · exact hne.1 (by rw [hε', hb])
          · exact hne.2 (by rw [hε', hb])
        · rw [if_neg hc]
      rw [h0]
      simp
    · intro h'
      exact absurd (mem_univ _) h'
    · intro h'
      exact absurd (mem_univ _) h'
  rw [hL, hR, hchi _ (hεβ_off false), hchi _ (hεβ_off true)]
  simp only [hεβ_p, hεβ_q]
  by_cases hk : κ' (g p) = κ' (g q)
  · rw [if_pos hk, ← hk]
    cases ε (f p) <;> cases κ' (g p) <;> norm_num [sg] <;> ring
  · rw [if_neg hk]
    have hk' : κ' (g q) = !κ' (g p) := by
      revert hk
      cases κ' (g p) <;> cases κ' (g q) <;> simp
    rw [hk']
    cases ε (f p) <;> cases κ' (g p) <;> norm_num [sg]

/-- **The character table intertwines every edge map with its weight.** -/
theorem sum_edgeCoeff_mul_chi {f : X → A} {g : X → B} {p q : X} (h : MergeOrSplit f g p q)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (ε : A → Bool) (κ' : B → Bool) :
    ∑ ε' : B → Bool, (edgeCoeff f g p q leeMul leeComul ε ε' : ℚ) * chi ε' κ' =
      ∑ κ : A → Bool, chi ε κ * wCoeff f g p q κ κ' := by
  by_cases hpq : f p = f q
  · exact sum_edgeCoeff_mul_chi_split (h.split hpq) hf hg ε κ'
  · exact sum_edgeCoeff_mul_chi_merge (h.merge hpq) hf hg ε κ'


omit [Fintype X] [Fintype B] [DecidableEq B] in
/-- Orthogonality of the characters of `(ℤ/2)^A`. -/
theorem sum_chi_mul_chi (ε ε' : A → Bool) :
    ∑ κ : A → Bool, chi ε κ * chi ε' κ = if ε = ε' then 2 ^ Fintype.card A else 0 := by
  unfold chi
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun a b => sg (ε a && b) * sg (ε' a && b))]
  have h : ∀ a, ∑ b : Bool, sg (ε a && b) * sg (ε' a && b) = if ε a = ε' a then 2 else 0 := by
    intro a
    rw [Fintype.sum_bool]
    cases ε a <;> cases ε' a <;> norm_num [sg]
  simp_rw [h]
  rw [Fintype.prod_ite_zero]
  simp [funext_iff, Finset.card_univ]

omit [Fintype A] [Fintype B] [DecidableEq B] in
/-- The weight of an edge is not zero exactly between colourings that colour the points in the
same way. -/
theorem wCoeff_ne_zero_iff {f : X → A} {g : X → B} {p q : X} {κ : A → Bool} {κ' : B → Bool} :
    wCoeff f g p q κ κ' ≠ 0 ↔ ∀ z, κ' (g z) = κ (f z) := by
  unfold wCoeff
  constructor
  · intro h
    by_contra hc
    exact h (if_neg hc)
  · intro h
    rw [if_pos h]
    split_ifs
    · exact mul_ne_zero two_ne_zero (sg_ne_zero _)
    · exact one_ne_zero

omit [Fintype X] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- If two colourings of the circles of two neighbouring smoothings colour the points in the same
way, the two strands at the crossing have the same colour. -/
theorem col_eq_of_mergeOrSplit {f : X → A} {g : X → B} {p q : X} (h : MergeOrSplit f g p q)
    {κ : A → Bool} {κ' : B → Bool} (hκ : ∀ z, κ' (g z) = κ (f z)) : κ (f p) = κ (f q) := by
  rcases h with R | R
  · rw [← hκ p, ← hκ q, R.2.1]
  · rw [R.2.1]

omit [Fintype X] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- A colouring of the circles of a smoothing in which the two strands at a crossing have the same
colour is carried to the neighbouring smoothing by any choice of points on its circles. -/
theorem col_surjInv_of_mergeOrSplit {f : X → A} {g : X → B} {p q : X} (h : MergeOrSplit f g p q)
    (hg : Function.Surjective g) {κ : A → Bool} (hκ : κ (f p) = κ (f q)) (z : X) :
    κ (f (Function.surjInv hg (g z))) = κ (f z) := by
  have h1 : g (Function.surjInv hg (g z)) = g z := Function.surjInv_eq hg (g z)
  rcases h with R | R
  · rcases (R.2.2 _ _).1 h1 with h2 | ⟨h2, h3⟩
    · rw [h2]
    · rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> simp [h2, h3, hκ]
  · rw [R.of_fine_eq h1]

end Local

section Global

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]

/-- The colouring of the points given by a labelling of the circles of a state. -/
def col (circleOf : ∀ s, X → Circ s) (x : Σ s : Fin n → Bool, Circ s → Bool) : X → Bool :=
  fun z => x.2 (circleOf x.1 z)

omit [Fintype X] [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)] in
/-- An enhanced state is determined by its state and the colouring of the points. -/
theorem ext_of_col {circleOf : ∀ s, X → Circ s} (hsurj : ∀ s, Function.Surjective (circleOf s))
    {x y : Σ s : Fin n → Bool, Circ s → Bool} (h1 : x.1 = y.1)
    (h2 : col circleOf x = col circleOf y) : x = y := by
  obtain ⟨s, κ⟩ := x
  obtain ⟨s', κ'⟩ := y
  dsimp only at h1
  subst h1
  congr 1
  funext a
  obtain ⟨z, rfl⟩ := hsurj s a
  exact congrFun h2 z

/-- Lee's incidence matrix with rational entries. -/
def leeMatrix (circleOf : ∀ s, X → Circ s) (p q : Fin n → X) :
    Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℚ :=
  fun x y => (cubeIncidence circleOf p q leeMul leeComul x y : ℚ)

/-- The coefficient of the cube edge at the crossing `c` in the basis of colourings. -/
def wEntry (circleOf : ∀ s, X → Circ s) (p q : Fin n → X) (c : Fin n)
    (x y : Σ s : Fin n → Bool, Circ s → Bool) : ℚ :=
  if x.1 c = false ∧ y.1 = Function.update x.1 c true then
    wCoeff (circleOf x.1) (circleOf y.1) (p c) (q c) x.2 y.2
  else 0

/-- Lee's incidence matrix in the basis of colourings. -/
def wMatrix (circleOf : ∀ s, X → Circ s) (p q : Fin n → X) :
    Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℚ :=
  fun x y => ∑ c : Fin n, (edgeSign x.1 c : ℚ) * wEntry circleOf p q c x y

/-- The character table of all states: the block diagonal matrix of the values of the monomials
at the colourings. -/
def charMatrix (Circ : (Fin n → Bool) → Type*) [∀ s, Fintype (Circ s)] :
    Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℚ :=
  Matrix.blockDiagonal' fun s => Matrix.of fun ε κ : Circ s → Bool => chi ε κ

/-- The inverse of the character table. -/
def charInv (Circ : (Fin n → Bool) → Type*) [∀ s, Fintype (Circ s)] :
    Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℚ :=
  Matrix.blockDiagonal' fun s => Matrix.of fun κ ε : Circ s → Bool =>
    ((2 : ℚ) ^ Fintype.card (Circ s))⁻¹ * chi ε κ

/-- The character table times its scaled transpose is the identity. -/
theorem charMatrix_mul_charInv : charMatrix Circ * charInv Circ = 1 := by
  unfold charMatrix charInv
  rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_one]
  congr 1
  funext s
  ext ε ε'
  show (_ * _ : Matrix (Circ s → Bool) (Circ s → Bool) ℚ) ε ε' =
    (1 : Matrix (Circ s → Bool) (Circ s → Bool) ℚ) ε ε'
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  simp_rw [mul_left_comm (chi ε _)]
  rw [← Finset.mul_sum, sum_chi_mul_chi, Matrix.one_apply]
  split_ifs <;> simp

/-- **Change of basis.** The character table carries Lee's incidence matrix to the weight
matrix. -/
theorem leeMatrix_mul_charMatrix (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c)) :
    leeMatrix circleOf p q * charMatrix Circ = charMatrix Circ * wMatrix circleOf p q := by
  ext x z
  obtain ⟨s, ε⟩ := x
  obtain ⟨s', κ'⟩ := z
  have hL : (leeMatrix circleOf p q * charMatrix Circ) ⟨s, ε⟩ ⟨s', κ'⟩ =
      ∑ ε' : Circ s' → Bool, leeMatrix circleOf p q ⟨s, ε⟩ ⟨s', ε'⟩ * chi ε' κ' := by
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single s']
    · simp only [charMatrix, Matrix.blockDiagonal'_apply_eq, Matrix.of_apply]
    · intro t _ ht
      apply Finset.sum_eq_zero
      intro ε' _
      rw [charMatrix, Matrix.blockDiagonal'_apply_ne _ _ _ ht, mul_zero]
    · intro h
      exact absurd (mem_univ _) h
  have hR : (charMatrix Circ * wMatrix circleOf p q) ⟨s, ε⟩ ⟨s', κ'⟩ =
      ∑ κ : Circ s → Bool, chi ε κ * wMatrix circleOf p q ⟨s, κ⟩ ⟨s', κ'⟩ := by
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single s]
    · simp only [charMatrix, Matrix.blockDiagonal'_apply_eq, Matrix.of_apply]
    · intro t _ ht
      apply Finset.sum_eq_zero
      intro κ _
      rw [charMatrix, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm ht), zero_mul]
    · intro h
      exact absurd (mem_univ _) h
  rw [hL, hR]
  unfold leeMatrix wMatrix
  simp_rw [cubeIncidence_eq]
  push_cast
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : s c = false ∧ s' = Function.update s c true
  · have key := sum_edgeCoeff_mul_chi (hMS s s' c hc.1 hc.2) (hsurj s) (hsurj s') ε κ'
    simp only [edgeEntry, wEntry, if_pos hc]
    simp_rw [mul_assoc, mul_left_comm (chi ε _)]
    rw [← Finset.mul_sum, ← Finset.mul_sum, key]
  · simp [edgeEntry, wEntry, hc]

omit [∀ s, Fintype (Circ s)] in
/-- The weight of an edge is not zero exactly when the target is the source with the crossing
changed and the same colouring of the points. -/
theorem wEntry_ne_zero_iff (circleOf : ∀ s, X → Circ s) (p q : Fin n → X) (c : Fin n)
    (x y : Σ s : Fin n → Bool, Circ s → Bool) :
    wEntry circleOf p q c x y ≠ 0 ↔
      x.1 c = false ∧ y.1 = Function.update x.1 c true ∧ col circleOf y = col circleOf x := by
  unfold wEntry
  constructor
  · intro h
    have h1 : x.1 c = false ∧ y.1 = Function.update x.1 c true := by
      by_contra hc
      exact h (if_neg hc)
    rw [if_pos h1] at h
    have h' : ∀ z, y.2 (circleOf y.1 z) = x.2 (circleOf x.1 z) := wCoeff_ne_zero_iff.1 h
    exact ⟨h1.1, h1.2, funext h'⟩
  · rintro ⟨h1, h2, h3⟩
    rw [if_pos ⟨h1, h2⟩]
    exact wCoeff_ne_zero_iff.2 (congrFun h3)

omit [∀ s, Fintype (Circ s)] in
/-- The weight of an edge: `1` for a merge and `2` times the colour for a split. -/
theorem wEntry_eq (circleOf : ∀ s, X → Circ s) (p q : Fin n → X) {c : Fin n}
    {x y : Σ s : Fin n → Bool, Circ s → Bool} (h1 : x.1 c = false)
    (h2 : y.1 = Function.update x.1 c true) (h3 : col circleOf y = col circleOf x) :
    wEntry circleOf p q c x y =
      if circleOf x.1 (p c) = circleOf x.1 (q c) then 2 * sg (col circleOf x (p c)) else 1 := by
  unfold wEntry wCoeff
  rw [if_pos ⟨h1, h2⟩,
    if_pos (show ∀ z : X, y.2 (circleOf y.1 z) = x.2 (circleOf x.1 z) from congrFun h3)]
  rfl

omit [∀ s, Fintype (Circ s)] in
/-- An entry of the weight matrix between a state and the state with the crossing `c` changed is
the signed weight of that edge. -/
theorem wMatrix_apply_of (circleOf : ∀ s, X → Circ s) (p q : Fin n → X) {c : Fin n}
    {x y : Σ s : Fin n → Bool, Circ s → Bool} (h1 : x.1 c = false)
    (h2 : y.1 = Function.update x.1 c true) :
    wMatrix circleOf p q x y = (edgeSign x.1 c : ℚ) * wEntry circleOf p q c x y := by
  unfold wMatrix
  rw [Finset.sum_eq_single c]
  · intro c' _ hc'
    have h0 : wEntry circleOf p q c' x y = 0 := by
      unfold wEntry
      rw [if_neg]
      rintro ⟨-, h3⟩
      have h4 := congrFun (h2.symm.trans h3) c
      rw [Function.update_self, Function.update_of_ne (Ne.symm hc'), h1] at h4
      exact Bool.noConfusion h4
    rw [h0, mul_zero]
  · intro h
    exact absurd (mem_univ _) h

omit [∀ s, Fintype (Circ s)] in
/-- A nonzero entry of the weight matrix comes from an edge of the cube. -/
theorem exists_wEntry_ne_zero (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    {x y : Σ s : Fin n → Bool, Circ s → Bool} (h : wMatrix circleOf p q x y ≠ 0) :
    ∃ c, wEntry circleOf p q c x y ≠ 0 := by
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨c, right_ne_zero_of_mul hc⟩

/-- The two paths around a face of the cube contribute opposite amounts to the square of the
weight matrix. -/
theorem sum_wEntry_antisymm (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (x z : Σ s : Fin n → Bool, Circ s → Bool) (c c' : Fin n) :
    ∑ y : Σ s : Fin n → Bool, Circ s → Bool,
        ((edgeSign x.1 c : ℚ) * wEntry circleOf p q c x y) *
          ((edgeSign y.1 c' : ℚ) * wEntry circleOf p q c' y z) =
      -∑ y : Σ s : Fin n → Bool, Circ s → Bool,
        ((edgeSign x.1 c' : ℚ) * wEntry circleOf p q c' x y) *
          ((edgeSign y.1 c : ℚ) * wEntry circleOf p q c y z) := by
  classical
  -- what a nonzero product of two weights says
  have supp : ∀ (c c' : Fin n) (y : Σ s : Fin n → Bool, Circ s → Bool),
      wEntry circleOf p q c x y * wEntry circleOf p q c' y z ≠ 0 →
      (x.1 c = false ∧ x.1 c' = false ∧ c ≠ c' ∧
        z.1 = Function.update (Function.update x.1 c true) c' true ∧
        col circleOf z = col circleOf x ∧ col circleOf x (p c) = col circleOf x (q c) ∧
        col circleOf x (p c') = col circleOf x (q c')) ∧
      y.1 = Function.update x.1 c true ∧ col circleOf y = col circleOf x := by
    intro c c' y h
    obtain ⟨a1, a2, a3⟩ := (wEntry_ne_zero_iff circleOf p q c x y).1 (left_ne_zero_of_mul h)
    obtain ⟨b1, b2, b3⟩ := (wEntry_ne_zero_iff circleOf p q c' y z).1 (right_ne_zero_of_mul h)
    have hne : c ≠ c' := by
      rintro rfl
      rw [a2, Function.update_self] at b1
      exact Bool.noConfusion b1
    have hc' : x.1 c' = false := by
      rw [a2, Function.update_of_ne (Ne.symm hne)] at b1
      exact b1
    refine ⟨⟨a1, hc', hne, by rw [b2, a2], b3.trans a3, ?_, ?_⟩, a2, a3⟩
    · exact col_eq_of_mergeOrSplit (hMS x.1 y.1 c a1 a2) (congrFun a3)
    · have h1 := col_eq_of_mergeOrSplit (hMS y.1 z.1 c' b1 b2) (congrFun b3)
      rw [← a3]
      exact h1
  have zero_of_not : ∀ (c c' : Fin n),
      ¬ (x.1 c = false ∧ x.1 c' = false ∧ c ≠ c' ∧
        z.1 = Function.update (Function.update x.1 c true) c' true ∧
        col circleOf z = col circleOf x ∧ col circleOf x (p c) = col circleOf x (q c) ∧
        col circleOf x (p c') = col circleOf x (q c')) →
      ∑ y : Σ s : Fin n → Bool, Circ s → Bool,
        ((edgeSign x.1 c : ℚ) * wEntry circleOf p q c x y) *
          ((edgeSign y.1 c' : ℚ) * wEntry circleOf p q c' y z) = 0 := by
    intro c c' G
    refine Finset.sum_eq_zero fun y _ => ?_
    by_contra h
    refine G (supp c c' y fun h0 => h ?_).1
    have e : ((edgeSign x.1 c : ℚ) * wEntry circleOf p q c x y) *
        ((edgeSign y.1 c' : ℚ) * wEntry circleOf p q c' y z) =
        (edgeSign x.1 c : ℚ) * (edgeSign y.1 c' : ℚ) *
          (wEntry circleOf p q c x y * wEntry circleOf p q c' y z) := by ring
    rw [e, h0, mul_zero]
  by_cases G : x.1 c = false ∧ x.1 c' = false ∧ c ≠ c' ∧
        z.1 = Function.update (Function.update x.1 c true) c' true ∧
        col circleOf z = col circleOf x ∧ col circleOf x (p c) = col circleOf x (q c) ∧
        col circleOf x (p c') = col circleOf x (q c')
  swap
  · rw [zero_of_not c c' G, zero_of_not c' c, neg_zero]
    rintro ⟨g1, g2, g3, g4, g5, g6, g7⟩
    exact G ⟨g2, g1, g3.symm, by rw [g4, Function.update_comm g3], g5, g7, g6⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := G
  -- the two intermediate enhanced states
  have M1 := hMS x.1 (Function.update x.1 c true) c g1 rfl
  have M2 := hMS x.1 (Function.update x.1 c' true) c' g2 rfl
  let y₁ : Σ s : Fin n → Bool, Circ s → Bool := ⟨Function.update x.1 c true, fun b =>
    x.2 (circleOf x.1 (Function.surjInv (hsurj (Function.update x.1 c true)) b))⟩
  let y₂ : Σ s : Fin n → Bool, Circ s → Bool := ⟨Function.update x.1 c' true, fun b =>
    x.2 (circleOf x.1 (Function.surjInv (hsurj (Function.update x.1 c' true)) b))⟩
  have hy₁ : col circleOf y₁ = col circleOf x :=
    funext fun w => col_surjInv_of_mergeOrSplit M1 (hsurj _) g6 w
  have hy₂ : col circleOf y₂ = col circleOf x :=
    funext fun w => col_surjInv_of_mergeOrSplit M2 (hsurj _) g7 w
  have hz1 : z.1 = Function.update y₁.1 c' true := g4
  have hz2 : z.1 = Function.update y₂.1 c true := by
    rw [g4]
    exact Function.update_comm g3 _ _ _
  have h10 : y₁.1 c' = false := by
    show Function.update x.1 c true c' = false
    rw [Function.update_of_ne (Ne.symm g3), g2]
  have h01 : y₂.1 c = false := by
    show Function.update x.1 c' true c = false
    rw [Function.update_of_ne g3, g1]
  have M1' := hMS y₂.1 z.1 c h01 hz2
  have M2' := hMS y₁.1 z.1 c' h10 hz1
  rw [Finset.sum_eq_single y₁, Finset.sum_eq_single y₂]
  · rw [wEntry_eq circleOf p q g1 rfl hy₁, wEntry_eq circleOf p q h10 hz1 (g5.trans hy₁.symm),
      wEntry_eq circleOf p q g2 rfl hy₂, wEntry_eq circleOf p q h01 hz2 (g5.trans hy₂.symm),
      hy₁, hy₂]
    have hsign : (edgeSign x.1 c : ℚ) * (edgeSign y₁.1 c' : ℚ) =
        -((edgeSign x.1 c' : ℚ) * (edgeSign y₂.1 c : ℚ)) := by
      exact_mod_cast edgeSign_antisymm x.1 g3 g1 g2
    have hw : (if circleOf x.1 (p c) = circleOf x.1 (q c) then 2 * sg (col circleOf x (p c))
          else 1) *
        (if circleOf y₁.1 (p c') = circleOf y₁.1 (q c') then 2 * sg (col circleOf x (p c'))
          else 1) =
        (if circleOf x.1 (p c') = circleOf x.1 (q c') then 2 * sg (col circleOf x (p c'))
          else 1) *
        (if circleOf y₂.1 (p c) = circleOf y₂.1 (q c) then 2 * sg (col circleOf x (p c))
          else 1) := by
      rcases face_types M1 M2 M1' M2' with ⟨i1, i2⟩ | ⟨n1, e1', n2, e2', hcl⟩ |
        ⟨e1, n1', e2, n2', hall⟩
      · by_cases S1 : circleOf x.1 (p c) = circleOf x.1 (q c) <;>
          by_cases S2 : circleOf x.1 (p c') = circleOf x.1 (q c')
        · rw [if_pos S1, if_pos S2, if_pos (i1.1 S1), if_pos (i2.1 S2)]
          ring
        · rw [if_pos S1, if_neg S2, if_pos (i1.1 S1), if_neg (fun h => S2 (i2.2 h))]
          ring
        · rw [if_neg S1, if_pos S2, if_neg (fun h => S1 (i1.2 h)), if_pos (i2.1 S2)]
          ring
        · rw [if_neg S1, if_neg S2, if_neg (fun h => S1 (i1.2 h)), if_neg (fun h => S2 (i2.2 h))]
      · rw [if_neg n1, if_pos e2', if_neg n2, if_pos e1']
        have hK : col circleOf x (p c) = col circleOf x (p c') := by
          rcases hcl with ⟨ha, -⟩ | ⟨ha, -⟩
          · exact congrArg x.2 ha
          · exact (congrArg x.2 ha).trans g7.symm
        rw [hK]
      · rw [if_pos e1, if_neg n2', if_pos e2, if_neg n1']
        have hK : col circleOf x (p c) = col circleOf x (p c') := congrArg x.2 hall
        rw [hK]
    linear_combination (exp := 1)
      ((if circleOf x.1 (p c) = circleOf x.1 (q c) then 2 * sg (col circleOf x (p c)) else 1) *
        (if circleOf y₁.1 (p c') = circleOf y₁.1 (q c') then 2 * sg (col circleOf x (p c'))
          else 1)) * hsign - (edgeSign x.1 c' : ℚ) * (edgeSign y₂.1 c : ℚ) * hw
  · intro y _ hy
    by_contra h
    have h' : wEntry circleOf p q c' x y * wEntry circleOf p q c y z ≠ 0 := by
      intro h0
      apply h
      have e : ((edgeSign x.1 c' : ℚ) * wEntry circleOf p q c' x y) *
          ((edgeSign y.1 c : ℚ) * wEntry circleOf p q c y z) =
          (edgeSign x.1 c' : ℚ) * (edgeSign y.1 c : ℚ) *
            (wEntry circleOf p q c' x y * wEntry circleOf p q c y z) := by ring
      rw [e, h0, mul_zero]
    obtain ⟨-, k1, k2⟩ := supp c' c y h'
    exact hy (ext_of_col hsurj k1 (k2.trans hy₂.symm))
  · intro h
    exact absurd (mem_univ _) h
  · intro y _ hy
    by_contra h
    have h' : wEntry circleOf p q c x y * wEntry circleOf p q c' y z ≠ 0 := by
      intro h0
      apply h
      have e : ((edgeSign x.1 c : ℚ) * wEntry circleOf p q c x y) *
          ((edgeSign y.1 c' : ℚ) * wEntry circleOf p q c' y z) =
          (edgeSign x.1 c : ℚ) * (edgeSign y.1 c' : ℚ) *
            (wEntry circleOf p q c x y * wEntry circleOf p q c' y z) := by ring
      rw [e, h0, mul_zero]
    obtain ⟨-, k1, k2⟩ := supp c c' y h'
    exact hy (ext_of_col hsurj k1 (k2.trans hy₁.symm))
  · intro h
    exact absurd (mem_univ _) h

/-- The weight matrix squares to zero. -/
theorem wMatrix_mul_self (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c)) :
    wMatrix circleOf p q * wMatrix circleOf p q = 0 := by
  ext x z
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have h1 : ∑ y : Σ s : Fin n → Bool, Circ s → Bool,
        wMatrix circleOf p q x y * wMatrix circleOf p q y z =
      ∑ c : Fin n, ∑ c' : Fin n, ∑ y : Σ s : Fin n → Bool, Circ s → Bool,
        ((edgeSign x.1 c : ℚ) * wEntry circleOf p q c x y) *
          ((edgeSign y.1 c' : ℚ) * wEntry circleOf p q c' y z) := by
    unfold wMatrix
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
  have h2 : ∑ c : Fin n, ∑ c' : Fin n, ∑ y : Σ s : Fin n → Bool, Circ s → Bool,
        ((edgeSign x.1 c : ℚ) * wEntry circleOf p q c x y) *
          ((edgeSign y.1 c' : ℚ) * wEntry circleOf p q c' y z) =
      -∑ c : Fin n, ∑ c' : Fin n, ∑ y : Σ s : Fin n → Bool, Circ s → Bool,
        ((edgeSign x.1 c : ℚ) * wEntry circleOf p q c x y) *
          ((edgeSign y.1 c' : ℚ) * wEntry circleOf p q c' y z) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c' _ => ?_
    exact sum_wEntry_antisymm circleOf p q hsurj hMS x z c' c
  rw [h1]
  linarith

/-- The first crossing whose two strands have the same colour, if there is one. -/
def firstFree (p q : Fin n → X) (K : X → Bool) : Option (Fin n) :=
  (List.finRange n).find? fun c => K (p c) == K (q c)

omit [Fintype X] in
/-- There is no first crossing with two strands of the same colour exactly when the two strands
have different colours at every crossing. -/
theorem firstFree_eq_none_iff (p q : Fin n → X) (K : X → Bool) :
    firstFree p q K = none ↔ ∀ c, K (p c) ≠ K (q c) := by
  simp [firstFree, List.find?_eq_none]

omit [Fintype X] in
/-- The two strands at the first crossing with two strands of the same colour have the same
colour. -/
theorem eq_of_firstFree_eq_some {p q : Fin n → X} {K : X → Bool} {c : Fin n}
    (h : firstFree p q K = some c) : K (p c) = K (q c) := by
  have h1 := List.find?_some h
  simpa using h1

/-- The enhanced state with the first crossing whose two strands have the same colour changed,
and the same colouring of the points; an enhanced state without such a crossing is kept. -/
noncomputable def flip (circleOf : ∀ s, X → Circ s)
    (hsurj : ∀ s, Function.Surjective (circleOf s)) (p q : Fin n → X)
    (x : Σ s : Fin n → Bool, Circ s → Bool) : Σ s : Fin n → Bool, Circ s → Bool :=
  match firstFree p q (col circleOf x) with
  | none => x
  | some c => ⟨Function.update x.1 c (!x.1 c), fun b =>
      x.2 (circleOf x.1 (Function.surjInv (hsurj (Function.update x.1 c (!x.1 c))) b))⟩

/-- Whether the first crossing whose two strands have the same colour carries the
`1`-smoothing. -/
def isUp (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (x : Σ s : Fin n → Bool, Circ s → Bool) : Bool :=
  match firstFree p q (col circleOf x) with
  | none => false
  | some c => x.1 c

omit [Fintype X] [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)] in
/-- Changing a crossing in either direction merges or splits. -/
theorem mergeOrSplit_update_not (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c)) (s : Fin n → Bool) (c : Fin n) :
    MergeOrSplit (circleOf s) (circleOf (Function.update s c (!s c))) (p c) (q c) := by
  cases hs : s c
  · exact hMS s _ c hs rfl
  · refine (hMS (Function.update s c false) s c (Function.update_self ..) ?_).symm
    rw [Function.update_idem, ← hs, Function.update_eq_self]

omit [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)] [Fintype X] in
/-- Changing the first crossing whose two strands have the same colour changes the state at that
crossing only and keeps the colouring of the points. -/
theorem flip_of_some (circleOf : ∀ s, X → Circ s)
    (hsurj : ∀ s, Function.Surjective (circleOf s)) (p q : Fin n → X)
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    {x : Σ s : Fin n → Bool, Circ s → Bool} {c : Fin n}
    (h : firstFree p q (col circleOf x) = some c) :
    (flip circleOf hsurj p q x).1 = Function.update x.1 c (!x.1 c) ∧
      col circleOf (flip circleOf hsurj p q x) = col circleOf x := by
  have e : flip circleOf hsurj p q x = ⟨Function.update x.1 c (!x.1 c), fun b =>
      x.2 (circleOf x.1 (Function.surjInv (hsurj (Function.update x.1 c (!x.1 c))) b))⟩ := by
    unfold flip
    rw [h]
  rw [e]
  refine ⟨rfl, funext fun w => ?_⟩
  exact col_surjInv_of_mergeOrSplit (mergeOrSplit_update_not circleOf p q hMS x.1 c) (hsurj _)
    (eq_of_firstFree_eq_some h) w

/-- **The homology of the weight matrix.** Its dimension is the number of enhanced states whose
two strands at every crossing have different colours. -/
theorem finrank_homology_wMatrix (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c)) :
    Module.finrank ℚ (LinearMap.ker (wMatrix circleOf p q).vecMulLinear ⧸
      (LinearMap.range (wMatrix circleOf p q).vecMulLinear).submoduleOf
        (LinearMap.ker (wMatrix circleOf p q).vecMulLinear)) =
      Fintype.card {x : Σ s : Fin n → Bool, Circ s → Bool //
        ∀ c, col circleOf x (p c) ≠ col circleOf x (q c)} := by
  have some_of_not : ∀ x : Σ s : Fin n → Bool, Circ s → Bool,
      ¬ (∀ c, col circleOf x (p c) ≠ col circleOf x (q c)) →
      ∃ c, firstFree p q (col circleOf x) = some c := by
    intro x hx
    rw [← firstFree_eq_none_iff] at hx
    exact Option.ne_none_iff_exists'.1 hx
  refine DifferentialModule.Matching.finrank_homology (wMatrix circleOf p q)
    (fun x => ∀ c, col circleOf x (p c) ≠ col circleOf x (q c)) (flip circleOf hsurj p q)
    (isUp circleOf p q) (wMatrix_mul_self circleOf p q hsurj hMS) ?_ ?_ ?_ ?_ ?_
  · -- the matching is an involution exchanging lower and upper states
    intro x hx
    obtain ⟨c, hc⟩ := some_of_not x hx
    obtain ⟨f1, f2⟩ := flip_of_some circleOf hsurj p q hMS hc
    have hc' : firstFree p q (col circleOf (flip circleOf hsurj p q x)) = some c := by
      rw [f2, hc]
    obtain ⟨k1, k2⟩ := flip_of_some circleOf hsurj p q hMS hc'
    refine ⟨by rw [f2]; exact hx, ?_, ?_⟩
    · apply ext_of_col hsurj
      · rw [k1, f1, Function.update_self, Function.update_idem, Bool.not_not,
          Function.update_eq_self]
      · rw [k2, f2]
    · unfold isUp
      rw [hc', hc]
      show (flip circleOf hsurj p q x).1 c = !x.1 c
      rw [f1, Function.update_self]
  · -- the matched entry is a unit
    intro x hx hup
    obtain ⟨c, hc⟩ := some_of_not x hx
    obtain ⟨f1, f2⟩ := flip_of_some circleOf hsurj p q hMS hc
    have hxc : x.1 c = false := by
      unfold isUp at hup
      rw [hc] at hup
      exact hup
    rw [hxc] at f1
    rw [wMatrix_apply_of circleOf p q hxc f1]
    refine mul_ne_zero ?_ ((wEntry_ne_zero_iff circleOf p q c x _).2 ⟨hxc, f1, f2⟩)
    unfold edgeSign
    exact_mod_cast pow_ne_zero _ (by norm_num : (-1 : ℤ) ≠ 0)
  · -- no other upper state is reached from a lower state
    intro x y hx hy hupx hupy hW
    obtain ⟨c, hc⟩ := some_of_not x hx
    obtain ⟨f1, f2⟩ := flip_of_some circleOf hsurj p q hMS hc
    obtain ⟨c₁, hc₁⟩ := exists_wEntry_ne_zero circleOf p q hW
    obtain ⟨a1, a2, a3⟩ := (wEntry_ne_zero_iff circleOf p q c₁ x y).1 hc₁
    have hxc : x.1 c = false := by
      unfold isUp at hupx
      rw [hc] at hupx
      exact hupx
    have hyc : y.1 c = true := by
      unfold isUp at hupy
      rw [a3, hc] at hupy
      exact hupy
    have hcc : c₁ = c := by
      by_contra hne
      rw [a2, Function.update_of_ne (Ne.symm hne), hxc] at hyc
      exact Bool.noConfusion hyc
    subst hcc
    apply ext_of_col hsurj
    · rw [f1, a2, hxc]
      rfl
    · rw [a3, f2]
  · -- nothing leaves a critical state
    intro u y hu
    by_contra hW
    obtain ⟨c₁, hc₁⟩ := exists_wEntry_ne_zero circleOf p q hW
    obtain ⟨a1, a2, a3⟩ := (wEntry_ne_zero_iff circleOf p q c₁ u y).1 hc₁
    exact hu c₁ (col_eq_of_mergeOrSplit (hMS u.1 y.1 c₁ a1 a2) (congrFun a3))
  · -- nothing enters a critical state
    intro u y hu
    by_contra hW
    obtain ⟨c₁, hc₁⟩ := exists_wEntry_ne_zero circleOf p q hW
    obtain ⟨a1, a2, a3⟩ := (wEntry_ne_zero_iff circleOf p q c₁ y u).1 hc₁
    have h1 := col_eq_of_mergeOrSplit (hMS y.1 u.1 c₁ a1 a2) (congrFun a3)
    apply hu c₁
    rw [a3]
    exact h1

end Global

section Main

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]

/-- The scaled transpose of the character table times the character table is the identity. -/
theorem charInv_mul_charMatrix : charInv Circ * charMatrix Circ = 1 :=
  mul_eq_one_comm.1 charMatrix_mul_charInv

/-- Multiplication by the character table, as a linear equivalence of the chain module. -/
noncomputable def charEquiv (Circ : (Fin n → Bool) → Type*) [∀ s, DecidableEq (Circ s)]
    [∀ s, Fintype (Circ s)] :
    ((Σ s : Fin n → Bool, Circ s → Bool) → ℚ) ≃ₗ[ℚ] ((Σ s : Fin n → Bool, Circ s → Bool) → ℚ) :=
  LinearEquiv.ofLinearMap (charMatrix Circ).vecMulLinear (charInv Circ).vecMulLinear
    (LinearMap.ext fun f => by
      show Matrix.vecMul (Matrix.vecMul f (charInv Circ)) (charMatrix Circ) = f
      rw [Matrix.vecMul_vecMul, charInv_mul_charMatrix, Matrix.vecMul_one])
    (LinearMap.ext fun f => by
      show Matrix.vecMul (Matrix.vecMul f (charMatrix Circ)) (charInv Circ) = f
      rw [Matrix.vecMul_vecMul, charMatrix_mul_charInv, Matrix.vecMul_one])

/-- Lee's incidence matrix squares to zero, for the standard instances. -/
theorem leeMatrix_mul_self (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c)) :
    leeMatrix circleOf p q * leeMatrix circleOf p q = 0 := by
  have e : leeMatrix circleOf p q = charMatrix Circ * wMatrix circleOf p q * charInv Circ := by
    rw [← leeMatrix_mul_charMatrix circleOf p q hsurj hMS, Matrix.mul_assoc,
      charMatrix_mul_charInv, Matrix.mul_one]
  rw [e]
  calc charMatrix Circ * wMatrix circleOf p q * charInv Circ *
        (charMatrix Circ * wMatrix circleOf p q * charInv Circ)
      = charMatrix Circ * (wMatrix circleOf p q * (charInv Circ * charMatrix Circ) *
          wMatrix circleOf p q) * charInv Circ := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by
        rw [charInv_mul_charMatrix, Matrix.mul_one, wMatrix_mul_self circleOf p q hsurj hMS,
          Matrix.mul_zero, Matrix.zero_mul]

/-- The dimension of Lee's homology, for the standard instances. -/
theorem finrank_homology_leeMatrix (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c)) :
    Module.finrank ℚ (LinearMap.ker (leeMatrix circleOf p q).vecMulLinear ⧸
      (LinearMap.range (leeMatrix circleOf p q).vecMulLinear).submoduleOf
        (LinearMap.ker (leeMatrix circleOf p q).vecMulLinear)) =
      Fintype.card {x : Σ s : Fin n → Bool, Circ s → Bool //
        ∀ c, x.2 (circleOf x.1 (p c)) ≠ x.2 (circleOf x.1 (q c))} := by
  refine Eq.trans ?_ (finrank_homology_wMatrix circleOf p q hsurj hMS)
  refine (DifferentialModule.homologyCongr (charEquiv Circ) _ _ fun f => ?_).finrank_eq
  show Matrix.vecMul (Matrix.vecMul f (leeMatrix circleOf p q)) (charMatrix Circ) =
    Matrix.vecMul (Matrix.vecMul f (charMatrix Circ)) (wMatrix circleOf p q)
  rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
    leeMatrix_mul_charMatrix circleOf p q hsurj hMS]

/-- The standard enumeration of the enhanced states. -/
private abbrev stdFintype (Circ : (Fin n → Bool) → Type*) [∀ s, DecidableEq (Circ s)]
    [∀ s, Fintype (Circ s)] : Fintype (Σ s : Fin n → Bool, Circ s → Bool) :=
  inferInstance

/-- **Lee's differential squares to zero.** Let `circleOf s : X → Circ s` send each point of a
diagram to its circle in the smoothing `s`, every circle having a point, and let `p c`, `q c` be
points on the two strands at the crossing `c`. If changing any crossing from the `0`- to the
`1`-smoothing either joins the two circles through `p c` and `q c` or cuts their common circle in
two, then a rational matrix `L` whose entries are the incidence numbers built from the
multiplication and comultiplication of Lee's algebra squares to zero. -/
theorem mul_self_eq_zero [inst : Fintype (Σ s : Fin n → Bool, Circ s → Bool)]
    (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hms : ∀ (s : Fin n → Bool) (c : Fin n), s c = false →
      (circleOf s (p c) ≠ circleOf s (q c) ∧
        circleOf (Function.update s c true) (p c) = circleOf (Function.update s c true) (q c) ∧
        ∀ u v, circleOf (Function.update s c true) u = circleOf (Function.update s c true) v ↔
          circleOf s u = circleOf s v ∨
            ((circleOf s u = circleOf s (p c) ∨ circleOf s u = circleOf s (q c)) ∧
              (circleOf s v = circleOf s (p c) ∨ circleOf s v = circleOf s (q c)))) ∨
      (circleOf s (p c) = circleOf s (q c) ∧
        circleOf (Function.update s c true) (p c) ≠ circleOf (Function.update s c true) (q c) ∧
        ∀ u v, circleOf s u = circleOf s v ↔
          circleOf (Function.update s c true) u = circleOf (Function.update s c true) v ∨
            ((circleOf (Function.update s c true) u = circleOf (Function.update s c true) (p c) ∨
                circleOf (Function.update s c true) u = circleOf (Function.update s c true) (q c)) ∧
              (circleOf (Function.update s c true) v = circleOf (Function.update s c true) (p c) ∨
                circleOf (Function.update s c true) v =
                  circleOf (Function.update s c true) (q c)))))
    (m Δ : Bool → Bool → Bool → ℤ) (hm : ∀ a b c, m a b c = if c = xor a b then 1 else 0)
    (hΔ : ∀ a b c, Δ a b c = if xor b c = !a then 1 else 0)
    (L : Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℚ)
    (hL : ∀ x y, L x y = (cubeIncidence circleOf p q m Δ x y : ℚ)) :
    L * L = 0 := by
  obtain rfl : inst = stdFintype Circ := Subsingleton.elim _ _
  obtain rfl : m = leeMul := by
    funext a b c
    exact hm a b c
  obtain rfl : Δ = leeComul := by
    funext a b c
    exact hΔ a b c
  obtain rfl : L = leeMatrix circleOf p q := by
    ext x y
    exact hL x y
  exact leeMatrix_mul_self circleOf p q hsurj (mergeOrSplit_of_forall circleOf p q hms)

/-- **The dimension of Lee's homology of a cube of resolutions.** Under the hypotheses of
`KhovanovB.LeeCube.mul_self_eq_zero`, the homology `ker / im` of the endomorphism `v ↦ v ᵥ* L` of
the rational functions on the enhanced states has dimension the number of enhanced states in
which the two strands at every crossing lie on circles with different labels. -/
theorem finrank_homology [inst : Fintype (Σ s : Fin n → Bool, Circ s → Bool)]
    (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hms : ∀ (s : Fin n → Bool) (c : Fin n), s c = false →
      (circleOf s (p c) ≠ circleOf s (q c) ∧
        circleOf (Function.update s c true) (p c) = circleOf (Function.update s c true) (q c) ∧
        ∀ u v, circleOf (Function.update s c true) u = circleOf (Function.update s c true) v ↔
          circleOf s u = circleOf s v ∨
            ((circleOf s u = circleOf s (p c) ∨ circleOf s u = circleOf s (q c)) ∧
              (circleOf s v = circleOf s (p c) ∨ circleOf s v = circleOf s (q c)))) ∨
      (circleOf s (p c) = circleOf s (q c) ∧
        circleOf (Function.update s c true) (p c) ≠ circleOf (Function.update s c true) (q c) ∧
        ∀ u v, circleOf s u = circleOf s v ↔
          circleOf (Function.update s c true) u = circleOf (Function.update s c true) v ∨
            ((circleOf (Function.update s c true) u = circleOf (Function.update s c true) (p c) ∨
                circleOf (Function.update s c true) u = circleOf (Function.update s c true) (q c)) ∧
              (circleOf (Function.update s c true) v = circleOf (Function.update s c true) (p c) ∨
                circleOf (Function.update s c true) v =
                  circleOf (Function.update s c true) (q c)))))
    (m Δ : Bool → Bool → Bool → ℤ) (hm : ∀ a b c, m a b c = if c = xor a b then 1 else 0)
    (hΔ : ∀ a b c, Δ a b c = if xor b c = !a then 1 else 0)
    (L : Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℚ)
    (hL : ∀ x y, L x y = (cubeIncidence circleOf p q m Δ x y : ℚ)) :
    Module.finrank ℚ (LinearMap.ker L.vecMulLinear ⧸
      (LinearMap.range L.vecMulLinear).submoduleOf (LinearMap.ker L.vecMulLinear)) =
      Fintype.card {x : Σ s : Fin n → Bool, Circ s → Bool //
        ∀ c, x.2 (circleOf x.1 (p c)) ≠ x.2 (circleOf x.1 (q c))} := by
  obtain rfl : inst = stdFintype Circ := Subsingleton.elim _ _
  obtain rfl : m = leeMul := by
    funext a b c
    exact hm a b c
  obtain rfl : Δ = leeComul := by
    funext a b c
    exact hΔ a b c
  obtain rfl : L = leeMatrix circleOf p q := by
    ext x y
    exact hL x y
  exact finrank_homology_leeMatrix circleOf p q hsurj (mergeOrSplit_of_forall circleOf p q hms)

end Main

end LeeCube

end KhovanovB
