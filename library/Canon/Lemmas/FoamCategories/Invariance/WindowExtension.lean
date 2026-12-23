/-
A window and the window with one more strand on its right.
-/
import Canon.Lemmas.FoamCategories.Invariance.BlockWordMaps
import Canon.Lemmas.FoamCategories.Invariance.MarkedWindow

/-!
# One more strand on the right of a window

The window of `N` strands and a marked one before a word that begins with a strand of the same
colour agrees with the window of `N + 1` strands below its unit, so both have the same idempotents
and columns on the first `N + 1` places (`FoamCat.kIdem_window_succ`,
`FoamCat.cornerColumn_window_succ`).
-/

universe u v w

open PresentedBicategory KacMoody KLRAlgebra MulOpposite

namespace FoamCat

/-- The linear marked relations restrict to fewer strands. -/
theorem IsLinearMarked.restrict {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]
    {a b : k} {P X T : ℕ → A} {n m : ℕ} (h : IsLinearMarked a b P X T n) (hm : m ≤ n) :
    IsLinearMarked a b P X T m where
  idem j hj := h.idem j (by omega)
  dot_idem j c hj hc := h.dot_idem j c (by omega) (by omega)
  cross_idem j c hj hc := h.cross_idem j c (by omega) (by omega)
  cross_idem_lo c hc := h.cross_idem_lo c (by omega)
  cross_idem_hi c hc := h.cross_idem_hi c (by omega)
  dot_comm c d hc hd := h.dot_comm c d (by omega) (by omega)
  cross_comm c d hcd hd := h.cross_comm c d hcd (by omega)
  cross_dot c d hc hd := h.cross_dot c d (by omega) (by omega)
  cross_sq j c hj hc := h.cross_sq j c (by omega) (by omega)
  cross_sq_lo c hc := h.cross_sq_lo c (by omega)
  cross_sq_hi c hc := h.cross_sq_hi c (by omega)
  cross_dot_lo j c hj hc := h.cross_dot_lo j c (by omega) (by omega)
  dot_cross_lo j c hj hc := h.dot_cross_lo j c (by omega) (by omega)
  braid j c hj hc := h.braid j c (by omega) (by omega)
  braid_mid c hc := h.braid_mid c (by omega)
  dot_slide j c hc := h.dot_slide j c (by omega)
  dot_slide' j c hc := h.dot_slide' j c (by omega)

noncomputable section

/-- A word with one letter `t` and `N` letters `s` is a marked word. -/
theorem exists_markedWord {I : Type*} {s t : I} {N : ℕ} {y : List I}
    (hy : (y : Multiset I) = markedLetters s t N) :
    ∃ j, j ≤ N ∧ y = markedWord s t N j := by
  obtain ⟨u, w, rfl⟩ := List.append_of_mem (show t ∈ y from Multiset.mem_coe.1 (by
    rw [hy]; simp [markedLetters]))
  have h1 : ((u ++ w : List I) : Multiset I) = Multiset.replicate N s := by
    have e : ((u ++ t :: w : List I) : Multiset I) = t ::ₘ ((u ++ w : List I) : Multiset I) := by
      rw [Multiset.cons_coe]
      exact Multiset.coe_eq_coe.2 List.perm_middle
    rw [e, markedLetters] at hy
    exact Multiset.cons_inj_right t |>.1 hy
  rw [← Multiset.coe_replicate, Multiset.coe_eq_coe] at h1
  have hl : u.length + w.length = N := by simpa using h1.length_eq
  refine ⟨u.length, by omega, ?_⟩
  obtain ⟨hu, hw⟩ : u = List.replicate u.length s ∧ w = List.replicate w.length s :=
    ⟨List.eq_replicate_of_mem fun x hx => by
        have := List.perm_replicate.1 h1 ▸ List.mem_append_left w hx
        exact List.eq_of_mem_replicate this,
      List.eq_replicate_of_mem fun x hx => by
        have := List.perm_replicate.1 h1 ▸ List.mem_append_right u hx
        exact List.eq_of_mem_replicate this⟩
  rw [markedWord, show N - u.length = w.length by omega, ← hu, ← hw]

/-- The marked words of one more strand of colour `s`. -/
theorem markedWord_succ {I : Type*} (s t : I) {N j : ℕ} (hj : j ≤ N) :
    markedWord s t (N + 1) j = markedWord s t N j ++ [s] := by
  rw [markedWord, markedWord, show N + 1 - j = N - j + 1 by omega, List.replicate_succ']
  simp

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {Q : I → I → MvPolynomial (Fin 2) k} [HasCoreRel α Q R] (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  {a : X} {ur v : List (Letter I)} {s t : I} {N : ℕ}

/-- Corresponding projections of the two windows are equal. -/
theorem windowP_succ {j : ℕ} (hj : j ≤ N) :
    (windowP hQ0 hQs a ur v s t (N + 1) j : Module.End k (UFam k α R a)) =
      windowP hQ0 hQs a ur ((1, s) :: v) s t N j := by
  rw [windowP_eq hQ0 hQs a ur v s t (N + 1) (by omega), windowP_eq hQ0 hQs a ur _ s t N hj,
    markedWord_succ s t hj, upWord_append]
  simp

/-- Corresponding dots of the two windows agree on a projection. -/
theorem windowP_mul_windowX_succ {j c : ℕ} (hj : j ≤ N) (hc : c ≤ N) :
    (windowP hQ0 hQs a ur v s t (N + 1) j * windowX hQ0 hQs a ur v s t (N + 1) c :
        Module.End k (UFam k α R a)) =
      windowP hQ0 hQs a ur ((1, s) :: v) s t N j *
        windowX hQ0 hQs a ur ((1, s) :: v) s t N c := by
  obtain ⟨x₁, r, x₂, e, hl⟩ := exists_split_one (markedWord s t N j) c (by
    simp [markedWord]; omega)
  rw [windowP_mul_windowX hQ0 hQs a ur ((1, s) :: v) s t N hj e hl,
    windowP_mul_windowX hQ0 hQs a ur v s t (N + 1) (x₁ := x₁) (x₂ := x₂ ++ [s]) (r := r)
      (by omega) (by rw [markedWord_succ s t hj, ← e]; simp) hl, upWord_append]
  simp

/-- Corresponding crossings of the two windows agree on a projection. -/
theorem windowP_mul_windowT_succ {j c : ℕ} (hj : j ≤ N) (hc : c + 1 ≤ N) :
    (windowP hQ0 hQs a ur v s t (N + 1) j * windowT hQ0 hQs a ur v s t (N + 1) c :
        Module.End k (UFam k α R a)) =
      windowP hQ0 hQs a ur ((1, s) :: v) s t N j *
        windowT hQ0 hQs a ur ((1, s) :: v) s t N c := by
  obtain ⟨x₁, r, r', x₂, e, hl⟩ := exists_split_two (markedWord s t N j) c (by
    simp [markedWord]; omega)
  rw [windowP_mul_windowT hQ0 hQs a ur ((1, s) :: v) s t N hj e hl,
    windowP_mul_windowT hQ0 hQs a ur v s t (N + 1) (x₁ := x₁) (x₂ := x₂ ++ [s]) (r := r)
      (r' := r') (by omega) (by rw [markedWord_succ s t hj, ← e]; simp) hl, upWord_append]
  simp

variable (a ur v s t N) in
/-- The unit of the window as an operator. -/
def windowOne : Module.End k (UFam k α R a) :=
  markedWindow hQ0 hQs a ur ((1, s) :: v) s t N 1

/-- The unit is absorbed by the projections. -/
theorem windowP_mul_windowOne (j : ℕ) :
    windowP hQ0 hQs a ur ((1, s) :: v) s t N j * windowOne hQ0 hQs a ur v s t N =
      (windowP hQ0 hQs a ur ((1, s) :: v) s t N j : Module.End k (UFam k α R a)) := by
  rw [windowP, windowOne, ← map_mul, mul_one]

/-- An element agrees with another below the unit when they do so after and before each
projection. -/
theorem mem_agreePairs_window {y : (KLRAlgebra Q (markedLetters s t N))ᵐᵒᵖ}
    {y' : Module.End k (UFam k α R a)}
    (hl : ∀ j, j ≤ N → windowP hQ0 hQs a ur ((1, s) :: v) s t N j * y' =
      windowP hQ0 hQs a ur ((1, s) :: v) s t N j * markedWindow hQ0 hQs a ur ((1, s) :: v) s t N y)
    (hr : ∀ j, j ≤ N → y' * windowP hQ0 hQs a ur ((1, s) :: v) s t N j =
      markedWindow hQ0 hQs a ur ((1, s) :: v) s t N y *
        windowP hQ0 hQs a ur ((1, s) :: v) s t N j) :
    (markedWindow hQ0 hQs a ur ((1, s) :: v) s t N y, y') ∈
      agreePairs (k := k) (windowOne hQ0 hQs a ur v s t N) := by
  have : Fintype (Seq (markedLetters s t N)) := Fintype.ofFinite _
  have : Fintype (WordOf (markedLetters s t N)) := Fintype.ofEquiv _ seqEquivWord
  have h1 : (windowOne hQ0 hQs a ur v s t N : Module.End k (UFam k α R a)) =
      ∑ x : WordOf (markedLetters s t N), markedWindow hQ0 hQs a ur ((1, s) :: v) s t N
        (op (wordIdem Q (markedLetters s t N) x.1)) := by
    rw [windowOne, ← map_sum, ← Finset.op_sum, sum_wordIdem, op_one]
  have e1 : windowOne hQ0 hQs a ur v s t N * y' =
      windowOne hQ0 hQs a ur v s t N * markedWindow hQ0 hQs a ur ((1, s) :: v) s t N y := by
    simp only [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨j, hj, hx⟩ := exists_markedWord x.2
    rw [hx]
    exact hl j hj
  have e2 : y' * windowOne hQ0 hQs a ur v s t N =
      markedWindow hQ0 hQs a ur ((1, s) :: v) s t N y * windowOne hQ0 hQs a ur v s t N := by
    simp only [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨j, hj, hx⟩ := exists_markedWord x.2
    rw [hx]
    exact hr j hj
  refine ⟨e1.symm, ?_⟩
  show windowOne hQ0 hQs a ur v s t N * y' = y' * windowOne hQ0 hQs a ur v s t N
  rw [e1, e2, windowOne, ← map_mul, ← map_mul, one_mul, mul_one]

section Columns

variable {u : kˣ} {b : k} (hst : s ≠ t)
  (hQ : Q s t = MvPolynomial.C (-(u : k)) * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1)

include hst hQ

/-- The dots of the two windows agree below the unit. -/
theorem windowX_agree {c : ℕ} (hc : c < N + 1) :
    ((windowX hQ0 hQs a ur ((1, s) :: v) s t N c : Module.End k (UFam k α R a)),
      windowX hQ0 hQs a ur v s t (N + 1) c) ∈
      agreePairs (k := k) (windowOne hQ0 hQs a ur v s t N) := by
  have h := isLinearMarked_window (α := α) (R := R) hQ0 hQs a ur ((1, s) :: v) N hst hQ
  have h' := isLinearMarked_window (α := α) (R := R) hQ0 hQs a ur v (N + 1) hst hQ
  have key : ∀ j, j ≤ N → windowP hQ0 hQs a ur ((1, s) :: v) s t N j *
      windowX hQ0 hQs a ur v s t (N + 1) c =
      (windowP hQ0 hQs a ur ((1, s) :: v) s t N j *
        windowX hQ0 hQs a ur ((1, s) :: v) s t N c : Module.End k (UFam k α R a)) := fun j hj => by
    rw [← windowP_succ hQ0 hQs hj, windowP_mul_windowX_succ hQ0 hQs hj (by omega),
      ← windowP_succ hQ0 hQs hj]
  refine mem_agreePairs_window hQ0 hQs key fun j hj => ?_
  calc windowX hQ0 hQs a ur v s t (N + 1) c * windowP hQ0 hQs a ur ((1, s) :: v) s t N j
      = windowP hQ0 hQs a ur ((1, s) :: v) s t N j * windowX hQ0 hQs a ur v s t (N + 1) c := by
        rw [← windowP_succ hQ0 hQs hj]
        exact (h'.dot_idem j c (by omega) (by omega)).symm
    _ = _ := (key j hj).trans (h.dot_idem j c (by omega) (by omega))

/-- The crossings of the two windows agree below the unit. -/
theorem windowT_agree {c : ℕ} (hc : c + 1 < N + 1) :
    ((windowT hQ0 hQs a ur ((1, s) :: v) s t N c : Module.End k (UFam k α R a)),
      windowT hQ0 hQs a ur v s t (N + 1) c) ∈
      agreePairs (k := k) (windowOne hQ0 hQs a ur v s t N) := by
  have h := isLinearMarked_window (α := α) (R := R) hQ0 hQs a ur ((1, s) :: v) N hst hQ
  have h' := isLinearMarked_window (α := α) (R := R) hQ0 hQs a ur v (N + 1) hst hQ
  have key : ∀ j, j ≤ N → windowP hQ0 hQs a ur ((1, s) :: v) s t N j *
      windowT hQ0 hQs a ur v s t (N + 1) c =
      (windowP hQ0 hQs a ur ((1, s) :: v) s t N j *
        windowT hQ0 hQs a ur ((1, s) :: v) s t N c : Module.End k (UFam k α R a)) := fun j hj => by
    rw [← windowP_succ hQ0 hQs hj, windowP_mul_windowT_succ hQ0 hQs hj (by omega),
      ← windowP_succ hQ0 hQs hj]
  refine mem_agreePairs_window hQ0 hQs key fun j hj => ?_
  rw [← windowP_succ hQ0 hQs hj]
  by_cases h1 : j = c
  · subst h1
    rw [← h'.cross_idem_hi j (by omega), windowP_succ hQ0 hQs (by omega), key _ (by omega),
      h.cross_idem_hi j (by omega), windowP_succ hQ0 hQs hj]
    rfl
  · by_cases h2 : j = c + 1
    · subst h2
      rw [← h'.cross_idem_lo c (by omega), windowP_succ hQ0 hQs (by omega), key _ (by omega),
        h.cross_idem_lo c (by omega), windowP_succ hQ0 hQs hj]
      rfl
    · rw [← h'.cross_idem j c (by omega) (by omega) h1 h2, windowP_succ hQ0 hQs hj, key j hj,
        h.cross_idem j c (by omega) (by omega) h1 h2]
      rfl

/-- The two windows have the same idempotents on the places of the smaller one. -/
theorem kIdem_window_succ {j lo M : ℕ} (hj : j ≤ N) (hM : lo + M ≤ N + 1) :
    (kIdem (windowP hQ0 hQs a ur ((1, s) :: v) s t N) (windowX hQ0 hQs a ur ((1, s) :: v) s t N)
        (windowT hQ0 hQs a ur ((1, s) :: v) s t N) j lo M : Module.End k (UFam k α R a)) =
      kIdem (windowP hQ0 hQs a ur v s t (N + 1)) (windowX hQ0 hQs a ur v s t (N + 1))
        (windowT hQ0 hQs a ur v s t (N + 1)) j lo M :=
  kIdem_agree (e := windowOne hQ0 hQs a ur v s t N)
    (fun j _ => ⟨by rw [windowOne, windowP, ← map_mul, one_mul],
      windowP_succ hQ0 hQs (by omega), windowP_mul_windowOne hQ0 hQs j⟩)
    (fun _ hc => windowX_agree hQ0 hQs hst hQ hc) (fun _ hc => windowT_agree hQ0 hQs hst hQ hc)
    (n := N + 1) (by omega) hM

/-- The two windows have the same columns on the places of the smaller one. -/
theorem cornerColumn_window_succ {p : ℕ} (hp : p + 2 ≤ N + 1) :
    (cornerColumn b (windowP hQ0 hQs a ur ((1, s) :: v) s t N)
        (windowX hQ0 hQs a ur ((1, s) :: v) s t N) (windowT hQ0 hQs a ur ((1, s) :: v) s t N) u p :
      MergedColumn (Module.End k (UFam k α R a))) =
      cornerColumn b (windowP hQ0 hQs a ur v s t (N + 1)) (windowX hQ0 hQs a ur v s t (N + 1))
        (windowT hQ0 hQs a ur v s t (N + 1)) u p := by
  have h := isLinearMarked_window (α := α) (R := R) hQ0 hQs a ur ((1, s) :: v) N hst hQ
  have h' := isLinearMarked_window (α := α) (R := R) hQ0 hQs a ur v (N + 1) hst hQ
  have hlt : ∀ j, j < N + 1 → windowP hQ0 hQs a ur v s t (N + 1) j =
      (windowP hQ0 hQs a ur ((1, s) :: v) s t N j : Module.End k (UFam k α R a)) :=
    fun j hj => windowP_succ hQ0 hQs (by omega)
  exact cornerColumn_agree (e := windowOne hQ0 hQs a ur v s t N) (n := N + 1)
    (fun j hj => ⟨by rw [windowOne, windowP, ← map_mul, one_mul], hlt j hj,
      windowP_mul_windowOne hQ0 hQs j⟩)
    (fun _ hc => windowX_agree hQ0 hQs hst hQ hc) (fun _ hc => windowT_agree hQ0 hQs hst hQ hc)
    h (h'.restrict (by omega)) hp

end Columns

end

end FoamCat
