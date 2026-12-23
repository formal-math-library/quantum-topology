/-
Crossings of a letter with a block, drawn under any word.
-/
import Canon.Lemmas.FoamCategories.Bending.CrossDrawing

/-!
# Crossings drawn under any word

The foam that draws a product of crossings in a lower part of a word does not depend on the
letters above it. No condition of fitting is needed: where a layer does not fit, it is zero.

* `FoamCat.exists_draws_tau_above`: one crossing.
* `FoamCat.exists_draws_right_above`: a letter moved down through a block of equal letters.
-/

universe u

open PresentedBicategory KacMoody KLRAlgebra FoamCat.Strands

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L R : List ℕ}
  {Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k}

/-- The foam of one crossing, whatever stands above it. -/
theorem exists_draws_tau_above (a : ℤ × ℤ × ℤ) (hR : ThinRelationsHold k n L R Q) (s t : Fin 2)
    (v : List (Fin 2)) : ∃ m, ∀ (ν : Multiset (Fin 2)) [Fintype (WordOf ν)] (u : List (Fin 2))
      (y z : WordOf ν), y.1 = u ++ s :: t :: v → z.1 = u ++ t :: s :: v →
      IsDrawnAs a hR y z (tau Q ν u.length)
        (whisk k (thinWord n L u (a + wordShift (s :: t :: v))) [] m) := by
  classical
  refine ⟨if WordFits n (s :: t :: v) a ∧ WordFits n (t :: s :: v) a then
    whisk k [] (thinWord n L v a) (thinGenFoam L R k (s, some t) (a + wordShift v)) else 0,
    fun ν _ u y z hy hz => ?_⟩
  obtain ⟨y, hy'⟩ := y
  obtain ⟨z, hz'⟩ := z
  dsimp only at hy hz
  subst hy hz
  have hlt : u.length < Multiset.card ν - 1 := length_lt_card_sub_one hy'
  refine IsDrawnAs.of_mul_idem ?_
  rw [tau_of_lt Q hlt, wordIdem_of_eq hy', crossSum_mul_idem,
    ← homKLR_mk_halfCross hy' ⟨u.length, hlt⟩ rfl]
  have h := draws_arrow (a := a) (hR := hR) (y := ⟨_, hy'⟩) (z := ⟨_, hz'⟩)
    (halfCross_mem_halfCells (k := k) u s t v)
  simp only [halfCross, thinFoam_ι, HalfGen.dom, HalfGen.cod, List.cons_append,
    List.nil_append] at h
  rw [wordShift_append, ← add_assoc, add_right_comm, add_sub_cancel_right] at h
  convert h using 1
  · rfl
  · split_ifs with hfit
    · simp [whisk_whisk, hfit.1, hfit.2]
    · simp [hfit]

/-- The foam of a letter moved down through a block of one letter, whatever stands above it. -/
theorem exists_draws_right_above (a : ℤ × ℤ × ℤ) (hR : ThinRelationsHold k n L R Q) (s t : Fin 2)
    (v : List (Fin 2)) : ∀ r, ∃ m, ∀ (ν : Multiset (Fin 2)) [Fintype (WordOf ν)]
      (u : List (Fin 2)) (y z : WordOf ν), y.1 = u ++ s :: (List.replicate r t ++ v) →
      z.1 = u ++ (List.replicate r t ++ s :: v) →
      IsDrawnAs a hR y z (tauWord Q (rightWord u.length r))
        (whisk k (thinWord n L u (a + wordShift (s :: (List.replicate r t ++ v)))) [] m) := by
  intro r
  induction r with
  | zero =>
    refine ⟨1, fun ν _ u y z hy hz => ?_⟩
    obtain rfl : y = z := Subtype.ext (by rw [hy, hz]; rfl)
    rw [rightWord, tauWord_nil, map_one]
    exact draws_one y
  | succ r ih =>
    obtain ⟨m₁, h₁⟩ := exists_draws_tau_above a hR s t (List.replicate r t ++ v)
    obtain ⟨m₂, h₂⟩ := ih
    refine ⟨m₁ * whisk k (thinWord n L [t] (a + wordShift (s :: (List.replicate r t ++ v)))) [] m₂,
      fun ν _ u y z hy hz => ?_⟩
    have hy' : y.1 = u ++ s :: t :: (List.replicate r t ++ v) := by
      rw [hy, List.replicate_succ]
      rfl
    let w : WordOf ν := ⟨_, word_swap u s t _ hy'⟩
    have d₁ := h₁ ν u y w hy' rfl
    have d₂ := h₂ ν (u ++ [t]) w z (by simp [w]) (by rw [hz, List.replicate_succ]; simp)
    rw [List.length_append, List.length_singleton] at d₂
    rw [rightWord_concat, tauWord_append, tauWord_cons, tauWord_nil, mul_one]
    convert d₁.mul d₂ using 1
    simp only [map_mul, whisk_whisk, thinWord_append, List.replicate_succ, List.cons_append,
      wordShift_cons, wordShift_nil, wordShift_append, add_zero, List.append_nil]
    abel_nf

end FoamCat
