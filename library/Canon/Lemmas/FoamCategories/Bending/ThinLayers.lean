/-
The foams of single dots and crossings between thin ladders.
-/
import Canon.Lemmas.FoamCategories.Bending.ThinModel
import Canon.Lemmas.FoamCategories.FoamKLR.SameColour.NilHecke

/-!
# Dots and crossings between thin ladders

* `FoamCat.thinFoam_halfDot`, `FoamCat.thinFoam_halfCross`: the foam of one dot or crossing.
* `FoamCat.exists_colourCut`: the two uprights of a colour, with the sheets on either side.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L R : List ℕ}

open Classical in
/-- The foam of a dot between two words. -/
theorem thinFoam_halfDot (u : List (Fin 2)) (s : Fin 2) (v : List (Fin 2)) (a b : ℤ × ℤ × ℤ) :
    thinFoam n L R k a b (halfDot k u s v) =
      if WordFits n (s :: v) a then
        whisk k (thinWord n L u (b - wordShift u)) (thinWord n L v a)
          (thinGenFoam L R k (s, none) (a + wordShift v))
      else 0 := by
  simp [halfDot, thinFoam_ι, HalfGen.dom, HalfGen.cod]

open Classical in
/-- The foam of a crossing between two words. -/
theorem thinFoam_halfCross (u : List (Fin 2)) (s t : Fin 2) (v : List (Fin 2))
    (a b : ℤ × ℤ × ℤ) :
    thinFoam n L R k a b (halfCross k u s t v) =
      if WordFits n (s :: t :: v) a ∧ WordFits n (t :: s :: v) a then
        whisk k (thinWord n L u (b - wordShift u)) (thinWord n L v a)
          (thinGenFoam L R k (s, some t) (a + wordShift v))
      else 0 := by
  simp only [halfCross, thinFoam_ι, HalfGen.dom, HalfGen.cod, List.cons_append, List.nil_append]
  congr

/-- Rungs of one colour move along two uprights between fixed sheets. -/
theorem exists_colourCut (n : ℕ) (L R : List ℕ) (c : Fin 2) (s : ℤ × ℤ × ℤ) :
    ∃ (L' R' : List ℕ) (p q : ℤ), ∀ i : ℕ,
      (RungFits n c (s + wordShift (List.replicate i c)) ↔
        0 ≤ p + i ∧ p + i + 1 ≤ n ∧ 1 ≤ q - i ∧ q - i ≤ n) ∧
      ∀ A B : ℕ, p + i = A → q - i = B + 1 →
        thinLabels L R (s + wordShift (List.replicate i c)) =
            some (eraseZeros (L' ++ [A, B + 1] ++ R')) ∧
          (A + 1 ≤ n → B + 1 ≤ n →
            thinRung n L c (s + wordShift (List.replicate i c)) = eRung L' A B 1) ∧
          thinGenFoam L R k (c, none) (s + wordShift (List.replicate i c)) =
            dotFoam k L' A B R' ∧
          ∀ f : ℕ, B = f + 1 →
            thinGenFoam L R k (c, some c) (s + wordShift (List.replicate i c)) =
              eeCrossing k L' A f R' := by
  obtain ⟨p, q, r⟩ := s
  match c with
  | 0 =>
    refine ⟨L, r.toNat :: R, p, q, fun i => ?_⟩
    have e : ((p, q, r) : ℤ × ℤ × ℤ) + wordShift (List.replicate i (0 : Fin 2)) =
        (p + i, q - i, r) := by
      simp [wordShift, colourShift, List.map_replicate, sub_eq_add_neg]
    rw [e]
    refine ⟨Iff.rfl, fun A B hA hB => ?_⟩
    simp only [hA, hB]
    refine ⟨?_, fun h h' => thinRung_zero rfl rfl h h', rfl, fun f hf => ?_⟩
    · simp [thinLabels, show ((B : ℤ) + 1).toNat = B + 1 by omega]
    · subst hf
      simp [thinGenFoam, crossSameFoam_eq, show ((f : ℤ) + 1 + 1).toNat - 2 = f by omega]
  | 1 =>
    refine ⟨L ++ [p.toNat], R, q, r, fun i => ?_⟩
    have e : ((p, q, r) : ℤ × ℤ × ℤ) + wordShift (List.replicate i (1 : Fin 2)) =
        (p, q + i, r - i) := by
      simp [wordShift, colourShift, List.map_replicate, sub_eq_add_neg]
    rw [e]
    refine ⟨Iff.rfl, fun A B hA hB => ?_⟩
    simp only [hA, hB]
    refine ⟨?_, fun h h' => thinRung_one rfl rfl rfl h h', rfl, fun f hf => ?_⟩
    · simp [thinLabels, show ((B : ℤ) + 1).toNat = B + 1 by omega]
    · subst hf
      simp [thinGenFoam, crossSameFoam_eq, show ((f : ℤ) + 1 + 1).toNat - 2 = f by omega]

end FoamCat
