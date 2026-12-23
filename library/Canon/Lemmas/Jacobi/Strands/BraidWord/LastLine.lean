/-
A half turn away from the last line.
-/
import Canon.Lemmas.Jacobi.Strands.BraidWord.Polygon
import Canon.Lemmas.Jacobi.Strands.BraidWord.Vertex
import Canon.Lemmas.StrandChord.BraidRepStabilise

/-!
# Adding a line

A half turn among the lines before the last is the half turn of the fewer lines, seen from the
feet where these lines are gathered.

## Main results

* `Jacobi.Strands.segment_gathered_mul_halfTurn`
-/

open Braid BraidGroup Function StrandChord.BraidRep

noncomputable section

namespace Jacobi.Strands

variable {n : ℕ} (a : Fin (n - 1) × Bool)

/-- The gathered feet are the origin before the last line. -/
theorem gatheredFeet_succ (x : Fin (n + 1)) :
    gatheredFeet (n + 1) x = if x.val < n then 0 else ![(n : ℝ), 0] := by
  have := x.isLt
  unfold gatheredFeet
  split_ifs <;> first | omega | rfl | (congr; omega)

/-- The polygon of a letter does not see a line added last. -/
theorem polygon_addLast {i : Fin (n + 1 - 1)} (hi : i.val = a.1.val) {x : Fin (n + 1)}
    (hx : x.val < n) :
    lineFeet (n + 1) x = lineFeet n ⟨x.val, hx⟩ ∧
      turnFeet (n + 1) (i, a.2) x = turnFeet n a ⟨x.val, hx⟩ ∧
      (lineFeet (n + 1) ∘ adjSwap (n + 1) i) x = (lineFeet n ∘ adjSwap n a.1) ⟨x.val, hx⟩ := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [turnFeet, lineFeet, hi]
  · rw [lineFeet_comp_adjSwap (i, a.2), lineFeet_comp_adjSwap]
    simp [lineFeet, hi]

/-- The last line stands still in the polygon of a letter before it. -/
theorem polygon_last {i : Fin (n + 1 - 1)} (hi : i.val = a.1.val) {x : Fin (n + 1)}
    (hx : x.val = n) :
    lineFeet (n + 1) x = ![(n : ℝ), 0] ∧ turnFeet (n + 1) (i, a.2) x = ![(n : ℝ), 0] ∧
      (lineFeet (n + 1) ∘ adjSwap (n + 1) i) x = ![(n : ℝ), 0] := by
  have := a.1.isLt
  have h1 : x.val ≠ i.val := by omega
  have h2 : x.val ≠ i.val + 1 := by omega
  refine ⟨by rw [lineFeet, hx], ?_, ?_⟩
  · rw [turnFeet, if_neg h1, if_neg h2, lineFeet, hx]
  · rw [lineFeet_comp_adjSwap (i, a.2), if_neg h1, if_neg h2, lineFeet, hx]

omit a in
/-- A triangle at the gathered feet. -/
theorem segment_gathered_mul_segment (hn2 : 2 ≤ n)
    {V W : Feet (n + 1)} {V₀ W₀ : Feet n}
    (hV : ∀ x : Fin (n + 1), ∀ hx : x.val < n, V x = V₀ ⟨x.val, hx⟩)
    (hW : ∀ x : Fin (n + 1), ∀ hx : x.val < n, W x = W₀ ⟨x.val, hx⟩)
    (hV' : ∀ x : Fin (n + 1), x.val = n → V x = ![(n : ℝ), 0])
    (hW' : ∀ x : Fin (n + 1), x.val = n → W x = ![(n : ℝ), 0])
    (hV0 : ∀ c, V₀ c 0 ≤ (n : ℝ) - 1 ∧ W₀ c 0 ≤ (n : ℝ) - 1)
    (hinj : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 < u + v → Injective (u • V₀ + v • W₀)) :
    segment (gatheredFeet (n + 1)) V * segment V W =
      cable (addLast n) (segment V₀ W₀) * segment (gatheredFeet (n + 1)) W := by
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hlt : ∀ (x : Fin (n + 1)) c, addLast n x = some c → ∃ hx : x.val < n, c = ⟨x.val, hx⟩ := by
    intro x c h
    unfold addLast at h
    split_ifs at h with hx
    exact ⟨hx, (Option.some.inj h).symm⟩
  have hlast : ∀ x : Fin (n + 1), ¬ x.val < n → x.val = n := fun x hx => by
    have := x.isLt; omega
  refine segment_mul_segment_gathered (f := addLast n) ?_ ?_ ?_ ?_ ?_
  · intro x c h
    obtain ⟨hx, rfl⟩ := hlt x c h
    rw [gatheredFeet_succ, if_pos hx, sub_zero, hV x hx]
  · intro x c h
    obtain ⟨hx, rfl⟩ := hlt x c h
    rw [gatheredFeet_succ, if_pos hx, sub_zero, hW x hx]
  · intro x y hx hy
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hx
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hy
    rw [gatheredFeet_succ, gatheredFeet_succ, if_pos (hlt x c hc).1, if_pos (hlt y d hd).1]
  · intro x y hx hxy
    have hx' : ¬ x.val < n := fun h => by simp [addLast, h] at hx
    by_cases hy : y.val < n
    · rw [gatheredFeet_succ, gatheredFeet_succ, if_neg hx', if_pos hy] at hxy
      have := congrFun hxy 0
      simp at this
      linarith [show (n : ℝ) = 0 from by exact_mod_cast this]
    · exact Fin.ext ((hlast x hx').trans (hlast y hy).symm)
  · intro u v hu hv huv hpos
    have hlow : ∀ (x : Fin (n + 1)) (hx : x.val < n), (gatheredFeet (n + 1) +
        u • (V - gatheredFeet (n + 1)) + v • (W - gatheredFeet (n + 1))) x =
        (u • V₀ + v • W₀) ⟨x.val, hx⟩ := fun x hx => by
      simp [gatheredFeet_succ, hx, hV x hx, hW x hx]
    have htop : ∀ x : Fin (n + 1), x.val = n → (gatheredFeet (n + 1) +
        u • (V - gatheredFeet (n + 1)) + v • (W - gatheredFeet (n + 1))) x =
        ![(n : ℝ), 0] := fun x hx => by
      simp [gatheredFeet_succ, hx, hV' x hx, hW' x hx]
    have hapart : ∀ (x : Fin (n + 1)) (hx : x.val < n),
        (u • V₀ + v • W₀) ⟨x.val, hx⟩ ≠ ![(n : ℝ), 0] := fun x hx h => by
      have h' := congrFun h 0
      obtain ⟨h1, h2⟩ := hV0 ⟨x.val, hx⟩
      simp at h'
      nlinarith
    intro x y hxy
    by_cases hx : x.val < n <;> by_cases hy : y.val < n
    · rw [hlow x hx, hlow y hy] at hxy
      exact Fin.ext (congrArg Fin.val (hinj u v hu hv hpos hxy) :)
    · rw [hlow x hx, htop y (hlast y hy)] at hxy
      exact absurd hxy (hapart x hx)
    · rw [htop x (hlast x hx), hlow y hy] at hxy
      exact absurd hxy.symm (hapart y hy)
    · exact Fin.ext ((hlast x hx).trans (hlast y hy).symm)

/-- The first coordinate in a polygon of a letter. -/
theorem polygon_le (c : Fin n) : lineFeet n c 0 ≤ (n : ℝ) - 1 ∧
    turnFeet n a c 0 ≤ (n : ℝ) - 1 ∧ (lineFeet n ∘ adjSwap n a.1) c 0 ≤ (n : ℝ) - 1 := by
  have hc : (c.val : ℝ) + 1 ≤ n := by exact_mod_cast c.isLt
  have ha : (a.1.val : ℝ) + 1 + 1 ≤ n := by
    have := a.1.isLt
    exact_mod_cast (show a.1.val + 1 + 1 ≤ n by omega)
  refine ⟨by simp [lineFeet]; linarith, ?_, ?_⟩
  · unfold turnFeet lineFeet
    split_ifs <;> simp <;> linarith
  · rw [lineFeet_comp_adjSwap, lineFeet]
    split_ifs <;> simp <;> linarith

/-- **A half turn before the last line.** -/
theorem segment_gathered_mul_halfTurn (i : Fin (n + 1 - 1)) (hi : i.val = a.1.val) :
    segment (gatheredFeet (n + 1)) (lineFeet (n + 1)) * halfTurn (n + 1) (i, a.2) =
      cable (addLast n) (halfTurn n a) * cable (fun x => some (adjSwap (n + 1) i x))
        (segment (gatheredFeet (n + 1)) (lineFeet (n + 1))) := by
  have hg : gatheredFeet (n + 1) ∘ adjSwap (n + 1) i = gatheredFeet (n + 1) := by
    funext x
    have := a.1.isLt
    have h : adjSwap (n + 1) i x = (adjSwap (n + 1) i).symm x := by rw [adjSwap, Equiv.symm_swap]
    rw [comp_apply, gatheredFeet_succ, gatheredFeet_succ, h, adjSwap_symm_apply]
    split_ifs <;> first | rfl | omega
  have hn2 : 2 ≤ n := by have := a.1.isLt; omega
  rw [cable_segment, hg, halfTurn, halfTurn, map_mul, ← mul_assoc,
    segment_gathered_mul_segment hn2 (fun x hx => (polygon_addLast a hi hx).1)
      (fun x hx => (polygon_addLast a hi hx).2.1) (fun x hx => (polygon_last a hi hx).1)
      (fun x hx => (polygon_last a hi hx).2.1)
      (fun c => ⟨(polygon_le a c).1, (polygon_le a c).2.1⟩) fun u v hu hv h => by
        simpa using injective_combination_turn a hu hv le_rfl (by linarith) (Or.inr rfl),
    mul_assoc,
    segment_gathered_mul_segment hn2 (fun x hx => (polygon_addLast a hi hx).2.1)
      (fun x hx => (polygon_addLast a hi hx).2.2) (fun x hx => (polygon_last a hi hx).2.1)
      (fun x hx => (polygon_last a hi hx).2.2)
      (fun c => ⟨(polygon_le a c).2.1, (polygon_le a c).2.2⟩) fun u v hu hv h => by
        simpa using injective_combination_turn a le_rfl hu hv (by linarith) (Or.inl rfl)]
  rw [mul_assoc]

end Jacobi.Strands

end
