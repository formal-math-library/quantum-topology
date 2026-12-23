/-
Linking numbers of integer polygons that draw a code.
-/
import Canon.Lemmas.Diagram.NumberedUnique.IntegerPolygons
import Canon.Lemmas.Knot.PolygonChain.Linking

/-!
# Linking numbers from the crossings of a drawn code

Integer polygons that draw a code have a regular projection, with the crossings of the code in the
midpoints of their edges, so the linking numbers are sums over the crossings of the code.

## Main results

* `Diagram.IntPolygons.Draws.linkingNumber_eq_sum`: the linking number of two components of the
  smooth links near the polygons.
-/

open Knot Knot.PolygonChain PolyLink
open scoped Manifold

noncomputable section

namespace Diagram.IntPolygons.Draws

variable {k : ℕ} {m : Fin k → ℕ} {D : PD} {u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ}
  {A B : Fin D.numCrossings → Σ j : Fin k, Fin (m j + 1)} {ε : Fin D.numCrossings → ℤˣ}

/-- The edges of a crossing cross in midpoints, the upper one above. -/
theorem crosses_and_isHigher (hD : Draws D u A B ε) (c : Fin D.numCrossings) :
    Crosses (edgeAt u (B c)) (edgeAt u (A c)) ∧ IsHigher (edgeAt u (B c)) (edgeAt u (A c)) ∧
      ¬IsHigher (edgeAt u (A c)) (edgeAt u (B c)) := by
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := hD.crossing c
  simp only [edgeAt, turn, tail, head] at h₁ h₂ h₃ h₄ ⊢
  generalize u (A c).1 (A c).2 = R at *
  generalize u (A c).1 ((A c).2 + 1) = T at *
  generalize u (B c).1 (B c).2 = P at *
  generalize u (B c).1 ((B c).2 + 1) = Q at *
  obtain ⟨r₁, r₂, r₃⟩ := R
  obtain ⟨t₁, t₂, t₃⟩ := T
  obtain ⟨p₁, p₂, p₃⟩ := P
  obtain ⟨q₁, q₂, q₃⟩ := Q
  simp only [IntPolygon.cross] at h₁ h₂ h₃ h₄
  obtain rfl : t₁ = p₁ + q₁ - r₁ := by omega
  obtain rfl : t₂ = p₂ + q₂ - r₂ := by omega
  have hz : (q₁ - p₁) * (r₂ - p₂) - (q₂ - p₂) * (r₁ - p₁) ≠ 0 := fun h => h₃ (by
    linear_combination 2 * h)
  have hz' := mul_self_pos.2 hz
  simp only [Crosses, IsHigher, crossingDen, crossingNum, IntPolygon.cross, not_lt]
  have hw := mul_pos hz' (sub_pos.2 h₄)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Only the edges of a crossing cross. -/
theorem exists_of_crosses (hD : Draws D u A B ε) {p q : Σ j : Fin k, Fin (m j + 1)}
    (h : Crosses (edgeAt u p) (edgeAt u q)) : ∃ c, (A c = p ∧ B c = q) ∨ (A c = q ∧ B c = p) := by
  have hself : ∀ {e f : Point × Point}, e.2 = f.1 → ¬Crosses e f := fun {e f} hef h => by
    have := h.1
    simp only [← hef, IntPolygon.cross] at this
    linarith
  rcases hD.apart p q with rfl | h' | ⟨rfl, -⟩ | ⟨rfl, -⟩ | h'
  · have := h.1
    simp only [IntPolygon.cross] at this
    linarith
  · exact h'
  · exact absurd h (hself rfl)
  · exact absurd h.symm (hself rfl)
  · exact (h'.not_eq (Set.Ioo_subset_Ico_self h.crossingParam_mem)
      (Set.Ioo_subset_Ico_self h.symm.crossingParam_mem) h.shadow_eq.1 h.shadow_eq.2).elim

/-- Two edges meet as in a regular projection. -/
theorem meets (hD : Draws D u A B ε) {p q : Σ j : Fin k, Fin (m j + 1)} (hpq : p ≠ q) :
    Meets (edgeAt u p) (edgeAt u q) := by
  rcases hD.apart p q with h | ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | h
  · exact absurd h hpq
  · exact Or.inr (Or.inr (Or.inr (hD.crosses_and_isHigher c).1.symm))
  · exact Or.inr (Or.inr (Or.inr (hD.crosses_and_isHigher c).1))
  · exact Or.inr (Or.inl ⟨rfl, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
  · exact Or.inl h

/-- **Linking numbers of a drawn code**: the linking number of two components of the smooth links
near polygons that draw a code is the sum of the signs of the crossings at which the first passes
over the second. -/
theorem linkingNumber_eq_sum (hD : Draws D u A B ε) {s : ℝ} (hs : 0 < s)
    (hE : PolyLink.Embedded fun i => List.ofFn (vertex s u i))
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : IsRoundedBy (fun i => List.ofFn (vertex s u i)) L) {i j : Fin k} (hij : i ≠ j) :
    L.linkingNumber i j = ∑ c, if (B c).1 = i ∧ (A c).1 = j then
      if 0 < turn u (B c) (A c) then 1 else -1 else 0 := by
  have hinj : ∀ {c c' : Fin D.numCrossings}, (A c = A c' → c = c') ∧ (B c = B c' → c = c') ∧
      A c ≠ B c' := fun {c c'} =>
    ⟨fun h => Sum.inl_injective (hD.injective (a₁ := Sum.inl c) (a₂ := Sum.inl c') h),
      fun h => Sum.inr_injective (hD.injective (a₁ := Sum.inr c) (a₂ := Sum.inr c') h),
      fun h => Sum.inl_ne_inr (hD.injective (a₁ := Sum.inl c) (a₂ := Sum.inr c') h)⟩
  rw [linkingNumber_ofFn hs (fun i => (List.nodup_ofFn.1 (hE.nodup i)).of_comp) hE hD.horizontal
    (fun a b hab => hD.meets hab) (fun a b c hbc hb hc => absurd ?_ hbc) hL hij]
  · have hsum : ∀ (i : Fin k) (F : (Σ j : Fin k, Fin (m j + 1)) → ℤ),
        ∑ a : Fin (m i + 1), F ⟨i, a⟩ = ∑ p, if p.1 = i then F p else 0 := fun i F => by
      rw [Fintype.sum_sigma, Finset.sum_eq_single i (fun j _ h => by simp [h]) (by simp)]
      simp
    rw [hsum i fun p => ∑ b, overSign (edgeAt u p) (edgeAt u ⟨j, b⟩)]
    simp only [fun p => hsum j fun q => overSign (edgeAt u p) (edgeAt u q)]
    rw [show (∑ p, if p.1 = i then ∑ q, if q.1 = j then overSign (edgeAt u p) (edgeAt u q) else 0
        else 0) = ∑ x : (Σ j : Fin k, Fin (m j + 1)) × Σ j : Fin k, Fin (m j + 1),
          if x.1.1 = i ∧ x.2.1 = j then overSign (edgeAt u x.1) (edgeAt u x.2) else 0 by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : p.1 = i <;> simp [h]]
    refine (Fintype.sum_of_injective (fun c => (B c, A c))
      (fun c c' h => hinj.1 (congrArg Prod.snd h)) _ _ (fun x hx => ?_) fun c => ?_).symm
    · refine ite_eq_right_iff.2 fun _ => if_neg fun h => ?_
      obtain ⟨c, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := hD.exists_of_crosses h.1
      · exact (hD.crosses_and_isHigher c).2.2 (h₁ ▸ h₂ ▸ h.2)
      · exact hx ⟨c, Prod.ext h₂ h₁⟩
    · obtain ⟨h₁, h₂, -⟩ := hD.crosses_and_isHigher c
      simp only [overSign, if_pos (And.intro h₁ h₂)]
      rfl
  · obtain ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hD.exists_of_crosses hb <;>
      obtain ⟨y, ⟨h, rfl⟩ | ⟨rfl, h⟩⟩ := hD.exists_of_crosses hc
    · rw [hinj.1 h]
    · exact absurd h.symm hinj.2.2
    · exact absurd h hinj.2.2
    · rw [hinj.2.1 h]

end Diagram.IntPolygons.Draws

end
