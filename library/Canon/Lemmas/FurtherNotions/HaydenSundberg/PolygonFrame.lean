/-
A rounding of a drawing of a code, marked by the code.
-/
import Canon.Lemmas.Diagram.NumberedUnique.IntegerPolygons

/-!
# A rounding of a drawing of a code

Polygons with integer vertices that draw a code have roundings as near to them as wanted, and the
code is placed on the projection of such a rounding at the midpoints of the edges.

## Main results

* `FurtherNotions.HaydenSundberg.exists_isRounding_isMarking`.
-/

open Set Diagram Diagram.IntPolygons

open scoped Manifold

noncomputable section

namespace FurtherNotions.HaydenSundberg

variable {k : ℕ} {m : Fin k → ℕ} {D : PD} {u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ}
  {A B : Fin D.numCrossings → Σ j : Fin k, Fin (m j + 1)} {ε : Fin D.numCrossings → ℤˣ}

/-- **A rounding marked by the code.** -/
theorem exists_isRounding_isMarking (h : Draws D u A B ε) {o : D.Orientation}
    (ho : ∀ d, o.out d = true ↔ direction u A B ε d = 1) {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) :
    ∃ (r : ℝ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
      (P : PlaneDiagram k), r ≤ r₀ ∧ IsRounding (vertices 1 u) L r ∧
        (∀ j t, ‖L j t - polygonLoop (vertices 1 u j) t‖ ≤ δ) ∧ P.IsProjectionOf L ∧
        D.IsMarking o P (fun d => (passage A B d).1)
          fun d => polygonAngle (m (passage A B d).1) (((passage A B d).2 : ℕ) + 1 / 2) := by
  have hs : (0 : ℝ) < 1 := one_pos
  have hv := h.injOn_polygonPoint hs
  have hsh : ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint (vertices 1 u) p) =
        polygonShadow (polygonPoint (vertices 1 u) q) →
        ∃ c, (p = mid (A c) ∧ q = mid (B c)) ∨ (p = mid (B c) ∧ q = mid (A c)) :=
    fun p hp q hq hne he => h.exists_passage hs hp.2 hq.2 hne he
  have hinj : Function.Injective (Sum.elim (fun c => mid (A c)) fun c => mid (B c)) := by
    have e : Sum.elim (fun c => mid (A c)) (fun c => mid (B c)) = mid ∘ Sum.elim A B := by
      ext x <;> cases x <;> rfl
    rw [e]
    exact Function.Injective.comp (fun p q e' => congrArg Prod.fst e') h.injective
  have hc : ∀ c, (mid (A c)).2 ∈ Ioo (0 : ℝ) 1 ∧ (mid (B c)).2 ∈ Ioo (0 : ℝ) 1 ∧
      polygonShadow (polygonPoint (vertices 1 u) (mid (A c))) =
        polygonShadow (polygonPoint (vertices 1 u) (mid (B c))) ∧
      polygonTurn (vertices 1 u) (mid (A c)).1 (mid (B c)).1 ≠ 0 ∧
      (D.oddOver c = true ↔ polygonPoint (vertices 1 u) (mid (A c)) 2 <
        polygonPoint (vertices 1 u) (mid (B c)) 2) := fun c => by
    obtain ⟨m0, m1, ht, -, ho⟩ := h.crossing c
    refine ⟨by norm_num [mid], by norm_num [mid], ?_, ?_, by simp [ho, h.height_lt hs c]⟩
    · simp only [polygonShadow, mid, (point_eq (A c) _).1, (point_eq (A c) _).2.1,
        (point_eq (B c) _).1, (point_eq (B c) _).2.1]
      have m0' : ((tail u (A c)).1 : ℝ) + (head u (A c)).1 =
          (tail u (B c)).1 + (head u (B c)).1 := by exact_mod_cast m0
      have m1' : ((tail u (A c)).2.1 : ℝ) + (head u (A c)).2.1 =
          (tail u (B c)).2.1 + (head u (B c)).2.1 := by exact_mod_cast m1
      exact Prod.ext (by linear_combination 1 / 2 * m0') (by linear_combination 1 / 2 * m1')
    · show polygonTurn (vertices 1 u) (A c) (B c) ≠ 0
      rw [polygonTurn_eq]
      exact mul_ne_zero (pow_ne_zero _ hs.ne') (Int.cast_ne_zero.2 ht)
  have hloops : D.loops = (Finset.univ.filter fun j : Fin k =>
      ∀ c, (mid (A c)).1.1 ≠ j ∧ (mid (B c)).1.1 ≠ j).card := by
    rw [h.loops, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    obtain ⟨c, hc | hc⟩ := h.covered j
    exacts [(hj c).1 hc, (hj c).2 hc]
  obtain ⟨r₁, hr₁, H⟩ := exists_pos_forall_mem_Ioo (fun c => (hc c).1) (fun c => (hc c).2.1)
  have hreg : ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint (vertices 1 u) p) =
        polygonShadow (polygonPoint (vertices 1 u) q) →
        0 < p.2 ∧ polygonTurn (vertices 1 u) p.1 q.1 ≠ 0 := fun p hp q hq hne he => by
    obtain ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hsh p hp q hq hne he
    · exact ⟨(hc c).1.1, (hc c).2.2.2.1⟩
    · refine ⟨(hc c).2.1.1, ?_⟩
      rw [polygonTurn_swap]
      exact neg_ne_zero.2 (hc c).2.2.2.1
  obtain ⟨r, -, hle, L, hL, hnear⟩ :=
    exists_isRounding hv hreg (lt_min hr₀ hr₁) (ρ := 1) one_pos hδ
  have hr := H r (hle.trans (min_le_right _ _))
  obtain ⟨-, P, -, hP, -⟩ := hL.exists_presents hinj hc hsh (h.edge_spec hs) hloops hr
  have hmark := hL.isMarking hinj hc hsh (h.edge_spec hs) hloops hr hP
    (o := o) fun d => by rw [ho, h.dartDirection_eq hs]
  refine ⟨r, L, P, hle.trans (min_le_left _ _), hL, hnear.1, hP, ?_⟩
  simp only [Draws.dartPassage_eq] at hmark
  exact hmark

end FurtherNotions.HaydenSundberg

end
