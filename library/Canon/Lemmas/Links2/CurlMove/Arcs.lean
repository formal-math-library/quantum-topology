/-
The arcs of a link diagram code after a curl has been added.
-/
import Canon.Lemmas.Diagram.InsertCrossing

/-!
# The arcs after a first Reidemeister move

Let `e` pair the darts of a code with `n` crossings. A curl adds one crossing, the last one of the
new code; its loop joins the darts `0` and `1` there. Either the curl lies on the arc between a dart
`x` and its partner `e x`, or the strand closes up behind it.

## Main definitions

* `Published2.CurlMove.arcs`: the arcs after a curl has been added on an arc.
* `Published2.CurlMove.arcsBeside`: the arcs and beside them a closed curve that is a curl.

## Main results

* `Published2.CurlMove.arcs_arcs`, `Published2.CurlMove.arcs_ne`: the new arcs pair the darts.
* `Published2.CurlMove.isPlanarPairing_arcs`, `Published2.CurlMove.isPlanarPairing_arcsBeside`: the
  new arcs are planar.
-/

open Diagram

namespace Published2.CurlMove

variable {n : ℕ}

/-- The arcs `e` after a curl has been added on the arc from the dart `x` to the dart `e x`.
Followed from `x`, the strand enters the new crossing at its dart `2`, leaves it at `0`, comes back
at `1`, leaves it at `3` and arrives at `e x`. -/
def arcs (e : Fin n × ZMod 4 → Fin n × ZMod 4) (x : Fin n × ZMod 4) (d : Fin (n + 1) × ZMod 4) :
    Fin (n + 1) × ZMod 4 :=
  Fin.lastCases (motive := fun _ => Fin (n + 1) × ZMod 4)
    ((![(Fin.last n, 1), (Fin.last n, 0), liftDart x, liftDart (e x)] : Fin 4 → _) d.2)
    (fun c =>
      if (c, d.2) = x then (Fin.last n, 2)
      else if (c, d.2) = e x then (Fin.last n, 3)
      else liftDart (e (c, d.2)))
    d.1

/-- The arcs `e` and beside them a closed curve with one crossing, the new one, whose darts `0` and
`1` are joined and whose darts `2` and `3` are joined. -/
def arcsBeside (e : Fin n × ZMod 4 → Fin n × ZMod 4) :
    Fin (n + 1) × ZMod 4 → Fin (n + 1) × ZMod 4 :=
  liftMap e fun i => if i = 0 ∨ i = 2 then i + 1 else i - 1

/-- The new arc at an old dart. -/
theorem arcs_liftDart (e : Fin n × ZMod 4 → Fin n × ZMod 4) (x d : Fin n × ZMod 4) :
    arcs e x (liftDart d) = if d = x then (Fin.last n, 2) else if d = e x then (Fin.last n, 3)
      else liftDart (e d) := by
  unfold arcs liftDart
  simp only [Fin.lastCases_castSucc]

/-- The new arcs at the new crossing. -/
theorem arcs_last (e : Fin n × ZMod 4 → Fin n × ZMod 4) (x : Fin n × ZMod 4) (i : ZMod 4) :
    arcs e x (Fin.last n, i) =
      (![(Fin.last n, 1), (Fin.last n, 0), liftDart x, liftDart (e x)] : Fin 4 → _) i := by
  unfold arcs
  simp only [Fin.lastCases_last]

/-- The new arc at an old dart, beside a closed curve. -/
theorem arcsBeside_liftDart (e : Fin n × ZMod 4 → Fin n × ZMod 4) (d : Fin n × ZMod 4) :
    arcsBeside e (liftDart d) = liftDart (e d) :=
  liftMap_liftDart e _ d

/-- The arcs of the closed curve. -/
theorem arcsBeside_last (e : Fin n × ZMod 4 → Fin n × ZMod 4) (i : ZMod 4) :
    arcsBeside e (Fin.last n, i) = (Fin.last n, if i = 0 ∨ i = 2 then i + 1 else i - 1) :=
  liftMap_last e _ i

private theorem eq_zero_or (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i
  decide

variable {e : Fin n × ZMod 4 → Fin n × ZMod 4}

/-- The new arcs pair the darts. -/
theorem arcs_arcs (he : ∀ d, e (e d) = d) (hne : ∀ d, e d ≠ d) (x : Fin n × ZMod 4)
    (d : Fin (n + 1) × ZMod 4) : arcs e x (arcs e x d) = d := by
  rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
  · rw [arcs_liftDart]
    split_ifs with h1 h2
    · rw [h1]
      exact arcs_last e x 2
    · rw [h2]
      exact arcs_last e x 3
    · rw [arcs_liftDart, if_neg fun h => h2 (by rw [← h, he]),
        if_neg fun h => h1 (by rw [← he d, h, he]), he]
  · rw [arcs_last]
    rcases eq_zero_or i with rfl | rfl | rfl | rfl
    · exact arcs_last e x 1
    · exact arcs_last e x 0
    · exact (arcs_liftDart e x x).trans (if_pos rfl)
    · exact (arcs_liftDart e x (e x)).trans ((if_neg (hne x)).trans (if_pos rfl))

/-- No new arc joins a dart to itself. -/
theorem arcs_ne (hne : ∀ d, e d ≠ d) (x : Fin n × ZMod 4) (d : Fin (n + 1) × ZMod 4) :
    arcs e x d ≠ d := by
  rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
  · rw [arcs_liftDart]
    split_ifs
    · exact last_ne_liftDart _ _
    · exact last_ne_liftDart _ _
    · exact fun h => hne d (liftDart_injective h)
  · rw [arcs_last]
    rcases eq_zero_or i with rfl | rfl | rfl | rfl
    · exact last_ne_last (by decide)
    · exact last_ne_last (by decide)
    · exact liftDart_ne_last _ _
    · exact liftDart_ne_last _ _

/-- The arcs with a closed curve beside them pair the darts. -/
theorem arcsBeside_arcsBeside (he : ∀ d, e (e d) = d) (d : Fin (n + 1) × ZMod 4) :
    arcsBeside e (arcsBeside e d) = d := by
  have h : ∀ i j : ZMod 4, j = (if i = 0 ∨ i = 2 then i + 1 else i - 1) →
      (if j = 0 ∨ j = 2 then j + 1 else j - 1) = i := by decide
  rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
  · rw [arcsBeside_liftDart, arcsBeside_liftDart, he]
  · rw [arcsBeside_last, arcsBeside_last]
    exact congrArg _ (h i _ rfl)

/-- The arcs with a closed curve beside them join no dart to itself. -/
theorem arcsBeside_ne (hne : ∀ d, e d ≠ d) (d : Fin (n + 1) × ZMod 4) : arcsBeside e d ≠ d := by
  have h : ∀ i : ZMod 4, (if i = 0 ∨ i = 2 then i + 1 else i - 1) ≠ i := by decide
  rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
  · rw [arcsBeside_liftDart]
    exact fun h' => hne d (liftDart_injective h')
  · rw [arcsBeside_last]
    exact last_ne_last (h i)

private theorem exists_extension {α : Type*} (g : Fin n × ZMod 4 → α) (k : ZMod 4 → α) :
    ∃ G : Fin (n + 1) × ZMod 4 → α, (∀ d, G (liftDart d) = g d) ∧ ∀ i, G (Fin.last n, i) = k i :=
  ⟨fun d => Fin.lastCases (motive := fun _ => α) (k d.2) (fun c => g (c, d.2)) d.1,
    fun d => Fin.lastCases_castSucc (motive := fun _ => α) d.1, fun _ => Fin.lastCases_last⟩

/-- The arcs of a diagram after a curl has been added on one of them are planar. -/
theorem isPlanarPairing_arcs (D : PD) (x : D.Dart) : IsPlanarPairing (arcs D.edge x) := by
  refine ⟨arcs_arcs D.edge_edge D.edge_ne x,
    faceCount_eq_of_flows _ _ (arcs_ne D.edge_ne x) fun z hz hc => ?_⟩
  have z0 : z (Fin.last _, 1) = -z (Fin.last _, 0) := hz (Fin.last _, 0) ▸ by rw [arcs_last]; rfl
  have z2 : z (liftDart x) = -z (Fin.last _, 2) := hz (Fin.last _, 2) ▸ by rw [arcs_last]; rfl
  have z3 : z (liftDart (D.edge x)) = -z (Fin.last _, 3) :=
    hz (Fin.last _, 3) ▸ by rw [arcs_last]; rfl
  have hxy : z (liftDart (D.edge x)) = -z (liftDart x) := by
    have h := (Fin.sum_univ_four fun i => z (Fin.last _, i)).symm.trans (hc (Fin.last _))
    change z (Fin.last _, 0) + z (Fin.last _, 1) + z (Fin.last _, 2) + z (Fin.last _, 3) = 0 at h
    omega
  obtain ⟨g, h1, h2⟩ := D.isPlanar.exists_flow_potential (fun d => z (liftDart d)) (fun d => by
    by_cases hx : d = x
    · rw [hx, hxy]
    · by_cases hy : d = D.edge x
      · rw [hy, D.edge_edge, hxy, neg_neg]
      · rw [← hz, arcs_liftDart, if_neg hx, if_neg hy]) fun c => hc c.castSucc
  have gx : g (D.rot x) = g (D.edge x) := by rw [← h1 (D.edge x), D.edge_edge]
  obtain ⟨G, hold, hnew⟩ := exists_extension g
    (![g (D.edge x), g (D.edge x) - z (Fin.last _, 0), g (D.edge x), g x] : Fin 4 → ℚ)
  refine ⟨G, fun d => ?_, fun d => ?_⟩
  · rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rw [arcs_liftDart, hold]
      split_ifs with hx hy
      · rw [hx]
        exact hnew 3
      · rw [hy]
        exact hnew 0
      · exact (hold (D.rot (D.edge d))).trans (h1 d)
    · rw [arcs_last, hnew]
      rcases eq_zero_or i with rfl | rfl | rfl | rfl
      · exact hnew 2
      · exact hnew 1
      · exact (hold (D.rot x)).trans gx
      · exact (hold (D.rot (D.edge x))).trans (h1 x)
  · rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rw [arcs_liftDart, hold]
      split_ifs with hx hy
      · rw [hx, hnew]
        exact h2 x
      · rw [hy, hnew]
        exact (h2 (D.edge x)).trans (by rw [D.edge_edge]; rfl)
      · rw [hold]
        exact h2 d
    · rw [arcs_last]
      have k2 : (z (liftDart x) : ℚ) = g x - g (D.edge x) := h2 x
      have k3 : (z (liftDart (D.edge x)) : ℚ) = g (D.edge x) - g x :=
        (h2 (D.edge x)).trans (by rw [D.edge_edge])
      rw [z2, Int.cast_neg] at k2
      rw [z3, Int.cast_neg] at k3
      have e0 : G (Fin.last _, 0) = g (D.edge x) := hnew 0
      have e1 : G (Fin.last _, 1) = g (D.edge x) - z (Fin.last _, 0) := hnew 1
      have e2 : G (Fin.last _, 2) = g (D.edge x) := hnew 2
      have e3 : G (Fin.last _, 3) = g x := hnew 3
      rcases eq_zero_or i with rfl | rfl | rfl | rfl
      · show _ = G (Fin.last _, 0) - G (Fin.last _, 1)
        rw [e0, e1, sub_sub_cancel]
      · show _ = G (Fin.last _, 1) - G (Fin.last _, 0)
        rw [e0, e1, z0, Int.cast_neg]
        ring
      · show _ = G (Fin.last _, 2) - G (liftDart x)
        rw [e2, hold]
        linarith
      · show _ = G (Fin.last _, 3) - G (liftDart (D.edge x))
        rw [e3, hold]
        linarith

/-- The arcs of a diagram and beside them a closed curve that is a curl are planar. -/
theorem isPlanarPairing_arcsBeside (D : PD) : IsPlanarPairing (arcsBeside D.edge) := by
  refine ⟨arcsBeside_arcsBeside D.edge_edge,
    faceCount_eq_of_flows _ _ (arcsBeside_ne D.edge_ne) fun z hz hc => ?_⟩
  have z0 : z (Fin.last _, 1) = -z (Fin.last _, 0) :=
    hz (Fin.last _, 0) ▸ by rw [arcsBeside_last]; rfl
  have z2 : z (Fin.last _, 3) = -z (Fin.last _, 2) :=
    hz (Fin.last _, 2) ▸ by rw [arcsBeside_last]; rfl
  obtain ⟨g, h1, h2⟩ := D.isPlanar.exists_flow_potential (fun d => z (liftDart d))
    (fun d => by rw [← arcsBeside_liftDart, hz]) fun c => hc c.castSucc
  obtain ⟨G, hold, hnew⟩ := exists_extension g
    (![0, -(z (Fin.last _, 0) : ℚ), 0, -(z (Fin.last _, 2) : ℚ)] : Fin 4 → ℚ)
  have e0 : G (Fin.last _, 0) = 0 := hnew 0
  have e1 : G (Fin.last _, 1) = -(z (Fin.last _, 0) : ℚ) := hnew 1
  have e2 : G (Fin.last _, 2) = 0 := hnew 2
  have e3 : G (Fin.last _, 3) = -(z (Fin.last _, 2) : ℚ) := hnew 3
  refine ⟨G, fun d => ?_, fun d => ?_⟩
  · rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rw [arcsBeside_liftDart, hold]
      exact (hold (D.rot (D.edge d))).trans (h1 d)
    · rw [arcsBeside_last]
      rcases eq_zero_or i with rfl | rfl | rfl | rfl
      · exact e2.trans e0.symm
      · rfl
      · exact e0.trans e2.symm
      · rfl
  · rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rw [arcsBeside_liftDart, hold, hold]
      exact h2 d
    · rw [arcsBeside_last]
      rcases eq_zero_or i with rfl | rfl | rfl | rfl
      · show _ = G (Fin.last _, 0) - G (Fin.last _, 1)
        rw [e0, e1, zero_sub, neg_neg]
      · show _ = G (Fin.last _, 1) - G (Fin.last _, 0)
        rw [e0, e1, z0, Int.cast_neg, sub_zero]
      · show _ = G (Fin.last _, 2) - G (Fin.last _, 3)
        rw [e2, e3, zero_sub, neg_neg]
      · show _ = G (Fin.last _, 3) - G (Fin.last _, 2)
        rw [e2, e3, z2, Int.cast_neg, sub_zero]

end Published2.CurlMove
