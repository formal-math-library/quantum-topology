/-
A completion of two tangles in a disc completes their parts in a smaller disc.
-/
import Canon.Lemmas.FloerLinks.Locality.Webs
import Canon.Lemmas.FloerLinks.TangleMaps.Middle

/-!
# Completions in a larger disc

Let two diagrams agree outside a disc and outside a smaller one with `b` more crossings outside.
Diagrams that agree outside the larger disc and are these tangles inside agree outside the smaller
one and are the smaller tangles inside it.  Resolutions are clear on the rim of either disc.

## Main results

* `FloerLinks.TangleMaps.agreeOutside_shrink`, `FloerLinks.TangleMaps.sameInside_shrink`:
  completions restrict.
* `FloerLinks.TangleMaps.sameOuter_add_iff`: choices outside the smaller disc.
* `FloerLinks.TangleMaps.isArcEnd_resolution`: resolutions end in arcs at a rim, whatever
  crossings are inside.
-/

open GlFoam FoamCat Set

namespace FloerLinks.TangleMaps

variable {D D' E E' : DrawnDiagram} {U U' : Set (ℝ × ℝ)} {m m' n b : ℕ}

/-- A crossing from `n` on and the crossing of the same tangle it is. -/
theorem exists_crossing_cast (hs : SameInside D E U m n) {c : Fin E.numCrossings}
    (hc : n ≤ (c : ℕ)) : ∃ c₀ : Fin D.numCrossings, m ≤ (c₀ : ℕ) ∧ (c₀ : ℕ) + n = c + m ∧
      D.tail (D.overEdge c₀) = E.tail (E.overEdge c) ∧
      D.head (D.overEdge c₀) = E.head (E.overEdge c) ∧
      D.tail (D.underEdge c₀) = E.tail (E.underEdge c) ∧
      D.head (D.underEdge c₀) = E.head (E.underEdge c) := by
  have h := hs.2.1
  have := c.isLt
  exact ⟨⟨(c : ℕ) + m - n, by omega⟩, by simp only; omega, by simp only; omega,
    hs.2.2 _ c (by simp only; omega) (by simp only; omega)⟩

/-- **A completion fits a smaller disc that the tangle fits.** -/
theorem fitsDisc_shrink (hsub : U' ⊆ U) (hm : m + b = m') (hD : FitsDisc D U' m')
    (hE : FitsDisc E U n) (hs : SameInside D E U m n) : FitsDisc E U' (n + b) := by
  have hint : interior U' ⊆ interior U := interior_mono hsub
  refine ⟨?_, fun e => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · have := hs.2.1
    have := hD.1
    have := hE.1
    omega
  · rcases hE.2.1 e with he | he
    · obtain ⟨e₀, -, ht, hh⟩ := exists_inDisc_of_sameInside (sameInside_symm hs) he
      rcases hD.2.1 e₀ with h | h
      · exact .inl ⟨ht ▸ h.1, hh ▸ h.2⟩
      · exact .inr (by rwa [ht, hh])
    · exact .inr (eq_empty_of_subset_empty fun x hx => he.le ⟨hx.1, hint hx.2⟩)
  · by_cases hn : (c : ℕ) < n
    · exact eq_empty_of_subset_empty fun x hx => (hE.2.2.1 c hn).le ⟨hx.1, hint hx.2⟩
    · obtain ⟨c₀, -, e, q₁, q₂, q₃, q₄⟩ := exists_crossing_cast hs (not_lt.1 hn)
      have := hD.2.2.1 c₀ (by omega)
      rwa [show corners E c = corners D c₀ by simp only [corners, q₁, q₂, q₃, q₄]]
  · obtain ⟨c₀, -, e, q₁, q₂, q₃, q₄⟩ :=
      exists_crossing_cast hs (show n ≤ (c : ℕ) by omega)
    obtain ⟨ho, hu⟩ := hD.2.2.2 c₀ (by omega)
    exact ⟨⟨q₁ ▸ ho.1, q₂ ▸ ho.2⟩, q₃ ▸ hu.1, q₄ ▸ hu.2⟩

/-- **A completion is the smaller tangle inside the smaller disc.** -/
theorem sameInside_shrink (hsub : U' ⊆ U) (hm : m + b = m') (hs : SameInside D E U m n) :
    SameInside D E U' m' (n + b) := by
  refine ⟨?_, by have := hs.2.1; omega, fun c c' hc e => hs.2.2 c c' (by omega) (by omega)⟩
  have key : ∀ {G : DrawnDiagram}, {x | ∃ e, InDisc G U' e ∧ x = (G.tail e, G.head e)} =
      {x | ∃ e, InDisc G U e ∧ x = (G.tail e, G.head e)} ∩ U' ×ˢ U' := by
    intro G
    ext x
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨⟨e, ⟨hsub he.1, hsub he.2⟩, rfl⟩, he⟩
    · rintro ⟨⟨e, -, rfl⟩, he⟩
      exact ⟨e, he, rfl⟩
  rw [key, key, hs.1]

/-- Of the segments not in the smaller disc those of the larger are the same in two completions. -/
theorem outside_shrink_subset (hsub : U' ⊆ U) (hs : SameInside D E U m n)
    (hs' : SameInside D' E' U m n)
    (hout : {x | ∃ e, ¬InDisc D U' e ∧ x = (D.tail e, D.head e)} ⊆
      {x | ∃ e, ¬InDisc D' U' e ∧ x = (D'.tail e, D'.head e)})
    (houtE : {x | ∃ e, ¬InDisc E U e ∧ x = (E.tail e, E.head e)} ⊆
      {x | ∃ e, ¬InDisc E' U e ∧ x = (E'.tail e, E'.head e)}) :
    {x | ∃ e, ¬InDisc E U' e ∧ x = (E.tail e, E.head e)} ⊆
      {x | ∃ e, ¬InDisc E' U' e ∧ x = (E'.tail e, E'.head e)} := by
  rintro _ ⟨e, he, rfl⟩
  by_cases hin : InDisc E U e
  · obtain ⟨e₀, hi₀, ht, hh⟩ := exists_inDisc_of_sameInside (sameInside_symm hs) hin
    obtain ⟨e₁, h₁, hx⟩ := hout ⟨e₀, fun q => he ⟨ht ▸ q.1, hh ▸ q.2⟩, rfl⟩
    obtain ⟨t₁, u₁⟩ := Prod.mk.inj hx
    obtain ⟨e₂, -, t₂, u₂⟩ := exists_inDisc_of_sameInside hs'
      (show InDisc D' U e₁ from ⟨t₁ ▸ hi₀.1, u₁ ▸ hi₀.2⟩)
    exact ⟨e₂, fun q => h₁ ⟨t₂ ▸ q.1, u₂ ▸ q.2⟩,
      Prod.ext (ht.trans (t₁.trans t₂)) (hh.trans (u₁.trans u₂))⟩
  · obtain ⟨e', he', hx⟩ := houtE ⟨e, hin, rfl⟩
    exact ⟨e', fun q => he' ⟨hsub q.1, hsub q.2⟩, hx⟩

/-- **Completions in the larger disc agree outside the smaller.** -/
theorem agreeOutside_shrink (hsub : U' ⊆ U) (hm : m + b = m') (hD : AgreeOutside D D' U' m')
    (hE : AgreeOutside E E' U n) (hs : SameInside D E U m n) (hs' : SameInside D' E' U m n) :
    AgreeOutside E E' U' (n + b) := by
  obtain ⟨hU, hc, hne, -, -, hDf, hD'f, hout, hcr⟩ := hD
  obtain ⟨-, -, -, hEu, hE'u, hEf, hE'f, houtE, hcrE⟩ := hE
  refine ⟨hU, hc, hne, hEu, hE'u, fitsDisc_shrink hsub hm hDf hEf hs,
    fitsDisc_shrink hsub hm hD'f hE'f hs',
    (outside_shrink_subset hsub hs hs' hout.le houtE.le).antisymm
      (outside_shrink_subset hsub hs' hs hout.ge houtE.ge), fun c c' e hcb => ?_⟩
  by_cases hn : (c : ℕ) < n
  · exact hcrE c c' e hn
  · obtain ⟨c₀, -, e₀, p₁, p₂, p₃, p₄⟩ := exists_crossing_cast hs (not_lt.1 hn)
    obtain ⟨c₀', -, e₀', q₁, q₂, q₃, q₄⟩ :=
      exists_crossing_cast hs' (show n ≤ (c' : ℕ) by omega)
    obtain ⟨r₁, r₂, r₃, r₄⟩ := hcr c₀ c₀' (by omega) (by omega)
    exact ⟨p₁.symm.trans (r₁.trans q₁), p₂.symm.trans (r₂.trans q₂),
      p₃.symm.trans (r₃.trans q₃), p₄.symm.trans (r₄.trans q₄)⟩

/-- The choices inside the smaller disc are the later ones of those inside the larger. -/
theorem innerState_add (r : E.State) :
    innerState E (n + b) r = fun i => innerState E n r (b + i) := by
  funext i
  unfold innerState
  by_cases h : n + (b + i) < E.numCrossings
  · rw [dif_pos (by omega), dif_pos h]
    exact congrArg (fun c => (r c : ℕ)) (Fin.ext (add_assoc n b i))
  · rw [dif_neg (by omega), dif_neg h]

/-- **Choices outside the smaller disc**: those outside the larger and the first `b` inside. -/
theorem sameOuter_add_iff (hE : n + b ≤ E.numCrossings) (hE' : n + b ≤ E'.numCrossings)
    (r : E.State) (r' : E'.State) : SameOuter E E' (n + b) r r' ↔
      SameOuter E E' n r r' ∧ ∀ i < b, innerState E n r i = innerState E' n r' i := by
  refine ⟨fun h => ⟨fun c c' e hc => h c c' e (by omega), fun i hi => ?_⟩,
    fun h c c' e hc => ?_⟩
  · simp only [innerState]
    rw [dif_pos (by omega), dif_pos (by omega)]
    exact h ⟨n + i, _⟩ ⟨n + i, _⟩ rfl (by simp only; omega)
  · by_cases hn : (c : ℕ) < n
    · exact h.1 c c' e hn
    · have hi := h.2 ((c : ℕ) - n) (by omega)
      simp only [innerState] at hi
      rw [dif_pos (by omega), dif_pos (by omega)] at hi
      have key : ∀ {F : DrawnDiagram} (q : F.State) {a a' : Fin F.numCrossings}, (a : ℕ) = a' →
          (q a : ℕ) = q a' := by
        intro F q a a' h
        obtain rfl := Fin.ext h
        rfl
      exact ((key r (show (c : ℕ) = n + ((c : ℕ) - n) by omega)).trans hi).trans
        (key r' (show n + ((c : ℕ) - n) = (c' : ℕ) by omega))

/-- The choices inside a completion are choices inside the tangle. -/
theorem exists_state_eq (hDu : D.IsUncoloured) (hEu : E.IsUncoloured)
    (hs : SameInside D E U m n) (r : E.State) :
    ∃ r₀ : D.State, innerState D m r₀ = innerState E n r := by
  refine ⟨fun c => ⟨innerState E n r ((c : ℕ) - m), ?_⟩, funext fun i => ?_⟩
  · simp only [DrawnDiagram.leftColour, DrawnDiagram.rightColour, hDu _, min_self, innerState]
    split_ifs
    · exact state_lt_two hEu r _
    · norm_num
  · by_cases h : m + i < D.numCrossings
    · show dite _ _ _ = _
      rw [dif_pos h]
      show innerState E n r (m + i - m) = _
      rw [Nat.add_sub_cancel_left]
    · have := hs.2.1
      simp only [innerState]
      rw [dif_neg h, dif_neg (by omega)]

/-- **A resolution ends in arcs at the rim of a disc that the diagram fits**, whatever crossings
lie inside. -/
theorem isArcEnd_resolution (hU : StrictConvex ℝ U) (hne : (interior U).Nonempty)
    (hE : FitsDisc E U n) (r : E.State) : OneLine.IsArcEnd U (E.resolution r) := by
  refine ⟨fun e => (isClearOutside_resolution hU.convex hne hE
    (hasClearSegments_of_strictConvex hU hE) r e).imp id And.left, fun p hp hpi =>
      Locality.not_isVertex_resolution_of_node_ne r fun c k hk e => ?_⟩
  have hin := node_mem_interior (D := E) c hk
  rw [e] at hin
  by_cases hc : (c : ℕ) < n
  · exact notMem_of_mem_interior hU.convex hne (hE.2.2.1 c hc) hin hp
  · obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hE.2.2.2 c (not_lt.1 hc)
    refine hpi (interior_mono (convexHull_min ?_ hU.convex) hin)
    rintro y (rfl | rfl | rfl | rfl) <;> assumption

end FloerLinks.TangleMaps
