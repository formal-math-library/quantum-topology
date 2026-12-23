import Canon.Lemmas.KhovanovRozansky.InsideEquivalence
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedMatching
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Closure
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Numbers.Crossings
import Canon.Lemmas.FurtherTheorems.TangleCobordism.SaddleMap

/-!
# The maps of a step of a movie of tangles and of the closed movie

Two marked tangle diagrams are closed by the mirror image of one marked tangle diagram.  A map of
their chains is assigned to a change of the picture inside if and only if the map that it gives,
tensored with the identity outside, is assigned to the change of the closed diagrams.

## Main results

* `FurtherTheorems.TangleCobordism.exists_isAssignedMap`: a change inside has an assigned map if the
  change of the closed diagrams has one.
* `FurtherTheorems.TangleCobordism.ClosureDatum.Extends.isLocallyAssignedMap`: an assigned map gives
  an assigned map of the closed diagrams.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky LinkMarking FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {X Y : Σ P : Diagram.PD, P.Orientation}

/-- If every closed component without crossings has a mark, every tensor factor has end marks. -/
theorem ends_ne_nil {D : MarkedCode ε} (hD : ∀ l, 0 < D.marking.loopMarks l) :
    ∀ r : D.Position, D.ends r ≠ []
  | .inl _ => List.cons_ne_nil _ _
  | .inr (.inl _) => List.cons_ne_nil _ _
  | .inr (.inr j) => (isEmpty_marklessLoops hD).elim j

/-- With no crossings inside the disc all crossings are matched. -/
theorem positions_ne_none_of_hasInside {L : DiscMatching X Y} {i j : ℕ} (h : L.HasInside 0 i j)
    (c : X.1.Crossing) : L.positions (.inl c) ≠ none := fun hc =>
  (Finite.card_eq_zero_iff.1 h.1).elim ⟨c, hc⟩

/-- A birth, a death and a saddle have no crossings inside their disc. -/
theorem exists_hasInside_of_hasShape {L : DiscMatching X Y} {k : Knot.MoveKind}
    (hk : k = .birth ∨ k = .death ∨ k = .saddle) (h : L.HasShape k) :
    (∃ i j, L.HasInside 0 i j) ∧ ∃ i j, L.symm.HasInside 0 i j := by
  obtain rfl | rfl | rfl := hk <;> exact ⟨⟨_, _, h.1⟩, _, _, h.2⟩

/-- The map of a birth, a death or a saddle is a morphism inside the disc. -/
theorem isInsideMap_of_isMorseMap {L : DiscMatching X Y} {k : Knot.MoveKind}
    {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} (h : L.IsMorseMap n k f) :
    L.IsInsideMap n 1 0 ((1 - (n : ℤ)) * stepEulerCharacteristic k) f := by
  obtain ⟨h₁, h₂, ⟨K, h₃, -, h₄, -⟩, h₅⟩ := h
  have hk : (k = .birth ∨ k = .death ∨ k = .saddle) ∧ L.IsOutsideLinear n 1 0 f := by
    cases k
    · exact h₅.elim
    · exact h₅.elim
    · exact ⟨by simp, h₅.1⟩
    · exact ⟨by simp, h₅.1⟩
    · exact ⟨by simp, h₅.choose_spec.2.1⟩
  obtain ⟨⟨_, _, h₆⟩, _, _, h₇⟩ := exists_hasInside_of_hasShape hk.1 h₂
  refine ⟨hk.2, 0, ⟨fun _ _ _ v => by simp, fun _ _ _ _ _ _ v => by simp⟩, h₃,
    fun _ _ _ _ _ γ u hu => by simp at hu, h₄, fun v => ?_⟩
  rw [map_edgeDifferential L h₁.2.2.1 (positions_ne_none_of_hasInside h₆)
    (positions_ne_none_of_hasInside h₇) hk.2]
  simp

variable {D₀ D D' : MarkedCode ε} {m : LinkMarking X} {m' : LinkMarking Y}

variable {c : ClosureDatum D₀ D m} {c' : ClosureDatum D₀ D' m'} {R : D.Mark → D'.Mark → Prop}

/-- The parity of a Reidemeister move inside is that of the closed move. -/
theorem stepParity_eq (c : ClosureDatum D₀ D m) (c' : ClosureDatum D₀ D' m') {k : Knot.MoveKind}
    (hk : k = .isotopy ∨ k = .reidemeister) :
    stepParity X Y k = (D.code.numCrossings : ZMod 2) + D'.code.numCrossings := by
  have e : stepParity X Y k = (X.1.numCrossings : ZMod 2) + Y.1.numCrossings := by
    obtain rfl | rfl := hk <;> rfl
  have h : ∀ x y z : ZMod 2, x + y + (x + z) = y + z := by decide
  rw [e, c.numCrossings_eq, c'.numCrossings_eq, h]

/-- The parity on chains of a birth, a death and a saddle. -/
theorem one_eq_parity (hR : IsMarkMatching R)
    (hL : (ofMarks (c.matchMarks c' hR)).MatchesOutside) {k : Knot.MoveKind}
    (hk : k = .birth ∨ k = .death ∨ k = .saddle)
    (h : (ofMarks (c.matchMarks c' hR)).HasShape k) :
    (1 : ZMod 2) = 1 + D.code.numCrossings + D'.code.numCrossings := by
  obtain ⟨⟨_, _, h₁⟩, _, _, h₂⟩ := exists_hasInside_of_hasShape hk h
  rw [add_assoc, numCrossings_add_eq_zero c c'
    (numCrossings_eq_of_hasInside h₁ h₂ fun r r' hr => (hL.2.2.1 r r' hr).1), add_zero]

/-- The matching of the closed diagrams is the identity outside. -/
theorem matchesInside_matchMarks (hR : IsMarkMatching R)
    (h₀ : ∀ l, 0 < D₀.marking.loopMarks l) :
    MatchesInside c c' R (AreOutside R) (matchEnds (c.matchMarks c' hR)) (c.matchMarks c' hR) :=
  matchesInside_matchEnds (fun x => ClosureDatum.mem_matchMarks.2 (.inl ⟨x, rfl, rfl⟩))
    (fun _ _ => ClosureDatum.mem_matchMarks.trans (ClosureDatum.related_mark₁_iff hR))
    (ends_ne_nil h₀)

/-- **Existence of assigned maps**: a change inside has an assigned map if the change of the closed
diagrams has one. -/
theorem exists_isAssignedMap (hR : IsMarkMatching R) (h₀ : ∀ l, 0 < D₀.marking.loopMarks l)
    (h : ∀ l, 0 < D.marking.loopMarks l) (h' : ∀ l, 0 < D'.marking.loopMarks l)
    {k : Knot.MoveKind} {F : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hF : (ofMarks (c.matchMarks c' hR)).IsLocallyAssignedMap n k F) :
    ∃ f, TangleMovie.IsAssignedMap R n (some k) f := by
  have hL := matchesInside_matchMarks (c := c) (c' := c') hR h₀
  obtain ⟨γ₀, hγ₀⟩ := (existsUnique_mirrorBase (n := n) (ends_ne_nil h₀)).exists
  refine ⟨c.inside c' γ₀ F, ?_⟩
  have h₁ := ends_ne_nil h₀
  have h₂ := ends_ne_nil h
  have h₃ := ends_ne_nil h'
  have d : (1 - (n : ℤ)) * 1 = 1 - n := mul_one _
  have d' : (1 - (n : ℤ)) * -1 = n - 1 := by ring
  cases k
  · exact hL.isInsideIso_inside hF (stepParity_eq c c' (.inl rfl)) γ₀
  · exact hL.isInsideIso_inside hF (stepParity_eq c c' (.inr rfl)) γ₀
  · have e := hL.isInsideMap_inside (isInsideMap_of_isMorseMap hF)
      (one_eq_parity hR hF.1 (.inl rfl) hF.2.1) γ₀
    exact ⟨d ▸ e, hL.isUnitMap_inside h₁ h₂ h₃ hγ₀ hF.2.2.2⟩
  · have e := hL.isInsideMap_inside (isInsideMap_of_isMorseMap hF)
      (one_eq_parity hR hF.1 (.inr (.inl rfl)) hF.2.1) γ₀
    exact ⟨d ▸ e, hL.isTraceMap_inside h₁ h₂ h₃ hγ₀ hF.2.2.2⟩
  · have e := hL.isInsideMap_inside (isInsideMap_of_isMorseMap hF)
      (one_eq_parity hR hF.1 (.inr (.inr rfl)) hF.2.1) γ₀
    obtain ⟨r, hr, h₄⟩ := hF.2.2.2
    exact ⟨d' ▸ e, r, hr, hL.isSaddleMap_inside h₁ h₂ h₃ hγ₀ h₄⟩

/-- **The closed map of an assigned map** is assigned to the change of the closed diagrams. -/
theorem ClosureDatum.Extends.isLocallyAssignedMap (hR : IsMarkMatching R)
    (h₀ : ∀ l, 0 < D₀.marking.loopMarks l) (h : ∀ l, 0 < D.marking.loopMarks l)
    (h' : ∀ l, 0 < D'.marking.loopMarks l) {k : Knot.MoveKind} {f : D.Chain n →ₗ[ℚ] D'.Chain n}
    {F : m.Chain n →ₗ[ℚ] m'.Chain n} (hF : c.Extends c' f F)
    (hf : TangleMovie.IsAssignedMap R n (some k) f)
    (hL : (ofMarks (c.matchMarks c' hR)).MatchesOutside)
    (hk : (ofMarks (c.matchMarks c' hR)).HasShape k) :
    (ofMarks (c.matchMarks c' hR)).IsLocallyAssignedMap n k F := by
  have hM := matchesInside_matchMarks (c := c) (c' := c') hR h₀
  have h₁ := ends_ne_nil h₀
  have h₂ := ends_ne_nil h
  have h₃ := ends_ne_nil h'
  have d : (1 - (n : ℤ)) * 1 = 1 - n := mul_one _
  have d' : (1 - (n : ℤ)) * -1 = n - 1 := by ring
  cases k
  · exact hM.isLocalEquivalence_of_extends hF hf (stepParity_eq c c' (.inl rfl))
  · exact hM.isLocalEquivalence_of_extends hF hf (stepParity_eq c c' (.inr rfl))
  · obtain ⟨hl, K, -, e⟩ := hM.isInsideMap_of_extends hF hf.1 (one_eq_parity hR hL (.inl rfl) hk)
    exact ⟨hL, hk, ⟨K, d.symm ▸ e⟩, hM.isUnitMap_of_extends h₁ h₂ h₃ hF hl hf.2⟩
  · obtain ⟨hl, K, -, e⟩ := hM.isInsideMap_of_extends hF hf.1
      (one_eq_parity hR hL (.inr (.inl rfl)) hk)
    exact ⟨hL, hk, ⟨K, d.symm ▸ e⟩, hM.isTraceMap_of_extends h₁ h₂ h₃ hF hl hf.2⟩
  · obtain ⟨hl, K, -, e⟩ := hM.isInsideMap_of_extends hF hf.1
      (one_eq_parity hR hL (.inr (.inr rfl)) hk)
    obtain ⟨r, hr, h₄⟩ := hf.2
    exact ⟨hL, hk, ⟨K, d'.symm ▸ e⟩, r, hr, hM.isSaddleMap_of_extends h₁ h₂ h₃ hF hl h₄⟩

end FurtherTheorems.TangleCobordism
