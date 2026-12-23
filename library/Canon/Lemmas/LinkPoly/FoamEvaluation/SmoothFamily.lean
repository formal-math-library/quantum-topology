/-
Diagrams with smoothed crossings, as parts of local families.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CancellationDiagram
import Canon.Lemmas.LinkPoly.FoamEvaluation.CutFrame
import Canon.Lemmas.LinkPoly.FoamEvaluation.SmoothCutMatch
import Mathlib.Order.Fin.Basic

/-!
# A diagram as the smoothed part of a larger one

When `D` is `E` with the crossings of `S` smoothed and `S` lies among the local crossings of a
split of `E`, the state spaces of `D` are, by isomorphisms that keep the degrees and commute with
the foams of the steps, those of the choices of `E` that smooth `S`, and the parts of the
differential of the two families over the outer choices are the same, signs included.

* `GlFoam.DrawnDiagram.SmoothMatch.IsSplit`: splits of the two diagrams that go together.
* `GlFoam.DrawnDiagram.SmoothMatch.exists_familyIso`: the isomorphisms.
* `GlFoam.DrawnDiagram.SmoothMatch.IsSplit.stateShift_eq`: the powers of `q` differ by a constant.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace DrawnDiagram

/-- The part of the power of `q` that smoothed crossings contribute to every choice. -/
noncomputable def smoothedShift (E : DrawnDiagram) (S : Set (Fin E.numCrossings)) (N : ℕ) : ℤ :=
  open Classical in ∑ c, if c ∈ S then E.crossingSign c * E.baseShift N c else 0

/-- Two smoothed crossings of opposite signs contribute nothing. -/
theorem smoothedShift_pair {E : DrawnDiagram} (hE : ∀ x, E.colour x = 1)
    {c c' : Fin E.numCrossings} (hc : E.IsPositive c) (hc' : ¬ E.IsPositive c') (N : ℕ) :
    E.smoothedShift {c, c'} N = 0 := by
  classical
  have hne : c ≠ c' := fun h => hc' (h ▸ hc)
  rw [smoothedShift, Finset.sum_eq_add c c' hne ?_ (by simp) (by simp)]
  · simp [crossingSign, baseShift, leftColour, rightColour, hE, hc, hc']
  · rintro d - ⟨hd, hd'⟩
    exact if_neg (by simp [hd, hd'])

/-- The part of the differential of a family along any step. -/
theorem splitTransition_of_step {D : DrawnDiagram} (hD : ∀ x, D.colour x = 1) {p q : ℕ}
    (e : Fin p ⊕ Fin q ≃ Fin D.numCrossings) {N : ℕ} {k : Type} [CommRing k]
    {c : Fin D.numCrossings} {x y : (Fin p → Fin 2) × (Fin q → Fin 2)}
    (h : D.IsStepAt c (splitState hD e x) (splitState hD e y)) {z : ℤ}
    (hz : splitSign hD e x * splitSign hD e y * D.stepSign c (splitState hD e x) = z) :
    splitTransition hD e N k x y = z • StateSpace.foamMap N k (D.stepFoam h) := by
  rw [← hz, splitTransition, transition_of_step N k h, smul_smul]

/-- Between choices that are no step apart a family has no part of the differential. -/
theorem splitTransition_of_forall_not_step {D : DrawnDiagram} (hD : ∀ x, D.colour x = 1)
    {p q : ℕ} (e : Fin p ⊕ Fin q ≃ Fin D.numCrossings) {N : ℕ} {k : Type} [CommRing k]
    {x y : (Fin p → Fin 2) × (Fin q → Fin 2)}
    (h : ∀ c, ¬ D.IsStepAt c (splitState hD e x) (splitState hD e y)) :
    splitTransition hD e N k x y = 0 := by
  rw [splitTransition, transition_eq_zero N k h, smul_zero]

namespace SmoothMatch

variable {D E : DrawnDiagram} {S : Set (Fin E.numCrossings)} (m : SmoothMatch D E S) {p q q₀ : ℕ}

/-- Splits of the crossings of the two diagrams with the same outer crossings, the local ones of
`D` being in their order those local ones of `E` that are not smoothed. -/
structure IsSplit (eD : Fin p ⊕ Fin q₀ ≃ Fin D.numCrossings)
    (e : Fin p ⊕ Fin q ≃ Fin E.numCrossings) (j : Fin q₀ → Fin q) : Prop where
  /-- The outer crossings correspond. -/
  outer : ∀ c, (m.crossing (eD (.inl c))).1 = e (.inl c)
  /-- The local crossings correspond. -/
  inner : ∀ b, (m.crossing (eD (.inr b))).1 = e (.inr (j b))
  /-- Their order is kept. -/
  strictMono : StrictMono j

namespace IsSplit

variable {m} {eD : Fin p ⊕ Fin q₀ ≃ Fin D.numCrossings} {e : Fin p ⊕ Fin q ≃ Fin E.numCrossings}
  {j : Fin q₀ → Fin q} (h : m.IsSplit eD e j) (hD : ∀ x, D.colour x = 1)
  (hE : ∀ x, E.colour x = 1)

include h

/-- The local crossings of `E` that are not smoothed are those of `D`. -/
theorem mem_range_iff (a : Fin q) : a ∈ Set.range j ↔ e (.inr a) ∉ S := by
  constructor
  · rintro ⟨b, rfl⟩
    exact h.inner b ▸ (m.crossing _).2
  · intro ha
    obtain ⟨z, hz⟩ := (eD.trans m.crossing).surjective ⟨_, ha⟩
    rw [Equiv.trans_apply, Subtype.ext_iff] at hz
    rcases z with c | b
    · rw [h.outer, e.injective.eq_iff] at hz
      exact absurd hz (by simp)
    · rw [h.inner, e.injective.eq_iff] at hz
      exact ⟨b, Sum.inr_injective hz⟩

/-- No outer crossing is smoothed. -/
theorem outer_notMem (c : Fin p) : e (.inl c) ∉ S :=
  h.outer c ▸ (m.crossing _).2

/-- A choice of `D` and the choice of `E` that smooths `S` agree at corresponding crossings. -/
theorem val_splitState_extend (o : Fin p → Fin 2) (l : Fin q₀ → Fin 2) :
    (∀ c, (splitState hE e (o, Function.extend j l 0) (m.crossing c).1 : ℕ) =
        splitState hD eD (o, l) c) ∧
      ∀ c ∈ S, (splitState hE e (o, Function.extend j l 0) c : ℕ) = 0 := by
  refine ⟨fun c => ?_, fun c hc => ?_⟩
  · obtain ⟨z, rfl⟩ := eD.surjective c
    rcases z with c | b
    · rw [h.outer, val_splitState, val_splitState]
      rfl
    · rw [h.inner, val_splitState, val_splitState, Sum.elim_inr, Sum.elim_inr]
      dsimp only
      rw [h.strictMono.injective.extend_apply]
  · obtain ⟨c | a, rfl⟩ := e.surjective c
    · exact absurd hc (h.outer_notMem c)
    · rw [val_splitState, Sum.elim_inr]
      dsimp only
      rw [Function.extend_apply' l _ a fun ha => (h.mem_range_iff a).1 ha hc]
      rfl

/-- Corresponding local choices have one homological degree. -/
theorem deg_extend (N : ℕ) (k : Type) [CommRing k] (l : Fin q₀ → Fin 2) :
    (localFamily hE e N k).deg (Function.extend j l 0) = (localFamily hD eD N k).deg l := by
  classical
  simp only [localFamily, StateFamily.ofMatrix]
  refine congrArg Neg.neg (Fintype.sum_of_injective j h.strictMono.injective _ _ ?_ ?_).symm
  · intro a ha
    rw [Function.extend_apply' l _ a (by simpa using ha)]
    simp
  · intro b
    rw [h.strictMono.injective.extend_apply]
    simp [crossingSign, ← h.inner, m.positive_iff]

/-- The powers of `q` differ by that of the smoothed crossings. -/
theorem stateShift_eq (N : ℕ) (o : Fin p → Fin 2) (l : Fin q₀ → Fin 2) :
    E.stateShift N (splitState hE e (o, Function.extend j l 0)) =
      D.stateShift N (splitState hD eD (o, l)) + E.smoothedShift S N := by
  classical
  obtain ⟨hv, hz⟩ := h.val_splitState_extend hD hE o l
  have hterm : ∀ c, E.crossingSign c *
      (E.baseShift N c + (splitState hE e (o, Function.extend j l 0) c : ℕ)) =
      (if c ∈ S then 0 else E.crossingSign c *
        (E.baseShift N c + (splitState hE e (o, Function.extend j l 0) c : ℕ))) +
      if c ∈ S then E.crossingSign c * E.baseShift N c else 0 := fun c => by
    by_cases hc : c ∈ S <;> simp [hc, hz]
  rw [stateShift, Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_add_distrib, stateShift,
    smoothedShift, add_left_inj]
  refine (Fintype.sum_of_injective (fun c => (m.crossing c).1)
    (Subtype.val_injective.comp m.crossing.injective) _ _ ?_ ?_).symm
  · intro c hc
    exact if_pos (by_contra fun hs => hc ⟨m.crossing.symm ⟨c, hs⟩, by simp⟩)
  · intro c
    rw [if_neg (m.crossing c).2, hv]
    simp [crossingSign, baseShift, leftColour, rightColour, hD, hE, m.positive_iff]

omit hD hE in
/-- The sign of the local crossings before a kept one counts those of `D`. -/
theorem outerSign_extend (b : Fin q₀) (l : Fin q₀ → Fin 2) :
    outerSign (j b) (Function.extend j l 0) = outerSign b l := by
  classical
  have hs : (∑ a, if a < j b then ((Function.extend j l 0 a : Fin 2) : ℤ) else 0) =
      ∑ b', if b' < b then ((l b' : Fin 2) : ℤ) else 0 := by
    refine (Fintype.sum_of_injective j h.strictMono.injective _ _ (fun a ha => ?_)
      fun b' => ?_).symm
    · rw [Function.extend_apply' l _ a (by simpa using ha)]
      simp
    · simp [h.strictMono.injective.extend_apply, h.strictMono.lt_iff_lt]
  rw [outerSign, outerSign, hs]

end IsSplit

/-- **The family of a smoothed diagram.**  The state spaces of `D` are those of the choices of `E`
that smooth `S`: the isomorphisms keep the degrees, commute with the foams of the steps at
corresponding crossings, and carry the parts of the differential of the one family to those of
the other. -/
theorem exists_familyIso {eD : Fin p ⊕ Fin q₀ ≃ Fin D.numCrossings}
    {e : Fin p ⊕ Fin q ≃ Fin E.numCrossings} {j : Fin q₀ → Fin q} (h : m.IsSplit eD e j)
    (hD : ∀ x, D.colour x = 1) (hE : ∀ x, E.colour x = 1) (N : ℕ) :
    ∃ φ : ∀ o l, StateSpace N ℤ (D.resolution (splitState hD eD (o, l))) ≃ₗ[SymPoly N ℤ]
        StateSpace N ℤ (E.resolution (splitState hE e (o, Function.extend j l 0))),
      (∀ o l i x, φ o l x ∈ StateSpace.part N ℤ
          (E.resolution (splitState hE e (o, Function.extend j l 0))) i ↔
        x ∈ StateSpace.part N ℤ (D.resolution (splitState hD eD (o, l))) i) ∧
      (∀ o o' l l' c (hs : D.IsStepAt c (splitState hD eD (o, l)) (splitState hD eD (o', l')))
        (hs' : E.IsStepAt (m.crossing c).1 (splitState hE e (o, Function.extend j l 0))
          (splitState hE e (o', Function.extend j l' 0))) x,
        StateSpace.foamMap N ℤ (E.stepFoam hs') (φ o l x) =
          φ o' l' (StateSpace.foamMap N ℤ (D.stepFoam hs) x)) ∧
      ∀ o o' l l' x,
        splitTransition hE e N ℤ (o, Function.extend j l 0) (o', Function.extend j l' 0)
            (φ o l x) =
          φ o' l' (splitTransition hD eD N ℤ (o, l) (o', l') x) := by
  obtain ⟨M, hM⟩ := m.exists_cutMatch
  obtain ⟨π, hπ⟩ := M.exists_carries
  have hag : ∀ o l, M.Agrees (splitState hD eD (o, l))
      (splitState hE e (o, Function.extend j l 0)) := fun o l =>
    ⟨fun c => by rw [hM]; exact (h.val_splitState_extend hD hE o l).1 c,
      (h.val_splitState_extend hD hE o l).2⟩
  obtain ⟨φ, hφ⟩ :
      ∃ φ : ∀ o l, StateSpace N ℤ (D.resolution (splitState hD eD (o, l))) ≃ₗ[SymPoly N ℤ]
      StateSpace N ℤ (E.resolution (splitState hE e (o, Function.extend j l 0))),
      ∀ o l, φ o l = M.stateSpaceIso (N := N) hD hE hπ (hag o l) :=
    ⟨fun o l => M.stateSpaceIso (N := N) hD hE hπ (hag o l), fun _ _ => rfl⟩
  have hMc : ∀ c, (M.crossing c).1 = (m.crossing c).1 := fun c => by rw [hM]
  have hcomm : ∀ o o' l l' c
      (hs : D.IsStepAt c (splitState hD eD (o, l)) (splitState hD eD (o', l')))
      (hs' : E.IsStepAt (m.crossing c).1 (splitState hE e (o, Function.extend j l 0))
        (splitState hE e (o', Function.extend j l' 0))) x,
      StateSpace.foamMap N ℤ (E.stepFoam hs') (φ o l x) =
        φ o' l' (StateSpace.foamMap N ℤ (D.stepFoam hs) x) := by
    intro o o' l l' c hs hs' x
    have key : ∀ d, (M.crossing c).1 = d →
        ∀ hd : E.IsStepAt d (splitState hE e (o, Function.extend j l 0))
          (splitState hE e (o', Function.extend j l' 0)),
        StateSpace.foamMap N ℤ (E.stepFoam hd) (φ o l x) =
          φ o' l' (StateSpace.foamMap N ℤ (D.stepFoam hs) x) := by
      rintro d rfl hd
      rw [hφ, hφ]
      exact LinearMap.congr_fun (M.foamMap_stepFoam_stateSpaceIso (N := N) hD hE hπ (hag o l)
        (hag o' l') (fun c => by rw [hMc]; exact m.positive_iff c) hs hd) x
    exact key _ (hMc c) hs'
  refine ⟨φ, fun o l i x => ?_, hcomm, fun o o' l l' x => ?_⟩
  · rw [hφ, ← M.map_part_stateSpaceIso hD hE hπ (hag o l)]
    exact ⟨fun ⟨y, hy, he⟩ => (M.stateSpaceIso (N := N) hD hE hπ (hag o l)).injective he ▸ hy,
      fun hx => ⟨x, hx, rfl⟩⟩
  · by_cases hex : ∃ c, D.IsStepAt c (splitState hD eD (o, l)) (splitState hD eD (o', l'))
    · obtain ⟨c, hc⟩ := hex
      have hc' : E.IsStepAt (m.crossing c).1 (splitState hE e (o, Function.extend j l 0))
          (splitState hE e (o', Function.extend j l' 0)) := by
        rw [← hMc]
        exact (M.isStepAt_iff (hag o l) (hag o' l')
          (fun c => by rw [hMc]; exact m.positive_iff c) c).2 hc
      have hsign : splitSign hE e (o, Function.extend j l 0) *
          splitSign hE e (o', Function.extend j l' 0) *
            E.stepSign (m.crossing c).1 (splitState hE e (o, Function.extend j l 0)) =
          splitSign hD eD (o, l) * splitSign hD eD (o', l') *
            D.stepSign c (splitState hD eD (o, l)) := by
        obtain ⟨z, rfl⟩ := eD.surjective c
        rcases z with c | b
        · rw [h.outer] at hc' ⊢
          rw [stepSign_outer hD eD hc, stepSign_outer hE e hc']
        · rw [h.inner] at hc' ⊢
          have h₂ := stepSign_inner hE e hc'
          rw [h.outerSign_extend, ← stepSign_inner hD eD hc] at h₂
          have := congrArg (outerParity o * ·) h₂
          simpa only [← mul_assoc (outerParity o) (outerParity o), outerParity_mul_self,
            one_mul] using this
      refine square_zsmul (φ := (φ o l).toLinearMap) (ψ := (φ o' l').toLinearMap)
        (z := splitSign hD eD (o, l) * splitSign hD eD (o', l') *
          D.stepSign c (splitState hD eD (o, l))) ?_ ?_
        (fun y => hcomm o o' l l' c hc hc' y) x
      · exact splitTransition_of_step hD eD hc rfl
      · exact splitTransition_of_step hE e hc' hsign
    · refine square_zero (φ := (φ o l).toLinearMap) (ψ := (φ o' l').toLinearMap) ?_ ?_ x
      · exact splitTransition_of_forall_not_step hD eD (not_exists.1 hex)
      refine splitTransition_of_forall_not_step hE e fun d hd => ?_
      by_cases hdS : d ∈ S
      · have h₀ := (hag o l).eq_zero d hdS
        have h₁ := (hag o' l').eq_zero d hdS
        have h₂ := hd.2
        rw [h₀, h₁] at h₂
        split_ifs at h₂
      · obtain ⟨c, hc⟩ := M.crossing.surjective ⟨d, hdS⟩
        exact hex ⟨c, (M.isStepAt_iff (hag o l) (hag o' l')
          (fun c => by rw [hMc]; exact m.positive_iff c) c).1 (by rwa [hc])⟩

end SmoothMatch

end DrawnDiagram

end GlFoam
