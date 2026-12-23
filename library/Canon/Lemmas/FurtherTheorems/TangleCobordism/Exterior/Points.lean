/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Exterior.Diagram
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Gluing.Points
import Canon.Lemmas.Tangle.BigonCrossings

/-!
# The points of a closed tangle

Let the tangle `T` be closed to a link by the mirror image of the tangle `T₀`.  Every point of `T`
and every point of `T₀` has its place on the link.

## Main definitions

* `FurtherTheorems.TangleCobordism.innerPoint`, `FurtherTheorems.TangleCobordism.outerPoint`: the places
  of the points of `T` and of `T₀`.
* `FurtherTheorems.TangleCobordism.closeLink_innerPoint`,
  `FurtherTheorems.TangleCobordism.closeLink_outerPoint`: the link and its diagram there.
-/

open Set

namespace FurtherTheorems.TangleCobordism

open TangleB (proj toDiagramSpace planeEquiv familyDomain)

variable {k l k₀ l₀ : ℕ}

/-- The parameter, on its piece, of the point of parameter `s` of a component of `T`. -/
noncomputable def innerTime : Fin k ⊕ Fin l → ℝ → ℝ
  | Sum.inl _, s => (s + 1) / 3
  | Sum.inr _, s => s

/-- The parameter, on its piece, of the mirror image of the point of parameter `s` of a component of
`T₀`. -/
noncomputable def outerTime : Fin k₀ ⊕ Fin l₀ → ℝ → ℝ
  | Sum.inl _, s => (2 - s) / 3
  | Sum.inr _, s => -s

/-- The place on the link of the point of parameter `s` of a component of `T`. -/
noncomputable def innerPoint (l₀ : ℕ) (a b : Fin k ≃ Fin k₀) (x : Fin k ⊕ Fin l) (s : ℝ) :
    CirclePoint (numCyc (closePerm l l₀ a b)) :=
  piecePoint (closePerm l l₀ a b) (Sum.inl x) (innerTime x s)

/-- The place on the link of the mirror image of the point of parameter `s` of a component of
`T₀`. -/
noncomputable def outerPoint (l : ℕ) (a b : Fin k ≃ Fin k₀) (x : Fin k₀ ⊕ Fin l₀) (s : ℝ) :
    CirclePoint (numCyc (closePerm l l₀ a b)) :=
  piecePoint (closePerm l l₀ a b) (Sum.inr x) (outerTime x s)

/-- The point of a component of `T` on its piece. -/
theorem exists_innerPoint_eq (l₀ : ℕ) (a b : Fin k ≃ Fin k₀) {x : Fin k ⊕ Fin l} {s : ℝ}
    (hs : s ∈ familyDomain x) : ∃ u ∈ Ico (0 : ℝ) 1,
      innerPoint l₀ a b x s = piecePoint (closePerm l l₀ a b) (Sum.inl x) u ∧
        TangleB.SameParam x (innerPar x u) s := by
  rcases x with i | j
  · have hs : s ∈ Icc (0 : ℝ) 1 := hs
    refine ⟨(s + 1) / 3, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl, ?_⟩
    show 3 * ((s + 1) / 3) - 1 = s
    ring
  · refine ⟨Int.fract s, ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, piecePoint_closed rfl s,
      -⌊s⌋, ?_⟩
    show Int.fract s - s = _
    rw [Int.fract]
    push_cast
    ring

/-- The mirror image of the point of a component of `T₀` on its piece. -/
theorem exists_outerPoint_eq (l : ℕ) (a b : Fin k ≃ Fin k₀) {x : Fin k₀ ⊕ Fin l₀} {s : ℝ}
    (hs : s ∈ familyDomain x) : ∃ u ∈ Ico (0 : ℝ) 1,
      outerPoint l a b x s = piecePoint (closePerm l l₀ a b) (Sum.inr x) u ∧
        TangleB.SameParam x (curvePar x u) s := by
  rcases x with i | j
  · have hs : s ∈ Icc (0 : ℝ) 1 := hs
    refine ⟨(2 - s) / 3, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl, ?_⟩
    refine (backPar_of_mem_Icc ⟨?_, ?_⟩).trans (by ring) <;> linarith [hs.1, hs.2]
  · refine ⟨Int.fract (-s), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, piecePoint_closed rfl (-s),
      ⌊-s⌋, ?_⟩
    show -Int.fract (-s) - s = _
    rw [Int.fract]
    ring

variable {a b : Fin k ≃ Fin k₀} {s t : ℝ}

/-- Different points of `T` are at different places. -/
theorem innerPoint_injective {x y : Fin k ⊕ Fin l} (hs : s ∈ familyDomain x)
    (ht : t ∈ familyDomain y) (h : innerPoint l₀ a b x s = innerPoint l₀ a b y t) :
    x = y ∧ TangleB.SameParam x s t := by
  obtain ⟨u, hu, h1, h2⟩ := exists_innerPoint_eq l₀ a b hs
  obtain ⟨v, hv, h3, h4⟩ := exists_innerPoint_eq l₀ a b ht
  obtain ⟨h5, rfl⟩ := piecePoint_injective hu hv (h1.symm.trans (h.trans h3))
  obtain rfl := Sum.inl.inj h5
  exact ⟨rfl, h2.symm.trans h4⟩

/-- Different points of `T₀` are at different places. -/
theorem outerPoint_injective {x y : Fin k₀ ⊕ Fin l₀} (hs : s ∈ familyDomain x)
    (ht : t ∈ familyDomain y) (h : outerPoint l a b x s = outerPoint l a b y t) :
    x = y ∧ TangleB.SameParam x s t := by
  obtain ⟨u, hu, h1, h2⟩ := exists_outerPoint_eq l a b hs
  obtain ⟨v, hv, h3, h4⟩ := exists_outerPoint_eq l a b ht
  obtain ⟨h5, rfl⟩ := piecePoint_injective hu hv (h1.symm.trans (h.trans h3))
  obtain rfl := Sum.inr.inj h5
  exact ⟨rfl, h2.symm.trans h4⟩

/-- The points of `T` and those of `T₀` are at different places. -/
theorem innerPoint_ne_outerPoint {x : Fin k ⊕ Fin l} {y : Fin k₀ ⊕ Fin l₀}
    (hs : s ∈ familyDomain x) (ht : t ∈ familyDomain y) :
    innerPoint l₀ a b x s ≠ outerPoint l a b y t := by
  obtain ⟨u, hu, h1, -⟩ := exists_innerPoint_eq l₀ a b hs
  obtain ⟨v, hv, h3, -⟩ := exists_outerPoint_eq l a b ht
  rw [h1, h3]
  exact fun h => Sum.inl_ne_inr (piecePoint_injective hu hv h).1

variable {T₀ : TangleB k₀ l₀} {T : TangleB k l} {i : Fin (numCyc (closePerm l l₀ a b))} {θ : ℝ}

/-- The points of a tangle lie to the right of the left side of its box. -/
theorem curve_fst_pos (h₀ : HasRays T₀) {x : Fin k₀ ⊕ Fin l₀} (hs : s ∈ familyDomain x) :
    0 < (T₀.curve x s).1 := by
  obtain ⟨u, hu, -, h1⟩ := exists_outerPoint_eq 0 (Equiv.refl _) (Equiv.refl _) hs
  rw [← T₀.curve_eq_of_sameParam h1]
  exact (curve_mem_strip h₀ x hu).1

section Link

variable (h₀ : HasRays T₀) (h : HasRays T) (he : EndsAgree T₀ T a b)
  (hg₀ : T₀.HasGenericProjection) (hg : T.HasGenericProjection)

/-- The link and the velocity of its diagram at a point of `T`. -/
theorem closeLink_innerPoint {x : Fin k ⊕ Fin l} (hs : s ∈ familyDomain x)
    (hi : circlePoint i θ = innerPoint l₀ a b x s) :
    closeLink h₀ h he i θ = toDiagramSpace (T.curve x s) ∧
      ∃ r > (0 : ℝ), deriv (closeDiagram h₀ h he hg₀ hg i) θ =
        r • planeEquiv (proj (deriv (T.curve x) s)) := by
  obtain ⟨u, hu, h1, h2⟩ := exists_innerPoint_eq l₀ a b hs
  obtain ⟨h3, r, hr, h4⟩ := glueLink_of_eq (isWeave_closePiece h₀ h he)
    (isGenericWeave_closePiece h₀ h he hg₀ hg) hu (hi.trans h1)
  refine ⟨h3.trans ?_, r * deriv (innerPar x) u, mul_pos hr (deriv_innerPar_pos x u), h4.trans ?_⟩
  · rw [closePiece, boxPiece_inl, T.curve_eq_of_sameParam h2]
  · rw [vertProj_deriv_closePiece, deriv_boxPiece_inl T₀ h, T.deriv_curve_eq_of_sameParam h2,
      mul_smul]
    exact congrArg _ (map_smul planeEquiv (deriv (innerPar x) u) (proj (deriv (T.curve x) s)))

/-- The diagram at a point of `T`. -/
theorem closeDiagram_innerPoint {x : Fin k ⊕ Fin l} (hs : s ∈ familyDomain x)
    (hi : circlePoint i θ = innerPoint l₀ a b x s) :
    closeDiagram h₀ h he hg₀ hg i θ = planeEquiv (proj (T.curve x s)) := by
  rw [(isProjectionOf_closeDiagram h₀ h he hg₀ hg).1,
    (closeLink_innerPoint h₀ h he hg₀ hg hs hi).1, TangleB.vertProj_toDiagramSpace]

/-- The link and the velocity of its diagram at the mirror image of a point of `T₀`. -/
theorem closeLink_outerPoint {x : Fin k₀ ⊕ Fin l₀} (hs : s ∈ familyDomain x)
    (hi : circlePoint i θ = outerPoint l a b x s) :
    closeLink h₀ h he i θ = toDiagramSpace (outerSpace T₀.height (T₀.curve x s)) ∧
      ∃ r < (0 : ℝ), deriv (closeDiagram h₀ h he hg₀ hg i) θ = r • planeEquiv
        (fderiv ℝ (outer T₀.height) (proj (T₀.curve x s)) (proj (deriv (T₀.curve x) s))) := by
  obtain ⟨u, hu, h1, h2⟩ := exists_outerPoint_eq l a b hs
  obtain ⟨h3, r, hr, h4⟩ := glueLink_of_eq (isWeave_closePiece h₀ h he)
    (isGenericWeave_closePiece h₀ h he hg₀ hg) hu (hi.trans h1)
  refine ⟨h3.trans ?_, r * deriv (curvePar x) u, mul_neg_of_pos_of_neg hr (deriv_curvePar_neg x u),
    h4.trans ?_⟩
  · rw [closePiece, boxPiece_inr, T₀.curve_eq_of_sameParam h2]
  · rw [vertProj_deriv_closePiece, proj_deriv_boxPiece_inr h₀, T₀.deriv_curve_eq_of_sameParam h2,
      T₀.curve_eq_of_sameParam h2, mul_smul, map_smul]

/-- The diagram at the mirror image of a point of `T₀`. -/
theorem closeDiagram_outerPoint {x : Fin k₀ ⊕ Fin l₀} (hs : s ∈ familyDomain x)
    (hi : circlePoint i θ = outerPoint l a b x s) :
    closeDiagram h₀ h he hg₀ hg i θ = planeEquiv (outer T₀.height (proj (T₀.curve x s))) := by
  rw [(isProjectionOf_closeDiagram h₀ h he hg₀ hg).1,
    (closeLink_outerPoint h₀ h he hg₀ hg hs hi).1, TangleB.vertProj_toDiagramSpace, proj_outerSpace]

end Link

end FurtherTheorems.TangleCobordism
