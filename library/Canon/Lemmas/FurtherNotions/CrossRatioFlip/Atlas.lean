/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FockGoncharov.HoleRescaling
import Canon.Lemmas.FurtherNotions.CrossRatioFlip.Exchange

/-!
# The charts of the moduli space of framed local systems are cross-ratios

The coordinate of an edge of an ideal triangulation on the moduli space of framed `PGL₂`-local
systems is the cross-ratio `r⁺` of the four lines at the corners of the square around the edge,
counted from an end of the edge in the order given by the orientation of the surface. A trivalent
ribbon graph is dual to an ideal triangulation, and its flips are dual to the diagonal exchanges.
Here it is shown that `FockGoncharov.xFlip` is the change of these cross-ratios under a flip: with
the coordinate `X` of the flipped edge, the coordinate of another edge is multiplied by `1 + X` at
an end that follows an end of the flipped edge in the counterclockwise order, and by `(1 + X⁻¹)⁻¹`
at an end that precedes one. So the charts of `FockGoncharov.xAtlas` are the cross-ratios of one
framed local system over the field of rational functions, in the triangulations that are reached by
diagonal exchanges.

The edge function `FockGoncharov.edgeCoordinate` of the four lines in the same order is the inverse
of the cross-ratio. So the edge functions change by the rule for the opposite orientation.

## Main definitions

* `FurtherNotions.CrossRatioFlip.IsDual`: a trivalent ribbon graph is dual to an ideal triangulation.
* `FurtherNotions.CrossRatioFlip.IsReached`: an ideal triangulation is reached from another one by
  diagonal exchanges.

## Main statements

* `FurtherNotions.CrossRatioFlip.IsDual.flip`: flips are dual to diagonal exchanges.
* `FurtherNotions.CrossRatioFlip.HasCrossRatios.flip`,
  `FurtherNotions.CrossRatioFlip.HasCrossRatios.eq_xFlip`: a flip changes the cross-ratios by `xFlip`.
* `FurtherNotions.CrossRatioFlip.exists_hasCrossRatios`: the cross-ratios that are not zero may be
  prescribed.
* `FurtherNotions.CrossRatioFlip.exists_hasCrossRatios_xAtlas`: the functions of `xAtlas` are the
  cross-ratios of one framed local system.
* `FurtherNotions.CrossRatioFlip.inv_xFlip`: the change of the edge functions.
-/

open FockGoncharov Surface Surface.DiagonalExchange

noncomputable section

namespace FurtherNotions.CrossRatioFlip

universe u v

variable {F E : Type*}

/-! ### The dual graph -/

section Dual

variable {S : Type*} [TopologicalSpace S] {T : IdealTriangulation S F E}
  {Γ : TrivalentRibbonGraph E} {δ : E × Bool ≃ F × Fin 3}

/-- The trivalent ribbon graph `Γ` is *dual* to the triangulation `T`: the bijection `δ` takes the
two ends of each edge to the two sides of this edge, and the rotation at the vertices to the
counterclockwise order of the sides of the faces. -/
def IsDual (Γ : TrivalentRibbonGraph E) (T : IdealTriangulation S F E) (δ : E × Bool ≃ F × Fin 3) :
    Prop :=
  (∀ d, T.side (δ d).1 (δ d).2 = d.1) ∧ ∀ d, δ (Γ.rot d) = ((δ d).1, (δ d).2 + 1)

/-- The two ends of an edge give the two sides of this edge. -/
theorem IsDual.isMate (h : IsDual Γ T δ) (d : E × Bool) : T.IsMate (δ d) (δ (otherEnd d)) := by
  refine ⟨δ.injective.ne fun e => ?_, (h.1 d).trans (h.1 (otherEnd d)).symm⟩
  have := congrArg Prod.snd e
  simp [otherEnd] at this

/-- The two sides of an edge have one label. -/
theorem IsDual.side_eq (h : IsDual Γ T δ) (k : E) : T.side (δ (k, false)).1 (δ (k, false)).2 =
    T.side (δ (k, true)).1 (δ (k, true)).2 :=
  (h.isMate (k, false)).2

/-- The loops of the dual graph are the edges with one face on both sides. -/
theorem IsDual.isLoop_iff (h : IsDual Γ T δ) (k : E) :
    Γ.IsLoop k ↔ (δ (k, false)).1 = (δ (k, true)).1 := by
  have h1 := h.2 (k, false)
  have h2 := h.2 (k, true)
  constructor
  · rintro (e | e)
    · exact (Prod.ext_iff.1 (h1.symm.trans (congrArg δ e))).1
    · exact (Prod.ext_iff.1 (h2.symm.trans (congrArg δ e))).1.symm
  · intro e
    rcases fin_three_cases (δ (k, false)).2 (δ (k, true)).2 with h' | h' | h'
    · exact absurd (Prod.ext e h'.symm) (h.isMate (k, false)).1
    · exact Or.inl (δ.injective (h1.trans (Prod.ext e h'.symm)))
    · refine Or.inr (δ.injective (h2.trans (Prod.ext e.symm ?_)))
      show (δ (k, true)).2 + 1 = _
      rw [h', fin_three_add_two_add_one]

variable [DecidableEq E] [DecidableEq F]

/-- **A flip of the dual graph is dual to a diagonal exchange.** -/
theorem IsDual.flip (h : IsDual Γ T δ) {k : E} (hk : ¬ Γ.IsLoop k) :
    IsDual (Γ.flip k) (T.diagonalExchange (mt (h.isLoop_iff k).2 hk) (h.side_eq k))
      (δ.trans (perm (δ (k, false)).1 (δ (k, false)).2 (δ (k, true)).1 (δ (k, true)).2).symm) := by
  have hf := mt (h.isLoop_iff k).2 hk
  set π := perm (δ (k, false)).1 (δ (k, false)).2 (δ (k, true)).1 (δ (k, true)).2 with hπ
  refine ⟨fun d => ?_, fun d => ?_⟩
  · show flipSide T.side _ _ _ _ (π.symm (δ d)).1 (π.symm (δ d)).2 = d.1
    rw [flipSide_eq _ _ _ hf, ← hπ, Equiv.apply_symm_apply, h.1]
  · set g := Equiv.swap (Γ.rot (k, false)) (Γ.rot (Γ.rot (k, false))) *
      Equiv.swap (Γ.rot (Γ.rot (k, false))) (Γ.rot (k, true)) *
      Equiv.swap (Γ.rot (k, true)) (Γ.rot (Γ.rot (k, true))) with hg
    have e2 : ∀ d, δ (g d) = π (δ d) := fun d => by
      simp only [hg, hπ, perm, Equiv.Perm.mul_apply, δ.injective.map_swap, h.2,
        fin_three_add_one_add_one]
    have e3 : (Γ.flip k).rot d = g (Γ.rot (g.symm d)) := by
      rw [TrivalentRibbonGraph.flip, if_neg hk]
      rfl
    have e4 : δ (g.symm d) = π.symm (δ d) := by
      rw [Equiv.eq_symm_apply, ← e2, Equiv.apply_symm_apply]
    show π.symm (δ ((Γ.flip k).rot d)) = ((π.symm (δ d)).1, (π.symm (δ d)).2 + 1)
    rw [e3, e2, Equiv.symm_apply_apply, h.2, e4]

/-- The triangulation `T'` is reached from `T` by the diagonal exchanges at the edges of the list
`w`, one after the other. At an edge with one face on both sides nothing is exchanged. -/
def IsReached (T' : IdealTriangulation S F E) : List E → IdealTriangulation S F E → Prop
  | [], T => T' = T
  | k :: w, T => ∃ (T₁ : IdealTriangulation S F E) (f₁ f₂ : F) (k₁ k₂ : Fin 3),
      T.side f₁ k₁ = k ∧ T.IsDiagonalExchange T₁ f₁ k₁ f₂ k₂ ∧ IsReached T' w T₁

end Dual

/-! ### The change of the cross-ratios under flips -/

variable {K : Type v} [Field K] {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  {P : Finset M} {T : IdealTriangulation ↥((P : Set M)ᶜ) F E} {Γ : TrivalentRibbonGraph E}
  {δ : E × Bool ≃ F × Fin 3} {L : FramedLocalSystem K 2 P} {x : E → K}

/-- The cross-ratios are determined by the framed local system. -/
theorem HasCrossRatios.unique (hΓ : IsDual Γ T δ) {y : E → K} (hx : HasCrossRatios T L x)
    (hy : HasCrossRatios T L y) : x = y :=
  funext fun e => by simpa only [hΓ.1] using hx.eq_of_isMate hy (hΓ.isMate (e, false))

/-- **The cross-ratios that are not zero may be prescribed.** -/
theorem exists_hasCrossRatios (hΓ : IsDual Γ T δ) (h : ∀ e, x e ≠ 0) :
    ∃ L : FramedLocalSystem K 2 P, HasCrossRatios T L x := by
  obtain ⟨L, hL⟩ := exists_hasCoordinates (T := T) two_pos (σ := fun e => δ (e, false))
    (fun e => hΓ.1 (e, false))
    (fun q => ⟨_, by simpa only [Equiv.apply_symm_apply] using hΓ.isMate (δ.symm q)⟩)
    (x := Sum.elim (fun _ => 1) fun p => (x p.1)⁻¹)
    (by rintro (i | p); exacts [one_ne_zero, inv_ne_zero (h _)])
  exact ⟨L, by simpa using hasCrossRatios_of_hasCoordinates hL⟩

variable [DecidableEq E] [DecidableEq F]

/-- **A flip changes the cross-ratios of a framed local system by `xFlip`.** -/
theorem HasCrossRatios.flip (hΓ : IsDual Γ T δ) (hx : HasCrossRatios T L x) {k : E}
    (hk : ¬ Γ.IsLoop k) (hX : x k ≠ -1) : HasCrossRatios
      (T.diagonalExchange (mt (hΓ.isLoop_iff k).2 hk) (hΓ.side_eq k)) L (xFlip Γ k x) := by
  have e0 : T.side (δ (k, false)).1 (δ (k, false)).2 = k := hΓ.1 (k, false)
  have e1 : ∀ b, T.side (δ (k, b)).1 ((δ (k, b)).2 + 1) = (Γ.rot (k, b)).1 := fun b => by
    rw [← hΓ.1, hΓ.2]
  have e2 : ∀ b, T.side (δ (k, b)).1 ((δ (k, b)).2 + 2) = (Γ.rot (Γ.rot (k, b))).1 := fun b => by
    rw [← hΓ.1, hΓ.2, hΓ.2, fin_three_add_one_add_one]
  refine hx.diagonalExchange (fun q => ⟨_, by
    simpa only [Equiv.apply_symm_apply] using hΓ.isMate (δ.symm q)⟩) _ _ (congrArg x e0) hX ?_
    fun e he => ?_
  · rw [e0, xFlip, if_neg hk, if_pos rfl]
  · rw [e0] at he
    rw [e1, e1, e2, e2, xFlip, if_neg hk, if_neg he]

/-- A framed local system that has cross-ratios in both triangulations has those given by `xFlip` in
the second one. -/
theorem HasCrossRatios.eq_xFlip (hΓ : IsDual Γ T δ) (hx : HasCrossRatios T L x) {k : E}
    (hk : ¬ Γ.IsLoop k) {y : E → K} (hy : HasCrossRatios
      (T.diagonalExchange (mt (hΓ.isLoop_iff k).2 hk) (hΓ.side_eq k)) L y) : y = xFlip Γ k x := by
  have hf := mt (hΓ.isLoop_iff k).2 hk
  have hd := hΓ.side_eq k
  have h := (hasCrossRatios_iff.1 hy _ _ (isMate_diag hf hd)).1.1
  obtain ⟨h0, h1, -⟩ := (isRecut_fst hf hd).flagAt_diag (L := L)
  rw [h0, h1] at h
  have hX := (hx.opposite_ne_iff (hΓ.isMate (k, false))).1 h
  rw [hΓ.1] at hX
  exact hy.unique (hΓ.flip hk) (hx.flip hΓ hk hX)

/-- The cross-ratios after a sequence of flips. -/
theorem HasCrossRatios.xChart {ι : Type*} {z : ι → K} (hz : ∀ f, IsPositiveIn z f → f ≠ -1)
    (hΓ : IsDual Γ T δ) (hx : HasCrossRatios T L x) (h : ∀ e, IsPositiveIn z (x e)) (w : List E) :
    ∃ T' δ', IsReached T' w T ∧ IsDual (w.foldl (fun Γ' k => Γ'.flip k) Γ) T' δ' ∧
      HasCrossRatios T' L (xChart Γ x w) := by
  induction w generalizing Γ T δ x with
  | nil => exact ⟨T, δ, rfl, hΓ, hx⟩
  | cons k w ih =>
    by_cases hk : Γ.IsLoop k
    · obtain ⟨T', δ', h1, h2, h3⟩ := ih hΓ hx h
      have e1 : Γ.flip k = Γ := if_pos hk
      have e2 : xFlip Γ k x = x := if_pos hk
      have hf := (hΓ.isLoop_iff k).1 hk
      refine ⟨T', δ', ⟨T, _, _, _, _, hΓ.1 (k, false), ⟨(hΓ.isMate (k, false)).1, hΓ.side_eq k,
        ?_, fun _ _ => rfl, fun _ => rfl, fun h => absurd hf h⟩, h1⟩, ?_, ?_⟩
      · funext f i
        exact (if_pos hf).symm
      · rwa [List.foldl_cons, e1]
      · rwa [FockGoncharov.xChart, e1, e2]
    · obtain ⟨T', δ', h1, h2, h3⟩ := ih (hΓ.flip hk) (hx.flip hΓ hk (hz _ (h k)))
        (isPositiveIn_xFlip Γ k h)
      exact ⟨T', δ', ⟨_, _, _, _, _, hΓ.1 (k, false), T.isDiagonalExchange_diagonalExchange _ _,
        h1⟩, h2, h3⟩

/-- **The functions of `xAtlas` are the cross-ratios of one framed local system** over the field of
rational functions, in all the triangulations that are reached by diagonal exchanges. -/
theorem exists_hasCrossRatios_xAtlas (hΓ : IsDual Γ T δ) :
    ∃ L : FramedLocalSystem (FractionRing (MvPolynomial E ℤ)) 2 P, HasCrossRatios T L coord ∧
      ∀ w, ∃ T' δ', IsReached T' w T ∧ IsDual (w.foldl (fun Γ' k => Γ'.flip k) Γ) T' δ' ∧
        HasCrossRatios T' L (xAtlas Γ w) := by
  obtain ⟨L, hL⟩ := exists_hasCrossRatios (x := coord) hΓ fun e =>
    (IsPositiveIn.coord e).ne_zero_of_coord
  refine ⟨L, hL, hL.xChart (z := coord) (fun f hf e => ?_) hΓ fun e => .coord e⟩
  exact (IsPositiveIn.one.add hf).ne_zero_of_coord (by rw [e, add_neg_cancel])

/-! ### The opposite orientation -/

/-- The graph of the same surface with the opposite orientation. -/
def opposite (Γ : TrivalentRibbonGraph E) : TrivalentRibbonGraph E where
  rot := Γ.rot.symm
  rot_rot_rot d := by
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, Equiv.symm_apply_eq, Γ.rot_rot_rot]
  rot_ne d h := Γ.rot_ne d ((Equiv.symm_apply_eq _).1 h).symm

omit [DecidableEq F] in
/-- The inverses of the cross-ratios, which are the edge functions, change by the rule for the
opposite orientation. -/
theorem inv_xFlip (Γ : TrivalentRibbonGraph E) (k : E) (x : E → K) :
    (fun e => (xFlip Γ k x e)⁻¹) = xFlip (opposite Γ) k fun e => (x e)⁻¹ := by
  have h1 : ∀ d, (opposite Γ).rot d = Γ.rot (Γ.rot d) := fun d =>
    (Equiv.symm_apply_eq _).2 (Γ.rot_rot_rot d).symm
  have h2 : (opposite Γ).IsLoop k ↔ Γ.IsLoop k := by
    rw [TrivalentRibbonGraph.IsLoop, TrivalentRibbonGraph.IsLoop, or_comm]
    exact or_congr ((Equiv.symm_apply_eq _).trans eq_comm) ((Equiv.symm_apply_eq _).trans eq_comm)
  by_cases hk : Γ.IsLoop k
  · rw [xFlip, if_pos hk, xFlip, if_pos (h2.2 hk)]
  funext e
  rw [xFlip, if_neg hk, xFlip, if_neg (mt h2.1 hk)]
  by_cases he : e = k
  · rw [if_pos he, if_pos he]
  · have h3 : ∀ (p : Prop) [Decidable p] (c : K),
        (if p then c else 1)⁻¹ = if p then c⁻¹ else 1 := fun p _ c => by
      rw [apply_ite (·⁻¹), inv_one]
    simp only [if_neg he, h1, Γ.rot_rot_rot, mul_inv, h3, inv_inv]
    ring

end FurtherNotions.CrossRatioFlip
