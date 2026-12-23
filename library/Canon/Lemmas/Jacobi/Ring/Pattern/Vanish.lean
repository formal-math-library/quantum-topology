/-
Patterns of clusters whose form vanishes.
-/
import Canon.Lemmas.Jacobi.Ring.Calculus

/-!
# Patterns whose form vanishes

At distance zero a motion of the coordinates that moves every function of an edge along itself
kills the form of a pattern.  A dilation of a cluster is such a motion if all its legs are on the
lap of the anchor, so is a translation along the tangent of a part without the anchor that no edge
of the cluster joins to the rest, and so is the motion along an edge of a trivalent vertex that
meets only this edge inside its cluster.

## Main results

* `Jacobi.ThinRing.Pattern.density_eq_zero_of_sameLap`
* `Jacobi.ThinRing.Pattern.density_eq_zero_of_part`
* `Jacobi.ThinRing.Pattern.density_eq_zero_of_oneEdge`
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Jacobi.ThinRing.Pattern

open Convergence (Config configBasis pair_involutive mem_iff_pair_notMem)

variable {R : RingData} {t s : ℕ} {P : Pattern t s R.laps}

theorem differentiable_edgeValue (P : Pattern t s R.laps) (D : Diagram (Fin t) (Fin s)) (ε : ℝ)
    (h : HalfEdge (Fin t) (Fin s)) : Differentiable ℝ fun y => P.edgeValue D ε y h :=
  fun y => (hasFDerivAt_edgeValue P D ε y h).differentiableAt

/-- A motion that moves every function of an edge along itself kills the form. -/
theorem density_eq_zero_of_motion (D : Diagram (Fin t) (Fin s)) {ε : ℝ} {y K : Config t s}
    (hK : K ≠ 0) (hline : ∀ h, ∃ κ : ℝ, ∀ r : ℝ,
      P.edgeValue D ε (y + r • K) h = (1 + r * κ) • P.edgeValue D ε y h) :
    P.density D ε y = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, configBasis.repr K a ≠ 0 := by
    by_contra h
    push Not at h
    exact hK (configBasis.repr.injective (by ext a; simp [h a]))
  refine mul_eq_zero_of_right _ (Convergence.pairForm_eq_zero_of_radial _ _ _ _ _
    (fun b => configBasis.repr K b) ha fun h _ => ?_)
  obtain ⟨κ, hκ⟩ := hline h
  refine ⟨κ, ?_⟩
  rw [configBasis.sum_repr]
  have h1 : HasDerivAt (fun r : ℝ => y + r • K) K 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const K).const_add y
  have h2 := (differentiable_edgeValue P D ε h y).hasFDerivAt.comp_hasDerivAt_of_eq
    (f := fun r : ℝ => y + r • K) (0 : ℝ) h1 (by simp)
  refine h2.unique ?_
  have h3 : HasDerivAt (fun r : ℝ => (1 + r * κ) • P.edgeValue D ε y h)
      (κ • P.edgeValue D ε y h) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const κ).const_add 1).smul_const
      (P.edgeValue D ε y h)
  exact h3.congr_of_eventuallyEq (Eventually.of_forall hκ)

/-- A motion of vertices that are no anchors keeps the parameters of the anchors. -/
theorem anchorParam_add (hP : P.Valid) (y : Config t s) {K : Config t s}
    (hK : ∀ l, P.IsAnchor (Sum.inr l) → K.1 l = 0) (r : ℝ) (l : Fin s) :
    P.anchorParam (y + r • K) l = P.anchorParam y l := by
  obtain ⟨a, ha⟩ := exists_anchor_leg hP l
  have h0 : K.1 a = 0 := hK a (by rw [← ha]; exact hP.idem _)
  simp [anchorParam, ha, h0]

/-- A motion of vertices that are no anchors keeps the points of the anchors. -/
theorem basePoint_anchor_add (hP : P.Valid) (ε : ℝ) (y : Config t s) {K : Config t s}
    (hK : ∀ l, P.IsAnchor (Sum.inr l) → K.1 l = 0)
    (hK' : ∀ i, P.IsAnchor (Sum.inl i) → K.2 i = 0) (r : ℝ) (v : Fin t ⊕ Fin s) :
    basePoint R ε (y + r • K) (P.anchor v) = basePoint R ε y (P.anchor v) := by
  have h := isAnchor_anchor hP v
  generalize P.anchor v = a at h ⊢
  rcases a with i | l
  · simp [basePoint, hK' i h]
  · simp [basePoint, hK l h]

/-- The shape of a leg at distance zero. -/
theorem shape_zero_leg (y : Config t s) {l : Fin s} (hl : ¬P.IsAnchor (Sum.inr l)) :
    P.shape 0 y (Sum.inr l) = (y.1 l * R.laps) • deriv R.base (R.laps * P.anchorParam y l) +
      (R.shift (P.anchorParam y l + P.winding l * (2 * Real.pi / R.laps)) -
        R.shift (P.anchorParam y l)) := by
  simp [shape, hl, stepDifference, Convergence.chord]

/-- The shape of a trivalent vertex. -/
theorem shape_vertex (ε : ℝ) (y : Config t s) {i : Fin t} (hi : ¬P.IsAnchor (Sum.inl i)) :
    P.shape ε y (Sum.inl i) = y.2 i := by
  simp [shape, hi]

theorem shape_anchor (ε : ℝ) (y : Config t s) {v : Fin t ⊕ Fin s} (hv : P.IsAnchor v) :
    P.shape ε y v = 0 := if_pos hv

/-- The function of an edge at distance zero. -/
theorem edgeValue_zero (D : Diagram (Fin t) (Fin s)) (y : Config t s)
    (h : HalfEdge (Fin t) (Fin s)) : P.edgeValue D 0 y h =
      if P.anchor (Diagram.vertexOf (D.pair h)) = P.anchor (Diagram.vertexOf h) then
        P.shape 0 y (Diagram.vertexOf (D.pair h)) - P.shape 0 y (Diagram.vertexOf h)
      else basePoint R 0 y (P.anchor (Diagram.vertexOf (D.pair h))) -
        basePoint R 0 y (P.anchor (Diagram.vertexOf h)) := by
  simp [edgeValue]

/-- **The dilation.**  The form vanishes if a cluster of at least two vertices has all its legs on
the lap of its anchor, in particular if the anchor is trivalent. -/
theorem density_eq_zero_of_sameLap (hP : P.Valid) (D : Diagram (Fin t) (Fin s))
    {a v₀ : Fin t ⊕ Fin s} (hv₀ : P.anchor v₀ = a) (hne : v₀ ≠ a)
    (hlap : ∀ l, P.anchor (Sum.inr l) = a → (R.laps : ℤ) ∣ P.winding l) {y : Config t s}
    (hy : y ∈ P.limitDomain) : P.density D 0 y = 0 := by
  classical
  let C : Fin t ⊕ Fin s → Prop := fun v => P.anchor v = a ∧ v ≠ a
  have hC : ∀ v, C v → ¬P.IsAnchor v := fun v hv h => hv.2 (h.symm.trans hv.1)
  let K : Config t s := (fun l => if C (Sum.inr l) then y.1 l else 0,
    fun i => if C (Sum.inl i) then y.2 i else 0)
  have hK : ∀ l, P.IsAnchor (Sum.inr l) → K.1 l = 0 := fun l h => if_neg fun hl => hC _ hl h
  have hK' : ∀ i, P.IsAnchor (Sum.inl i) → K.2 i = 0 := fun i h => if_neg fun hi => hC _ hi h
  have hshape : ∀ (r : ℝ) v, P.shape 0 (y + r • K) v =
      (if C v then 1 + r else 1) • P.shape 0 y v := fun r v => by
    by_cases hv : P.IsAnchor v
    · simp [shape_anchor 0 _ hv]
    rcases v with i | l
    · rw [shape_vertex 0 _ hv, shape_vertex 0 _ hv]
      by_cases h : C (Sum.inl i) <;> simp [K, h, add_smul]
    · rw [shape_zero_leg _ hv, shape_zero_leg _ hv, anchorParam_add hP y hK]
      by_cases h : C (Sum.inr l)
      · obtain ⟨k, hk⟩ := hlap l h.1
        have e : P.anchorParam y l + P.winding l * (2 * Real.pi / R.laps) =
            P.anchorParam y l + k * (2 * Real.pi) := by
          have hn : (R.laps : ℝ) ≠ 0 := Nat.cast_ne_zero.2 R.laps_pos.ne'
          rw [hk]
          push_cast
          field_simp
        rw [e, (R.shift_periodic.int_mul k) _, sub_self, add_zero, add_zero, if_pos h, smul_smul]
        congr 1
        simp [K, h]
        ring
      · simp [K, h]
  refine density_eq_zero_of_motion D (K := K) ?_ fun h => ?_
  · intro h0
    have hh : P.shape 0 y v₀ ≠ P.shape 0 y (P.anchor v₀) := by
      simpa [hP.idem v₀] using hy.2.2 v₀ (P.anchor v₀) (by rwa [hv₀])
    rw [shape_anchor 0 y (isAnchor_anchor hP v₀)] at hh
    have hv : C v₀ := ⟨hv₀, hne⟩
    refine hh ?_
    have h1 := hshape (-1) v₀
    rwa [h0, smul_zero, add_zero, if_pos hv, add_neg_cancel, zero_smul] at h1
  simp only [edgeValue_zero]
  by_cases e : P.anchor (Diagram.vertexOf (D.pair h)) = P.anchor (Diagram.vertexOf h)
  · by_cases ha : P.anchor (Diagram.vertexOf h) = a
    · refine ⟨1, fun r => ?_⟩
      have hv : ∀ v, P.anchor v = a → P.shape 0 (y + r • K) v = (1 + r) • P.shape 0 y v :=
        fun v hv => by
          by_cases hva : v = a
          · have : P.IsAnchor v := by
              show P.anchor v = v
              rw [hv, hva]
            simp [shape_anchor 0 _ this]
          · rw [hshape, if_pos (show C v from ⟨hv, hva⟩)]
      rw [if_pos e, if_pos e, hv _ (e.trans ha), hv _ ha, mul_one, smul_sub]
    · refine ⟨0, fun r => ?_⟩
      rw [if_pos e, if_pos e, hshape, hshape, if_neg fun hc : C _ => ha (e.symm.trans hc.1),
        if_neg fun hc : C _ => ha hc.1]
      simp
  · refine ⟨0, fun r => ?_⟩
    rw [if_neg e, if_neg e, basePoint_anchor_add hP 0 y hK hK',
      basePoint_anchor_add hP 0 y hK hK', mul_zero, add_zero, one_smul]

/-- **The translation.**  The form vanishes if a part of a cluster of a leg, without the anchor, is
joined by no edge to the rest of the cluster. -/
theorem density_eq_zero_of_part (hP : P.Valid) (D : Diagram (Fin t) (Fin s)) {a : Fin s}
    {C : Fin t ⊕ Fin s → Prop} {v₀ : Fin t ⊕ Fin s} (hv₀ : C v₀)
    (hC : ∀ v, C v → P.anchor v = Sum.inr a ∧ v ≠ Sum.inr a)
    (hclosed : ∀ h, C (Diagram.vertexOf h) →
      P.anchor (Diagram.vertexOf (D.pair h)) = Sum.inr a → C (Diagram.vertexOf (D.pair h)))
    (y : Config t s) : P.density D 0 y = 0 := by
  classical
  have hna : ∀ v, C v → ¬P.IsAnchor v := fun v hv h => (hC v hv).2 (h.symm.trans (hC v hv).1)
  set τ := (R.laps : ℝ) • deriv R.base (R.laps * y.1 a) with hτ
  let K : Config t s := (fun l => if C (Sum.inr l) then 1 else 0,
    fun i => if C (Sum.inl i) then τ else 0)
  have hK : ∀ l, P.IsAnchor (Sum.inr l) → K.1 l = 0 := fun l h => if_neg fun hl => hna _ hl h
  have hK' : ∀ i, P.IsAnchor (Sum.inl i) → K.2 i = 0 := fun i h => if_neg fun hi => hna _ hi h
  have hshape : ∀ (r : ℝ) v, P.shape 0 (y + r • K) v =
      P.shape 0 y v + if C v then r • τ else 0 := fun r v => by
    by_cases hv : P.IsAnchor v
    · simp [shape_anchor 0 _ hv, show ¬C v from fun h => hna v h hv]
    rcases v with i | l
    · rw [shape_vertex 0 _ hv, shape_vertex 0 _ hv]
      by_cases h : C (Sum.inl i) <;> simp [K, h]
    · rw [shape_zero_leg _ hv, shape_zero_leg _ hv, anchorParam_add hP y hK]
      by_cases h : C (Sum.inr l)
      · have : P.anchorParam y l = y.1 a := by simp [anchorParam, (hC _ h).1]
        rw [if_pos h, this, hτ]
        simp only [K, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, if_pos h,
          smul_eq_mul]
        module
      · simp [K, h]
  refine density_eq_zero_of_motion D (K := K) ?_ fun h => ⟨0, fun r => ?_⟩
  · intro h0
    rcases v₀ with i | l
    · have := congrArg (fun c : Config t s => c.2 i) h0
      simp [K, hv₀, hτ, R.laps_pos.ne', R.base_immersed] at this
    · have := congrArg (fun c : Config t s => c.1 l) h0
      simp [K, hv₀] at this
  rw [mul_zero, add_zero, one_smul]
  simp only [edgeValue_zero]
  by_cases e : P.anchor (Diagram.vertexOf (D.pair h)) = P.anchor (Diagram.vertexOf h)
  · rw [if_pos e, if_pos e, hshape, hshape]
    by_cases ch : C (Diagram.vertexOf h)
    · rw [if_pos ch, if_pos (hclosed h ch (e.trans (hC _ ch).1))]
      abel
    · have cp : ¬C (Diagram.vertexOf (D.pair h)) := fun cp => ch (by
        have := hclosed (D.pair h) cp (by rw [D.pair_pair, ← e]; exact (hC _ cp).1)
        rwa [D.pair_pair] at this)
      rw [if_neg ch, if_neg cp]
      simp
  · rw [if_neg e, if_neg e, basePoint_anchor_add hP 0 y hK hK',
      basePoint_anchor_add hP 0 y hK hK']

/-- **The motion along an edge.**  The form vanishes if a trivalent vertex that is no anchor meets
only one edge inside its cluster. -/
theorem density_eq_zero_of_oneEdge (hP : P.Valid) (D : Diagram (Fin t) (Fin s))
    (hD : D.IsLoopFree) {i : Fin t} (hi : ¬P.IsAnchor (Sum.inl i)) {j₀ : Fin 3}
    (hin : P.anchor (Diagram.vertexOf (D.pair (Sum.inl (i, j₀)))) = P.anchor (Sum.inl i))
    (hout : ∀ j, j ≠ j₀ →
      P.anchor (Diagram.vertexOf (D.pair (Sum.inl (i, j)))) ≠ P.anchor (Sum.inl i))
    {y : Config t s} (hy : y ∈ P.limitDomain) : P.density D 0 y = 0 := by
  classical
  set h₀ : HalfEdge (Fin t) (Fin s) := Sum.inl (i, j₀) with hh₀
  set X := P.edgeValue D 0 y h₀ with hXdef
  let K : Config t s := (0, Pi.single i X)
  have hK : ∀ l, P.IsAnchor (Sum.inr l) → K.1 l = 0 := fun _ _ => rfl
  have hK' : ∀ k, P.IsAnchor (Sum.inl k) → K.2 k = 0 := fun k h => by
    have : k ≠ i := fun e => hi (e ▸ h)
    simp [K, this]
  have hX : X ≠ 0 := by
    have h1 := hy.2.2 (Diagram.vertexOf (D.pair h₀)) (Sum.inl i) (hD h₀)
    rw [if_pos hin] at h1
    have e' : P.anchor (Diagram.vertexOf (D.pair h₀)) = P.anchor (Diagram.vertexOf h₀) := hin
    rw [hXdef, edgeValue_zero, if_pos e']
    exact sub_ne_zero.2 h1
  have hp : Diagram.vertexOf (D.pair h₀) ≠ Sum.inl i := hD h₀
  have hshape : ∀ (r : ℝ) v, v ≠ Sum.inl i → P.shape 0 (y + r • K) v = P.shape 0 y v :=
    fun r v hv => by
      by_cases ha : P.IsAnchor v
      · simp [shape_anchor 0 _ ha]
      rcases v with k | l
      · rw [shape_vertex 0 _ ha, shape_vertex 0 _ ha]
        simp [K, show k ≠ i from fun e => hv (e ▸ rfl)]
      · rw [shape_zero_leg _ ha, shape_zero_leg _ ha, anchorParam_add hP y hK]
        simp [K]
  have hshapei : ∀ r : ℝ, P.shape 0 (y + r • K) (Sum.inl i) = P.shape 0 y (Sum.inl i) + r • X :=
    fun r => by
      rw [shape_vertex 0 _ hi, shape_vertex 0 _ hi]
      simp [K]
  refine density_eq_zero_of_motion D (K := K) ?_ fun h => ?_
  · intro h0
    exact hX (by simpa [K] using congrArg (fun c : Config t s => c.2 i) h0)
  by_cases e : P.anchor (Diagram.vertexOf (D.pair h)) = P.anchor (Diagram.vertexOf h)
  · have only : ∀ g, Diagram.vertexOf g = Sum.inl i →
        P.anchor (Diagram.vertexOf (D.pair g)) = P.anchor (Diagram.vertexOf g) → g = h₀ := by
      rintro (⟨k, j⟩ | l) hg he
      · obtain rfl : k = i := by simpa [Diagram.vertexOf] using hg
        by_contra hne
        exact hout j (fun ej => hne (by rw [hh₀, ej])) he
      · simp [Diagram.vertexOf] at hg
    by_cases h1 : h = h₀
    · subst h1
      refine ⟨-1, fun r => ?_⟩
      simp only [edgeValue_zero, if_pos e] at hXdef ⊢
      change P.shape 0 (y + r • K) _ - P.shape 0 (y + r • K) (Sum.inl i) = _
      rw [hshape r _ hp, hshapei, hXdef]
      simp only [Diagram.vertexOf]
      module
    by_cases h2 : h = D.pair h₀
    · subst h2
      refine ⟨-1, fun r => ?_⟩
      rw [D.pair_pair] at e
      simp only [edgeValue_zero, D.pair_pair, if_pos e]
      have e' : P.anchor (Diagram.vertexOf (D.pair h₀)) = P.anchor (Diagram.vertexOf h₀) :=
        hin
      simp only [edgeValue_zero, if_pos e'] at hXdef
      rw [hshape r _ hp, show Diagram.vertexOf h₀ = Sum.inl i from rfl, hshapei, hXdef,
        show Diagram.vertexOf h₀ = Sum.inl i from rfl]
      module
    refine ⟨0, fun r => ?_⟩
    have n1 : Diagram.vertexOf h ≠ Sum.inl i := fun hv => h1 (only h hv e)
    have n2 : Diagram.vertexOf (D.pair h) ≠ Sum.inl i := fun hv => h2 (by
      rw [← only (D.pair h) hv (by rw [D.pair_pair]; exact e.symm), D.pair_pair])
    simp only [edgeValue_zero, if_pos e, hshape r _ n1, hshape r _ n2]
    simp
  · refine ⟨0, fun r => ?_⟩
    simp only [edgeValue_zero, if_neg e]
    rw [basePoint_anchor_add hP 0 y hK hK', basePoint_anchor_add hP 0 y hK hK', mul_zero,
      add_zero, one_smul]

end Jacobi.ThinRing.Pattern

end
