/-
Linking numbers of the smooth links near integer polygonal links.
-/
import Canon.Diagram.Plane
import Canon.Lemmas.Diagram.PolygonMarking
import Canon.Lemmas.Diagram.PolygonRounding
import Canon.Lemmas.Diagram.PolygonSmooth
import Canon.Lemmas.Diagram.PresentsLinking
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.PolygonChain.GenericCheck
import Canon.Lemmas.Knot.PolygonChain.Isotopy
import Canon.Lemmas.Knot.Sphere

/-!
# The linking number from integer data

Let the projection of an integer polygonal link be regular.  The linking number of two components
of the smooth links near it is the sum of the signs of the crossings at which the first passes
over the second.

* `Knot.PolygonChain.linkingNumber_ofFn`: the statement for vertex families.
* `Knot.PolygonChain.linkingNumber_eq_crossingSum`: the statement for a checked state.
* `Knot.PolygonChain.sphereLinkingNumber_eq_crossingSum`: two components of a state, in the
  3-sphere.
-/

open scoped Manifold

open Set PolyLink Diagram

open Diagram.IntPolygon (cross Corner)

namespace Knot.PolygonChain

/-- The parameter of the crossing with `f` on the edge `e`. -/
noncomputable def crossingParam (e f : Point × Point) : ℝ :=
  (crossingNum e f : ℝ) / (crossingDen e f : ℝ)

theorem Crosses.symm {e f : Point × Point} (h : Crosses e f) : Crosses f e := ⟨h.2, h.1⟩

theorem Crosses.den_ne_zero {e f : Point × Point} (h : Crosses e f) : crossingDen e f ≠ 0 := by
  intro h0
  have e1 : cross e.1 e.2 e.1 f.2 - cross e.1 e.2 e.1 f.1 = crossingDen e f := by
    simp only [cross, crossingDen]
    ring
  rw [h0, sub_eq_zero] at e1
  have := h.1
  rw [e1] at this
  exact absurd this (not_lt.2 (mul_self_nonneg _))

theorem Crosses.crossingParam_mem {e f : Point × Point} (h : Crosses e f) :
    crossingParam e f ∈ Ioo (0 : ℝ) 1 := by
  have eA : crossingNum e f = cross f.1 f.2 f.1 e.1 := by
    simp only [cross, crossingNum]
    ring
  have eB : crossingDen e f = cross f.1 f.2 f.1 e.1 - cross f.1 f.2 f.1 e.2 := by
    simp only [cross, crossingDen]
    ring
  have h2 : ((cross f.1 f.2 f.1 e.1 : ℤ) : ℝ) * (cross f.1 f.2 f.1 e.2 : ℤ) < 0 := by
    exact_mod_cast h.2
  rw [crossingParam, eA, eB]
  push_cast
  rcases mul_neg_iff.1 h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨div_pos ha (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  · exact ⟨div_pos_of_neg_of_neg ha (by linarith), (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩

section Shadow

variable {e f : Point × Point} {x y : ℝ}

/-- Where two edges with different points have one shadow, they cross at the known parameter. -/
theorem crosses_of_shadow (hhor : e.1.1 ≠ e.2.1 ∨ e.1.2.1 ≠ e.2.2.1)
    (hhor' : f.1.1 ≠ f.2.1 ∨ f.1.2.1 ≠ f.2.2.1) (hm : Meets e f) (hx : x ∈ Ico (0 : ℝ) 1)
    (hy : y ∈ Ico (0 : ℝ) 1) (h0 : (1 - x) * (e.1.1 : ℝ) + x * e.2.1 = (1 - y) * f.1.1 + y * f.2.1)
    (h1 : (1 - x) * (e.1.2.1 : ℝ) + x * e.2.2.1 = (1 - y) * f.1.2.1 + y * f.2.2.1) :
    Crosses e f ∧ x = crossingParam e f := by
  rcases hm with h | ⟨h, hc⟩ | ⟨h, hc⟩ | h
  · exact (h.not_eq hx hy h0 h1).elim
  · rw [← h] at h0 h1
    exact (hc.not_eq hhor hx hy.1 h0 h1).elim
  · rw [← h] at h0 h1
    exact (hc.not_eq hhor' hy hx.1 h0.symm h1.symm).elim
  · have hd : (crossingDen e f : ℝ) ≠ 0 := Int.cast_ne_zero.2 h.den_ne_zero
    refine ⟨h, (eq_div_iff hd).2 ?_⟩
    simp only [crossingDen, crossingNum, cross]
    push_cast
    linear_combination ((f.2.2.1 : ℝ) - f.1.2.1) * h0 - ((f.2.1 : ℝ) - f.1.1) * h1

/-- Two crossing edges have one shadow at the known parameters. -/
theorem Crosses.shadow_eq (h : Crosses e f) :
    (1 - crossingParam e f) * (e.1.1 : ℝ) + crossingParam e f * e.2.1 =
        (1 - crossingParam f e) * f.1.1 + crossingParam f e * f.2.1 ∧
      (1 - crossingParam e f) * (e.1.2.1 : ℝ) + crossingParam e f * e.2.2.1 =
        (1 - crossingParam f e) * f.1.2.1 + crossingParam f e * f.2.2.1 := by
  have hd : (crossingDen e f : ℝ) ≠ 0 := Int.cast_ne_zero.2 h.den_ne_zero
  have e' : (crossingDen f e : ℝ) = -crossingDen e f := by
    simp only [crossingDen, cross]
    push_cast
    ring
  simp only [crossingParam, e']
  constructor <;> field_simp <;> simp only [crossingDen, crossingNum, cross] <;> push_cast <;> ring

/-- The heights at a crossing. -/
theorem Crosses.lt_iff_isHigher (h : Crosses e f) :
    ((1 - crossingParam f e) * (f.1.2.2 : ℝ) + crossingParam f e * f.2.2.2 <
        (1 - crossingParam e f) * e.1.2.2 + crossingParam e f * e.2.2.2) ↔ IsHigher e f := by
  have hd : (crossingDen e f : ℝ) ≠ 0 := Int.cast_ne_zero.2 h.den_ne_zero
  have e' : (crossingDen f e : ℝ) = -crossingDen e f := by
    simp only [crossingDen, cross]
    push_cast
    ring
  have key : ((crossingDen e f * ((e.1.2.2 - f.1.2.2) * crossingDen e f +
      crossingNum e f * (e.2.2.2 - e.1.2.2) + crossingNum f e * (f.2.2.2 - f.1.2.2)) : ℤ) : ℝ) =
      (crossingDen e f : ℝ) ^ 2 * (((1 - crossingParam e f) * e.1.2.2 +
        crossingParam e f * e.2.2.2) - ((1 - crossingParam f e) * f.1.2.2 +
        crossingParam f e * f.2.2.2)) := by
    simp only [crossingParam, e']
    field_simp
    push_cast
    ring
  rw [IsHigher, ← Int.cast_pos (R := ℝ), key, mul_pos_iff_of_pos_left (by positivity), sub_pos]

end Shadow

variable {n : ℕ} {s : ℝ} {m : Fin n → ℕ} {u : (i : Fin n) → Fin (m i + 1) → Point}

/-- The vertices in space. -/
noncomputable def vertex (s : ℝ) (u : (i : Fin n) → Fin (m i + 1) → Point) (i : Fin n)
    (a : Fin (m i + 1)) : R3 :=
  point s (u i a)

/-- An edge by its index. -/
def edgeAt (u : (i : Fin n) → Fin (m i + 1) → Point) (p : Σ i : Fin n, Fin (m i + 1)) :
    Point × Point :=
  (u p.1 p.2, u p.1 (p.2 + 1))

theorem polygonPoint_vertex (p : (Σ i : Fin n, Fin (m i + 1)) × ℝ) :
    polygonPoint (vertex s u) p 0 =
        s * ((1 - p.2) * (edgeAt u p.1).1.1 + p.2 * (edgeAt u p.1).2.1) ∧
      polygonPoint (vertex s u) p 1 =
        s * ((1 - p.2) * (edgeAt u p.1).1.2.1 + p.2 * (edgeAt u p.1).2.2.1) ∧
      polygonPoint (vertex s u) p 2 =
        s * ((1 - p.2) * (edgeAt u p.1).1.2.2 + p.2 * (edgeAt u p.1).2.2.2) := by
  obtain ⟨⟨i, a⟩, x⟩ := p
  refine ⟨?_, ?_, ?_⟩ <;> rw [polygonPoint_apply (vertex s u) i a x] <;>
    simp [vertex, edgeAt] <;> ring

theorem polygonShadow_vertex_eq_iff (hs : 0 < s) (p q : (Σ i : Fin n, Fin (m i + 1)) × ℝ) :
    polygonShadow (polygonPoint (vertex s u) p) = polygonShadow (polygonPoint (vertex s u) q) ↔
      (1 - p.2) * ((edgeAt u p.1).1.1 : ℝ) + p.2 * (edgeAt u p.1).2.1 =
          (1 - q.2) * (edgeAt u q.1).1.1 + q.2 * (edgeAt u q.1).2.1 ∧
        (1 - p.2) * ((edgeAt u p.1).1.2.1 : ℝ) + p.2 * (edgeAt u p.1).2.2.1 =
          (1 - q.2) * (edgeAt u q.1).1.2.1 + q.2 * (edgeAt u q.1).2.2.1 := by
  simp only [polygonShadow, Prod.ext_iff, (polygonPoint_vertex p).1, (polygonPoint_vertex p).2.1,
    (polygonPoint_vertex q).1, (polygonPoint_vertex q).2.1, mul_right_inj' hs.ne']

theorem polygonTurn_vertex (e f : Σ i : Fin n, Fin (m i + 1)) :
    polygonTurn (vertex s u) e f = s ^ 2 * (crossingDen (edgeAt u e) (edgeAt u f) : ℤ) := by
  simp only [polygonTurn, vertex, edgeAt, crossingDen, cross]
  simp
  ring

/-- Two different positions with one shadow lie at the crossing of their edges. -/
theorem eq_crossingParam_of_shadow (hs : 0 < s)
    (hhor : ∀ a, (edgeAt u a).1.1 ≠ (edgeAt u a).2.1 ∨ (edgeAt u a).1.2.1 ≠ (edgeAt u a).2.2.1)
    (hmeet : ∀ a b, a ≠ b → Meets (edgeAt u a) (edgeAt u b))
    {p q : (Σ i : Fin n, Fin (m i + 1)) × ℝ} (hp : p.2 ∈ Ico (0 : ℝ) 1)
    (hq : q.2 ∈ Ico (0 : ℝ) 1) (hne : p ≠ q)
    (he : polygonShadow (polygonPoint (vertex s u) p) =
      polygonShadow (polygonPoint (vertex s u) q)) :
    p.1 ≠ q.1 ∧ Crosses (edgeAt u p.1) (edgeAt u q.1) ∧
      p.2 = crossingParam (edgeAt u p.1) (edgeAt u q.1) := by
  obtain ⟨h0, h1⟩ := (polygonShadow_vertex_eq_iff hs p q).1 he
  have h01 : p.1 ≠ q.1 := by
    intro e
    refine hne (Prod.ext e ?_)
    rw [← e] at h0 h1
    rcases hhor p.1 with h | h
    · exact mul_left_cancel₀ (sub_ne_zero.2 (Int.cast_injective.ne h.symm) :
        ((edgeAt u p.1).2.1 : ℝ) - (edgeAt u p.1).1.1 ≠ 0) (by linear_combination h0)
    · exact mul_left_cancel₀ (sub_ne_zero.2 (Int.cast_injective.ne h.symm) :
        ((edgeAt u p.1).2.2.1 : ℝ) - (edgeAt u p.1).1.2.1 ≠ 0) (by linear_combination h1)
  exact ⟨h01, crosses_of_shadow (hhor _) (hhor _) (hmeet _ _ h01) hp hq h0 h1⟩

/-- The linking number of two components of the class of an integer polygonal link. -/
theorem linkingNumber_ofFn (hs : 0 < s) (hu : ∀ i, Function.Injective (u i))
    (hE : PolyLink.Embedded fun i => List.ofFn (vertex s u i))
    (hhor : ∀ a, (edgeAt u a).1.1 ≠ (edgeAt u a).2.1 ∨ (edgeAt u a).1.2.1 ≠ (edgeAt u a).2.2.1)
    (hmeet : ∀ a b, a ≠ b → Meets (edgeAt u a) (edgeAt u b))
    (hdist : ∀ a b c, b ≠ c → Crosses (edgeAt u a) (edgeAt u b) →
      Crosses (edgeAt u a) (edgeAt u c) →
      crossingParam (edgeAt u a) (edgeAt u b) ≠ crossingParam (edgeAt u a) (edgeAt u c))
    {L : Link 𝓘(ℝ, R3) R3 n} (hL : IsRoundedBy (fun i => List.ofFn (vertex s u i)) L)
    {i j : Fin n} (hij : i ≠ j) :
    L.linkingNumber i j =
      ∑ a : Fin (m i + 1), ∑ b : Fin (m j + 1), overSign (edgeAt u ⟨i, a⟩) (edgeAt u ⟨j, b⟩) := by
  classical
  have hvinj : ∀ i, Function.Injective (vertex s u i) := fun i =>
    (point_injective hs).comp (hu i)
  have hv := injOn_polygonPoint hvinj hE
  have hreg : ∀ p ∈ (univ : Set (Σ i : Fin n, Fin (m i + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∀ q ∈ (univ : Set (Σ i : Fin n, Fin (m i + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint (vertex s u) p) = polygonShadow (polygonPoint (vertex s u) q) →
        0 < p.2 ∧ polygonTurn (vertex s u) p.1 q.1 ≠ 0 := by
    intro p hp q hq hne he
    obtain ⟨-, hc, hx⟩ := eq_crossingParam_of_shadow hs hhor hmeet hp.2 hq.2 hne he
    refine ⟨hx ▸ hc.crossingParam_mem.1, ?_⟩
    rw [polygonTurn_vertex]
    exact mul_ne_zero (pow_ne_zero _ hs.ne') (Int.cast_ne_zero.2 hc.den_ne_zero)
  -- a size below which the crossings are on straight parts
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_forall_le_of_finite
    (fun ab : (Σ i : Fin n, Fin (m i + 1)) × Σ i : Fin n, Fin (m i + 1) =>
      if Crosses (edgeAt u ab.1) (edgeAt u ab.2) then
        min (crossingParam (edgeAt u ab.1) (edgeAt u ab.2))
          (1 - crossingParam (edgeAt u ab.1) (edgeAt u ab.2)) else 1) fun ab => by
    split_ifs with h
    · exact lt_min h.crossingParam_mem.1 (by linarith [h.crossingParam_mem.2])
    · exact one_pos
  obtain ⟨ρ, hρ, ε, hε, H⟩ := PD.exists_forall_isotopic_of_isNear_polygonLoop hv
  obtain ⟨r, hr, hrle, M, hM, hnear⟩ := exists_isRounding hv hreg (r₀ := δ / 3) (by positivity) hρ hε
  have hM' : IsRoundedBy (fun i => List.ofFn (vertex s u i)) M :=
    isRoundedBy_ofFn hvinj ⟨ρ, hρ, ε, hε, fun L' hL' => H L' M hL' hnear⟩
  rw [(hL.isotopic hM' hE).linkingNumber_eq]
  have hstraight : ∀ a b, Crosses (edgeAt u a) (edgeAt u b) →
      crossingParam (edgeAt u a) (edgeAt u b) ∈ Ioo (2 * r) (1 - 2 * r) := by
    intro a b h
    have h1 := hδle (a, b)
    simp only [if_pos h, le_min_iff] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hdouble : ∀ {i j : Fin n} {x y : ℝ},
      vertProj (M i (polygonAngle (m i) x)) = vertProj (M j (polygonAngle (m j) y)) →
      polygonPosition m i x ≠ polygonPosition m j y →
      (polygonPosition m i x).1 ≠ (polygonPosition m j y).1 ∧
      Crosses (edgeAt u (polygonPosition m i x).1) (edgeAt u (polygonPosition m j y).1) ∧
      Int.fract x = crossingParam (edgeAt u (polygonPosition m i x).1)
        (edgeAt u (polygonPosition m j y).1) := fun h hne =>
    eq_crossingParam_of_shadow hs hhor hmeet (polygonPosition_mem _ _).2 (polygonPosition_mem _ _).2
      hne (hM.polygonShadow_eq_of_vertProj_eq h hne).2.2
  have htrans : ∀ i j x y, vertProj (M i x) = vertProj (M j y) → ¬ SameParam i j x y →
      LinearIndependent ℝ ![vertProj (deriv (M i) x), vertProj (deriv (M j) y)] := by
    intro i j θ φ h hne
    obtain ⟨x, rfl⟩ : ∃ x, polygonAngle (m i) x = θ := ⟨_, polygonAngle_mul_div (m i) θ⟩
    obtain ⟨y, rfl⟩ : ∃ y, polygonAngle (m j) y = φ := ⟨_, polygonAngle_mul_div (m j) φ⟩
    have hne' : polygonPosition m i x ≠ polygonPosition m j y := fun e =>
      hne (sameParam_polygonAngle_iff.2 e)
    obtain ⟨hx, hy⟩ := hM.fract_mem_of_vertProj_eq h hne'
    obtain ⟨-, hc, -⟩ := hdouble h hne'
    apply linearIndependent_of_planeDet_ne_zero
    rw [(hM.hasDerivAt i (t := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩).deriv,
      (hM.hasDerivAt j (t := y) ⟨by linarith [hy.1], by linarith [hy.2]⟩).deriv,
      planeDet_vertProj_smul_edge (vertex s u) ⟨i, polygonEdgeAt (m i) x⟩
        ⟨j, polygonEdgeAt (m j) y⟩, polygonTurn_vertex]
    exact mul_ne_zero (by positivity) (mul_ne_zero (pow_ne_zero _ hs.ne')
      (Int.cast_ne_zero.2 hc.den_ne_zero))
  have htriple : ∀ i j k x y z, vertProj (M i x) = vertProj (M j y) →
      vertProj (M j y) = vertProj (M k z) →
      SameParam i j x y ∨ SameParam j k y z ∨ SameParam i k x z := by
    intro i j k θ φ ψ h h'
    obtain ⟨x, rfl⟩ : ∃ x, polygonAngle (m i) x = θ := ⟨_, polygonAngle_mul_div (m i) θ⟩
    obtain ⟨y, rfl⟩ : ∃ y, polygonAngle (m j) y = φ := ⟨_, polygonAngle_mul_div (m j) φ⟩
    obtain ⟨z, rfl⟩ : ∃ z, polygonAngle (m k) z = ψ := ⟨_, polygonAngle_mul_div (m k) ψ⟩
    by_contra hcon
    rw [not_or, not_or] at hcon
    obtain ⟨n1, n2, n3⟩ := hcon
    simp only [sameParam_polygonAngle_iff] at n1 n2 n3
    obtain ⟨-, c1, e1⟩ := hdouble h n1
    obtain ⟨-, c3, e3⟩ := hdouble (h.trans h') n3
    obtain ⟨h23, -, -⟩ := hdouble h' n2
    exact hdist _ _ _ h23 c1 c3 (e1.symm.trans e3)
  have hD := PlaneDiagram.isProjectionOf_ofLink M hM.vertProj_deriv_ne htrans htriple
  set D := PlaneDiagram.ofLink M hM.vertProj_deriv_ne htrans htriple with hDdef
  rw [hD.linkingNumber_eq_over hij, ← Finset.sum_product']
  -- positions of the crossings
  set pos : Fin (m i + 1) → Fin (m j + 1) → (Σ i : Fin n, Fin (m i + 1)) × ℝ := fun a b =>
    (⟨i, a⟩, crossingParam (edgeAt u ⟨i, a⟩) (edgeAt u ⟨j, b⟩)) with hpos
  set pos' : Fin (m i + 1) → Fin (m j + 1) → (Σ i : Fin n, Fin (m i + 1)) × ℝ := fun a b =>
    (⟨j, b⟩, crossingParam (edgeAt u ⟨j, b⟩) (edgeAt u ⟨i, a⟩)) with hpos'
  set C := (Finset.univ ×ˢ Finset.univ : Finset (Fin (m i + 1) × Fin (m j + 1))).filter fun ab =>
    Crosses (edgeAt u ⟨i, ab.1⟩) (edgeAt u ⟨j, ab.2⟩) ∧
      IsHigher (edgeAt u ⟨i, ab.1⟩) (edgeAt u ⟨j, ab.2⟩) with hC
  have hat : ∀ a b, Crosses (edgeAt u ⟨i, a⟩) (edgeAt u ⟨j, b⟩) →
      M i (polygonAngle (m i) (polygonPlace (pos a b))) = polygonPoint (vertex s u) (pos a b) ∧
      M j (polygonAngle (m j) (polygonPlace (pos' a b))) = polygonPoint (vertex s u) (pos' a b) ∧
      D i (polygonAngle (m i) (polygonPlace (pos a b))) =
        D j (polygonAngle (m j) (polygonPlace (pos' a b))) := by
    intro a b hc
    have g1 := hstraight _ _ hc
    have g2 := hstraight _ _ hc.symm
    have e1 := hM.apply_polygonPlace (p := pos a b) ⟨by linarith [g1.1], by linarith [g1.2]⟩
    have e2 := hM.apply_polygonPlace (p := pos' a b) ⟨by linarith [g2.1], by linarith [g2.2]⟩
    refine ⟨e1, e2, ?_⟩
    rw [hD.1, hD.1, e1, e2, ← polygonShadow_eq_iff_vertProj_eq, polygonShadow_vertex_eq_iff hs]
    exact hc.shadow_eq
  have hnsame : ∀ x y, ¬ SameParam i j x y := fun x y h => hij h.1
  have hover : ∀ a b, Crosses (edgeAt u ⟨i, a⟩) (edgeAt u ⟨j, b⟩) →
      (D.IsOver i (polygonAngle (m i) (polygonPlace (pos a b))) ↔
        IsHigher (edgeAt u ⟨i, a⟩) (edgeAt u ⟨j, b⟩)) := by
    intro a b hc
    obtain ⟨e1, e2, e3⟩ := hat a b hc
    rw [hD.2 i j _ _ e3 (hnsame _ _), e1, e2, (polygonPoint_vertex (pos a b)).2.2,
      (polygonPoint_vertex (pos' a b)).2.2, mul_lt_mul_iff_right₀ hs]
    exact hc.lt_iff_isHigher
  have hsign : ∀ ab ∈ C, D.localWrithe (vertProj (polygonPoint (vertex s u) (pos ab.1 ab.2))) =
      overSign (edgeAt u ⟨i, ab.1⟩) (edgeAt u ⟨j, ab.2⟩) := by
    rintro ⟨a, b⟩ hab
    obtain ⟨-, hc, hh⟩ := Finset.mem_filter.1 hab
    obtain ⟨e1, e2, e3⟩ := hat a b hc
    have ho := (hover a b hc).2 hh
    have hu' : ¬ D.IsOver j (polygonAngle (m j) (polygonPlace (pos' a b))) := by
      rw [hD.2 j i _ _ e3.symm fun h => hnsame _ _ h.symm]
      exact not_lt.2 ((hD.2 i j _ _ e3 (hnsame _ _)).1 ho).le
    have g1 := hstraight _ _ hc
    have g2 := hstraight _ _ hc.symm
    have d1 := (hM.hasDerivAt_polygonPlace (p := pos a b)
      ⟨by linarith [g1.1], by linarith [g1.2]⟩).deriv
    have d2 := (hM.hasDerivAt_polygonPlace (p := pos' a b)
      ⟨by linarith [g2.1], by linarith [g2.2]⟩).deriv
    have hdet : planeDet (deriv (D i) (polygonAngle (m i) (polygonPlace (pos a b))))
        (deriv (D j) (polygonAngle (m j) (polygonPlace (pos' a b)))) =
        ((m i : ℝ) + 1) / (2 * Real.pi) * (((m j : ℝ) + 1) / (2 * Real.pi)) *
          (s ^ 2 * (crossingDen (edgeAt u ⟨i, a⟩) (edgeAt u ⟨j, b⟩) : ℤ)) := by
      rw [funext (hD.1 i), funext (hD.1 j),
        deriv_vertProj_comp ((M.contDiff i).differentiable (by simp) _),
        deriv_vertProj_comp ((M.contDiff j).differentiable (by simp) _), ← polygonTurn_vertex]
      exact (congrArg₂ (fun p q => planeDet (vertProj p) (vertProj q)) d1 d2).trans
        (planeDet_vertProj_smul_edge (vertex s u) ⟨i, a⟩ ⟨j, b⟩ _ _)
    show D.localWrithe (vertProj (polygonPoint (vertex s u) (pos a b))) = _
    rw [← e1, ← hD.1, overSign, if_pos ⟨hc, hh⟩]
    rcases lt_or_gt_of_ne hc.den_ne_zero with hneg | hpos0
    · rw [if_neg (not_lt.2 hneg.le), D.localWrithe_eq_neg_one e3 ho hu']
      rw [hdet]
      exact mul_neg_of_pos_of_neg (by positivity)
        (mul_neg_of_pos_of_neg (by positivity) (Int.cast_lt_zero.2 hneg))
    · rw [if_pos hpos0, D.localWrithe_eq_one e3 ho hu']
      rw [hdet]
      exact mul_pos (by positivity) (mul_pos (by positivity) (Int.cast_pos.2 hpos0))
  have hbij : Set.BijOn (fun ab : Fin (m i + 1) × Fin (m j + 1) => vertProj (polygonPoint (vertex s u) (pos ab.1 ab.2))) ↑C
      {p | ∃ x y, D i x = p ∧ D j y = p ∧ D.IsOver i x} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b⟩ hab
      obtain ⟨-, hc, hh⟩ := Finset.mem_filter.1 hab
      obtain ⟨e1, -, e3⟩ := hat a b hc
      have e4 : D i (polygonAngle (m i) (polygonPlace (pos a b))) =
          vertProj (polygonPoint (vertex s u) (pos a b)) := by rw [hD.1, e1]
      exact ⟨_, _, e4, e3.symm.trans e4, (hover a b hc).2 hh⟩
    · rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' he
      obtain ⟨-, hc, -⟩ := Finset.mem_filter.1 hab
      obtain ⟨-, hc', -⟩ := Finset.mem_filter.1 hab'
      by_cases hpp : pos a b = pos a' b'
      · obtain rfl : a = a' := eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Prod.fst hpp)).2
        by_cases hbb : b = b'
        · rw [hbb]
        · exact absurd (congrArg Prod.snd hpp)
            (hdist _ _ _ (fun e => hbb (eq_of_heq (Sigma.mk.inj_iff.1 e).2)) hc hc')
      · obtain ⟨-, hcc, hx⟩ := eq_crossingParam_of_shadow hs hhor hmeet
          (Ioo_subset_Ico_self hc.crossingParam_mem) (Ioo_subset_Ico_self hc'.crossingParam_mem)
          hpp ((polygonShadow_eq_iff_vertProj_eq _ _).2 he)
        exact absurd hx (hdist _ _ _ (fun e => hij (congrArg Sigma.fst e).symm) hc hcc)
    · rintro p ⟨θ, φ, h1, h2, ho⟩
      obtain ⟨x, rfl⟩ : ∃ x, polygonAngle (m i) x = θ := ⟨_, polygonAngle_mul_div (m i) θ⟩
      obtain ⟨y, rfl⟩ : ∃ y, polygonAngle (m j) y = φ := ⟨_, polygonAngle_mul_div (m j) φ⟩
      have h12 : vertProj (M i (polygonAngle (m i) x)) = vertProj (M j (polygonAngle (m j) y)) := by
        rw [← hD.1, ← hD.1, h1, h2]
      have hne : polygonPosition m i x ≠ polygonPosition m j y := fun e =>
        hij (congrArg (fun q => q.1.1) e)
      obtain ⟨-, hc, hx⟩ := hdouble h12 hne
      have hp : polygonPosition m i x = pos (polygonEdgeAt (m i) x) (polygonEdgeAt (m j) y) :=
        Prod.ext rfl hx
      have hy : polygonPosition m j y = pos' (polygonEdgeAt (m i) x) (polygonEdgeAt (m j) y) :=
        Prod.ext rfl (hdouble h12.symm hne.symm).2.2
      obtain ⟨f1, f2, -⟩ := hM.polygonShadow_eq_of_vertProj_eq h12 hne
      have hz := (hD.2 i j _ _ (h1.trans h2.symm) (hnsame _ _)).1 ho
      rw [f1, f2, hp, hy, (polygonPoint_vertex (pos _ _)).2.2,
        (polygonPoint_vertex (pos' _ _)).2.2, mul_lt_mul_iff_right₀ hs] at hz
      refine ⟨(polygonEdgeAt (m i) x, polygonEdgeAt (m j) y),
        Finset.mem_coe.2 (Finset.mem_filter.2 ⟨by simp, hc, hc.lt_iff_isHigher.1 hz⟩), ?_⟩
      show vertProj (polygonPoint (vertex s u) (pos _ _)) = p
      rw [← hp, ← f1, ← hD.1, h1]
  rw [← finsum_mem_eq_of_bijOn _ hbij (fun ab hab => (hsign ab (Finset.mem_coe.1 hab)).symm),
    finsum_mem_coe_finset]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun ab hab hnot => ?_
  rw [overSign, if_neg fun h => hnot (Finset.mem_filter.2 ⟨hab, h⟩)]

theorem edgesOf_ofFn {k : ℕ} (w : Fin (k + 1) → Point) :
    edgesOf (List.ofFn w) = List.ofFn fun a => (w a, w (a + 1)) := by
  refine List.ext_getElem (by simp [edgesOf]) fun r h1 h2 => ?_
  simp only [edgesOf, List.getElem_zip, List.getElem_rotate, List.getElem_ofFn, Prod.mk.injEq,
    true_and]
  congr 1
  simp [Fin.ext_iff, Fin.val_add]

/-- The linking number of two components of the class of a checked state. -/
theorem linkingNumber_eq_crossingSum (hs : 0 < s) {S : List (List Point)} (hlen : S.length = n)
    (hS : (polyLink n s S).Embedded) (hG : IsGeneric S) {L : Link 𝓘(ℝ, R3) R3 n}
    (hL : IsRoundedBy (polyLink n s S) L) {i j : Fin n} (hij : i ≠ j) :
    L.linkingNumber i j = crossingSum (S.getD i []) (S.getD j []) := by
  have h3 : ∀ i : Fin n, 3 ≤ (S.getD i []).length := fun i => by
    simpa [polyLink] using hS.three_le i
  have hl : ∀ i : Fin n, (S.getD i []).length - 1 + 1 = (S.getD i []).length := fun i => by
    have := h3 i
    omega
  let u : (i : Fin n) → Fin ((S.getD i []).length - 1 + 1) → Point :=
    fun i a => (S.getD i []).get (a.cast (hl i))
  have hof : ∀ i, List.ofFn (u i) = S.getD i [] := fun i => by
    refine List.ext_getElem (by rw [List.length_ofFn, hl]) fun a h h' => ?_
    rw [List.getElem_ofFn]
    rfl
  have hP : (fun i => List.ofFn (vertex s u i)) = polyLink n s S := funext fun i =>
    List.map_ofFn.symm.trans (congrArg (List.map (point s)) (hof i))
  have hu : ∀ i, Function.Injective (u i) := fun i =>
    List.nodup_ofFn.1 (by rw [hof]; exact List.Nodup.of_map (point s) (hS.nodup i))
  have hmem : ∀ a, edgeAt u a ∈ allEdges S := by
    rintro ⟨i, a⟩
    refine List.mem_flatMap.2 ⟨S.getD i [], ?_, ?_⟩
    · have hi : (i : ℕ) < S.length := hlen ▸ i.isLt
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    · rw [← hof i, edgesOf_ofFn, List.mem_ofFn]
      exact ⟨a, rfl⟩
  have hinj : ∀ a b, edgeAt u a = edgeAt u b → a = b := by
    rintro ⟨i, a⟩ ⟨j, b⟩ e
    have e1 : u i a = u j b := congrArg Prod.fst e
    obtain rfl : i = j := by
      by_contra hne
      refine hS.disjoint i j hne (point s (u i a)) ?_ (e1 ▸ ?_) <;>
        exact List.mem_map_of_mem (List.get_mem _ _)
    rw [hu i e1]
  obtain ⟨hhor, hmeet, hdist⟩ := hG
  rw [linkingNumber_ofFn hs hu (hP.symm ▸ hS) (fun a => hhor _ (hmem a))
    (fun a b hab => (hmeet _ (hmem a) _ (hmem b)).resolve_left fun e => hab (hinj _ _ e.symm))
    (fun a b c hbc hb hc => ?_) (hP.symm ▸ hL) hij]
  · unfold crossingSum
    have hedge : ∀ i : Fin n, edgesOf (S.getD i []) = List.ofFn fun a => (u i a, u i (a + 1)) :=
      fun i => (congrArg edgesOf (hof i)).symm.trans (edgesOf_ofFn (u i))
    rw [hedge i, hedge j, List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Function.comp_apply, List.map_ofFn, List.sum_ofFn]
    rfl
  · intro h
    have : Std.Symm fun f g => crossingNum (edgeAt u a) f * crossingDen (edgeAt u a) g ≠
        crossingNum (edgeAt u a) g * crossingDen (edgeAt u a) f := ⟨fun _ _ h => h.symm⟩
    refine (hdist _ (hmem a)).forall
      (List.mem_filter.2 ⟨hmem b, decide_eq_true hb⟩)
      (List.mem_filter.2 ⟨hmem c, decide_eq_true hc⟩) (fun e => hbc (hinj _ _ e)) ?_
    have h' := (div_eq_div_iff (Int.cast_ne_zero.2 hb.den_ne_zero)
      (Int.cast_ne_zero.2 hc.den_ne_zero)).1 h
    exact_mod_cast h'

/-- The linking number in the 3-sphere of two components of the class of a state. -/
theorem sphereLinkingNumber_eq_crossingSum (hs : 0 < s) {S : List (List Point)}
    (hS : (polyLink n s S).Embedded) {L : Link 𝓘(ℝ, R3) R3 n}
    (hL : IsRoundedBy (polyLink n s S) L) {i j : Fin n} (hij : i ≠ j)
    (hG : IsGeneric [S.getD i [], S.getD j []]) :
    L.toSphere.sphereLinkingNumber i j = crossingSum (S.getD i []) (S.getD j []) := by
  let f : Fin 2 ↪ Fin n := ⟨![i, j], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [hij.symm]⟩
  have hsub := hL.sublink hS f
  rw [← polyLink_comp (S' := [S.getD i [], S.getD j []]) f (fun k => by fin_cases k <;> rfl)] at hsub
  have hE : (polyLink 2 s [S.getD i [], S.getD j []]).Embedded := by
    rw [polyLink_comp (S := S) f (fun k => by fin_cases k <;> rfl)]
    exact ⟨fun k => hS.three_le _, fun k => hS.nodup _,
      fun k l hkl => hS.disjoint _ _ (f.injective.ne hkl),
      fun e ⟨k, he⟩ e' ⟨l, he'⟩ => hS.inter e ⟨f k, he⟩ e' ⟨f l, he'⟩⟩
  have h := linkingNumber_eq_crossingSum (n := 2) hs rfl hE hG hsub (i := 0) (j := 1) (by decide)
  rw [Link.linkingNumber_sublink] at h
  rw [Link.sphereLinkingNumber_toSphere]
  exact h

end Knot.PolygonChain
