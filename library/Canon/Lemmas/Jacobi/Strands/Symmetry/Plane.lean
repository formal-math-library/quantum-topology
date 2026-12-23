/-
The holonomy under rotations and reflections of the plane of the feet.
-/
import Canon.Lemmas.Jacobi.Strands.Symmetry.Affine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Rotations and reflections of the feet

An orthogonal map of the plane of determinant `κ` acts on the configurations through the trivalent
vertices and on the slopes edge by edge, with determinants `κ ^ t` and `κ ^ E`.  So it multiplies
the term of degree `d` of the holonomy by `κ ^ d`: rotations keep the holonomy, and the reflection
in a line through all the feet kills the terms of odd degree.

## Main definitions

* `Jacobi.Strands.pairMap`: the same orthogonal map on disjoint pairs of coordinates.
* `Jacobi.Strands.planeMap`: an orthogonal map of the plane.

## Main results

* `Jacobi.Strands.det_pairMap`
* `Jacobi.Strands.holonomyTerm_planeMap`
* `Jacobi.Strands.holonomyTerm_eq_zero_of_odd`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Real

noncomputable section

namespace Jacobi.Strands

open SlopeSystem (SlopeMap)

section PairMap

variable {H : Type*} [DecidableEq H] (A : Finset H) (q : H → H)

/-- The orthogonal map of angle `θ` and determinant `κ` on each pair `(h, q h)`, `h ∈ A`. -/
def pairMap (θ κ : ℝ) : (H → ℝ) →ₗ[ℝ] (H → ℝ) where
  toFun x h := if h ∈ A then cos θ * x h - κ * sin θ * x (q h)
    else if q h ∈ A then sin θ * x (q h) + κ * cos θ * x h else x h
  map_add' x y := funext fun h => by
    simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := funext fun h => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem pairMap_apply (θ κ : ℝ) (x : H → ℝ) (h : H) :
    pairMap A q θ κ x h = if h ∈ A then cos θ * x h - κ * sin θ * x (q h)
      else if q h ∈ A then sin θ * x (q h) + κ * cos θ * x h else x h := rfl

variable {A q} (hq : Function.Involutive q) (hA : ∀ h ∈ A, q h ∉ A)
include hq hA

theorem pairMap_comp (θ φ : ℝ) {κ κ' : ℝ} (hκ : κ = 1 ∨ κ = -1) :
    pairMap A q θ κ ∘ₗ pairMap A q φ κ' = pairMap A q (θ + κ * φ) (κ * κ') := by
  refine LinearMap.ext fun x => funext fun h => ?_
  simp only [LinearMap.comp_apply, pairMap_apply, hq h]
  by_cases h1 : h ∈ A
  · simp only [h1, hA h h1, if_true, if_false, cos_add, sin_add]
    rcases hκ with rfl | rfl <;>
      simp only [neg_mul, one_mul, cos_neg, sin_neg] <;> ring
  · by_cases h2 : q h ∈ A
    · simp only [h1, h2, if_true, if_false, cos_add, sin_add]
      rcases hκ with rfl | rfl <;>
        simp only [neg_mul, one_mul, cos_neg, sin_neg] <;> ring
    · simp [h1, h2]

omit hq hA in
theorem pairMap_zero_one : pairMap A q 0 1 = LinearMap.id :=
  LinearMap.ext fun x => funext fun h => by simp [pairMap_apply]

variable [Fintype H]

/-- The determinant is that of the plane to the number of pairs. -/
theorem det_pairMap (θ κ : ℝ) :
    LinearMap.det (pairMap A q θ κ) = κ ^ A.card := by
  have hd : ∀ κ : ℝ, LinearMap.det (pairMap A q 0 κ) = κ ^ A.card := fun κ => by
    have e : pairMap A q 0 κ =
        Matrix.toLin' (Matrix.diagonal fun h => if q h ∈ A then κ else 1) :=
      LinearMap.ext fun x => funext fun h => by
        simp only [pairMap_apply, Matrix.toLin'_apply, Matrix.mulVec_diagonal, cos_zero, sin_zero]
        by_cases h1 : h ∈ A
        · simp [h1, hA h h1]
        · by_cases h2 : q h ∈ A <;> simp [h1, h2]
    rw [e, LinearMap.det_toLin', Matrix.det_diagonal, Finset.prod_ite, Finset.prod_const_one,
      mul_one, Finset.prod_const]
    congr 1
    exact Finset.card_bij' (fun h _ => q h) (fun h _ => q h) (fun h hh => (Finset.mem_filter.1 hh).2)
      (fun h hh => Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [hq h]⟩)
      (fun h _ => hq h) (fun h _ => hq h)
  have hrot : ∀ φ : ℝ, LinearMap.det (pairMap A q φ 1) = 1 := fun φ => by
    have h1 : ∀ φ : ℝ, LinearMap.det (pairMap A q φ 1) * LinearMap.det (pairMap A q (-φ) 1) = 1 :=
      fun φ => by
        rw [← LinearMap.det_comp, pairMap_comp hq hA φ (-φ) (Or.inl rfl), one_mul, one_mul,
          add_neg_cancel, pairMap_zero_one, LinearMap.det_id]
    have h2 : ∀ φ : ℝ, LinearMap.det (pairMap A q (-φ) 1) = LinearMap.det (pairMap A q φ 1) :=
      fun φ => by
        have e : pairMap A q 0 (-1) ∘ₗ (pairMap A q φ 1 ∘ₗ pairMap A q 0 (-1)) =
            pairMap A q (-φ) 1 := by
          rw [pairMap_comp hq hA φ 0 (Or.inl rfl), pairMap_comp hq hA _ _ (Or.inr rfl)]
          congr 1 <;> ring
        rw [← e, LinearMap.det_comp, LinearMap.det_comp, hd]
        have : ((-1 : ℝ) ^ A.card) * (-1) ^ A.card = 1 := by rw [← mul_pow]; norm_num
        linear_combination LinearMap.det (pairMap A q φ 1) * this
    have h3 : 0 ≤ LinearMap.det (pairMap A q φ 1) := by
      have e := pairMap_comp hq hA (φ / 2) (φ / 2) (κ := 1) (κ' := 1) (Or.inl rfl)
      rw [one_mul, one_mul, add_halves] at e
      rw [← e, LinearMap.det_comp]
      exact mul_self_nonneg _
    have h4 := h1 φ
    rw [h2] at h4
    nlinarith
  have e := pairMap_comp hq hA θ 0 (κ := 1) (κ' := κ) (Or.inl rfl)
  rw [one_mul, one_mul, add_zero] at e
  rw [← e, LinearMap.det_comp, hrot, hd, one_mul]

/-- The map as an equivalence. -/
def pairEquiv (θ : ℝ) {κ : ℝ} (hκ : κ = 1 ∨ κ = -1) : (H → ℝ) ≃ₗ[ℝ] (H → ℝ) :=
  LinearEquiv.ofLinearMap (pairMap A q θ κ) (pairMap A q (-(κ * θ)) κ)
    (by
      rw [pairMap_comp hq hA _ _ hκ, show θ + κ * -(κ * θ) = 0 by
        rcases hκ with rfl | rfl <;> ring, show κ * κ = 1 by rcases hκ with rfl | rfl <;> ring,
        pairMap_zero_one])
    (by
      rw [pairMap_comp hq hA _ _ hκ, show -(κ * θ) + κ * θ = 0 by ring,
        show κ * κ = 1 by rcases hκ with rfl | rfl <;> ring, pairMap_zero_one])

end PairMap

variable {n t s : ℕ}

/-- The orthogonal map of the plane of angle `θ` and determinant `κ`. -/
def planeMap (θ κ : ℝ) (c : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![cos θ * c 0 - κ * sin θ * c 1, sin θ * c 0 + κ * cos θ * c 1]

/-- The first two coordinates of each trivalent vertex, exchanged. -/
def swapHorizontal : HalfEdge (Fin t) (Fin s) → HalfEdge (Fin t) (Fin s) :=
  Sum.map (fun a => (a.1, Equiv.swap 0 1 a.2)) id

/-- The first coordinate of each trivalent vertex. -/
def firstSlots : Finset (HalfEdge (Fin t) (Fin s)) :=
  Finset.univ.image fun a : Fin t => Sum.inl (a, 0)

theorem swapHorizontal_involutive :
    Function.Involutive (swapHorizontal (t := t) (s := s)) := by
  rintro (⟨a, i⟩ | l) <;> simp [swapHorizontal]

theorem swapHorizontal_firstSlots :
    ∀ h ∈ (firstSlots : Finset (HalfEdge (Fin t) (Fin s))), swapHorizontal h ∉ firstSlots := by
  rintro h hh
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hh
  simp [firstSlots, swapHorizontal]

variable {θ κ : ℝ} (hκ : κ = 1 ∨ κ = -1) {p v : Feet n} {col : Fin s → Fin n} {root : Fin s}
  {D : Diagram (Fin t) (Fin s)}

/-- The change of configurations. -/
def planeCoord (θ : ℝ) : Coord t s ≃ₗ[ℝ] Coord t s :=
  pairEquiv swapHorizontal_involutive swapHorizontal_firstSlots θ hκ

theorem height_planeCoord (x : Coord t s) (l : Fin s) :
    height root l (planeCoord hκ θ x) = height root l x := by
  rcases eq_or_ne l root with rfl | hl
  · simp [height]
  · simp [height, hl, coordinate, planeCoord, pairEquiv, pairMap_apply, firstSlots, swapHorizontal]

theorem pointMap_planeCoord (x : Coord t s) (a : Fin t ⊕ Fin s) :
    (pointMap (fun i => planeMap θ κ (p i)) (fun i => planeMap θ κ (v i)) col root a 0
        (planeCoord hκ θ x) =
      cos θ * pointMap p v col root a 0 x - κ * sin θ * pointMap p v col root a 1 x) ∧
    (pointMap (fun i => planeMap θ κ (p i)) (fun i => planeMap θ κ (v i)) col root a 1
        (planeCoord hκ θ x) =
      sin θ * pointMap p v col root a 0 x + κ * cos θ * pointMap p v col root a 1 x) ∧
    pointMap (fun i => planeMap θ κ (p i)) (fun i => planeMap θ κ (v i)) col root a 2
        (planeCoord hκ θ x) = pointMap p v col root a 2 x := by
  rcases a with a | l
  · simp [pointMap, coordinate, planeCoord, pairEquiv, pairMap_apply, firstSlots, swapHorizontal,
      Equiv.swap_apply_of_ne_of_ne]
  · have hroot : planeCoord hκ θ x (Sum.inr root) = x (Sum.inr root) := by
      simp [planeCoord, pairEquiv, pairMap_apply, firstSlots, swapHorizontal]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [pointMap, coordinate, planeMap, hroot, height_planeCoord] <;> ring

theorem edgeMap_planeCoord (x : Coord t s) (b : HalfEdge (Fin t) (Fin s)) :
    (edgeMap (fun i => planeMap θ κ (p i)) (fun i => planeMap θ κ (v i)) col root D b 0
        (planeCoord hκ θ x) =
      cos θ * edgeMap p v col root D b 0 x - κ * sin θ * edgeMap p v col root D b 1 x) ∧
    (edgeMap (fun i => planeMap θ κ (p i)) (fun i => planeMap θ κ (v i)) col root D b 1
        (planeCoord hκ θ x) =
      sin θ * edgeMap p v col root D b 0 x + κ * cos θ * edgeMap p v col root D b 1 x) ∧
    edgeMap (fun i => planeMap θ κ (p i)) (fun i => planeMap θ κ (v i)) col root D b 2
        (planeCoord hκ θ x) = edgeMap p v col root D b 2 x := by
  obtain ⟨a0, a1, a2⟩ := pointMap_planeCoord (θ := θ) hκ (p := p) (v := v) (col := col)
    (root := root) x (Diagram.vertexOf (D.pair b))
  obtain ⟨b0, b1, b2⟩ := pointMap_planeCoord (θ := θ) hκ (p := p) (v := v) (col := col)
    (root := root) x (Diagram.vertexOf b)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [edgeMap, AffineMap.coe_sub, Pi.sub_apply]
  · rw [a0, b0]; ring
  · rw [a1, b1]; ring
  · rw [a2, b2]

theorem den_planeCoord (x : Coord t s) (b : HalfEdge (Fin t) (Fin s)) :
    (system (fun i => planeMap θ κ (p i)) (fun i => planeMap θ κ (v i)) col root D).den b
      (planeCoord hκ θ x) = (system p v col root D).den b x :=
  (edgeMap_planeCoord hκ x _).2.2

/-- The change of configurations and of slopes. -/
def planeSlopeMap (θ : ℝ) : SlopeMap (system p v col root D)
    (system (fun i => planeMap θ κ (p i)) (fun i => planeMap θ κ (v i)) col root D) where
  map := (planeCoord hκ θ).toAffineEquiv
  slopeMap := pairEquiv D.pair_pair
    (fun h hh => (Invariance.isEdgeDirection_edgeTails D h).1 hh) θ hκ
  regular_map x := forall_congr' fun b => by
    rw [LinearEquiv.coe_toAffineEquiv, den_planeCoord]
  slope_map x _ := funext fun b => by
    have hT := Invariance.isEdgeDirection_edgeTails D
    simp only [LinearEquiv.coe_toAffineEquiv, SlopeSystem.slope, den_planeCoord, pairEquiv,
      LinearEquiv.coe_ofLinearMap, pairMap_apply]
    by_cases hb : b ∈ D.edgeTails
    · have e := (edgeMap_planeCoord (θ := θ) hκ (p := p) (v := v) (col := col) (root := root)
        (D := D) x b).1
      have hb' := (hT b).1 hb
      simp [system, tailOf, hb, hb', D.pair_pair, e]
      ring
    · have hb' : D.pair b ∈ D.edgeTails := not_not.1 (mt (hT b).2 hb)
      have e := (edgeMap_planeCoord (θ := θ) hκ (p := p) (v := v) (col := col) (root := root)
        (D := D) x (D.pair b)).2.1
      simp [system, tailOf, hb, hb', e]
      ring

theorem detSlope_planeSlopeMap : (planeSlopeMap hκ θ (p := p) (v := v) (col := col)
    (root := root) (D := D)).detSlope = κ ^ D.edgeTails.card :=
  det_pairMap D.pair_pair (fun h hh => (Invariance.isEdgeDirection_edgeTails D h).1 hh) θ κ

theorem detMap_planeSlopeMap : (planeSlopeMap hκ θ (p := p) (v := v) (col := col)
    (root := root) (D := D)).detMap = κ ^ t := by
  refine (det_pairMap (A := (firstSlots : Finset (HalfEdge (Fin t) (Fin s))))
    swapHorizontal_involutive swapHorizontal_firstSlots θ κ).trans ?_
  rw [firstSlots, Finset.card_image_of_injective _ fun a b h => by simpa using h,
    Finset.card_univ, Fintype.card_fin]

include hκ in
theorem indicator_weightDensity_planeMap (u : Coord t s) :
    (admissibleSlopes (fun i => planeMap θ κ (p i)) (fun i => planeMap θ κ (v i))
        col root D univ).indicator
      (weightDensity (fun i => planeMap θ κ (p i)) (fun i => planeMap θ κ (v i)) col root D)
      ((planeSlopeMap hκ θ (p := p) (v := v) (col := col) (root := root) (D := D)).slopeMap u) =
      κ ^ (t + D.edgeTails.card) *
        (admissibleSlopes p v col root D univ).indicator (weightDensity p v col root D) u := by
  set M := planeSlopeMap hκ θ (p := p) (v := v) (col := col) (root := root) (D := D) with hM
  have hT := Invariance.isEdgeDirection_edgeTails D
  have hG : M.detSlope = κ ^ D.edgeTails.card := detSlope_planeSlopeMap hκ
  have hF : M.detMap = κ ^ t := detMap_planeSlopeMap hκ
  rw [indicator_weightDensity_map M (κ := 1) (fun x _ => ?_) (fun u => ?_) (fun x _ => ?_) u,
    hG, hF, mul_one]
  · congr 1
    rcases hκ with rfl | rfl
    · simp
    · rw [pow_add]
      rcases neg_one_pow_eq_or ℝ t with e | e <;>
        rcases neg_one_pow_eq_or ℝ D.edgeTails.card with e' | e' <;>
        simp [e, e', Real.sign_neg]
  · rw [one_mul]
    simp only [denSignProduct, hM, planeSlopeMap, LinearEquiv.coe_toAffineEquiv, den_planeCoord]
  · refine Finset.prod_congr rfl fun h hh => ?_
    have e : cos θ ^ 2 + sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have eκ : κ ^ 2 = 1 := by rcases hκ with rfl | rfl <;> ring
    have key : (cos θ * u h - κ * sin θ * u (D.pair h)) ^ 2 +
        (sin θ * u h + κ * cos θ * u (D.pair h)) ^ 2 = u h ^ 2 + u (D.pair h) ^ 2 := by
      linear_combination (u h ^ 2 + κ ^ 2 * u (D.pair h) ^ 2) * e + u (D.pair h) ^ 2 * eκ
    simp only [hM, planeSlopeMap, pairEquiv, LinearEquiv.coe_ofLinearMap, pairMap_apply, hh,
      (hT h).1 hh, if_true, if_false, D.pair_pair, hemisphereDensity, add_assoc, key]
  · simp only [Ordered, hM, planeSlopeMap, LinearEquiv.coe_toAffineEquiv, height_planeCoord]

/-- **Rotations keep the holonomy and reflections change the sign of the odd degrees.** -/
theorem holonomyTerm_planeMap (hκ : κ = 1 ∨ κ = -1) (θ : ℝ) (p v : Feet n) (d : ℕ) (a b : ℝ) :
    holonomyTerm (fun i => planeMap θ κ (p i)) (fun i => planeMap θ κ (v i)) d a b =
      κ ^ d • holonomyTerm p v d a b := by
  have hκ2 : κ * κ = 1 := by rcases hκ with rfl | rfl <;> ring
  have hG : ∀ P : Piece n,
      |(planeSlopeMap hκ θ (p := p) (v := v) (col := P.col) (root := 0)
        (D := P.graph)).detSlope| = 1 := fun P => by
    rw [detSlope_planeSlopeMap hκ, abs_pow,
      show |κ| = 1 by rcases hκ with rfl | rfl <;> simp, one_pow]
  have hdeg : ∀ P : Piece n, κ ^ (P.t + P.graph.edgeTails.card) = κ ^ P.degree := fun P => by
    have h2 : 2 * P.graph.edgeTails.card = 3 * P.t + (P.s + 1) := by
      have h := prod_eq_prod_tails P.graph.pair_pair
        (Invariance.isEdgeDirection_edgeTails P.graph) fun _ => (2 : ℝ)
      simp only [Finset.prod_const, Finset.card_univ, HalfEdge, Fintype.card_sum,
        Fintype.card_prod, Fintype.card_fin] at h
      rw [← sq, ← pow_mul] at h
      have := pow_right_injective₀ (by norm_num) (by norm_num) h
      omega
    have h3 := P.two_mul_degree
    rw [show P.t + P.graph.edgeTails.card = P.degree + 2 * P.t by omega, pow_add, pow_mul, sq,
      hκ2, one_pow, mul_one]
  rw [holonomyTerm, holonomyTerm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun L hL => ?_
  rw [Set.Finite.mem_toFinset, mem_ofPred_eq] at hL
  have e := iterated_map (isDensityFamily_piece p v)
    (isDensityFamily_piece (fun i => planeMap θ κ (p i)) fun i => planeMap θ κ (v i)) id
    (fun P => slopeEquiv (planeSlopeMap hκ θ (p := p) (v := v) (col := P.col) (root := 0)
      (D := P.graph)))
    (fun P => (planeSlopeMap hκ θ (p := p) (v := v) (col := P.col) (root := 0)
      (D := P.graph)).measurePreserving (hG P))
    (fun P => κ ^ P.degree)
    (fun P u => (indicator_weightDensity_planeMap hκ u).trans
      (congrArg (· * pieceDensity p v P u) (hdeg P)))
    one_pos (c₀ := 0) (fun P u hu => ?_) L a b
  · have hprod : (L.map fun P => κ ^ P.degree).prod = κ ^ d := by
      rw [← hL]; clear hL e
      induction L with
      | nil => simp
      | cons P L ih => simp [ih, pow_add]
    rw [hprod, List.map_id, one_mul, one_mul, add_zero, add_zero] at e
    rw [e, mul_smul]
  · rw [one_mul, add_zero]
    refine (congrFun ((planeSlopeMap hκ θ).solve_eq
      (mem_admissibleSlopes_univ.1 (mem_of_indicator_ne_zero hu)).1) _).trans ?_
    simp [pieceParameter, planeSlopeMap, planeCoord, pairEquiv, pairMap_apply, firstSlots,
      swapHorizontal]

/-- **With all feet on one line through the origin the terms of odd degree vanish.** -/
theorem holonomyTerm_eq_zero_of_odd {p v : Feet n} (hp : ∀ i, p i 1 = 0) (hv : ∀ i, v i 1 = 0)
    {d : ℕ} (hd : Odd d) (a b : ℝ) : holonomyTerm p v d a b = 0 := by
  have h := holonomyTerm_planeMap (κ := -1) (Or.inr rfl) 0 p v d a b
  have e : ∀ w : Feet n, (∀ i, w i 1 = 0) → (fun i => planeMap 0 (-1) (w i)) = w := fun w hw => by
    funext i j
    fin_cases j <;> simp [planeMap, hw]
  rw [e p hp, e v hv, hd.neg_one_pow, neg_one_smul] at h
  have h2 : (2 : ℝ) • holonomyTerm p v d a b = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

end Jacobi.Strands

end
