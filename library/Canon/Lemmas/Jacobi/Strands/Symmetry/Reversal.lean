/-
The holonomy of a segment travelled backwards.
-/
import Canon.Lemmas.Jacobi.Strands.GroupLike
import Canon.Lemmas.Jacobi.Strands.Symmetry.Affine

/-!
# Going back

Backwards along a segment every connected diagram has the opposite weight.  In the first degree
in which there and back differs from one the difference would add over intervals; as the diagrams
taken one at a time cancel it is also at most quadratic in the mass of the interval.  So going
back gives the inverse holonomy.

## Main results

* `Jacobi.Strands.holonomy_mul_reverse`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Jacobi.Strands

open SlopeSystem (SlopeMap)

variable {t s n : ℕ} (p v : Feet n) (col : Fin s → Fin n) (root : Fin s)
  (D : Diagram (Fin t) (Fin s))

/-- The sign of the parameter is changed. -/
def reverseCoord : Coord t s ≃ₗ[ℝ] Coord t s :=
  LinearEquiv.piCongrRight fun a =>
    LinearEquiv.smulOfNeZero ℝ ℝ (if a = Sum.inr root then -1 else 1) (by split <;> norm_num)

theorem height_reverseCoord (x : Coord t s) (l : Fin s) :
    height root l (reverseCoord root x) = height root l x := by
  rcases eq_or_ne l root with rfl | hl
  · simp [height]
  · simp [height, hl, coordinate, reverseCoord]

theorem edgeMap_reverseCoord (x : Coord t s) (h : HalfEdge (Fin t) (Fin s)) (i : Fin 3) :
    edgeMap p (-v) col root D h i (reverseCoord root x) = edgeMap p v col root D h i x := by
  have key : ∀ a, pointMap p (-v) col root a i (reverseCoord root x) =
      pointMap p v col root a i x := by
    rintro (a | l)
    · simp [pointMap, coordinate, reverseCoord]
    · have hroot : reverseCoord root x (Sum.inr root) = -x (Sum.inr root) := by simp [reverseCoord]
      fin_cases i <;> simp [pointMap, coordinate, height_reverseCoord, hroot]
  simp only [edgeMap, AffineMap.coe_sub, Pi.sub_apply, key]

/-- Going back as a change of configurations that keeps the slopes. -/
def reverseSlopeMap : SlopeMap (system p v col root D) (system p (-v) col root D) where
  map := (reverseCoord root).toAffineEquiv
  slopeMap := LinearEquiv.refl ℝ _
  regular_map x := forall_congr' fun h => by
    rw [LinearEquiv.coe_toAffineEquiv]
    exact not_congr (Eq.congr_left (edgeMap_reverseCoord p v col root D x _ _))
  slope_map x _ := funext fun h => by
    simp only [SlopeSystem.slope, LinearEquiv.refl_apply, LinearEquiv.coe_toAffineEquiv]
    exact congrArg₂ (· / ·) (edgeMap_reverseCoord p v col root D x _ _)
      (edgeMap_reverseCoord p v col root D x _ _)

theorem detMap_reverseSlopeMap : (reverseSlopeMap p v col root D).detMap = -1 := by
  have e : (reverseCoord (t := t) root : Coord t s →ₗ[ℝ] Coord t s) =
      Matrix.toLin' (Matrix.diagonal fun a => if a = Sum.inr root then (-1 : ℝ) else 1) :=
    LinearMap.ext fun x => funext fun a => by simp [reverseCoord, Matrix.mulVec_diagonal]
  change LinearMap.det (reverseCoord (t := t) root : Coord t s →ₗ[ℝ] Coord t s) = -1
  rw [e, LinearMap.det_toLin', Matrix.det_diagonal, Finset.prod_ite_eq' Finset.univ (Sum.inr root),
    if_pos (Finset.mem_univ _)]

theorem pieceDensity_reverse (P : Piece n) (u : Coord P.t (P.s + 1)) :
    pieceDensity p (-v) P u = -pieceDensity p v P u := by
  have e := indicator_weightDensity_map (reverseSlopeMap p v P.col 0 P.graph) (κ := 1)
    (fun x _ => ?_) (fun _ => rfl) (fun x _ => ?_) u
  · rw [detMap_reverseSlopeMap] at e
    simpa [SlopeMap.detSlope, reverseSlopeMap, Real.sign_neg, pieceDensity] using e
  · rw [one_mul, denSignProduct, denSignProduct]
    refine Finset.prod_congr rfl fun h _ => congrArg Real.sign ?_
    exact edgeMap_reverseCoord p v P.col 0 P.graph x _ _
  · simp only [Ordered, reverseSlopeMap, LinearEquiv.coe_toAffineEquiv, height_reverseCoord]

theorem pieceParameter_reverse {P : Piece n} {u : Coord P.t (P.s + 1)}
    (hu : pieceDensity p v P u ≠ 0) :
    pieceParameter p (-v) P u = -pieceParameter p v P u := by
  have e := (reverseSlopeMap p v P.col 0 P.graph).solve_eq
    (mem_admissibleSlopes_univ.1 (mem_of_indicator_ne_zero hu)).1
  simp only [reverseSlopeMap, LinearEquiv.refl_apply, LinearEquiv.coe_toAffineEquiv] at e
  rw [pieceParameter, e, pieceParameter]
  simp [reverseCoord]

/-- A function of the density over the reversed interval. -/
theorem setIntegral_reverse (P : Piece n) (F : ℝ → ℝ) (hF : F 0 = 0) (a b : ℝ) :
    ∫ u in {u | pieceParameter p (-v) P u ∈ Ioo (-b) (-a)}, F (pieceDensity p (-v) P u) =
      ∫ u in {u | pieceParameter p v P u ∈ Ioo a b}, F (-pieceDensity p v P u) := by
  have h₁ : MeasurableSet {u | pieceParameter p (-v) P u ∈ Ioo (-b) (-a)} :=
    (isDensityFamily_piece p (-v)).measurable P measurableSet_Ioo
  have h₂ : MeasurableSet {u | pieceParameter p v P u ∈ Ioo a b} :=
    (isDensityFamily_piece p v).measurable P measurableSet_Ioo
  rw [← integral_indicator h₁, ← integral_indicator h₂]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [indicator_apply, mem_ofPred_eq, pieceDensity_reverse]
  by_cases hu : pieceDensity p v P u = 0
  · simp [hu, hF]
  · refine if_congr ?_ rfl rfl
    simp only [mem_Ioo, pieceParameter_reverse p v hu, neg_lt_neg_iff]
    exact and_comm

theorem iterated_singleton_reverse (P : Piece n) (a b : ℝ) :
    iterated (pieceDensity p (-v)) (pieceParameter p (-v)) [P] (-b) (-a) =
      -iterated (pieceDensity p v) (pieceParameter p v) [P] a b := by
  simp only [iterated, mul_one]
  exact (setIntegral_reverse p v P id rfl a b).trans (integral_neg _)

theorem intervalMass_reverse (P : Piece n) (a b : ℝ) :
    intervalMass (pieceDensity p (-v)) (pieceParameter p (-v)) P (-b) (-a) =
      intervalMass (pieceDensity p v) (pieceParameter p v) P a b := by
  simp only [intervalMass, iterated, mul_one]
  rw [setIntegral_reverse p v P (|·|) abs_zero a b]
  simp

/-- The term of degree `d` of there and back. -/
def roundTrip (d : ℕ) (a b : ℝ) : TangleSpace ℝ (fun _ : Fin n => SiteKind.interval) :=
  GradedCompletion.component _ d (holonomy p v a b * holonomy p (-v) (-b) (-a))

theorem roundTrip_zero (a b : ℝ) : roundTrip p v 0 a b = 1 := by
  rw [roundTrip, GradedCompletion.component_mul]
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, component_holonomy,
    holonomyTerm_zero, one_mul]

theorem roundTrip_add {d : ℕ} (hd : d ≠ 0)
    (hlow : ∀ e < d, ∀ a b, a ≤ b → roundTrip p v e a b = if e = 0 then 1 else 0)
    {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    roundTrip p v d a b = roundTrip p v d a c + roundTrip p v d c b := by
  set H := holonomy p v a c
  set G := holonomy p v c b * holonomy p (-v) (-b) (-c)
  set R := holonomy p (-v) (-c) (-a)
  have hsplit : holonomy p v a b * holonomy p (-v) (-b) (-a) = H * R + H * (G - 1) * R := by
    rw [← holonomy_mul p v hac hcb, ← holonomy_mul p (-v) (neg_le_neg hcb) (neg_le_neg hac)]
    simp only [H, G, R, mul_sub, sub_mul, mul_one, add_sub_cancel, mul_assoc]
  have hE : ∀ e ≤ d, GradedCompletion.component _ e (G - 1) =
      if e = d then roundTrip p v d c b else 0 := fun e he => by
    rw [map_sub, GradedCompletion.component_one]
    rcases eq_or_ne e d with rfl | hne
    · rw [if_neg hd, sub_zero, if_pos rfl]
      rfl
    · rw [if_neg hne]
      exact sub_eq_zero.2 (hlow e (lt_of_le_of_ne he hne) c b hcb)
  rw [roundTrip, hsplit, map_add]
  refine congrArg (roundTrip p v d a c + ·) ?_
  rw [GradedCompletion.component_mul, Finset.sum_eq_single (d, 0)]
  · rw [GradedCompletion.component_mul, Finset.sum_eq_single (0, d)]
    · simp only [H, R, component_holonomy, holonomyTerm_zero, one_mul, mul_one, hE d le_rfl,
        if_pos]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      rw [hE _ (by omega), if_neg (fun h => hne (Prod.ext (by simp; omega) (by simpa using h))),
        mul_zero]
    · simp
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    rw [GradedCompletion.component_mul, Finset.sum_eq_zero, zero_mul]
    intro y hy
    rw [Finset.mem_antidiagonal] at hy
    rw [hE _ (by omega), if_neg (fun h => hne (Prod.ext (by simp; omega) (by simp; omega))),
      mul_zero]
  · simp

/-- The mass is quadratic on there and back. -/
theorem exists_roundTrip_bound
    (φ : Module.Dual ℝ (TangleSpace ℝ (fun _ : Fin n => SiteKind.interval))) {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, ∀ a b, |φ (roundTrip p v d a b)| ≤ C * totalMass p v d a b ^ 2 := by
  set S : ℕ → Finset (List (Piece n)) := fun e => (finite_pieceLists (n := n) e).toFinset
  set c := (1 + fullMass p v d) ^ d
  set it := iterated (pieceDensity p v) (pieceParameter p v)
  set it' := iterated (pieceDensity p (-v)) (pieceParameter p (-v))
  set β : List (Piece n) → List (Piece n) → ℝ := fun L M =>
    φ ((L.map Piece.value).prod * (M.map Piece.value).prod)
  set K := ((Finset.antidiagonal d).filter fun x => x.1 ≠ 0 ∧ x.2 ≠ 0)
  refine ⟨c * (∑ L ∈ S d, |φ (L.map Piece.value).prod| * 2) +
    c * ∑ x ∈ K, ∑ L ∈ S x.1, ∑ M ∈ S x.2, |β L M|, fun a b => ?_⟩
  have hmass : ∀ L : List (Piece n), |it L a b| ≤
      (L.map fun P => intervalMass (pieceDensity p v) (pieceParameter p v) P a b).prod :=
    fun L => abs_iterated_le_intervalMass (isDensityFamily_piece p v) L a b
  have hmass' : ∀ L : List (Piece n), |it' L (-b) (-a)| ≤
      (L.map fun P => intervalMass (pieceDensity p v) (pieceParameter p v) P a b).prod :=
    fun L => (abs_iterated_le_intervalMass (isDensityFamily_piece p (-v)) L _ _).trans_eq
      (by simp only [intervalMass_reverse])
  have hmem : ∀ e L, L ∈ S e → L.length ≤ e ∧ (∀ P ∈ L, P.degree ≤ e) ∧ (0 < e → 1 ≤ L.length) :=
    fun e L hL => by
      have hsum : (L.map Piece.degree).sum = e := by simpa [S] using hL
      subst hsum
      have := List.card_nsmul_le_sum (L.map Piece.degree) 1 fun x hx => by
        obtain ⟨P, -, rfl⟩ := List.mem_map.1 hx
        exact P.degree_pos
      simp at this
      refine ⟨this, fun P hP => List.le_sum_of_mem (List.mem_map_of_mem hP), fun h => ?_⟩
      cases L with
      | nil => simp at h
      | cons => simp
  have hquad : ∀ L : List (Piece n), (∀ P ∈ L, P.degree ≤ d) → 2 ≤ L.length → L.length ≤ d →
      (L.map fun P => intervalMass (pieceDensity p v) (pieceParameter p v) P a b).prod ≤
        c * totalMass p v d a b ^ 2 := fun L h1 h2 h3 =>
    (prod_intervalMass_le_sq p v h1 h2 h3 a b).trans_eq (mul_comm _ _)
  have hterm : φ (roundTrip p v d a b) =
      (∑ L ∈ S d, (it L a b + it' L (-b) (-a)) * φ (L.map Piece.value).prod) +
        ∑ x ∈ K, ∑ L ∈ S x.1, ∑ M ∈ S x.2, it L a b * it' M (-b) (-a) * β L M := by
    have hsplit : Finset.antidiagonal d = insert (0, d) (insert (d, 0) K) := by
      ext ⟨i, j⟩
      simp only [K, Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_filter, Prod.mk.injEq]
      omega
    rw [roundTrip, GradedCompletion.component_mul, hsplit, Finset.sum_insert (by simp [K]; omega),
      Finset.sum_insert (by simp [K])]
    simp only [component_holonomy, holonomyTerm_zero, one_mul, mul_one, map_add, map_sum]
    simp only [holonomyTerm, Finset.sum_mul_sum, map_sum, map_smul, smul_mul_smul_comm, smul_eq_mul,
      add_mul, Finset.sum_add_distrib, β, it, it', S]
    ring
  rw [hterm, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Finset.mul_sum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun L hL => ?_)
    obtain ⟨h1, h2, h3⟩ := hmem d L hL
    rw [abs_mul]
    rcases le_or_gt 2 L.length with hlen | hlen
    · calc _ ≤ (c * totalMass p v d a b ^ 2 + c * totalMass p v d a b ^ 2) *
            |φ (L.map Piece.value).prod| :=
          mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add
            ((hmass L).trans (hquad L h2 hlen h1)) ((hmass' L).trans (hquad L h2 hlen h1))))
            (abs_nonneg _)
        _ = _ := by ring
    · match L, hlen, h3 hd with
      | [P], _, _ =>
        have : it [P] a b + it' [P] (-b) (-a) = 0 := by
          simp only [it, it', iterated_singleton_reverse, add_neg_cancel]
        rw [this, abs_zero, zero_mul]
        have : 0 ≤ c := pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun Q _ =>
          integral_nonneg fun u => abs_nonneg _)) _
        positivity
  · rw [Finset.mul_sum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
    simp only [K, Finset.mem_filter, Finset.mem_antidiagonal] at hx
    rw [Finset.mul_sum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun L hL => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun M hM => ?_)
    obtain ⟨l1, l2, l3⟩ := hmem _ L hL
    obtain ⟨m1, m2, m3⟩ := hmem _ M hM
    have hLM : |it L a b| * |it' M (-b) (-a)| ≤ c * totalMass p v d a b ^ 2 := by
      refine (mul_le_mul (hmass L) (hmass' M) (abs_nonneg _) (List.prod_nonneg fun z hz => by
        obtain ⟨P, -, rfl⟩ := List.mem_map.1 hz
        exact intervalMass_nonneg P a b)).trans ?_
      rw [← List.prod_append, ← List.map_append]
      refine hquad _ (fun P hP => ?_) ?_ ?_
      · rcases List.mem_append.1 hP with h | h
        · exact (l2 P h).trans (by omega)
        · exact (m2 P h).trans (by omega)
      · have := l3 (by omega)
        have := m3 (by omega)
        simp only [List.length_append]
        omega
      · simp only [List.length_append]
        omega
    rw [abs_mul, abs_mul]
    calc _ ≤ c * totalMass p v d a b ^ 2 * |β L M| :=
          mul_le_mul_of_nonneg_right hLM (abs_nonneg _)
      _ = _ := by ring

/-- **Going back gives the inverse.** -/
theorem holonomy_mul_reverse {a b : ℝ} (hab : a ≤ b) :
    holonomy p v a b * holonomy p (-v) (-b) (-a) = 1 := by
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_one]
  suffices h : ∀ a b, a ≤ b → roundTrip p v d a b = if d = 0 then 1 else 0 from h a b hab
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b hab
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [roundTrip_zero, if_pos rfl]
    rw [if_neg hd.ne']
    refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ => ?_
    obtain ⟨C, hC⟩ := exists_roundTrip_bound p v φ hd
    exact eq_zero_of_additive_of_le_sq (D := fun a b => φ (roundTrip p v d a b))
      (M := totalMass p v d)
      (fun a c b hac hcb => by
        rw [← map_add, roundTrip_add p v hd.ne' ih hac hcb])
      (fun _ _ _ => totalMass_add p v d) (fun a b _ => totalMass_nonneg p v d a b)
      (fun a => (continuous_totalMass p v d).comp (continuous_const.prodMk continuous_id))
      (fun a b _ => hC a b) hab

end Jacobi.Strands

end
