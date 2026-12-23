/-
Capping the pants times the circle by three solid tori: the projection of the chains.
-/
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.Polynomial
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.Product

/-!
# Solid tori cut by two meridian discs

To the cells of the pants times a polygon each solid torus adds two discs and the two balls
between them.  Whatever the meridians are, as soon as the first one of the torus `i` goes `qᵢ`
times along the boundary circle and `pᵢ` times along the fibre, the cells project onto the complex
of one disc and one ball with boundary `-(pᵢ Cᵢ - dᵢ Nᵢ)` on the loop and `Pᵢ ^ cᵢ - 1` on the
disc.

* `Gauge.SeifertTorsion.cappedTwo`, `Gauge.SeifertTorsion.cappedThree`: the boundaries.
* `Gauge.SeifertTorsion.IsCapping`: what is used about the meridians and the bands between them.
* `Gauge.SeifertTorsion.IsCapping.exists_projection`: the projection.
-/

open Matrix Polynomial

namespace Gauge.SeifertTorsion

/-- The two discs or the two balls of each solid torus. -/
abbrev Cap : Type := Fin 3 × Bool

variable {n m : ℕ} {a : Fin 3 → Fin 3 → ℝ}

/-- The boundary of the cells of dimension `2` of the capped space. -/
def cappedTwo (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (mid : Fin (n + 1))
    (γ : Matrix (ProductEdge n m) Cap (Matrix (Fin 3) (Fin 3) ℝ)) :
    Matrix (ProductEdge n m) (ProductFace n m ⊕ Cap) (Matrix (Fin 3) (Fin 3) ℝ) :=
  fromCols (productBoundaryTwo P mid m) γ

/-- The discs in the boundary of the balls: the first ball runs from the first disc to the second
one and the second ball from there to the first one, with the lifts given by the exponents. -/
def ballBoundary (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3 → Fin 4 → ℕ) :
    Matrix Cap Cap (Matrix (Fin 3) (Fin 3) ℝ) :=
  of fun x y => if x.1 = y.1 then
    (if y.2 then (if x.2 then -P y.1 ^ k y.1 3 else P y.1 ^ k y.1 2)
      else if x.2 then P y.1 ^ k y.1 1 else -P y.1 ^ k y.1 0) else 0

/-- The boundary of the cells of dimension `3` of the capped space. -/
def cappedThree (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (mid : Fin (n + 1))
    (β : Matrix (ProductFace n m) Cap (Matrix (Fin 3) (Fin 3) ℝ)) (k : Fin 3 → Fin 4 → ℕ) :
    Matrix (ProductFace n m ⊕ Cap) ((PantsFace × Fin (m + 1)) ⊕ Cap)
      (Matrix (Fin 3) (Fin 3) ℝ) :=
  fromBlocks (productBoundaryThree P mid m) β 0 (ballBoundary P k)

/-- The discs of the coarse complex. -/
def coarseDisc (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (q : Fin 3 → ℕ) (p : Fin 3 → ℤ) :
    Matrix ((Fin 2 × Unit) ⊕ (Unit × Unit)) (Fin 3) (Matrix (Fin 3) (Fin 3) ℝ) :=
  fromRows (of fun x i => loopColumn P i x.1 * ∑ l ∈ Finset.range (q i), P i ^ l)
    (of fun _ i => (p i : ℝ) • 1)

/-- The boundary of the coarse cells of dimension `2`. -/
def coarseTwo (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (q : Fin 3 → ℕ) (p : Fin 3 → ℤ) :
    Matrix ((Fin 2 × Unit) ⊕ (Unit × Unit)) ((Fin 2 × Unit) ⊕ Fin 3)
      (Matrix (Fin 3) (Fin 3) ℝ) :=
  fromCols (wedgeCircleBoundaryTwo P) (coarseDisc P q p)

/-- The boundary of the three coarse balls. -/
def coarseThree (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (q c : Fin 3 → ℕ) (p : Fin 3 → ℤ)
    (d : Fin 3 → ℝ) :
    Matrix ((Fin 2 × Unit) ⊕ Fin 3) (Fin 3) (Matrix (Fin 3) (Fin 3) ℝ) :=
  fromRows
    (of fun x i => -(loopColumn P i x.1 * ((p i : ℝ) • ∑ l ∈ Finset.range (c i), P i ^ l -
      d i • ∑ l ∈ Finset.range (q i), P i ^ l)))
    (diagonal fun i => P i ^ c i - 1)

/-- The projection of the cells of dimension `2`, given the images of the discs. -/
def cappedProjectionTwo (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (Z : Matrix (Fin 2 × Unit) Cap (Matrix (Fin 3) (Fin 3) ℝ))
    (κ : Cap → Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix ((Fin 2 × Unit) ⊕ Fin 3) (ProductFace n m ⊕ Cap) (Matrix (Fin 3) (Fin 3) ℝ) :=
  fromBlocks (productProjectionTwo P) Z 0 (of fun i x => if i = x.1 then κ x else 0)

/-- The projection of the cells of dimension `3`: only the second balls survive. -/
def cappedProjectionThree (ν : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) ((PantsFace × Fin (m + 1)) ⊕ Cap) (Matrix (Fin 3) (Fin 3) ℝ) :=
  fromCols 0 (of fun i x => if i = x.1 ∧ x.2 = true then ν i else 0)

/-- What is used about the meridians `γ` and the bands `β`: the composites of the boundaries are
zero, the projection of the first meridian and of the bands of the torus `i` are polynomials in
`P i` on its loop, the counts of this meridian are `q i` and `p i`, the two bands cover the torus
once, and `c i` is the exponent of the lifts along the core. -/
structure IsCapping (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (mid : Fin (n + 1))
    (γ : Matrix (ProductEdge n m) Cap (Matrix (Fin 3) (Fin 3) ℝ))
    (β : Matrix (ProductFace n m) Cap (Matrix (Fin 3) (Fin 3) ℝ))
    (k : Fin 3 → Fin 4 → ℕ) (q c : Fin 3 → ℕ) (p : Fin 3 → ℤ) : Prop where
  /-- The meridians are cycles. -/
  boundary_disc : productBoundaryOne P mid m * γ = 0
  /-- The balls are bounded by the bands and the discs. -/
  boundary_ball : productBoundaryTwo P mid m * β + γ * ballBoundary P k = 0
  /-- The counts of the first meridian. -/
  disc_projection : ∀ i, ∃ g h : ℤ[X],
    (∀ j, (productProjectionOne (n := n) (m := m) P * γ : Matrix _ Cap _)
        (Sum.inl (j, ())) (i, false) =
      loopColumn P i j * aeval (P i) g) ∧
    (productProjectionOne (n := n) (m := m) P * γ : Matrix _ Cap _) (Sum.inr ((), ())) (i, false) =
        aeval (P i) h ∧
    g.eval 1 = q i ∧ h.eval 1 = p i
  /-- The bands cover the torus once. -/
  ball_projection : ∀ i, ∃ f : Bool → ℤ[X],
    (∀ b j, (productProjectionTwo (n := n) (m := m) P * β : Matrix _ Cap _) (j, ()) (i, b) =
        loopColumn P i j * aeval (P i) (f b)) ∧
    ((f false).eval 1 + (f true).eval 1) ^ 2 = 1
  /-- The exponent along the core. -/
  exponent : ∀ i, (k i 1 + k i 2) % q i = (c i + k i 0 + k i 3) % q i

variable {P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ} {mid : Fin (n + 1)}
  {γ : Matrix (ProductEdge n m) Cap (Matrix (Fin 3) (Fin 3) ℝ)}
  {β : Matrix (ProductFace n m) Cap (Matrix (Fin 3) (Fin 3) ℝ)}
  {k : Fin 3 → Fin 4 → ℕ} {q c : Fin 3 → ℕ} {p : Fin 3 → ℤ}

/-- **The projection of the capped space.** -/
theorem IsCapping.exists_projection (h : IsCapping P mid γ β k q c p)
    (hax : ∀ i, IsAxis (P i) (a i) (q i)) (hP : P 1 * P 0 * P 2 = 1) (hmid : mid ≠ 0) :
    ∃ (d : Fin 3 → ℝ) (Z : Matrix (Fin 2 × Unit) Cap (Matrix (Fin 3) (Fin 3) ℝ))
      (κ : Cap → Matrix (Fin 3) (Fin 3) ℝ) (ν : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ i, ((p i : ℝ) * c i - d i * q i) ^ 2 = 1) ∧
      (∀ i, κ (i, false) = 1) ∧ (∀ i, (ν i).det = 1) ∧
      productProjectionOne P * cappedTwo P mid γ =
        coarseTwo P q p * cappedProjectionTwo (n := n) (m := m) P Z κ ∧
      cappedProjectionTwo (n := n) (m := m) P Z κ * cappedThree P mid β k =
        coarseThree P q c p d * cappedProjectionThree (m := m) ν := by
  have hP' : P 2 * (P 1 * P 0) = 1 := mul_eq_one_comm.1 hP
  have hone := productProjectionOne_mul_boundary (m := m) hP hP' hmid
  have hloop : ∀ i (y : Matrix (Fin 3) (Fin 3) ℝ),
      wedgeBoundary P () 0 * (loopColumn P i 0 * y) +
        wedgeBoundary P () 1 * (loopColumn P i 1 * y) = (P i - 1) * y := by
    intro i y
    rw [← wedgeBoundary_mul_loopColumn hP i, Fin.sum_univ_two, add_mul, mul_assoc, mul_assoc]
  choose g h' hg hh hgq hhp using h.disc_projection
  choose f hf hf1 using h.ball_projection
  -- the first meridian goes around the loop as the sum of all powers
  have hN : ∀ i, aeval (P i) (g i) = ∑ l ∈ Finset.range (q i), P i ^ l := by
    intro i
    have h0 : (productProjectionZero (A := Matrix (Fin 3) (Fin 3) ℝ) (n := n) (m := m)) *
        (productBoundaryOne P mid m * γ) = 0 := by
      rw [h.boundary_disc, Matrix.mul_zero]
    rw [← Matrix.mul_assoc, productProjectionZero_mul_boundary hP, Matrix.mul_assoc] at h0
    have h1 := congrFun (congrFun h0 ((), ())) (i, false)
    rw [Matrix.zero_apply, wedgeCircleBoundaryOne, Matrix.mul_apply, Fintype.sum_sum_type] at h1
    simp only [Fintype.sum_prod_type, fromCols_apply_inl, fromCols_apply_inr, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, Finset.univ_unique, Finset.sum_singleton,
      Fin.sum_univ_two, hg, tensorMatrix, of_apply, Matrix.one_apply_eq, one_smul] at h1
    rw [hloop] at h1
    rw [(hax i).aeval_eq_smul_of_fixed h1, hgq, (hax i).sum_pow]
    simp
  -- the part of the discs on the tori
  choose z hz using fun i => exists_sub_eval_one_eq (P i) (h' i)
  have hinv : ∀ i l, P i ^ l * P i ^ (l * (q i - 1)) = 1 := fun i l =>
    (hax i).pow_mul_pow_eq_one l
  -- a matrix times the discs of the balls
  have hball : ∀ {r : Type} (F : Matrix r Cap (Matrix (Fin 3) (Fin 3) ℝ)) (x : r) (i : Fin 3)
      (b : Bool), (F * ballBoundary P k) x (i, b) =
        if b then F x (i, false) * P i ^ k i 2 - F x (i, true) * P i ^ k i 3
        else F x (i, true) * P i ^ k i 1 - F x (i, false) * P i ^ k i 0 := by
    intro r F x i b
    rw [Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single i (fun j _ hj => by simp [ballBoundary, hj]) (by simp),
      Fintype.sum_bool]
    cases b <;> simp [ballBoundary, sub_eq_add_neg, add_comm]
  set G : Matrix ((Fin 2 × Unit) ⊕ (Unit × Unit)) Cap (Matrix (Fin 3) (Fin 3) ℝ) :=
    productProjectionOne (n := n) (m := m) P * γ with hG
  set V := productProjectionTwo (n := n) (m := m) P * β with hV
  have hwedge : ∀ {r : Type} (F : Matrix (Fin 2 × Unit) r (Matrix (Fin 3) (Fin 3) ℝ)) (x : r),
      (∀ j, (wedgeCircleBoundaryTwo P * F) (Sum.inl (j, ())) x = 0) ∧
      (wedgeCircleBoundaryTwo P * F) (Sum.inr ((), ())) x =
        wedgeBoundary P () 0 * F (0, ()) x + wedgeBoundary P () 1 * F (1, ()) x := by
    intro r F x
    simp [wedgeCircleBoundaryTwo, Matrix.mul_apply, Fintype.sum_prod_type, tensorMatrix,
      Fin.sum_univ_two]
  -- the equation of the balls, projected
  have hproj : wedgeCircleBoundaryTwo P * V +
      G * ballBoundary P k = 0 := by
    rw [hV, hG, ← Matrix.mul_assoc, ← hone, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add,
      h.boundary_ball, Matrix.mul_zero]
  have hrow : ∀ r i b, (wedgeCircleBoundaryTwo P * V) r (i, b) +
      (G * ballBoundary P k) r (i, b) = 0 :=
    fun r i b => congrFun (congrFun hproj r) (i, b)
  let e : Fin 3 → ℕ := fun i => k i 1 * (q i - 1)
  let w : Cap → ℤ[X] := fun x => bif x.2 then
      (z x.1 * Polynomial.X ^ k x.1 0 - f x.1 false) * Polynomial.X ^ e x.1
    else z x.1
  let κ : Cap → Matrix (Fin 3) (Fin 3) ℝ := fun x => bif x.2 then
      P x.1 ^ k x.1 0 * P x.1 ^ e x.1
    else 1
  let Z : Matrix (Fin 2 × Unit) Cap (Matrix (Fin 3) (Fin 3) ℝ) :=
    of fun j x => loopColumn P x.1 j.1 * aeval (P x.1) (w x)
  -- the images of the second meridians
  have hsecond : ∀ r i, G r (i, true) =
      (G r (i, false) * P i ^ k i 0 -
        (wedgeCircleBoundaryTwo P * V) r (i, false)) * P i ^ e i := by
    intro r i
    have h1 := hrow r i false
    rw [hball, if_neg Bool.false_ne_true, add_comm, ← eq_neg_iff_add_eq_zero, sub_eq_iff_eq_add]
      at h1
    calc G r (i, true) =
          G r (i, true) * P i ^ k i 1 * P i ^ e i := by
            rw [mul_assoc, hinv, mul_one]
      _ = _ := by rw [h1, neg_add_eq_sub]
  -- the images of all the meridians
  have hdiscs : ∀ i b, (∀ j, G (Sum.inl (j, ())) (i, b) =
        loopColumn P i j * (∑ l ∈ Finset.range (q i), P i ^ l) * κ (i, b)) ∧
      G (Sum.inr ((), ())) (i, b) =
        (P i - 1) * aeval (P i) (w (i, b)) + (p i : ℝ) • κ (i, b) := by
    intro i b
    have hfirst : G (Sum.inr ((), ())) (i, false) =
        (P i - 1) * aeval (P i) (z i) + (p i : ℝ) • 1 := by
      rw [hh, hz, hhp, add_comm]
      simp [Algebra.smul_def]
    cases b
    · exact ⟨fun j => by simp [hg, hN, κ], by simpa [w, κ] using hfirst⟩
    · refine ⟨fun j => ?_, ?_⟩
      · rw [hsecond, (hwedge V _).1, sub_zero, hg, hN]
        simp [κ, mul_assoc]
      · rw [hsecond, (hwedge V _).2, hf, hf, hloop, hfirst]
        simp [w, κ, add_mul, sub_mul, mul_sub, mul_assoc]
        abel
  -- the boundaries of the second balls
  have hκ : ∀ i, P i ^ k i 2 - κ (i, true) * P i ^ k i 3 =
      (P i ^ c i - 1) * P i ^ (k i 0 + e i + k i 3) := by
    intro i
    have h1 : P i ^ (c i + (k i 0 + e i + k i 3)) = P i ^ k i 2 := by
      rw [show c i + (k i 0 + e i + k i 3) = (c i + k i 0 + k i 3) + e i by ring, pow_add,
        (hax i).pow_eq_pow_of_mod (h.exponent i).symm, add_comm (k i 1), pow_add, mul_assoc, hinv,
        mul_one]
    rw [sub_mul, one_mul, ← pow_add, h1]
    simp [κ, ← pow_add]
  let x : Fin 3 → ℤ[X] := fun i =>
    f i true + z i * Polynomial.X ^ k i 2 - w (i, true) * Polynomial.X ^ k i 3
  have hx : ∀ i, (P i - 1) * aeval (P i) (x i) =
      -((p i : ℝ) • ((P i ^ c i - 1) * P i ^ (k i 0 + e i + k i 3))) := by
    intro i
    have h1 := hrow (Sum.inr ((), ())) i true
    rw [hball, if_pos rfl, (hwedge V _).2, hf, hf, hloop, (hdiscs i false).2,
      (hdiscs i true).2] at h1
    rw [← hκ, eq_neg_iff_add_eq_zero, ← h1]
    simp [x, w, κ, mul_add, mul_sub, add_mul, sub_mul, mul_assoc, smul_sub]
    abel
  have hx1 : ∀ i, (x i).eval 1 ^ 2 = 1 := by
    intro i
    rw [show (x i).eval 1 = (f i false).eval 1 + (f i true).eval 1 by simp [x, w]; ring]
    exact hf1 i
  choose d hd hd' using fun i => (hax i).exists_aeval_eq_geom_sum (hx i) (hx1 i)
  refine ⟨d, Z, κ, fun i => P i ^ (k i 0 + e i + k i 3), hd, fun i => rfl,
    fun i => by rw [det_pow, (hax i).det_eq_one, one_pow], ?_, ?_⟩
  · rw [cappedTwo, coarseTwo, cappedProjectionTwo, mul_fromCols, fromCols_mul_fromBlocks, hone,
      ← hG]
    simp only [Matrix.mul_zero, add_zero]
    congr 1
    ext r ⟨i, b⟩ : 1
    have hsum : ∀ r, (coarseDisc P q p *
        (of fun i x => if i = x.1 then κ x else 0 : Matrix (Fin 3) Cap _)) r (i, b) =
          coarseDisc P q p r i * κ (i, b) := by
      intro r
      rw [Matrix.mul_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
    rw [Matrix.add_apply, hsum]
    rcases r with ⟨j, ⟨⟩⟩ | ⟨⟨⟩, ⟨⟩⟩
    · rw [(hdiscs i b).1, (hwedge Z _).1, zero_add]
      simp [coarseDisc]
    · rw [(hdiscs i b).2, (hwedge Z _).2]
      simp only [Z, of_apply, hloop, coarseDisc, fromRows_apply_inr, smul_mul_assoc, one_mul]
  · rw [cappedThree, coarseThree, cappedProjectionTwo, cappedProjectionThree, fromBlocks_multiply,
      fromRows_mul_fromCols]
    simp only [productProjectionTwo_mul_boundary hP' hmid, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add]
    have hsum : ∀ {r : Type} (F : Matrix r (Fin 3) (Matrix (Fin 3) (Fin 3) ℝ)) y i b,
        (F * (of fun i x => if i = x.1 ∧ x.2 = true then P i ^ (k i 0 + e i + k i 3) else 0 :
          Matrix (Fin 3) Cap _)) y (i, b) =
            if b then F y i * P i ^ (k i 0 + e i + k i 3) else 0 := by
      intro r F y i b
      rw [Matrix.mul_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      cases b <;> simp
    congr 1
    · rw [← hV]
      ext ⟨j, ⟨⟩⟩ ⟨i, b⟩ : 1
      rw [Matrix.add_apply, hball, hsum]
      simp only [of_apply, Z, hf, mul_assoc, ← mul_sub]
      cases b
      · simp only [Bool.false_eq_true, if_false]
        have h1 : aeval (P i) (f i false) + (aeval (P i) (w (i, true)) * P i ^ k i 1 -
            aeval (P i) (w (i, false)) * P i ^ k i 0) = 0 := by
          simp [w, mul_assoc, show P i ^ e i * P i ^ k i 1 = 1
              by rw [← pow_add, add_comm, pow_add, hinv]]
        rw [← Matrix.mul_add, h1, Matrix.mul_zero]
      · simp only [if_true]
        have h1 : aeval (P i) (f i true) + (aeval (P i) (w (i, false)) * P i ^ k i 2 -
            aeval (P i) (w (i, true)) * P i ^ k i 3) =
            -((p i : ℝ) • ∑ l ∈ Finset.range (c i), P i ^ l -
              d i • ∑ l ∈ Finset.range (q i), P i ^ l) * P i ^ (k i 0 + e i + k i 3) := by
          rw [Matrix.neg_mul, ← hd' i]
          simp [x, w]
          abel
        rw [← Matrix.mul_add, h1]
        simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    · ext i' ⟨i, b⟩ : 1
      rw [hball, hsum]
      rcases eq_or_ne i' i with rfl | hne
      · cases b
        · simp [κ, mul_assoc, show P i' ^ e i' * P i' ^ k i' 1 = 1 by
            rw [← pow_add, add_comm, pow_add, hinv]]
        · simp only [of_apply, if_true, diagonal_apply_eq]
          rw [← hκ]
          simp [κ]
      · cases b <;> simp [hne]

end Gauge.SeifertTorsion
