/-
The parts of the saddle map between the two smoothings of a crossing of an annular diagram.
-/
import Canon.Lemmas.FurtherTheory.AnnularCurrent.CurrentMap
import Canon.Lemmas.FurtherTheory.AnnularCurrent.Smoothing

/-!
# The saddle maps of annular diagrams

Let `P` and `Q` be the two smoothings of a crossing of an annular diagram `A`.  A saddle goes from
`P` to `Q`; its map on the chains is the part of the cube of `A` that changes the crossing.  When
two parts of differentials of the cube of `A` anticommute, so do their blocks, and the parts of the
saddle maps commute with the differentials of `P` and `Q` up to a homotopy.

## Main definitions and results

* `FurtherTheory.AnnularCurrent.saddlePart`: a part of the saddle map of one annular degree.
* `FurtherTheory.AnnularCurrent.saddleMatrix_comm`: the relation for two parts that anticommute.
* `FurtherTheory.AnnularCurrent.saddleMatrix_even`: the saddle maps commute with the operators of
  `sl₂`.
-/

noncomputable section

namespace FurtherTheory.AnnularCurrent

open KhovanovB Diagram Matrix

variable {A : AnnularPD} {c : A.toPD.Crossing}

/-- The matrix of the part of annular degree `r` of the saddle map built from `m` and `Δ`. -/
def saddleMatrix (m Δ : Bool → Bool → Bool → ℤ) (P : Smoothing A c false) (Q : Smoothing A c true)
    (r : ℤ) : Matrix (EnhancedState P.diagram.toPD) (EnhancedState Q.diagram.toPD) ℂ :=
  Matrix.of fun x y => if kDegree Q.diagram y = kDegree P.diagram x + r then
    (edgeIncidence m Δ A.toPD c (EnhancedState.lift (c := c) (e := false) x)
      (EnhancedState.lift (c := c) (e := true) y) : ℂ) else 0

/-- The part of annular degree `r` of the saddle map built from `m` and `Δ`. -/
def saddlePart (m Δ : Bool → Bool → Bool → ℤ) (P : Smoothing A c false) (Q : Smoothing A c true)
    (r : ℤ) :
    (EnhancedState P.diagram.toPD → ℂ) →ₗ[ℂ] (EnhancedState Q.diagram.toPD → ℂ) :=
  Matrix.vecMulLinear (saddleMatrix m Δ P Q r)

/-- The entries of the cube between generators over different smoothings of `c`. -/
theorem cubeIncidence_of_ne {D : PD} {c : D.Crossing} (m Δ : Bool → Bool → Bool → ℤ)
    (S T : EnhancedState D) (hST : S.state c ≠ T.state c) :
    cubeIncidence m Δ D S T = edgeSign S.state c * edgeIncidence m Δ D c S T := by
  unfold cubeIncidence
  refine Finset.sum_eq_single c (fun k _ hk => ?_) (by simp)
  rw [edgeIncidence, if_neg, mul_zero]
  rintro ⟨-, h, -⟩
  exact hST (by rw [h, Function.update_of_ne (Ne.symm hk)])

/-- The sign of a generator changes when a crossing is changed to the `1`-smoothing. -/
theorem stateSign_of_update {D : PD} {x y : EnhancedState D} {k : D.Crossing}
    (hk : x.state k = false) (hy : y.state = Function.update x.state k true) :
    stateSign y = -stateSign x := by
  unfold stateSign
  rw [show (Finset.univ.filter fun j => y.state j = true) =
      insert k (Finset.univ.filter fun j => x.state j = true) from ?_,
    Finset.card_insert_of_notMem (by simp [hk]), pow_succ, mul_neg_one]
  ext j
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter, hy]
  by_cases hj : j = k
  · simp [hj]
  · simp [hj]

section Entries

variable (P : Smoothing A c false) (Q : Smoothing A c true) {m Δ : Bool → Bool → Bool → ℤ}
  (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b) (r : ℤ)

include hm hΔ

/-- The entries of a part of the cube over the `0`-smoothing of `c`. -/
theorem partMatrix_lift_false (x x' : EnhancedState (A.toPD.resolve c false)) :
    partMatrix m Δ A r x.lift x'.lift = partMatrix m Δ P.diagram r x x' := by
  have h : cubeIncidence m Δ A.toPD x.lift x'.lift = 1 * cubeIncidence m Δ _ x x' * 1 :=
    (x.isResolveLift_lift.cubeIncidence_eq (isMergeSplit_of_isPlanar A.toPD.isPlanar) m Δ hm hΔ
      x'.isResolveLift_lift).trans (congrArg₂ (fun a b => a * _ * b)
        (resolveSign_false c x.state) (resolveSign_false c x'.state))
  simp only [partMatrix, Matrix.of_apply, P.kDegree_lift, h, one_mul, mul_one]

/-- The entries of a part of the cube over the `1`-smoothing of `c`. -/
theorem partMatrix_lift_true (y y' : EnhancedState (A.toPD.resolve c true)) :
    partMatrix m Δ A r y.lift y'.lift = (resolveSign c true y.state : ℂ) *
      partMatrix m Δ Q.diagram r y y' * (resolveSign c true y'.state : ℂ) := by
  simp only [partMatrix, Matrix.of_apply, Q.kDegree_lift]
  rw [y.isResolveLift_lift.cubeIncidence_eq (isMergeSplit_of_isPlanar A.toPD.isPlanar) m Δ hm hΔ
    y'.isResolveLift_lift]
  split_ifs
  · push_cast
    rfl
  · simp

omit hm hΔ in
/-- The entries of a part of the cube that change `c`. -/
theorem partMatrix_lift_cross (x : EnhancedState (A.toPD.resolve c false))
    (y : EnhancedState (A.toPD.resolve c true)) :
    partMatrix m Δ A r x.lift y.lift =
      (resolveSign c true x.state : ℂ) * (stateSign x : ℂ) * saddleMatrix m Δ P Q r x y := by
  simp only [partMatrix, saddleMatrix, Matrix.of_apply, P.kDegree_lift, Q.kDegree_lift]
  rw [cubeIncidence_of_ne (c := c) m Δ _ _ (by simp [EnhancedState.lift_state_self]),
    edgeSign_eq_resolveSign_mul_stateSign, x.restrict_lift]
  split_ifs
  · push_cast
    rfl
  · simp

omit hm hΔ in
/-- A part of the cube does not change `c` back. -/
theorem partMatrix_lift_back (x : EnhancedState (A.toPD.resolve c false))
    (y : EnhancedState (A.toPD.resolve c true)) : partMatrix m Δ A r y.lift x.lift = 0 := by
  have h : edgeIncidence m Δ A.toPD c y.lift x.lift = 0 :=
    if_neg fun h => by simpa [EnhancedState.lift_state_self] using h.1
  simp only [partMatrix, Matrix.of_apply]
  rw [cubeIncidence_of_ne (c := c) m Δ _ _ (by simp [EnhancedState.lift_state_self]), h]
  simp

omit hm hΔ in
/-- The saddle map keeps the smoothings of the other crossings. -/
theorem state_eq_of_saddleMatrix_ne_zero {x : EnhancedState (A.toPD.resolve c false)}
    {y : EnhancedState (A.toPD.resolve c true)} (h : saddleMatrix m Δ P Q r x y ≠ 0) :
    (y.state : Fin (A.toPD.numCrossings - 1) → Bool) = x.state := by
  have he : edgeIncidence m Δ A.toPD c x.lift y.lift ≠ 0 := fun h0 => h (by
    simp only [saddleMatrix, Matrix.of_apply, h0, Int.cast_zero, ite_self])
  obtain ⟨-, h2⟩ := edgeIncidence_ne_zero he
  funext j
  have h1 := y.lift_state_skip j
  rw [h2, Function.update_of_ne (PD.skip_ne c j)] at h1
  exact h1.symm.trans (x.lift_state_skip j)

end Entries

/-- A sum over the generators of a diagram is the sum over those of the two smoothings. -/
theorem sum_eq_sum_lift {D : PD} (c : D.Crossing) (f : EnhancedState D → ℂ) :
    ∑ S, f S = ∑ x : EnhancedState (D.resolve c false), f x.lift +
      ∑ y : EnhancedState (D.resolve c true), f y.lift := by
  rw [← sum_ite_state_eq, ← sum_ite_state_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  cases S.state c <;> simp

/-- When two parts of the cube of `A` anticommute, the parts of the saddle maps intertwine the
parts of the cubes of the two smoothings up to one another. -/
theorem saddleMatrix_comm (P : Smoothing A c false) (Q : Smoothing A c true)
    {m Δ m' Δ' : Bool → Bool → Bool → ℤ}
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b)
    (hm' : ∀ a b c, m' a b c = m' b a c) (hΔ' : ∀ a b c, Δ' a b c = Δ' a c b) (r r' : ℤ)
    (h : partMatrix m Δ A r * partMatrix m' Δ' A r' + partMatrix m' Δ' A r' * partMatrix m Δ A r
      = 0) :
    partMatrix m Δ P.diagram r * saddleMatrix m' Δ' P Q r' +
        partMatrix m' Δ' P.diagram r' * saddleMatrix m Δ P Q r =
      saddleMatrix m Δ P Q r * partMatrix m' Δ' Q.diagram r' +
        saddleMatrix m' Δ' P Q r' * partMatrix m Δ Q.diagram r := by
  have key : ∀ {m Δ m' Δ' : Bool → Bool → Bool → ℤ},
      (∀ a b c, m a b c = m b a c) → (∀ a b c, Δ a b c = Δ a c b) →
      (∀ a b c, m' a b c = m' b a c) → (∀ a b c, Δ' a b c = Δ' a c b) → ∀ (r r' : ℤ)
      (x : EnhancedState P.diagram.toPD) (y : EnhancedState Q.diagram.toPD),
      (partMatrix m Δ A r * partMatrix m' Δ' A r') (EnhancedState.lift (c := c) (e := false) x)
          (EnhancedState.lift (c := c) (e := true) y) =
        (stateSign x : ℂ) * (resolveSign c true y.state : ℂ) *
          ((saddleMatrix m Δ P Q r * partMatrix m' Δ' Q.diagram r') x y -
            (partMatrix m Δ P.diagram r * saddleMatrix m' Δ' P Q r') x y) := by
    intro m Δ m' Δ' hm hΔ hm' hΔ' r r' x y
    rw [Matrix.mul_apply, sum_eq_sum_lift c, Matrix.mul_apply, Matrix.mul_apply, mul_sub,
      Finset.mul_sum, Finset.mul_sum, add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ _ (Finset.sum_congr rfl fun z _ => ?_) (Finset.sum_congr rfl fun z _ => ?_)
    · rw [partMatrix_lift_cross P Q, partMatrix_lift_true Q hm' hΔ']
      by_cases h0 : saddleMatrix m Δ P Q r x z = 0
      · simp [h0]
      · have h1 : resolveSign c true x.state = resolveSign c true z.state :=
          congrArg (resolveSign c true) (state_eq_of_saddleMatrix_ne_zero P Q r h0).symm
        have h2 : ((resolveSign c true z.state : ℤ) : ℂ) * ((resolveSign c true z.state : ℤ) : ℂ)
            = 1 := by exact_mod_cast resolveSign_mul_self c true z.state
        rw [h1]
        linear_combination (stateSign x : ℂ) * saddleMatrix m Δ P Q r x z *
          partMatrix m' Δ' Q.diagram r' z y * (resolveSign c true y.state : ℂ) * h2
    · rw [partMatrix_lift_cross P Q, partMatrix_lift_false P hm hΔ]
      by_cases h0 : saddleMatrix m' Δ' P Q r' z y = 0
      · simp [h0]
      by_cases h1 : partMatrix m Δ P.diagram r x z = 0
      · simp [h1]
      have h2 : resolveSign c true y.state = resolveSign c true z.state :=
        congrArg (resolveSign c true) (state_eq_of_saddleMatrix_ne_zero P Q r' h0)
      have h3 : cubeIncidence m Δ P.diagram.toPD x z ≠ 0 := fun h => h1 (by simp [partMatrix, h])
      obtain ⟨k, hk, hz⟩ := exists_of_cubeIncidence_ne_zero' h3
      rw [h2, stateSign_of_update hk hz]
      push_cast
      ring
  have hs : ∀ x : EnhancedState P.diagram.toPD, (stateSign x : ℂ) * (stateSign x : ℂ) = 1 :=
    fun x => by exact_mod_cast stateSign_mul_self x
  have ht : ∀ y : EnhancedState Q.diagram.toPD, ((resolveSign c true y.state : ℤ) : ℂ) *
      ((resolveSign c true y.state : ℤ) : ℂ) = 1 := fun y => by
    exact_mod_cast resolveSign_mul_self c true y.state
  ext x y
  have h0 := congrFun (congrFun h (EnhancedState.lift (c := c) (e := false) x))
    (EnhancedState.lift (c := c) (e := true) y)
  rw [Matrix.add_apply, key hm hΔ hm' hΔ' r r', key hm' hΔ' hm hΔ r' r, Matrix.zero_apply] at h0
  rw [Matrix.add_apply, Matrix.add_apply]
  have hx := hs x
  have hy := ht y
  set a := (saddleMatrix m Δ P Q r * partMatrix m' Δ' Q.diagram r') x y +
    (saddleMatrix m' Δ' P Q r' * partMatrix m Δ Q.diagram r) x y
  set b := (partMatrix m Δ P.diagram r * saddleMatrix m' Δ' P Q r') x y +
    (partMatrix m' Δ' P.diagram r' * saddleMatrix m Δ P Q r) x y
  linear_combination -((stateSign x : ℂ) * (resolveSign c true y.state : ℂ)) * h0 +
    (a - b) * ((stateSign x : ℂ) * (stateSign x : ℂ) * hy + hx)

/-- An operator of `sl₂` keeps the smoothings. -/
theorem state_eq_of_evenMatrix_ne_zero {M : Matrix (Fin 2) (Fin 2) ℂ} {x y : EnhancedState A.toPD}
    (h : evenMatrix ℂ A M x y ≠ 0) : y.state = x.state := by
  simp only [evenMatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply] at h
  obtain ⟨C, -, hC⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hC
  split_ifs at hb with hcond
  · rw [hcond.2]
  · exact absurd rfl hb

/-- When a part of the cube of `A` commutes with an operator of `sl₂`, so does the part of the
saddle map. -/
theorem saddleMatrix_even (P : Smoothing A c false) (Q : Smoothing A c true)
    (m Δ : Bool → Bool → Bool → ℤ) (r : ℤ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (h : evenMatrix ℂ A M * partMatrix m Δ A r = partMatrix m Δ A r * evenMatrix ℂ A M) :
    evenMatrix ℂ P.diagram M * saddleMatrix m Δ P Q r =
      saddleMatrix m Δ P Q r * evenMatrix ℂ Q.diagram M := by
  have hP : ∀ x x' : EnhancedState P.diagram.toPD,
      evenMatrix ℂ A M (EnhancedState.lift (c := c) (e := false) x)
        (EnhancedState.lift (c := c) (e := false) x') = evenMatrix ℂ P.diagram M x x' := by
    intro x x'
    rw [← P.evenMatrix_restrict ℂ M _ _ (EnhancedState.lift_state_self x)
      (EnhancedState.lift_state_self x'), EnhancedState.restrict_lift, EnhancedState.restrict_lift]
  have hQ : ∀ y y' : EnhancedState Q.diagram.toPD,
      evenMatrix ℂ A M (EnhancedState.lift (c := c) (e := true) y)
        (EnhancedState.lift (c := c) (e := true) y') = evenMatrix ℂ Q.diagram M y y' := by
    intro y y'
    rw [← Q.evenMatrix_restrict ℂ M _ _ (EnhancedState.lift_state_self y)
      (EnhancedState.lift_state_self y'), EnhancedState.restrict_lift, EnhancedState.restrict_lift]
  have hPQ : ∀ (x : EnhancedState P.diagram.toPD) (y : EnhancedState Q.diagram.toPD),
      evenMatrix ℂ A M (EnhancedState.lift (c := c) (e := false) x)
        (EnhancedState.lift (c := c) (e := true) y) = 0 := by
    intro x y
    by_contra hne
    have h1 := congrFun (state_eq_of_evenMatrix_ne_zero hne) c
    rw [EnhancedState.lift_state_self, EnhancedState.lift_state_self] at h1
    exact Bool.noConfusion h1
  ext x y
  have h0 := congrFun (congrFun h (EnhancedState.lift (c := c) (e := false) x))
    (EnhancedState.lift (c := c) (e := true) y)
  have hl : (evenMatrix ℂ A M * partMatrix m Δ A r) (EnhancedState.lift (c := c) (e := false) x)
      (EnhancedState.lift (c := c) (e := true) y) = (resolveSign c true x.state : ℂ) *
        (stateSign x : ℂ) * (evenMatrix ℂ P.diagram M * saddleMatrix m Δ P Q r) x y := by
    rw [Matrix.mul_apply, sum_eq_sum_lift c, Matrix.mul_apply, Finset.mul_sum,
      Finset.sum_eq_zero (f := fun z : EnhancedState Q.diagram.toPD => _) fun z _ => by
        rw [hPQ, zero_mul], add_zero]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hP, partMatrix_lift_cross P Q]
    by_cases h1 : evenMatrix ℂ P.diagram M x z = 0
    · rw [h1, zero_mul, zero_mul, mul_zero]
    · have h2 : z.state = x.state := state_eq_of_evenMatrix_ne_zero h1
      have h3 : stateSign z = stateSign x := by rw [stateSign, stateSign, h2]
      rw [h2, h3]
      ring
  have hr : (partMatrix m Δ A r * evenMatrix ℂ A M) (EnhancedState.lift (c := c) (e := false) x)
      (EnhancedState.lift (c := c) (e := true) y) = (resolveSign c true x.state : ℂ) *
        (stateSign x : ℂ) * (saddleMatrix m Δ P Q r * evenMatrix ℂ Q.diagram M) x y := by
    rw [Matrix.mul_apply, sum_eq_sum_lift c, Matrix.mul_apply, Finset.mul_sum,
      Finset.sum_eq_zero (f := fun z : EnhancedState P.diagram.toPD => _) fun z _ => by
        rw [hPQ, mul_zero], zero_add]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hQ, partMatrix_lift_cross P Q]
    ring
  have hne : (resolveSign c true x.state : ℂ) * (stateSign x : ℂ) ≠ 0 := by
    refine mul_ne_zero (Int.cast_ne_zero.2 fun h1 => ?_) (Int.cast_ne_zero.2 fun h1 => ?_)
    · have h2 := resolveSign_mul_self c true x.state
      rw [h1] at h2
      exact absurd h2 (by decide)
    · have h2 := stateSign_mul_self x
      rw [h1] at h2
      exact absurd h2 (by decide)
  rw [hl, hr] at h0
  exact mul_left_cancel₀ hne h0

end FurtherTheory.AnnularCurrent

end
