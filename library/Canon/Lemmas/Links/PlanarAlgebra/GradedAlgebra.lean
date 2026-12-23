import Canon.Lemmas.Links.PlanarAlgebra.GradedCalculus
import Canon.Lemmas.PlanarAlgebra.Embedding.OperationsDictionary
import Canon.Published.PlanarAlgebra.GradedAlgebra

/-!
# The laws of the graded algebras of a subfactor planar algebra

For a subfactor planar algebra `P` the graded space of boxes with `k` strands on either side is an
associative algebra with unit and involution. Its trace is a trace, the form of the trace is the
inner product, which is positive definite, and the conditional expectation preserves the trace.

## Main results

* `Published.PlanarAlgebra.gradedMul_assoc`: the product is associative.
* `Published.PlanarAlgebra.dagger_gradedMul`: the involution exchanges the factors of a product.
* `Published.PlanarAlgebra.gradedTrace_gradedMul_comm`: the trace is a trace.
* `Published.PlanarAlgebra.gradedTrace_dagger_gradedMul`: the inner product in terms of the trace.
* `Published.PlanarAlgebra.gradedForm_self_pos`: the inner product is positive definite.
-/

noncomputable section

namespace Published.PlanarAlgebra

open ShadedPlanar PlanarEmbedding
open scoped DirectSum

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable {O : Operations P} {δ : ℝ} {k : ℕ}

/-! ### Graded boxes in the calculus -/

/-- The graded space inside the product of all spaces. -/
def toTower (P : Colour → Type u) [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)] (k : ℕ) :
    GradedBoxes P k →+ Tower P false :=
  DirectSum.toAddMonoid fun n => (towerSingle (P := P) (c := (false, n + k))).toAddMonoidHom

/-- A box of one degree in the product of all spaces. -/
@[simp] theorem toTower_of (n : ℕ) (x : P (false, n + k)) :
    toTower P k (DirectSum.of (fun n => P (false, n + k)) n x) =
      towerSingle (c := (false, n + k)) x :=
  DirectSum.toAddMonoid_of _ _ _

/-- The components of an element of the graded space are those of its image. -/
theorem toTower_apply (a : GradedBoxes P k) (n : ℕ) : toTower P k a (n + k) = a n := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of m x =>
    rw [toTower_of]
    rcases eq_or_ne n m with rfl | hne
    · rw [DirectSum.of_eq_same]
      exact Pi.single_eq_same (M := fun i => P (false, i)) (n + k) x
    · rw [DirectSum.of_eq_of_ne _ _ _ hne]
      exact Pi.single_eq_of_ne (M := fun i => P (false, i)) (by simpa using hne) x
  | add a b ha hb => rw [map_add, Pi.add_apply, ha, hb, DirectSum.add_apply]

/-- The graded space is contained in the product of all spaces. -/
theorem toTower_injective : Function.Injective (toTower P k) := fun a b h =>
  DFinsupp.ext fun n => by rw [← toTower_apply, h, toTower_apply]

/-! ### The product -/

section Mul

variable (h : IsSubfactor O δ) {m n : ℕ}

/-- Two boxes side by side, in the calculus. -/
theorem towerSingle_joinBoxes {i : ℕ} (hm : i ≤ 2 * m) (hn : i ≤ 2 * n)
    (x : P (false, m + k)) (y : P (false, n + k)) :
    towerSingle (joinBoxes O i hm hn x y) =
      joined (subfactorCalculus h).toSliceCalculus k m n i
        (towerSingle (c := (false, m + k)) x) (towerSingle (c := (false, n + k)) y) := by
  unfold joinBoxes
  rw [single_act_eq_towerWord h.toIsPlanarAlgebra]
  simp only [joinPicture, towerWord, List.foldl_cons, List.foldl_append, foldl_maxes, towerStep]
  rw [show towerIns h.toIsPlanarAlgebra 0 (towerSingle (c := (false, m + k)) x) (towerUnit O false)
    = towerSingle (c := (false, m + k)) x from towerIns_unit h.toIsPlanarAlgebra x]
  rfl

include h

/-- Two boxes side by side depend additively on the left one. -/
theorem joinBoxes_add_left {i : ℕ} (hm : i ≤ 2 * m) (hn : i ≤ 2 * n) (x x' : P (false, m + k))
    (y : P (false, n + k)) :
    joinBoxes O i hm hn (x + x') y = joinBoxes O i hm hn x y + joinBoxes O i hm hn x' y :=
  towerSingle_injective <| by simp [towerSingle_joinBoxes h, joined]

/-- Two boxes side by side depend additively on the right one. -/
theorem joinBoxes_add_right {i : ℕ} (hm : i ≤ 2 * m) (hn : i ≤ 2 * n) (x : P (false, m + k))
    (y y' : P (false, n + k)) :
    joinBoxes O i hm hn x (y + y') = joinBoxes O i hm hn x y + joinBoxes O i hm hn x y' :=
  towerSingle_injective <| by simp [towerSingle_joinBoxes h, joined]

/-- Two boxes side by side are zero when the left one is. -/
theorem joinBoxes_zero_left {i : ℕ} (hm : i ≤ 2 * m) (hn : i ≤ 2 * n) (y : P (false, n + k)) :
    joinBoxes O i hm hn 0 y = 0 :=
  towerSingle_injective <| by simp [towerSingle_joinBoxes h, joined]

/-- Two boxes side by side are zero when the right one is. -/
theorem joinBoxes_zero_right {i : ℕ} (hm : i ≤ 2 * m) (hn : i ≤ 2 * n) (x : P (false, m + k)) :
    joinBoxes O i hm hn x 0 = 0 :=
  towerSingle_injective <| by simp [towerSingle_joinBoxes h, joined]

/-- The product is additive on the left. -/
theorem gradedMul_add_left (a a' b : GradedBoxes P k) :
    gradedMul O (a + a') b = gradedMul O a b + gradedMul O a' b := by
  classical
  unfold gradedMul
  refine DFinsupp.sum_add_index (fun m => ?_) fun m x x' => ?_
  · simp [joinBoxes_zero_left h, DFinsupp.sum]
  · simp [joinBoxes_add_left h, DFinsupp.sum, Finset.sum_add_distrib]

/-- The product is additive on the right. -/
theorem gradedMul_add_right (a b b' : GradedBoxes P k) :
    gradedMul O a (b + b') = gradedMul O a b + gradedMul O a b' := by
  classical
  unfold gradedMul
  rw [← DFinsupp.sum_add]
  refine Finset.sum_congr rfl fun m _ => DFinsupp.sum_add_index (fun n => ?_) fun n y y' => ?_
  · simp [joinBoxes_zero_right h]
  · simp [joinBoxes_add_right h, Finset.sum_add_distrib]

omit h [∀ c, Module ℂ (P c)] in
/-- The product vanishes when the left factor does. -/
@[simp] theorem gradedMul_zero_left (b : GradedBoxes P k) : gradedMul O 0 b = 0 := by
  classical
  exact DFinsupp.sum_zero_index

omit h [∀ c, Module ℂ (P c)] in
/-- The product vanishes when the right factor does. -/
@[simp] theorem gradedMul_zero_right (a : GradedBoxes P k) : gradedMul O a 0 = 0 := by
  classical
  exact Finset.sum_eq_zero fun m _ => DFinsupp.sum_zero_index

/-- The product as a biadditive map. -/
def gradedMulHom : GradedBoxes P k →+ GradedBoxes P k →+ GradedBoxes P k :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (gradedMul O a) (gradedMul_add_right h a))
    fun a a' => AddMonoidHom.ext (gradedMul_add_left h a a')

/-- The product of two boxes. -/
theorem gradedMul_of_of (x : P (false, m + k)) (y : P (false, n + k)) :
    gradedMul O (DirectSum.of (fun n => P (false, n + k)) m x)
        (DirectSum.of (fun n => P (false, n + k)) n y) =
      ∑ i : Fin (2 * min m n + 1), DirectSum.of (fun n => P (false, n + k)) (m + n - i)
        (joinBoxes O i (by omega) (by omega) x y) := by
  classical
  unfold gradedMul
  refine (DFinsupp.sum_single_index ?_).trans (DFinsupp.sum_single_index ?_)
  · simp [joinBoxes_zero_left h, DFinsupp.sum]
  · simp [joinBoxes_zero_right h]

/-- The product of two boxes, in the calculus. -/
theorem toTower_gradedMul_of_of (x : P (false, m + k)) (y : P (false, n + k)) :
    toTower P k (gradedMul O (DirectSum.of (fun n => P (false, n + k)) m x)
        (DirectSum.of (fun n => P (false, n + k)) n y)) =
      ∑ i ∈ Finset.range (2 * min m n + 1),
        joined (subfactorCalculus h).toSliceCalculus k m n i
          (towerSingle (c := (false, m + k)) x) (towerSingle (c := (false, n + k)) y) := by
  rw [gradedMul_of_of h, map_sum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [toTower_of, towerSingle_joinBoxes h]

/-- The product of three boxes from the left, in the calculus. -/
theorem toTower_gradedMul_left {p : ℕ} (x : P (false, m + k)) (y : P (false, n + k))
    (z : P (false, p + k)) :
    toTower P k (gradedMul O (gradedMul O (DirectSum.of (fun n => P (false, n + k)) m x)
        (DirectSum.of (fun n => P (false, n + k)) n y))
          (DirectSum.of (fun n => P (false, n + k)) p z)) =
      ∑ i ∈ Finset.range (2 * min m n + 1), ∑ j ∈ Finset.range (2 * min (m + n - i) p + 1),
        joined (subfactorCalculus h).toSliceCalculus k (m + n - i) p j
          (joined (subfactorCalculus h).toSliceCalculus k m n i
            (towerSingle (c := (false, m + k)) x) (towerSingle (c := (false, n + k)) y))
          (towerSingle (c := (false, p + k)) z) := by
  rw [gradedMul_of_of h, ← Fin.sum_univ_eq_sum_range]
  refine (congrArg (toTower P k) (map_sum ((gradedMulHom h).flip _) _ _)).trans
    ((map_sum (toTower P k) _ _).trans (Finset.sum_congr rfl fun i _ => ?_))
  refine (toTower_gradedMul_of_of h _ _).trans ?_
  rw [towerSingle_joinBoxes h]

/-- The product of three boxes from the right, in the calculus. -/
theorem toTower_gradedMul_right {p : ℕ} (x : P (false, m + k)) (y : P (false, n + k))
    (z : P (false, p + k)) :
    toTower P k (gradedMul O (DirectSum.of (fun n => P (false, n + k)) m x)
        (gradedMul O (DirectSum.of (fun n => P (false, n + k)) n y)
          (DirectSum.of (fun n => P (false, n + k)) p z))) =
      ∑ j ∈ Finset.range (2 * min n p + 1), ∑ i ∈ Finset.range (2 * min m (n + p - j) + 1),
        joined (subfactorCalculus h).toSliceCalculus k m (n + p - j) i
          (towerSingle (c := (false, m + k)) x)
          (joined (subfactorCalculus h).toSliceCalculus k n p j
            (towerSingle (c := (false, n + k)) y) (towerSingle (c := (false, p + k)) z)) := by
  rw [gradedMul_of_of h, ← Fin.sum_univ_eq_sum_range]
  refine (congrArg (toTower P k) (map_sum (gradedMulHom h _) _ _)).trans
    ((map_sum (toTower P k) _ _).trans (Finset.sum_congr rfl fun i _ => ?_))
  refine (toTower_gradedMul_of_of h _ _).trans ?_
  rw [towerSingle_joinBoxes h]

/-- The product is associative. -/
theorem gradedMul_assoc (a b c : GradedBoxes P k) :
    gradedMul O (gradedMul O a b) c = gradedMul O a (gradedMul O b c) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a a' ha ha' => simp only [gradedMul_add_left h, ha, ha']
  | of m x =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add b b' hb hb' => simp only [gradedMul_add_left h, gradedMul_add_right h, hb, hb']
    | of n y =>
      induction c using DirectSum.induction_on with
      | zero => simp
      | add c c' hc hc' => simp only [gradedMul_add_right h, hc, hc']
      | of p z =>
        refine toTower_injective ?_
        rw [toTower_gradedMul_left h, toTower_gradedMul_right h]
        exact sum_joined _ (towerSingle_mem (c := (false, m + k)) x)
          (towerSingle_mem (c := (false, n + k)) y) (towerSingle_mem (c := (false, p + k)) z)

/-- The strands on the sides are a unit on the left. -/
theorem one_gradedMul (a : GradedBoxes P k) :
    gradedMul O (DirectSum.of (fun n => P (false, n + k)) 0 (O.unit false (0 + k))) a = a := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a a' ha ha' => rw [gradedMul_add_right h, ha, ha']
  | of n y =>
    refine toTower_injective ?_
    rw [toTower_gradedMul_of_of h, towerSingle_unit h, toTower_of, Nat.zero_min, mul_zero,
      zero_add, zero_add, Finset.sum_range_one]
    exact idn_joined _ (towerSingle_mem (c := (false, n + k)) y)

/-- The strands on the sides are a unit on the right. -/
theorem gradedMul_one (a : GradedBoxes P k) :
    gradedMul O a (DirectSum.of (fun n => P (false, n + k)) 0 (O.unit false (0 + k))) = a := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a a' ha ha' => rw [gradedMul_add_left h, ha, ha']
  | of n y =>
    refine toTower_injective ?_
    rw [toTower_gradedMul_of_of h, towerSingle_unit h, toTower_of, Nat.min_zero, mul_zero,
      zero_add, zero_add, Finset.sum_range_one]
    exact joined_idn _ (towerSingle_mem (c := (false, n + k)) y)

end Mul

/-! ### The involution -/

section Dagger

variable (h : IsSubfactor O δ) {m n : ℕ}

/-- A turned box, in the calculus. -/
theorem towerSingle_turnPicture (x : P (false, n + k)) :
    towerSingle (O.act (turnPicture k n) fun _ => x) =
      turned (subfactorCalculus h).toSliceCalculus false (2 * k)
        (towerSingle (c := (false, n + k)) x) := by
  rw [single_act_eq_towerWord h.toIsPlanarAlgebra, turnPicture, towerWord, List.foldl_append]
  have e := foldl_mins (s := false) h.toIsPlanarAlgebra
    (fun _ : Unit => x) (2 * k)
  rw [towerWord] at e
  rw [e, List.foldl_cons, foldl_maxes]
  rfl

include h

/-- A box that is reflected and turned, in the calculus. -/
theorem towerSingle_turnPicture_star (x : P (false, n + k)) :
    towerSingle (O.act (turnPicture k n) fun _ => O.star x) =
      turned (subfactorCalculus h).toSliceCalculus false (2 * k)
        ((subfactorCalculus h).adj (towerSingle (c := (false, n + k)) x)) := by
  rw [towerSingle_turnPicture h, towerSingle_star h]

/-- The involution is additive. -/
theorem dagger_add (a b : GradedBoxes P k) : dagger O (a + b) = dagger O a + dagger O b := by
  classical
  unfold dagger
  refine DFinsupp.sum_add_index (fun n => ?_) fun n x y => ?_
  · refine (congrArg _ (towerSingle_injective ?_)).trans (map_zero _)
    rw [towerSingle_turnPicture_star h]
    simp [turned]
  · rw [← map_add]
    refine congrArg _ (towerSingle_injective ?_)
    rw [map_add]
    iterate 3 rw [towerSingle_turnPicture_star h]
    simp [turned]

omit h [∀ c, Module ℂ (P c)] in
/-- The involution fixes zero. -/
@[simp] theorem dagger_zero : dagger O (0 : GradedBoxes P k) = 0 := by
  classical
  exact DFinsupp.sum_zero_index

/-- The involution as an additive map. -/
def daggerHom : GradedBoxes P k →+ GradedBoxes P k :=
  AddMonoidHom.mk' (dagger O) (dagger_add h)

/-- The involution of a box. -/
theorem dagger_of (x : P (false, n + k)) :
    dagger O (DirectSum.of (fun n => P (false, n + k)) n x) =
      DirectSum.of (fun n => P (false, n + k)) n (O.act (turnPicture k n) fun _ => O.star x) := by
  classical
  refine DFinsupp.sum_single_index ((congrArg _ (towerSingle_injective ?_)).trans (map_zero _))
  rw [towerSingle_turnPicture_star h]
  simp [turned]

/-- The involution of a box, in the calculus. -/
theorem toTower_dagger_of (x : P (false, n + k)) :
    toTower P k (dagger O (DirectSum.of (fun n => P (false, n + k)) n x)) =
      turned (subfactorCalculus h).toSliceCalculus false (2 * k)
        ((subfactorCalculus h).adj (towerSingle (c := (false, n + k)) x)) := by
  rw [dagger_of h, toTower_of, towerSingle_turnPicture_star h]

/-- The involution is an involution. -/
theorem dagger_dagger (a : GradedBoxes P k) : dagger O (dagger O a) = a := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [dagger_add h, dagger_add h, ha, hb]
  | of n x =>
    refine toTower_injective ?_
    rw [dagger_of h, toTower_dagger_of h, towerSingle_turnPicture_star h, toTower_of]
    refine turned_adj_turned (r := 2 * n) _ (even_two_mul k) (even_two_mul n) ?_
    rw [show 2 * k + 2 * n = 2 * (n + k) by omega]
    exact towerSingle_mem (c := (false, n + k)) x

/-- The involution exchanges the factors of a product. -/
theorem dagger_gradedMul (a b : GradedBoxes P k) :
    dagger O (gradedMul O a b) = gradedMul O (dagger O b) (dagger O a) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a a' ha ha' =>
    rw [gradedMul_add_left h, dagger_add h, dagger_add h, gradedMul_add_right h, ha, ha']
  | of m x =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add b b' hb hb' =>
      rw [gradedMul_add_right h, dagger_add h, dagger_add h, gradedMul_add_left h, hb, hb']
    | of n y =>
      refine toTower_injective ?_
      rw [dagger_of h, dagger_of h, toTower_gradedMul_of_of h, towerSingle_turnPicture_star h,
        towerSingle_turnPicture_star h, gradedMul_of_of h, Nat.min_comm n m,
        ← Fin.sum_univ_eq_sum_range]
      refine (congrArg (toTower P k) (map_sum (daggerHom h) _ _)).trans
        ((map_sum (toTower P k) _ _).trans (Finset.sum_congr rfl fun i _ => ?_))
      refine (toTower_dagger_of h _).trans ?_
      rw [towerSingle_joinBoxes h]
      exact turned_adj_joined _ (by omega) (by omega) (towerSingle_mem (c := (false, m + k)) x)
        (towerSingle_mem (c := (false, n + k)) y)

end Dagger

/-! ### The trace -/

section Trace

variable (h : IsSubfactor O δ) {m n : ℕ}

/-- An element on at least two points has no coefficient of the empty diagram. -/
theorem coeff_eq_zero {r : ℕ} {y : Tower P false} (hy : y ∈ (subfactorCalculus h).gr false r)
    (hr : r ≠ 0) : (subfactorCalculus h).coeff y = 0 := by
  have hy0 : y 0 = 0 := hy 0 (by omega)
  have e := towerCoeff_single h (0 : P (false, 0))
  rw [map_zero, map_zero] at e
  show O.scalar false (y 0) = 0
  rw [hy0, ← e]

/-- The trace of the component without strands on top, in the calculus. -/
theorem rightTrace_zero (a : GradedBoxes P k) :
    O.rightTrace (a 0) =
      (subfactorCalculus h).coeff ((subfactorCalculus h).contract 0 k (toTower P k a)) := by
  induction a using DirectSum.induction_on with
  | zero => rw [DirectSum.zero_apply, trace_eq h, map_zero, map_zero, map_zero, map_zero, map_zero,
      map_zero]
  | add a b ha hb =>
    rw [DirectSum.add_apply, map_add, map_add, map_add, ← ha, ← hb, trace_eq h, trace_eq h,
      trace_eq h, map_add, map_add, map_add]
  | of n x =>
    rw [toTower_of]
    rcases eq_or_ne n 0 with rfl | hne
    · rw [DirectSum.of_eq_same, trace_eq h]
      exact congrArg (fun j => (subfactorCalculus h).coeff ((subfactorCalculus h).contract 0 j
        (towerSingle (c := (false, 0 + k)) x))) (zero_add k)
    · rw [DirectSum.of_eq_of_ne _ _ _ hne.symm, trace_eq h, map_zero, map_zero, map_zero]
      refine (coeff_eq_zero h (r := 2 * n) ?_ (by omega)).symm
      refine (subfactorCalculus h).contract_mem ?_ (by omega)
      rw [show 2 * n + (k + k) = 2 * (n + k) by omega]
      exact towerSingle_mem (c := (false, n + k)) x

/-- The closed diagram does not change when an even number of strands is led around it. -/
theorem coeff_turned {r : ℕ} (hr : Even r) (x : P (false, r)) :
    (subfactorCalculus h).coeff ((subfactorCalculus h).contract 0 r
        (turned (subfactorCalculus h).toSliceCalculus false r (towerSingle (c := (false, r)) x))) =
      (subfactorCalculus h).coeff ((subfactorCalculus h).contract 0 r
        (towerSingle (c := (false, r)) x)) := by
  rw [← trace_eq h, ← h.spherical]
  suffices H : ∀ t, t = ShadedPlanar.shade false r →
      (subfactorCalculus h).coeff ((subfactorCalculus h).contract 0 r
        (turned (subfactorCalculus h).toSliceCalculus t r (towerSingle (c := (false, r)) x))) =
      O.leftTrace x from
    H false (by rw [← shade_eq_shade, shade_even _ hr])
  rintro _ rfl
  unfold Operations.leftTrace
  rw [← towerCoeff_single h, single_act_eq_towerWord h.toIsPlanarAlgebra]
  refine congrArg (towerCoeff h) ?_
  rw [Picture.closeLeft, towerWord, List.foldl_append]
  have e := foldl_mins (s := ShadedPlanar.shade false r) h.toIsPlanarAlgebra (fun _ : Unit => x) r
  rw [towerWord] at e
  rw [e, List.foldl_cons, List.foldl_append, foldl_maxes, foldl_maxes]
  rfl

/-- The trace form, in the calculus. -/
theorem traceForm_eq {r : ℕ} (x y : P (false, r)) :
    O.traceForm x y = (subfactorCalculus h).coeff ((subfactorCalculus h).contract 0 (r + r)
      ((subfactorCalculus h).ins 0 ((subfactorCalculus h).adj (towerSingle (c := (false, r)) y))
        (towerSingle (c := (false, r)) x))) := by
  rw [Operations.traceForm, trace_eq h, towerSingle_mul' h, towerSingle_star h,
    SliceCalculus.act_apply, SliceCalculus.contract_add, zero_add]

/-- The closed diagram does not change when an even number of strands is led around it, for
elements of the calculus. -/
theorem coeff_turned' {r : ℕ} (hr : Even r) {z : Tower P false}
    (hz : z ∈ (subfactorCalculus h).gr false (r + r)) :
    (subfactorCalculus h).coeff ((subfactorCalculus h).contract 0 r
        (turned (subfactorCalculus h).toSliceCalculus false r z)) =
      (subfactorCalculus h).coeff ((subfactorCalculus h).contract 0 r z) := by
  rcases tower_cases hz with rfl | ⟨i, a, hi, rfl⟩
  · simp [turned]
  · obtain rfl : i = r := by omega
    exact coeff_turned h hr a

variable {x y : Tower P false}

/-- The closed diagram of two boxes joined along all their strands. -/
theorem coeff_joined (hx : x ∈ (subfactorCalculus h).gr false (2 * (n + k)))
    (hy : y ∈ (subfactorCalculus h).gr false (2 * (n + k))) :
    (subfactorCalculus h).coeff ((subfactorCalculus h).contract 0 k
      (joined (subfactorCalculus h).toSliceCalculus k n n (2 * n)
        (turned (subfactorCalculus h).toSliceCalculus false (2 * k) y) x)) =
      (subfactorCalculus h).coeff ((subfactorCalculus h).contract 0 (2 * (n + k))
        ((subfactorCalculus h).ins 0 y x)) := by
  have hV := (subfactorCalculus h).ins_mem (PlanarEmbedding.shade_zero false).symm hy hx
    (Nat.zero_le _)
  have hZ := (subfactorCalculus h).contract_mem (b := 2 * n) (c := 2 * k) (m := 2 * k + 2 * k)
    (by convert hV using 2; omega) (by omega)
  have e := (subfactorCalculus h).contract_add (2 * k) (2 * n) 0 ((subfactorCalculus h).ins 0 y x)
  rw [zero_add, show 2 * k + 2 * n = 2 * (n + k) by omega] at e
  rw [contract_joined_turned _ hx hy, e, coeff_turned' h (even_two_mul k) hZ]

/-- In the closed diagram of two boxes strands may be led around either of them. -/
theorem coeff_ins_turned (hx : x ∈ (subfactorCalculus h).gr false (2 * (n + k)))
    (hy : y ∈ (subfactorCalculus h).gr false (2 * (n + k))) :
    (subfactorCalculus h).coeff ((subfactorCalculus h).contract 0 (2 * (n + k))
        ((subfactorCalculus h).ins 0
          (turned (subfactorCalculus h).toSliceCalculus false (2 * k) y) x)) =
      (subfactorCalculus h).coeff ((subfactorCalculus h).contract 0 (2 * (n + k))
        ((subfactorCalculus h).ins 0 y
          (turned (subfactorCalculus h).toSliceCalculus false (2 * k) x))) := by
  have hev := eq_shade_two_mul false
  have hx' : x ∈ (subfactorCalculus h).gr false (2 * k + 2 * n) := by convert hx using 2; omega
  have hy' : y ∈ (subfactorCalculus h).gr false (2 * k + 2 * n) := by convert hy using 2; omega
  have hV := (subfactorCalculus h).ins_mem (hev k) hy hx (by omega)
  have e₁ := (subfactorCalculus h).contract_add (2 * n) (2 * k) 0 ((subfactorCalculus h).ins 0
    (turned (subfactorCalculus h).toSliceCalculus false (2 * k) y) x)
  have e₂ := (subfactorCalculus h).contract_add (2 * k) (2 * n) 0 ((subfactorCalculus h).ins 0 y
    (turned (subfactorCalculus h).toSliceCalculus false (2 * k) x))
  rw [zero_add, show 2 * n + 2 * k = 2 * (n + k) by omega] at e₁
  rw [zero_add, show 2 * k + 2 * n = 2 * (n + k) by omega] at e₂
  have e₃ := ins_turned (subfactorCalculus h).toSliceCalculus (q := 0) (hev k)
    (PlanarEmbedding.shade_zero false).symm (by rw [zero_add]; exact hev k) hx' hy (Nat.zero_le _)
  have e₄ := contract_turned (subfactorCalculus h).toSliceCalculus (q := 2 * k) (r := 2 * k)
    (j := 2 * n) (hev k) (w := (subfactorCalculus h).ins (2 * k) y x) (by convert hV using 2; omega)
    le_rfl
  have e₅ := (subfactorCalculus h).contract_contract (a := 2 * n) (b := 2 * k) (c := 0) (q := 0)
    (m := 0) (y := (subfactorCalculus h).ins (2 * k) y x) (by convert hV using 2; omega) le_rfl
    le_rfl
  rw [e₁, contract_ins_turned _ (even_two_mul k) hy' hx', e₂, e₃, zero_add, e₄,
    coeff_turned' h (even_two_mul k)
      ((subfactorCalculus h).contract_mem (by convert hV using 2; omega) (by omega)), ← e₅,
    zero_add]

/-- The closed diagram of two boxes joined along all their strands does not depend on their
order. -/
theorem coeff_joined_comm (hx : x ∈ (subfactorCalculus h).gr false (2 * (n + k)))
    (hy : y ∈ (subfactorCalculus h).gr false (2 * (n + k))) :
    (subfactorCalculus h).coeff ((subfactorCalculus h).contract 0 k
        (joined (subfactorCalculus h).toSliceCalculus k n n (2 * n) x y)) =
      (subfactorCalculus h).coeff ((subfactorCalculus h).contract 0 k
        (joined (subfactorCalculus h).toSliceCalculus k n n (2 * n) y x)) := by
  have key : ∀ w ∈ (subfactorCalculus h).gr false (2 * (n + k)),
      ∃ v ∈ (subfactorCalculus h).gr false (2 * (n + k)),
        turned (subfactorCalculus h).toSliceCalculus false (2 * k) v = w := fun w hw => by
    rw [show 2 * (n + k) = 2 * k + 2 * n by omega] at hw ⊢
    exact ⟨_, (subfactorCalculus h).adj_mem (turned_mem _ (eq_shade_two_mul false k)
      ((subfactorCalculus h).adj_mem hw)), turned_adj_turned (subfactorCalculus h).toStarCalculus
        (even_two_mul k) (even_two_mul n) hw⟩
  obtain ⟨x', hx', rfl⟩ := key x hx
  obtain ⟨y', hy', rfl⟩ := key y hy
  rw [coeff_joined h hy hx', ← coeff_ins_turned h hy' hx', coeff_joined h hx hy',
    (subfactorCalculus h).contract_ins_symm (even_two_mul _) hy' hx]

include h

/-- The trace form is additive in its first argument. -/
theorem traceForm_add_left {r : ℕ} (x x' y : P (false, r)) :
    O.traceForm (x + x') y = O.traceForm x y + O.traceForm x' y := by
  simp [traceForm_eq h]

/-- The trace form is additive in its second argument. -/
theorem traceForm_add_right {r : ℕ} (x y y' : P (false, r)) :
    O.traceForm x (y + y') = O.traceForm x y + O.traceForm x y' := by
  simp [traceForm_eq h]

/-- The trace form vanishes when its first argument does. -/
theorem traceForm_zero_left {r : ℕ} (y : P (false, r)) : O.traceForm 0 y = 0 := by
  simp [traceForm_eq h]

/-- The trace form vanishes when its second argument does. -/
theorem traceForm_zero_right {r : ℕ} (x : P (false, r)) : O.traceForm x 0 = 0 := by
  simp [traceForm_eq h]

/-- The inner product is additive in its first argument. -/
theorem gradedForm_add_left (a a' b : GradedBoxes P k) :
    gradedForm O (a + a') b = gradedForm O a b + gradedForm O a' b := by
  classical
  unfold gradedForm
  rw [← mul_add]
  exact congrArg _ (DFinsupp.sum_add_index (fun n => traceForm_zero_left h _)
    fun n x x' => traceForm_add_left h _ _ _)

/-- The inner product is additive in its second argument. -/
theorem gradedForm_add_right (a b b' : GradedBoxes P k) :
    gradedForm O a (b + b') = gradedForm O a b + gradedForm O a b' := by
  classical
  unfold gradedForm
  rw [← mul_add, ← DFinsupp.sum_add]
  exact congrArg _ (Finset.sum_congr rfl fun n _ => traceForm_add_right h _ _ _)

omit h in
/-- The inner product vanishes when its first argument does. -/
@[simp] theorem gradedForm_zero_left (b : GradedBoxes P k) : gradedForm O 0 b = 0 := by
  classical
  unfold gradedForm
  rw [DFinsupp.sum_zero_index, mul_zero]

/-- The inner product vanishes when its second argument does. -/
theorem gradedForm_zero_right (a : GradedBoxes P k) : gradedForm O a 0 = 0 := by
  simpa using gradedForm_add_right h a 0 0

/-- The inner product of a box with an element. -/
theorem gradedForm_of_left (x : P (false, n + k)) (b : GradedBoxes P k) :
    gradedForm O (DirectSum.of (fun n => P (false, n + k)) n x) b =
      O.loopParameter⁻¹ ^ k * O.traceForm x (b n) := by
  classical
  unfold gradedForm
  exact congrArg _ (DFinsupp.sum_single_index (traceForm_zero_left h _))

/-- The trace is additive. -/
theorem gradedTrace_add (a b : GradedBoxes P k) :
    gradedTrace O (a + b) = gradedTrace O a + gradedTrace O b := by
  simp only [gradedTrace, rightTrace_zero h, map_add, mul_add]

/-- The trace vanishes at zero. -/
theorem gradedTrace_zero : gradedTrace O (0 : GradedBoxes P k) = 0 := by
  simp only [gradedTrace, rightTrace_zero h, map_zero, mul_zero]

/-- The trace of the product of two boxes. -/
theorem gradedTrace_gradedMul_of_of (x : P (false, m + k)) (y : P (false, n + k)) :
    gradedTrace O (gradedMul O (DirectSum.of (fun n => P (false, n + k)) m x)
        (DirectSum.of (fun n => P (false, n + k)) n y)) =
      if m = n then O.loopParameter⁻¹ ^ k * (subfactorCalculus h).coeff
        ((subfactorCalculus h).contract 0 k (joined (subfactorCalculus h).toSliceCalculus k m m
          (2 * m) (towerSingle (c := (false, m + k)) x) (towerSingle (c := (false, n + k)) y)))
      else 0 := by
  have hzero : ∀ i ∈ Finset.range (2 * min m n + 1), m + n - i ≠ 0 →
      (subfactorCalculus h).coeff ((subfactorCalculus h).contract 0 k
        (joined (subfactorCalculus h).toSliceCalculus k m n i
          (towerSingle (c := (false, m + k)) x) (towerSingle (c := (false, n + k)) y))) = 0 :=
      fun i hi hne => by
    rw [Finset.mem_range] at hi
    have hj := joined_mem (subfactorCalculus h).toSliceCalculus (i := i) (by omega) (by omega)
      (towerSingle_mem (c := (false, m + k)) x) (towerSingle_mem (c := (false, n + k)) y)
    refine coeff_eq_zero h (r := 2 * (m + n - i)) ?_ (by omega)
    refine (subfactorCalculus h).contract_mem ?_ (by omega)
    rwa [show 2 * (m + n - i) + (k + k) = 2 * (m + n - i + k) by omega]
  rw [gradedTrace, rightTrace_zero h, toTower_gradedMul_of_of h, map_sum, map_sum]
  split_ifs with hmn
  · subst hmn
    rw [Finset.sum_eq_single (2 * m)]
    · intro i hi hne
      have hi' := hi
      rw [Finset.mem_range] at hi'
      exact hzero i hi (by omega)
    · intro hi
      rw [Finset.mem_range] at hi
      omega
  · rw [Finset.sum_eq_zero fun i hi => hzero i hi ?_, mul_zero]
    rw [Finset.mem_range] at hi
    omega

/-- The trace is a trace. -/
theorem gradedTrace_gradedMul_comm (a b : GradedBoxes P k) :
    gradedTrace O (gradedMul O a b) = gradedTrace O (gradedMul O b a) := by
  induction a using DirectSum.induction_on with
  | zero => rw [gradedMul_zero_right, gradedMul_zero_left]
  | add a a' ha ha' =>
    rw [gradedMul_add_right h, gradedMul_add_left h, gradedTrace_add h, gradedTrace_add h, ha, ha']
  | of m x =>
    induction b using DirectSum.induction_on with
    | zero => rw [gradedMul_zero_right, gradedMul_zero_left]
    | add b b' hb hb' =>
      rw [gradedMul_add_right h, gradedMul_add_left h, gradedTrace_add h, gradedTrace_add h, hb,
        hb']
    | of n y =>
      rw [gradedTrace_gradedMul_of_of h, gradedTrace_gradedMul_of_of h]
      rcases eq_or_ne m n with rfl | hne
      · rw [if_pos rfl, if_pos rfl, coeff_joined_comm h (towerSingle_mem (c := (false, m + k)) x)
          (towerSingle_mem (c := (false, m + k)) y)]
      · rw [if_neg hne, if_neg hne.symm]

/-- The inner product is given by the trace, the product and the involution. -/
theorem gradedTrace_dagger_gradedMul (a b : GradedBoxes P k) :
    gradedTrace O (gradedMul O (dagger O b) a) = gradedForm O a b := by
  induction a using DirectSum.induction_on with
  | zero => rw [gradedMul_zero_right, gradedForm_zero_left, gradedTrace_zero h]
  | add a a' ha ha' =>
    rw [gradedMul_add_right h, gradedTrace_add h, gradedForm_add_left h, ha, ha']
  | of n x =>
    induction b using DirectSum.induction_on with
    | zero => rw [dagger_zero, gradedMul_zero_left, gradedForm_zero_right h, gradedTrace_zero h]
    | add b b' hb hb' =>
      rw [dagger_add h, gradedMul_add_left h, gradedTrace_add h, gradedForm_add_right h, hb, hb']
    | of m y =>
      rw [gradedForm_of_left h, dagger_of h, gradedTrace_gradedMul_of_of h]
      rcases eq_or_ne m n with rfl | hne
      · rw [if_pos rfl, DirectSum.of_eq_same, towerSingle_turnPicture_star h,
          coeff_joined h (towerSingle_mem (c := (false, m + k)) x)
            ((subfactorCalculus h).adj_mem (towerSingle_mem (c := (false, m + k)) y)),
          traceForm_eq h, two_mul]
      · rw [if_neg hne, DirectSum.of_eq_of_ne _ _ _ hne.symm, traceForm_zero_right h, mul_zero]

omit h in
/-- The closed diagram of `r` strands consists of `r` loops. -/
theorem coeff_contract_idn (h : IsSubfactor O δ) (r : ℕ) :
    (subfactorCalculus h).coeff ((subfactorCalculus h).contract 0 r
      ((subfactorCalculus h).idn false r)) = (δ : ℂ) ^ r := by
  induction r with
  | zero => exact (subfactorCalculus h).coeff_unit false
  | succ r ih =>
    rw [SliceCalculus.contract_add _ r 1 0, Nat.zero_add, SliceCalculus.idn_succ,
      SliceCalculus.contract_succ, SliceCalculus.contract_zero,
      SliceCalculus.cap_cup_self _ (SliceCalculus.idn_mem _ r) (Nat.le_add_right r r), map_smul,
      map_smul, ih, smul_eq_mul, pow_succ']
    rfl

/-- The trace of the unit is one. -/
theorem gradedTrace_one :
    gradedTrace O (DirectSum.of (fun n => P (false, n + k)) 0 (O.unit false (0 + k))) = 1 := by
  have hδ : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.pos_delta.ne'
  rw [gradedTrace, rightTrace_zero h, toTower_of, towerSingle_unit h, zero_add,
    coeff_contract_idn h, O.loopParameter_of_isSubfactor h]
  rw [← mul_pow, inv_mul_cancel₀ hδ, one_pow]

/-- The inner product is positive definite. -/
theorem gradedForm_self_pos (a : GradedBoxes P k) (ha : a ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ gradedForm O a a = (r : ℂ) := by
  classical
  have key : ∀ n, ∃ r : ℝ, (a n ≠ 0 → 0 < r) ∧ O.traceForm (a n) (a n) = (r : ℂ) := fun n => by
    by_cases hn : a n = 0
    · exact ⟨0, fun h' => absurd hn h', by rw [hn, traceForm_zero_left h, Complex.ofReal_zero]⟩
    · obtain ⟨r, hr, he⟩ := h.positive _ _ hn
      exact ⟨r, fun _ => hr, he⟩
  choose r hr he using key
  have hne : (DFinsupp.support a).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, DFinsupp.support_eq_empty]
    exact ha
  refine ⟨δ⁻¹ ^ k * ∑ n ∈ DFinsupp.support a, r n, mul_pos (pow_pos (inv_pos.2 h.pos_delta) k)
    (Finset.sum_pos (fun n hn => hr n (DFinsupp.mem_support_iff.1 hn)) hne), ?_⟩
  unfold gradedForm
  rw [O.loopParameter_of_isSubfactor h, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
    Complex.ofReal_sum]
  refine congrArg _ (Finset.sum_congr ?_ fun n _ => he n)
  congr!

end Trace

/-! ### Boxes without strands on top or on the sides -/

section Extreme

variable (h : IsSubfactor O δ) {n : ℕ}

include h

/-- On boxes without strands on top the product is the opposite of the composition. -/
theorem gradedMul_of_zero (x y : P (false, 0 + k)) :
    gradedMul O (DirectSum.of (fun n => P (false, n + k)) 0 x)
        (DirectSum.of (fun n => P (false, n + k)) 0 y) =
      DirectSum.of (fun n => P (false, n + k)) 0 (O.mul y x) := by
  refine toTower_injective ?_
  rw [toTower_gradedMul_of_of h, toTower_of, towerSingle_mul' h]
  generalize towerSingle (c := (false, 0 + k)) x = X
  generalize towerSingle (c := (false, 0 + k)) y = Y
  simp [joined, SliceCalculus.act_apply]

/-- On boxes without strands on top the involution is the adjoint. -/
theorem dagger_of_zero (x : P (false, 0 + k)) :
    dagger O (DirectSum.of (fun n => P (false, n + k)) 0 x) =
      DirectSum.of (fun n => P (false, n + k)) 0 (O.star x) := by
  refine toTower_injective ?_
  have hx := (subfactorCalculus h).adj_mem (towerSingle_mem (c := (false, 0 + k)) x)
  rw [toTower_dagger_of h, toTower_of, towerSingle_star h]
  exact turned_self _ (even_two_mul k) (by convert hx using 2; dsimp only; omega)

/-- On boxes without strands on the sides the involution is the adjoint. -/
theorem dagger_of_noSides (x : P (false, n + 0)) :
    dagger O (DirectSum.of (fun n => P (false, n + 0)) n x) =
      DirectSum.of (fun n => P (false, n + 0)) n (O.star x) := by
  refine toTower_injective ?_
  rw [toTower_dagger_of h, toTower_of, towerSingle_star h]
  exact SliceCalculus.ins_unit _
    ((subfactorCalculus h).adj_mem (towerSingle_mem (c := (false, n + 0)) x))

end Extreme

/-! ### Closing strands -/

section Close

variable (h : IsSubfactor O δ) {n : ℕ}

/-- A box with its lowest strands on the two sides joined, in the calculus. -/
theorem towerSingle_closePicture (x : P (false, n + (k + 1))) :
    towerSingle (O.act (closePicture k n) fun _ => x) =
      (subfactorCalculus h).cap (2 * n + k) (towerSingle (c := (false, n + (k + 1))) x) := by
  rw [single_act_eq_towerWord h.toIsPlanarAlgebra]
  exact congrArg (towerCap h.toIsPlanarAlgebra (2 * n + k))
    (towerIns_unit h.toIsPlanarAlgebra (s := false) x)

/-- A box with its last two strands on top joined, in the calculus. -/
theorem towerSingle_capPicture (x : P (false, n + 1 + k)) :
    towerSingle (O.act (capPicture k n) fun _ => x) =
      (subfactorCalculus h).cap (2 * n) (towerSingle (c := (false, n + 1 + k)) x) := by
  rw [single_act_eq_towerWord h.toIsPlanarAlgebra]
  exact congrArg (towerCap h.toIsPlanarAlgebra (2 * n))
    (towerIns_unit h.toIsPlanarAlgebra (s := false) x)

include h

/-- The conditional expectation is additive. -/
theorem gradedExpectation_add (a b : GradedBoxes P (k + 1)) :
    gradedExpectation O (a + b) = gradedExpectation O a + gradedExpectation O b := by
  classical
  unfold gradedExpectation
  refine DFinsupp.sum_add_index (fun n => ?_) fun n x y => ?_
  · refine (congrArg _ (towerSingle_injective ?_)).trans (map_zero _)
    rw [map_smul, towerSingle_closePicture h]
    simp
  · rw [← map_add]
    refine congrArg _ (towerSingle_injective ?_)
    rw [map_add, map_smul, map_smul, map_smul]
    iterate 3 rw [towerSingle_closePicture h]
    simp

omit h in
/-- The conditional expectation of zero is zero. -/
@[simp] theorem gradedExpectation_zero :
    gradedExpectation O (0 : GradedBoxes P (k + 1)) = 0 := by
  classical
  exact DFinsupp.sum_zero_index

/-- The conditional expectation of a box. -/
theorem gradedExpectation_of (x : P (false, n + (k + 1))) :
    gradedExpectation O (DirectSum.of (fun n => P (false, n + (k + 1))) n x) =
      DirectSum.of (fun n => P (false, n + k)) n
        (O.loopParameter⁻¹ • O.act (closePicture k n) fun _ => x) := by
  classical
  refine DFinsupp.sum_single_index ((congrArg _ (towerSingle_injective ?_)).trans (map_zero _))
  rw [map_smul, towerSingle_closePicture h]
  simp

/-- The conditional expectation preserves the trace. -/
theorem gradedTrace_gradedExpectation (a : GradedBoxes P (k + 1)) :
    gradedTrace O (gradedExpectation O a) = gradedTrace O a := by
  induction a using DirectSum.induction_on with
  | zero => rw [gradedExpectation_zero, gradedTrace_zero h, gradedTrace_zero h]
  | add a b ha hb =>
    rw [gradedExpectation_add h, gradedTrace_add h, gradedTrace_add h, ha, hb]
  | of n x =>
    have hx : towerSingle (c := (false, n + (k + 1))) x ∈
        (subfactorCalculus h).gr false (2 * (n + (k + 1))) :=
      towerSingle_mem (c := (false, n + (k + 1))) x
    rw [gradedExpectation_of h, gradedTrace, gradedTrace, rightTrace_zero h, rightTrace_zero h,
      toTower_of, toTower_of, map_smul, towerSingle_closePicture h, map_smul, map_smul, smul_eq_mul,
      ← mul_assoc, ← pow_succ]
    refine congrArg _ ?_
    rcases eq_or_ne n 0 with rfl | hne
    · have e := (subfactorCalculus h).contract_add k 1 0
        (towerSingle (c := (false, 0 + (k + 1))) x)
      rw [e, mul_zero]
      rfl
    · generalize towerSingle (c := (false, n + (k + 1))) x = X at hx ⊢
      have e₁ := (subfactorCalculus h).cap_mem (p := 2 * n + k) (m := 2 * n + (k + k)) (y := X)
        (by convert hx using 2; omega) (by omega)
      rw [coeff_eq_zero h ((subfactorCalculus h).contract_mem e₁ (Nat.zero_le _)) (by omega),
        coeff_eq_zero h ((subfactorCalculus h).contract_mem (m := 2 * n)
          (by convert hx using 2; omega) (Nat.zero_le _)) (by omega)]

/-- The conditional expectation of a box with a further strand below it is the box. -/
theorem gradedExpectation_strand (x : P (false, n + k))
    (T : Picture (fun _ : Unit => ((false, n + k) : Colour)) (false, n + (k + 1)))
    (hT : T.word = [Slice.disc 0 (), Slice.min (2 * n + k)]) :
    gradedExpectation O (DirectSum.of (fun n => P (false, n + (k + 1))) n (O.act T fun _ => x)) =
      DirectSum.of (fun n => P (false, n + k)) n x := by
  have hδ : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.pos_delta.ne'
  have e : towerSingle (O.act T fun _ => x) =
      (subfactorCalculus h).cup (2 * n + k) (towerSingle (c := (false, n + k)) x) := by
    rw [single_act_eq_towerWord h.toIsPlanarAlgebra, hT]
    exact congrArg (towerCup h.toIsPlanarAlgebra (2 * n + k))
      (towerIns_unit h.toIsPlanarAlgebra (s := false) x)
  rw [gradedExpectation_of h]
  refine congrArg _ (towerSingle_injective ?_)
  rw [map_smul, towerSingle_closePicture h, e, (subfactorCalculus h).cap_cup_self
    (towerSingle_mem (c := (false, n + k)) x) (by dsimp only; omega), smul_smul,
    O.loopParameter_of_isSubfactor h, show (subfactorCalculus h).δ = δ from rfl,
    inv_mul_cancel₀ hδ, one_smul]

/-- Joining the last two strands on top of a box that has such strands. -/
theorem capTop_of_succ (x : P (false, n + 1 + k)) :
    capTop O (DirectSum.of (fun n => P (false, n + k)) (n + 1) x) =
      DirectSum.of (fun n => P (false, n + k)) n (O.act (capPicture k n) fun _ => x) := by
  classical
  refine DFinsupp.sum_single_index ((congrArg _ (towerSingle_injective ?_)).trans (map_zero _))
  rw [towerSingle_capPicture h]
  simp

omit h [∀ c, Module ℂ (P c)] in
/-- Boxes without strands on top are sent to zero. -/
theorem capTop_of_zero (x : P (false, 0 + k)) :
    capTop O (DirectSum.of (fun n => P (false, n + k)) 0 x) = 0 := by
  classical
  exact DFinsupp.sum_single_index rfl

/-- Joining the last two strands on top is the product with a cup in which both strands of the cup
are used. -/
theorem capTop_of_eq_joinBoxes (x : P (false, n + 1 + k))
    (T : Picture (Empty.elim : Empty → Colour) (false, 1 + k))
    (hT : T.word = mins 0 k ++ [Slice.min 0]) :
    capTop O (DirectSum.of (fun n => P (false, n + k)) (n + 1) x) =
      DirectSum.of (fun n => P (false, n + k)) (n + 1 + 1 - 2)
        (joinBoxes O 2 (by omega) (by omega) x (O.act T nofun)) := by
  have e : towerSingle (O.act T nofun) =
      (subfactorCalculus h).cup 0 ((subfactorCalculus h).idn false k) := by
    rw [single_act_eq_towerWord h.toIsPlanarAlgebra, hT, towerWord_concat,
      foldl_mins h.toIsPlanarAlgebra]
    rfl
  refine toTower_injective ?_
  rw [capTop_of_succ h, toTower_of, toTower_of, towerSingle_capPicture h, towerSingle_joinBoxes h,
    e]
  exact (joined_cup _ (towerSingle_mem (c := (false, n + 1 + k)) x)).symm

end Close

end Published.PlanarAlgebra

end
