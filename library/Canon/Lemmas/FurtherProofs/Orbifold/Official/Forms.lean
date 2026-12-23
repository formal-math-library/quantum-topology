/-
Sections and one-forms of a bifold bundle as functions with values in the quaternions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.Value
import Canon.Lemmas.FurtherProofs.Orbifold.Invariant.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Chosen
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OverForms

/-!
# Sections and one-forms of a bifold bundle

The sections of the adjoint bundle of a bifold bundle are functions on the bifold with imaginary
quaternions as values: the values at the chosen points of the manifold over the bifold.  One-forms
are functions in the same way, by their values on the frame.  The smooth sections and forms of the
bundle of quaternion algebras with imaginary values are those of the bifold bundle, also at singular
points.

## Main definitions

* `FurtherProofs.Orbifold.Official.toSection`, `FurtherProofs.Orbifold.Official.toForm`:
  a section and a one-form as functions.
* `FurtherProofs.Orbifold.Official.ofSection`, `FurtherProofs.Orbifold.Official.ofForm`: back.

## Main results

* `FurtherProofs.Orbifold.Official.pullSection_toSection`,
  `FurtherProofs.Orbifold.Official.pullForm_toForm`: these functions on the manifold over the
  bifold.
* `FurtherProofs.Orbifold.Official.isSmooth_toSection`,
  `FurtherProofs.Orbifold.Official.isZeroForm_ofSection`,
  `FurtherProofs.Orbifold.Official.isSmooth_toForm`,
  `FurtherProofs.Orbifold.Official.isOneForm_ofForm`: smoothness.
* `FurtherProofs.Orbifold.Official.toSection_ofSection`,
  `FurtherProofs.Orbifold.Official.ofSection_toSection`,
  `FurtherProofs.Orbifold.Official.toForm_ofForm`,
  `FurtherProofs.Orbifold.Official.ofForm_toForm`: the two ways are inverse to each other.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open GaugeAnalysis.BifoldConnection (contDiff_star)
open FurtherProofs.Orbifold.OrbifoldSpace
open FarTopology.Excision FarTopology.Excision.ParallelFrame
open FurtherProofs.InstantonKnot.Official (quaternionTurn quaternionTurn_spinValue_of_mul
  skewOf_quaternionTurn skewOf_spinValue formValue coordinates)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {K : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M K}

/-- A section of the adjoint bundle as a function. -/
def toSection (γ : FrameZeroForm A) (p : Bifold A) : ℍ[ℝ] :=
  spinValue (γ (Over.index (lift p)) (Over.coord (lift p)))

variable {P : BifoldBundle A} {γ : FrameZeroForm A}

/-- The function on the manifold over the bifold which belongs to a section. -/
theorem pullSection_toSection (hγ : P.IsZeroForm γ) (y : Over A) :
    pullSection (fun m y => quaternionTurn (rotation P m y)) (toSection γ) y =
      spinValue (γ y.index y.coord) := by
  obtain ⟨U, ψ, h, hh, hU, hψ, hr, -⟩ :=
    exists_isFrameChange_move P (lift_mem_source y) (move_base y)
  have h1 := hh.mul_zeroForm hγ hU
  rw [hψ] at h1
  rw [pullSection, ← hr]
  exact quaternionTurn_spinValue_of_mul (hh.isRotation hU) (hγ.2.2.1 _ _) h1

theorem re_toSection (γ : FrameZeroForm A) (p : Bifold A) : (toSection γ p).re = 0 :=
  FlatModel.spin_re _

variable (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))

/-- The chart chosen at a point of the manifold over the bifold is the only one there. -/
theorem baseChart_over (y : Over A) : InstantonKnot.Official.baseChart (I := 𝓘(ℝ, Coord n))
    (overMetric g) (isOriented_overAtlas A) (fun i => hA i.1) y = y.index := by
  obtain ⟨x, -, h⟩ := InstantonKnot.Official.mem_baseChart (I := 𝓘(ℝ, Coord n)) (overMetric g)
    (isOriented_overAtlas A) (fun i => hA i.1) y
  exact (Over.index_mk _ x).symm.trans (congrArg Over.index h)

variable {B : FrameOneForm A} (hB : P.IsConnection B)

/-- **A section of the adjoint bundle is a smooth section.** -/
theorem isSmooth_toSection (hγ : P.IsZeroForm γ) :
    (quaternionBundle g ho hA hB).IsSmooth (toSection γ) := by
  refine ((isInvariant_overQuaternions g ho hA hB).isSmooth_quaternionBundle _).2 ?_
  exact (congrArg (overQuaternions g hA hB).IsSmooth (funext fun y => (pullSection_toSection hγ
    y).trans (toSection_over g hA γ y).symm)).mpr (InstantonKnot.Official.isSmooth_toSection
      (I := 𝓘(ℝ, Coord n)) (overMetric g) (isOriented_overAtlas A) (fun i => hA i.1)
        (isConnection_overForm hB) (isZeroForm_over hγ))

open scoped Classical in
/-- A function as a section of the adjoint bundle. -/
def ofSection (P : BifoldBundle A) (f : Bifold A → ℍ[ℝ]) : FrameZeroForm A := fun i x =>
  if x ∈ A.domain i then star (turnChosen P i x) * skewOf (f (A.chart i x)) * turnChosen P i x
  else 0

variable {f : Bifold A → ℍ[ℝ]} {i : A.Index} {j : charts A} {U : Set (Coord n)}
  {φ : Coord n → Coord n} {h : Coord n → End3} {r x : Coord n}

/-- A function on the manifold over the bifold as a section. -/
private theorem ofSection_over (q : Over A → ℍ[ℝ]) (hx : x ∈ A.domain j) :
    InstantonKnot.Official.ofSection (I := 𝓘(ℝ, Coord n)) (overMetric g) (isOriented_overAtlas A)
      (fun i => hA i.1) (overBundle A) q j x = skewOf (q (Over.mk j x)) := by
  have h1 := InstantonKnot.Official.chartTurn_baseChart (I := 𝓘(ℝ, Coord n)) (overMetric g)
    (isOriented_overAtlas A) (fun i => hA i.1) (overBundle A) (Over.mk j x) (q (Over.mk j x))
  rw [baseChart_over, Over.index_mk] at h1
  exact (if_pos hx).trans (congrArg skewOf h1)

private theorem conj_mul {R S S' T : End3} (hR : star R * R = 1) (e : S' * R = R * S) :
    star T * S * T = star (R * T) * S' * (R * T) := by
  calc star T * S * T = star T * (star R * R) * S * T := by rw [hR, mul_one]
    _ = star T * star R * (R * S) * T := by simp only [mul_assoc]
    _ = _ := by rw [← e, star_mul]; simp only [mul_assoc]

private theorem star_conj {S T : End3} (hS : star S = -S) :
    star (star T * S * T) = -(star T * S * T) := by
  rw [star_mul, star_mul, star_star, hS, mul_assoc]
  exact (congrArg (star T * ·) (neg_mul S T)).trans (mul_neg (star T) (S * T))

private theorem ofSection_eq_of_isFree (H : IsFrameChange P i j U φ h) (hr : r ∈ U)
    (hf : IsFree (A.axes i) r) : ofSection P f i r = star (h r) * skewOf (pullSection
      (fun m y => quaternionTurn (rotation P m y)) f (Over.mk j (φ r))) * h r := by
  obtain ⟨W, ψ, k, hk, hW, hkr, -, h1, -⟩ := exists_factor H hr hf
  have h2 := hk.isRotation hW
  have h3 : pullSection (fun m y => quaternionTurn (rotation P m y)) f (Over.mk j (φ r)) =
      quaternionTurn (k (chosen i r).coord) (f (A.chart i r)) := by
    rw [hkr, pullSection, proj_mk_of_isLift H.isLift hr]
    rfl
  rw [ofSection, if_pos (H.isLift.2.1 hr), h1, h3]
  exact conj_mul h2.1 (skewOf_quaternionTurn h2 _)

private theorem contDiffOn_skewOf (hf : (quaternionBundle g ho hA hB).IsSmooth f)
    (H : IsFrameChange P i j U φ h) : ContDiffOn ℝ ∞ (fun x => star (h x) * skewOf (pullSection
      (fun m y => quaternionTurn (rotation P m y)) f (Over.mk j (φ x))) * h x) U := by
  have h1 := (InstantonKnot.Official.isZeroForm_ofSection (I := 𝓘(ℝ, Coord n)) (overMetric g)
    (isOriented_overAtlas A) (fun i => hA i.1) (isConnection_overForm hB)
      (((isInvariant_overQuaternions g ho hA hB).isSmooth_quaternionBundle _).1 hf)).1 j
  have h2 := (h1.congr fun x hx => (ofSection_over g hA _ hx).symm).comp H.isLift.2.2.2.1
    H.isLift.2.2.1
  exact ((contDiff_star.comp_contDiffOn H.contDiffOn).clm_comp h2).clm_comp H.contDiffOn

/-- A smooth section in a chart, by any change of charts. -/
private theorem ofSection_eq (hf : (quaternionBundle g ho hA hB).IsSmooth f)
    (H : IsFrameChange P i j U φ h) (hx : x ∈ U) : ofSection P f i x = star (h x) * skewOf
      (pullSection (fun m y => quaternionTurn (rotation P m y)) f (Over.mk j (φ x))) * h x := by
  obtain ⟨V, t, ht, hV, htx, htc⟩ := exists_isFrameChange_toChosen P (H.isLift.2.1 hx)
  have h1 := eqOn_of_isFree (T := A.axes i) (H.isLift.1.inter ht.isLift.1)
    ((contDiffOn_skewOf g ho hA hB hf H).continuousOn.mono inter_subset_left)
    ((contDiffOn_skewOf g ho hA hB hf ht).continuousOn.mono inter_subset_right)
    (fun r hr hfr => (ofSection_eq_of_isFree H hr.1 hfr).symm.trans
      (ofSection_eq_of_isFree ht hr.2 hfr)) ⟨hx, hV⟩
  have h2 := (isInvariant_overQuaternions g ho hA hB).pullSection_lift f (A.chart i x)
  refine Eq.trans ?_ h1.symm
  beta_reduce
  rw [ofSection, if_pos (H.isLift.2.1 hx), htx, htc, Over.mk_coord]
  exact congrArg (fun q => star (turnChosen P i x) * skewOf q * turnChosen P i x) h2.symm

/-- **A smooth section is a section of the adjoint bundle.** -/
theorem isZeroForm_ofSection (hf : (quaternionBundle g ho hA hB).IsSmooth f) :
    P.IsZeroForm (ofSection P f) := by
  refine ⟨fun i x hx => ?_, fun i x hx => if_neg hx, fun i x => ?_, fun i j U ψ hl r hr hfr => ?_⟩
  · obtain ⟨V, t, ht, hV, -⟩ := exists_isFrameChange_toChosen P hx
    refine (((contDiffOn_skewOf g ho hA hB hf ht).contDiffAt
      (ht.isLift.1.mem_nhds hV)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [ht.isLift.1.mem_nhds hV] with y hy using ofSection_eq g ho hA hB hf ht hy
  · unfold ofSection
    split_ifs
    · exact star_conj (star_skewOf _)
    · exact star_zero_end3.trans neg_zero.symm
  · obtain ⟨h, H⟩ := exists_isFrameChange P hl
    obtain ⟨V, t, ht, hV, -⟩ := exists_isFrameChange_toChosen P (hl.2.2.1 hr)
    rw [← H.apply_eq hr hfr, ofSection_eq g ho hA hB hf (H.trans ht) ⟨hr, hV⟩,
      ofSection_eq g ho hA hB hf ht hV, star_mul]
    simp only [← mul_assoc]
    rw [FrameHolonomy.mul_star_of_isRotation (H.isRotation hr), one_mul]
    rfl

/-- A function with imaginary values is the section that it gives. -/
theorem toSection_ofSection (P : BifoldBundle A) (hf : ∀ p, (f p).re = 0) :
    toSection (ofSection P f) = f := by
  funext p
  rw [toSection, ofSection, if_pos (Over.coord_mem _), turnChosen_index_coord, star_one, one_mul,
    mul_one, spinValue_skewOf, chart_coord, proj_lift, imQuaternion_vecPart (hf p)]

/-- A section of the adjoint bundle is determined by its function. -/
theorem ofSection_toSection (hγ : P.IsZeroForm γ) : ofSection P (toSection γ) = γ := by
  funext i x
  by_cases hx : x ∈ A.domain i
  · obtain ⟨V, t, ht, hV, htx, htc⟩ := exists_isFrameChange_toChosen P hx
    have h1 := ht.mul_zeroForm hγ hV
    have h2 := skewOf_spinValue (hγ.2.2.1 (chosen i x).index (chosen i x).coord)
    rw [htx] at h1
    rw [ofSection, if_pos hx, ← htc]
    refine (congrArg (fun a => star (t x) * a * t x) h2).trans ?_
    rw [mul_assoc, h1, ← mul_assoc, (ht.isRotation hV).1, one_mul]
  · exact (if_neg hx).trans (hγ.2.1 i x hx).symm

/-- A one-form with values in the adjoint bundle as a function: its values on the frame. -/
def toForm (b : FrameOneForm A) (p : Bifold A) : PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  InstantonKnot.Official.toForm (I := 𝓘(ℝ, Coord n)) (overMetric g) (isOriented_overAtlas A)
    (fun i => hA i.1) (overForm b) (lift p : Over A)

theorem toForm_over (b : FrameOneForm (overAtlas A)) (y : Over A) (j : Fin n) :
    InstantonKnot.Official.toForm (I := 𝓘(ℝ, Coord n)) (overMetric g) (isOriented_overAtlas A)
      (fun i => hA i.1) b y j = spinValue (formValue b y.index y ((overFrame g hA).frame j y)) := by
  show spinValue (formValue b (InstantonKnot.Official.baseChart _ _ _ y) y _) = _
  rw [baseChart_over]
  rfl

/-- The chosen move turns the frame at the chosen point. -/
private theorem mfderiv_move_frame (i : Fin n) (y : Over A) :
    (mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) (move (base y)) (lift (proj y))
      ((overFrame g hA).frame i (lift (proj y))) : Coord n) = ∑ l, InvariantMetric.spin
        (isIsometry_move g ho hA) (base y) y i l • ((overFrame g hA).frame l y : Coord n) :=
  (InvariantMetric.mfderiv_move_frame (isIsometry_move g ho hA) (lift_mem_source y) i).trans
    (congrArg (fun z : Over A => (∑ k, InvariantMetric.spin (isIsometry_move g ho hA) (base y) z i
      k • (overFrame g hA).frame k z : Coord n)) (move_base y))

/-- The chosen move carries this sum at the chosen point to a vector of the frame. -/
private theorem mfderiv_move_sum (i : Fin n) (y : Over A) :
    mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) (move (base y)) (lift (proj y)) (∑ l,
      InvariantMetric.spin (isIsometry_move g ho hA) (base y) y l i •
        (overFrame g hA).frame l (lift (proj y))) = (overFrame g hA).frame i y := by
  let Q := InvariantMetric.spin (isIsometry_move g ho hA) (base y) y
  have h2 := InstantonKnot.sum_mul_smul Q.transpose Q
    (fun l => ((overFrame g hA).frame l y : Coord n)) i
  rw [InstantonKnot.transpose_mul_of_mem (InvariantMetric.spin_mem _ _ _)] at h2
  refine (map_sum _ _ _).trans ((Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans
    (congrArg (Q l i • ·) (mfderiv_move_frame g ho hA l y))).trans (h2.symm.trans ?_))
  simp [Matrix.one_apply]

variable {b : FrameOneForm A}

/-- The function on the manifold over the bifold which belongs to a one-form. -/
theorem pullForm_toForm (hb : P.IsOneForm b) :
    pullForm (isIsometry_move g ho hA) (fun m y => quaternionTurn (rotation P m y))
      (toForm g hA b) = InstantonKnot.Official.toForm (I := 𝓘(ℝ, Coord n)) (overMetric g)
        (isOriented_overAtlas A) (fun i => hA i.1) (overForm b) := by
  funext y
  ext1 i
  obtain ⟨U, ψ, h, hh, hU, hψ, hr, hm⟩ :=
    exists_isFrameChange_move P (lift_mem_source y) (move_base y)
  let Q := InvariantMetric.spin (isIsometry_move g ho hA) (base y) y
  let w : Coord n := ∑ l, Q l i • (overFrame g hA).frame l (lift (proj y))
  have h1 := formValue_mfderiv_move (lift_mem_source y) (move_base y) hh.isLift hU hm
    (b := overForm b) (b' := overForm b) (R := h (Over.coord (lift (proj y))))
      (fun μ => hψ ▸ hh.mul_oneForm hb hU μ) w
  have h2 := quaternionTurn_spinValue_of_mul (hh.isRotation hU)
    (InstantonKnot.Official.star_formValue (b := overForm b) (fun i x μ => hb.2.2.1 i.1 x μ)
      (Over.index (lift (proj y))) (lift (proj y)) w) h1
  have h3 : formValue (overForm b) (Over.index (lift (proj y))) (lift (proj y)) w = ∑ l, Q l i •
      formValue (overForm b) (Over.index (lift (proj y))) (lift (proj y))
        ((overFrame g hA).frame l (lift (proj y))) :=
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun l _ => map_smul _ _ _)
  have h4 : ∑ l, Q l i • toForm g hA b (proj y) l =
      spinValue (formValue (overForm b) (Over.index (lift (proj y))) (lift (proj y)) w) := by
    refine (Finset.sum_congr rfl fun l _ => (congrArg (Q l i • ·)
      (toForm_over g hA (overForm b) (lift (proj y)) l)).trans
        (map_smul spinCLM _ _).symm).trans ((map_sum spinCLM _ _).symm.trans (congrArg _ h3.symm))
  rw [hr] at h2
  refine (congrArg (quaternionTurn _) h4).trans (h2.trans (Eq.trans ?_
    (toForm_over g hA (overForm b) y i).symm))
  exact congrArg (fun u : Coord n => spinValue (formValue (overForm b) (Over.index y) y u))
    (mfderiv_move_sum g ho hA i y)

/-- **A one-form with values in the adjoint bundle is a smooth section.** -/
theorem isSmooth_toForm (hb : P.IsOneForm b) :
    (quaternionBundle g ho hA hB).forms.IsSmooth (toForm g hA b) := by
  refine ((isInvariant_overQuaternions g ho hA hB).isSmooth_forms_quaternionBundle _).2 ?_
  rw [pullForm_toForm g ho hA hb]
  exact InstantonKnot.Official.isSmooth_toForm (I := 𝓘(ℝ, Coord n)) (overMetric g)
    (isOriented_overAtlas A) (fun i => hA i.1) (isConnection_overForm hB) (isOneForm_overForm hb)

/-- The components of a form at a point of the manifold over the bifold. -/
def components (a : PiLp 2 fun _ : Fin n => ℍ[ℝ]) (y : Over A) : Fin n → End3 :=
  InstantonKnot.Official.ofForm (I := 𝓘(ℝ, Coord n)) (overMetric g) (isOriented_overAtlas A)
    (fun i => hA i.1) (overBundle A) (fun _ => a) y.index y.coord

open scoped Classical in
/-- A function as a one-form with values in the adjoint bundle. -/
def ofForm (P : BifoldBundle A) (a : Bifold A → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : FrameOneForm A :=
  fun i x => if x ∈ A.domain i then fun μ => ∑ ν, jacobian (toChosen i x) x ν μ •
    (star (turnChosen P i x) * components g hA (a (A.chart i x)) (chosen i x) ν * turnChosen P i x)
  else 0

variable {a : Bifold A → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

private theorem ofForm_over (q : Over A → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (hx : x ∈ A.domain j) :
    InstantonKnot.Official.ofForm (I := 𝓘(ℝ, Coord n)) (overMetric g) (isOriented_overAtlas A)
      (fun i => hA i.1) (overBundle A) q j x = components g hA (q (Over.mk j x)) (Over.mk j x) := by
  rw [components, Over.index_mk, Over.coord_mk hx]
  rfl

private theorem vectorValue_move (U : Move 𝓘(ℝ, Coord n) (Bifold A) → Over A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (a : Bifold A → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (y : Over A) (v : Coord n) :
    InstantonKnot.Official.vectorValue (I := 𝓘(ℝ, Coord n)) (overMetric g) (isOriented_overAtlas A)
      (fun i => hA i.1) (pullForm (isIsometry_move g ho hA) U a y) y
        (mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) (move (base y)) (lift (proj y)) v) =
      U (base y) (lift (proj y)) (InstantonKnot.Official.vectorValue (I := 𝓘(ℝ, Coord n))
        (overMetric g) (isOriented_overAtlas A) (fun i => hA i.1) (a (proj y)) (lift (proj y))
          v) := by
  let Q := InvariantMetric.spin (isIsometry_move g ho hA) (base y) y
  let L (a : PiLp 2 fun _ : Fin n => ℍ[ℝ]) (z : Over A) : Coord n →ₗ[ℝ] ℍ[ℝ] :=
    InstantonKnot.Official.vectorValue (I := 𝓘(ℝ, Coord n)) (overMetric g) (isOriented_overAtlas A)
      (fun i => hA i.1) a z
  have h0 (a : PiLp 2 fun _ : Fin n => ℍ[ℝ]) (z : Over A) (l : Fin n) :
      L a z ((overFrame g hA).frame l z) = a l := InstantonKnot.Official.vectorValue_frame ..
  have h1 (l : Fin n) : L (pullForm (isIsometry_move g ho hA) U a y) y
      (mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) (move (base y)) (lift (proj y))
        ((overFrame g hA).frame l (lift (proj y)))) =
          U (base y) (lift (proj y)) (a (proj y) l) := by
    have h2 := InstantonKnot.sum_mul_smul Q Q.transpose (fun l => a (proj y) l) l
    rw [mul_eq_one_comm.1 (InstantonKnot.transpose_mul_of_mem (InvariantMetric.spin_mem ..))] at h2
    refine (congrArg _ (mfderiv_move_frame g ho hA l y)).trans ((map_sum _ _ _).trans
      ((Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans ((congrArg (Q l k • ·)
        (h0 _ y k)).trans ((U (base y) (lift (proj y))).map_smul _ _).symm)).trans
          ((map_sum _ _ _).symm.trans (congrArg _ (h2.symm.trans ?_)))))
    simp [Matrix.one_apply]
  let M := mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) (move (base y)) (lift (proj y))
  let c (l : Fin n) : ℝ := (overFrame g hA).coeff l (lift (proj y)) v
  have h2 : ∑ l, c l • ((overFrame g hA).frame l (lift (proj y)) : Coord n) = v :=
    (overFrame g hA).sum_coeff_smul (lift (proj y)) v
  have h3 (K : Coord n →ₗ[ℝ] ℍ[ℝ]) :
      K v = ∑ l, c l • K ((overFrame g hA).frame l (lift (proj y)) : Coord n) :=
    (congrArg K h2.symm).trans ((map_sum K _ _).trans (Finset.sum_congr rfl fun l _ =>
      K.map_smul _ _))
  refine (h3 (L _ y ∘ₗ M.toLinearMap)).trans (Eq.trans ?_
    (h3 ((U (base y) (lift (proj y))).toLinearEquiv.toLinearMap ∘ₗ L _ _)).symm)
  exact Finset.sum_congr rfl fun l _ => congrArg (c l • ·) ((h1 l).trans
    (congrArg (U (base y) (lift (proj y))) (h0 _ _ l)).symm)

private theorem sum_components_eq (q : PiLp 2 fun _ : Fin n => ℍ[ℝ]) (y : Over A) (v : Coord n) :
    ∑ μ, coordinates (overAtlas A) y.index y v μ • components g hA q y μ =
      skewOf (InstantonKnot.Official.vectorValue (I := 𝓘(ℝ, Coord n)) (overMetric g)
        (isOriented_overAtlas A) (fun i => hA i.1) q y v) := by
  have h1 := InstantonKnot.Official.formValue_ofForm (I := 𝓘(ℝ, Coord n)) (overMetric g)
    (isOriented_overAtlas A) (fun i => hA i.1) (overBundle A) (fun _ => q) (mem_image_chart y) v
  have h2 := InstantonKnot.Official.chartTurn_baseChart (I := 𝓘(ℝ, Coord n)) (overMetric g)
    (isOriented_overAtlas A) (fun i => hA i.1) (overBundle A) y
  rw [baseChart_over] at h2
  rw [h2] at h1
  exact (formValue_over _ y v).symm.trans h1

private theorem sum_single_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (f : Fin n → V)
    (μ : Fin n) : ∑ ν, (EuclideanSpace.single μ (1 : ℝ) : Coord n) ν • f ν = f μ := by
  simp

/-- The law of a form along the chosen move. -/
private theorem sum_components_mul (a : Bifold A → PiLp 2 fun _ : Fin n => ℍ[ℝ]) {c y : Over A}
    (hc : lift (proj y) = c) {j : charts A} (hj : y.index = j) {W : Set (Coord n)}
    {ψ : Coord n → Coord n} {k : Coord n → End3} (hk : IsFrameChange P c.index j W ψ k)
    (hW : c.coord ∈ W) (hkr : k c.coord = rotation P (base y) c)
    (hm : ∀ x ∈ W, move (base y) (Over.mk c.index x) = Over.mk j (ψ x)) (μ : Fin n) :
    (∑ ν, jacobian ψ c.coord ν μ • components g hA (pullForm (isIsometry_move g ho hA)
      (fun m y => quaternionTurn (rotation P m y)) a y) y ν) * k c.coord =
        k c.coord * components g hA (a (proj y)) c μ := by
  subst hc hj
  let v : Coord n := InstantonKnot.Official.coordField (I := 𝓘(ℝ, Coord n)) (overAtlas A)
    (Over.index (lift (proj y))) μ (lift (proj y))
  have h1 : coordinates (overAtlas A) (Over.index (lift (proj y))) (lift (proj y)) v =
      EuclideanSpace.single μ 1 := InstantonKnot.Official.coordinates_coordField
        (A := overAtlas A) (fun i => hA i.1) (mem_image_chart _) μ
  have h2 := sum_components_eq g hA (a (proj y)) (lift (proj y)) v
  have h3 := sum_components_eq g hA (pullForm (isIsometry_move g ho hA)
    (fun m y => quaternionTurn (rotation P m y)) a y) y
      (mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) (move (base y)) (lift (proj y)) v)
  have h4 := coordinates_mfderiv_move (lift_mem_source y) (move_base y) hk.isLift hW hm v
  rw [h1] at h2 h4
  have h5 := h3.trans (congrArg skewOf (vectorValue_move g ho hA _ a y v))
  rw [← hkr] at h5
  refine (congrArg (· * k (Over.coord (lift (proj y)))) (Eq.trans ?_ h5)).trans
    ((skewOf_quaternionTurn (hk.isRotation hW) _).trans
      (congrArg (k (Over.coord (lift (proj y))) * ·) (h2.symm.trans (sum_single_smul _ μ))))
  exact Finset.sum_congr rfl fun ν _ =>
    congrArg (· • _) (congrArg (fun u : Coord n => u ν) h4.symm)

private theorem mul_sum_smul_mul (S T : End3) (c : Fin n → ℝ) (X : Fin n → End3) :
    S * (∑ ν, c ν • X ν) * T = ∑ ν, c ν • (S * X ν * T) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ν _ => by rw [mul_smul_end3, smul_mul_end3]

private theorem sum_smul_sum {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J K : Matrix (Fin n) (Fin n) ℝ) (Y : Fin n → V) (μ : Fin n) :
    ∑ κ, K κ μ • ∑ ν, J ν κ • Y ν = ∑ ν, (J * K) ν μ • Y ν := by
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul, mul_comm]
  exact Finset.sum_comm

private theorem ofForm_eq_of_isFree (H : IsFrameChange P i j U φ h) (hr : r ∈ U)
    (hf : IsFree (A.axes i) r) (μ : Fin n) : ofForm g hA P a i r μ =
      ∑ ν, jacobian φ r ν μ • (star (h r) * components g hA (pullForm (isIsometry_move g ho hA)
        (fun m y => quaternionTurn (rotation P m y)) a (Over.mk j (φ r))) (Over.mk j (φ r)) ν *
          h r) := by
  obtain ⟨W, ψ, k, hk, hW, hkr, hm, h1, h2⟩ := exists_factor H hr hf
  have h3 := sum_components_mul g ho hA a (congrArg lift (proj_mk_of_isLift H.isLift hr))
    (Over.index_mk j (φ r)) hk hW hkr hm
  rw [proj_mk_of_isLift H.isLift hr] at h3
  rw [ofForm, if_pos (H.isLift.2.1 hr), h1, h2]
  refine (Finset.sum_congr rfl fun κ _ => congrArg (_ • ·) ((conj_mul (hk.isRotation hW).1
    (h3 κ)).trans (mul_sum_smul_mul _ _ _ _))).trans (sum_smul_sum _ _ _ μ)

private theorem contDiffOn_components (ha : (quaternionBundle g ho hA hB).forms.IsSmooth a)
    (H : IsFrameChange P i j U φ h) (μ : Fin n) : ContDiffOn ℝ ∞ (fun x => ∑ ν, jacobian φ x ν μ •
      (star (h x) * components g hA (pullForm (isIsometry_move g ho hA)
        (fun m y => quaternionTurn (rotation P m y)) a (Over.mk j (φ x))) (Over.mk j (φ x)) ν *
          h x)) U := by
  have h1 := (InstantonKnot.Official.isOneForm_ofForm (I := 𝓘(ℝ, Coord n)) (overMetric g)
    (isOriented_overAtlas A) (fun i => hA i.1) (isConnection_overForm hB)
      (((isInvariant_overQuaternions g ho hA hB).isSmooth_forms_quaternionBundle _).1 ha)).1 j
  refine ContDiffOn.sum fun ν _ => ContDiffOn.smul (fun x hx => (contDiffAt_jacobian
    (H.contDiffAt hx) ν μ).contDiffWithinAt) ?_
  have h2 := ((h1 ν).congr fun x hx => congrFun (ofForm_over g hA _ hx).symm ν).comp
    H.isLift.2.2.2.1 H.isLift.2.2.1
  exact ((contDiff_star.comp_contDiffOn H.contDiffOn).clm_comp h2).clm_comp H.contDiffOn

/-- A smooth form in a chart, by any change of charts. -/
private theorem ofForm_eq (ha : (quaternionBundle g ho hA hB).forms.IsSmooth a)
    (H : IsFrameChange P i j U φ h) (hx : x ∈ U) (μ : Fin n) :
    ofForm g hA P a i x μ = ∑ ν, jacobian φ x ν μ • (star (h x) * components g hA (pullForm
      (isIsometry_move g ho hA) (fun m y => quaternionTurn (rotation P m y)) a (Over.mk j (φ x)))
        (Over.mk j (φ x)) ν * h x) := by
  obtain ⟨V, t, ht, hV, htx, htc⟩ := exists_isFrameChange_toChosen P (H.isLift.2.1 hx)
  have h1 := eqOn_of_isFree (T := A.axes i) (H.isLift.1.inter ht.isLift.1)
    ((contDiffOn_components g ho hA hB ha H μ).continuousOn.mono inter_subset_left)
    ((contDiffOn_components g ho hA hB ha ht μ).continuousOn.mono inter_subset_right)
    (fun r hr hfr => (ofForm_eq_of_isFree g ho hA H hr.1 hfr μ).symm.trans
      (ofForm_eq_of_isFree g ho hA ht hr.2 hfr μ)) ⟨hx, hV⟩
  have h2 := (isInvariant_overQuaternions g ho hA hB).pullForm_lift a (A.chart i x)
  refine Eq.trans ?_ h1.symm
  beta_reduce
  rw [ofForm, if_pos (H.isLift.2.1 hx), htx, htc, Over.mk_coord]
  exact congrArg (fun q => ∑ ν, jacobian (toChosen i x) x ν μ • (star (turnChosen P i x) *
    components g hA q (chosen i x) ν * turnChosen P i x)) h2.symm

private theorem star_components (q : PiLp 2 fun _ : Fin n => ℍ[ℝ]) (y : Over A) (μ : Fin n) :
    star (components g hA q y μ) = -components g hA q y μ := by
  refine (congrArg star (if_pos y.coord_mem)).trans ((star_skewOf _).trans
    (congrArg Neg.neg (if_pos y.coord_mem).symm))

private theorem sum_conj_mul {h : End3} (hh : h * star h = 1) (t : End3)
    (J K : Matrix (Fin n) (Fin n) ℝ) (C : Fin n → End3) (μ : Fin n) :
    (∑ κ, K κ μ • ∑ ν, J ν κ • (star t * C ν * t)) * h =
      h * ∑ ν, (J * K) ν μ • (star (t * h) * C ν * (t * h)) := by
  have h1 (ν : Fin n) : star (t * h) * C ν * (t * h) = star h * (star t * C ν * t) * h := by
    rw [star_mul]
    simp only [mul_assoc]
  refine (congrArg (· * h) (sum_smul_sum J K (fun ν => star t * C ν * t) μ)).trans ?_
  simp only [h1]
  refine Eq.trans ?_ (congrArg (h * ·) (mul_sum_smul_mul (star h) h _ _))
  rw [← mul_assoc, ← mul_assoc, hh, one_mul]

/-- **A smooth section is a one-form with values in the adjoint bundle.** -/
theorem isOneForm_ofForm (ha : (quaternionBundle g ho hA hB).forms.IsSmooth a) :
    P.IsOneForm (ofForm g hA P a) := by
  refine ⟨fun i μ x hx => ?_, fun i x hx => if_neg hx, fun i x μ => ?_,
    fun i j U ψ hl r hr hfr μ => ?_⟩
  · obtain ⟨V, t, ht, hV, -⟩ := exists_isFrameChange_toChosen P hx
    refine (((contDiffOn_components g ho hA hB ha ht μ).contDiffAt
      (ht.isLift.1.mem_nhds hV)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [ht.isLift.1.mem_nhds hV] with y hy using ofForm_eq g ho hA hB ha ht hy μ
  · unfold ofForm
    split_ifs
    · rw [star_sum_end3, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun ν _ => by
        rw [star_smul_end3, star_conj (star_components g hA _ _ ν), smul_neg]
    · exact star_zero_end3.trans neg_zero.symm
  · obtain ⟨h, H⟩ := exists_isFrameChange P hl
    obtain ⟨V, t, ht, hV, -⟩ := exists_isFrameChange_toChosen P (hl.2.2.1 hr)
    have h1 := ofForm_eq g ho hA hB ha (H.trans ht) ⟨hr, hV⟩ μ
    rw [jacobian_comp ((ht.contDiffAt hV).differentiableAt (by simp))
      ((H.contDiffAt hr).differentiableAt (by simp))] at h1
    rw [← H.apply_eq hr hfr, h1]
    simp only [ofForm_eq g ho hA hB ha ht hV]
    exact sum_conj_mul (FrameHolonomy.mul_star_of_isRotation (H.isRotation hr)) _ _ _ _ μ

/-- A function with imaginary values is that of its one-form. -/
theorem toForm_ofForm (P : BifoldBundle A) (ha : ∀ p j, (a p j).re = 0) :
    toForm g hA (ofForm g hA P a) = a := by
  funext p
  ext1 j
  have h1 (μ : Fin n) : ofForm g hA P a (Over.index (lift p : Over A))
      (Over.coord (lift p : Over A)) μ = components g hA (a p) (lift p) μ := by
    rw [ofForm, if_pos (Over.coord_mem _), toChosen_index_coord, turnChosen_index_coord,
      GaugeAnalysis.jacobian_id, chosen_index_coord, chart_coord, proj_lift]
    simp [Matrix.one_apply, zero_smul_end3]
  have h2 := formValue_over (overForm (ofForm g hA P a)) (lift p)
    ((overFrame g hA).frame j (lift p))
  have h3 := sum_components_eq g hA (a p) (lift p) ((overFrame g hA).frame j (lift p))
  have h4 : InstantonKnot.Official.vectorValue (I := 𝓘(ℝ, Coord n)) (overMetric g)
      (isOriented_overAtlas A) (fun i => hA i.1) (a p) (lift p)
        ((overFrame g hA).frame j (lift p)) = a p j := InstantonKnot.Official.vectorValue_frame ..
  rw [← funext h1] at h3
  rw [h4] at h3
  refine (toForm_over g hA _ _ j).trans ((congrArg spinValue (h2.trans h3)).trans ?_)
  rw [spinValue_skewOf, imQuaternion_vecPart (ha p j)]

private theorem isConnection_zero : (overBundle A).IsConnection 0 :=
  ⟨fun _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ => star_zero_end3.trans neg_zero.symm,
    fun i j U ψ hl r hr hf μ => by
      show (∑ ν, jacobian ψ r ν μ • (0 : End3)) * 1 = 1 * 0 - pderiv μ (fun _ => (1 : End3)) r
      simp only [pderiv, fderiv_fun_const, mul_one, one_mul]
      exact (Finset.sum_eq_zero fun ν _ => smul_zero _).trans (sub_zero 0).symm⟩

private theorem components_toForm (hb : P.IsOneForm b) (p : Bifold A) :
    components g hA (toForm g hA b p) (lift p) =
      b (Over.index (lift p : Over A)) (Over.coord (lift p : Over A)) := by
  have h1 := ofForm_over g hA (InstantonKnot.Official.toForm (I := 𝓘(ℝ, Coord n)) (overMetric g)
    (isOriented_overAtlas A) (fun i => hA i.1) (overForm b)) (Over.coord_mem (lift p : Over A))
  rw [Over.mk_coord] at h1
  exact h1.symm.trans (congrFun (congrFun (InstantonKnot.Official.ofForm_toForm _ _ _
    isConnection_zero (isOneForm_overForm hb)) _) _)

/-- A one-form is determined by its function. -/
theorem ofForm_toForm (hb : P.IsOneForm b) : ofForm g hA P (toForm g hA b) = b := by
  funext i x
  by_cases hx : x ∈ A.domain i
  · funext μ
    obtain ⟨V, t, ht, hV, htx, htc⟩ := exists_isFrameChange_toChosen P hx
    have h1 := ht.mul_oneForm hb hV μ
    have h2 := components_toForm g hA hb (A.chart i x)
    rw [htx] at h1
    rw [ofForm, if_pos hx, ← htc]
    refine (mul_sum_smul_mul _ _ _ _).symm.trans ?_
    rw [mul_assoc]
    refine (congrArg (star (t x) * ·) ((congrArg (fun c : Fin n → End3 =>
      (∑ ν, jacobian (toChosen i x) x ν μ • c ν) * t x) h2).trans h1)).trans ?_
    rw [← mul_assoc, (ht.isRotation hV).1, one_mul]
  · exact (if_neg hx).trans (hb.2.1 i x hx).symm

end FurtherProofs.Orbifold.Official
