/-
The exterior and the solid tori of a tube as pieces with collars.
-/
import Canon.Lemmas.EulerStructure.TubeTransport
import Canon.Lemmas.FurtherTheory.ChargeChern.GluedClass

/-!
# The pieces of a tube

The boundary tori of a tube cut a closed three-manifold into the exterior and the solid tori.  The
exterior has the collars in which the circle coordinate of the tube is the angle of the discs and
the other way round, as they arise from a surgery with directed solid tori.

## Main definitions

* `FurtherTheory.ChargeChern.tubePiece`, `FurtherTheory.ChargeChern.tubeWall`
* `FurtherTheory.ChargeChern.tangentField`: a field tangent to the boundary tori.
* `FurtherTheory.ChargeChern.turnedCollar`: the collars of the exterior.

## Main results

* `FurtherTheory.ChargeChern.isWall_tube`
-/

open scoped Manifold ContDiff Topology
open Set Metric Manifold3.IsChargeStructure Knot.Tube

noncomputable section

namespace FurtherTheory.ChargeChern

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L)

/-- The exterior of a tube, for `none`, and its solid tori. -/
def tubePiece (i : Option (Fin n)) : Set M :=
  i.elim T.exterior (solidTorus T)

/-- The boundary tori of a tube. -/
def tubeWall : Set M := ⋃ i, T.boundaryTorus i

/-- A function of the radius which is positive between `1 / 2` and `3 / 2`. -/
def bump (r : ℝ) : ℝ := max 0 (1 - 2 * |r - 1|)

/-- The field with the coordinates `(a, b)` along the tori about the components, times a function of
the radius which is positive between `1 / 2` and `3 / 2`. -/
def tangentField (a b : ℝ) : ∀ x : M, TangentSpace (𝓡 3) x :=
  T.profileField 2 (fun _ r => (a * bump r, ((b * bump r : ℝ) : ℂ) * Complex.I)) fun _ => 0

theorem continuous_bump : Continuous bump := by
  unfold bump
  fun_prop

theorem bump_nonneg (r : ℝ) : 0 ≤ bump r := le_max_left _ _

theorem bump_one : bump 1 = 1 := by norm_num [bump]

theorem bump_eq_zero {r : ℝ} (hr : r ≤ 1 / 2 ∨ 3 / 2 ≤ r) : bump r = 0 := by
  refine max_eq_left ?_
  rcases hr with hr | hr
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith

/-- The field in polar coordinates. -/
theorem tangentField_polarMap (a b : ℝ) (i : Fin n) {α β : ℝ} {p : ℝ × ℝ × ℝ}
    (h0 : 0 < α + β * p.2.2) (h2 : α + β * p.2.2 < 2) :
    tangentField T a b (T i (polarMap α β p)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun q => T i (polarMap α β q)) p
        (a * bump (α + β * p.2.2), b * bump (α + β * p.2.2), 0) := by
  have hn : ‖(polarMap α β p).2‖ = α + β * p.2.2 := by
    show ‖((α + β * p.2.2 : ℝ) : ℂ) * Complex.exp (p.2.1 * Complex.I)‖ = _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h0]
  rw [tangentField, T.profileField_apply i _ (hn.trans_lt h2), T.mfderiv_comp_polarMap,
    fderiv_polarMap]
  refine congrArg _ (Prod.ext ?_ ?_)
  · show a * bump ‖(polarMap α β p).2‖ = a * bump (α + β * p.2.2)
    rw [hn]
  · show ((b * bump ‖(polarMap α β p).2‖ : ℝ) : ℂ) * Complex.I * (polarMap α β p).2 = _
    rw [hn]
    show _ * _ * (((α + β * p.2.2 : ℝ) : ℂ) * Complex.exp (p.2.1 * Complex.I)) = _
    push_cast
    ring

/-- The field vanishes where the function of the radius does. -/
theorem tangentField_eq_zero {a b : ℝ} {x : M}
    (h : ∀ (i : Fin n) (p : ℝ × ℂ), T i p = x → ‖p.2‖ ≤ 1 / 2 ∨ 3 / 2 ≤ ‖p.2‖) :
    tangentField T a b x = 0 := by
  refine (T.profileField_eq fun i p _ e => ?_)
  have h1 : profileVec (fun r => (a * bump r, ((b * bump r : ℝ) : ℂ) * Complex.I)) p = 0 := by
    rw [profileVec, bump_eq_zero (h i p e)]
    simp
  rw [h1]
  exact (map_zero _).symm

/-- The opposite field. -/
theorem tangentField_neg (a b : ℝ) (x : M) :
    tangentField T (-a) (-b) x = -tangentField T a b x := by
  by_cases hx : ∃ i, ∃ p : ℝ × ℂ, ‖p.2‖ < 2 ∧ T i p = x
  · obtain ⟨i, p, hp, rfl⟩ := hx
    rw [tangentField, tangentField, T.profileField_apply i p hp, T.profileField_apply i p hp]
    refine (congrArg _ (Prod.ext ?_ ?_)).trans (map_neg _ _)
    · exact neg_mul a _
    · show ((-b * bump ‖p.2‖ : ℝ) : ℂ) * Complex.I * p.2 =
        -(((b * bump ‖p.2‖ : ℝ) : ℂ) * Complex.I * p.2)
      push_cast
      ring
  · simp only [not_exists, not_and] at hx
    rw [tangentField, tangentField, T.profileField_of_forall_ne hx, T.profileField_of_forall_ne hx,
      neg_zero]

/-- A point of the plane in polar coordinates. -/
theorem polarMap_arg {b r : ℝ} {q : ℝ × ℂ} (h : ‖q.2‖ = 1 + b * r) :
    polarMap 1 b (q.1, Complex.arg q.2, r) = q := by
  refine Prod.ext rfl ?_
  show ((1 + b * r : ℝ) : ℂ) * Complex.exp (Complex.arg q.2 * Complex.I) = q.2
  rw [← h, Complex.norm_mul_exp_arg_mul_I]

/-- The linear map `(x, y, z) ↦ (y, -x - s y, z)`. -/
def turnMap (s : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  let x := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let y := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let z := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  y.prod ((-x - s • y).prod z)

theorem turnMap_apply (s : ℝ) (p : ℝ × ℝ × ℝ) : turnMap s p = (p.2.1, -p.1 - s * p.2.1, p.2.2) :=
  rfl

/-- The collar of the `i`-th boundary torus in the exterior, with the circle coordinate of the tube
as its second coordinate. -/
def turnedCollar (s : Fin n → ℤ) (i : Fin n) (p : ℝ × ℝ × ℝ) : M :=
  T i (polarMap 1 (1 / 2) (turnMap (s i) p))

/-- The differential of a collar of the exterior. -/
theorem mfderiv_turnedCollar (s : Fin n → ℤ) (i : Fin n) (p v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (turnedCollar T s i) p v : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun q => T i (polarMap 1 (1 / 2) q)) (turnMap (s i) p)
        (turnMap (s i) v) := by
  have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I'' := 𝓡 3) p
    (T.mdifferentiableAt_comp_polarMap i 1 (1 / 2) (turnMap (s i) p))
    (turnMap (s i)).mdifferentiableAt
  have h2 := congrArg (fun φ : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ v) h1
  refine h2.trans ?_
  rw [ContinuousLinearMap.mfderiv_eq]
  rfl

/-- The field in a collar of the exterior. -/
theorem tangentField_turnedCollar (a b : ℝ) (s : Fin n → ℤ) (i : Fin n) {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 ∈ Icc (0 : ℝ) 1) : tangentField T a b (turnedCollar T s i p) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (turnedCollar T s i) p
        ((-b - s i * a) * bump (1 + 1 / 2 * p.2.2), a * bump (1 + 1 / 2 * p.2.2), 0) := by
  have h0 := hp.1
  have h1 := hp.2
  have h2 := tangentField_polarMap T a b i (α := 1) (β := 1 / 2) (p := turnMap (s i) p)
    (by rw [turnMap_apply]; positivity) (by rw [turnMap_apply]; linarith)
  refine h2.trans ((mfderiv_turnedCollar T s i p _).trans (congrArg _ ?_)).symm
  rw [turnMap_apply, turnMap_apply]
  exact Prod.ext rfl (Prod.ext (by ring) rfl)

/-- The field in the collar of a solid torus. -/
theorem tangentField_innerCollar (a b : ℝ) (i : Fin n) {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 ∈ Icc (0 : ℝ) 1) : tangentField T a b (innerCollar T i p) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (innerCollar T i) p
        (a * bump (1 + -1 / 2 * p.2.2), b * bump (1 + -1 / 2 * p.2.2), 0) := by
  have h0 := hp.1
  have h1 := hp.2
  rw [innerCollar, Knot.SphereTube.collar_eq_polar]
  exact tangentField_polarMap T a b i (α := 1) (β := -1 / 2) (p := p) (by linarith) (by linarith)

variable [IsManifold (𝓡 3) ∞ M]

/-- The field moves continuously. -/
theorem continuous_tangentField [T2Space M] {Z : Type*} [TopologicalSpace Z] {a b : Z → ℝ}
    (ha : Continuous a) (hb : Continuous b) : Continuous fun p : Z × M =>
      (⟨p.2, tangentField T (a p.1) (b p.1) p.2⟩ : TangentBundle (𝓡 3) M) := by
  refine T.continuous_profileField (r := 3 / 2) (R := 2)
    (F := fun z _ r => (a z * bump r, ((b z * bump r : ℝ) : ℂ) * Complex.I)) (by norm_num)
    (fun _ => ?_) (Manifold.continuous_tangent_zero continuous_id) fun z i p hp _ => ?_
  · have h1 := continuous_bump.comp (continuous_snd (X := Z) (Y := ℝ))
    have h2 := ha.comp (continuous_fst (X := Z) (Y := ℝ))
    have h3 := hb.comp (continuous_fst (X := Z) (Y := ℝ))
    exact (h2.mul h1).prodMk ((Complex.continuous_ofReal.comp (h3.mul h1)).mul continuous_const)
  · have h1 : profileVec (fun r => (a z * bump r, ((b z * bump r : ℝ) : ℂ) * Complex.I)) p = 0 := by
      rw [profileVec, bump_eq_zero (Or.inr hp.le)]
      simp
    rw [h1]
    exact (map_zero _).symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- A point of the wall lies at the radius one. -/
theorem apply_mem_tubeWall_iff {i : Fin n} {p : ℝ × ℂ} : T i p ∈ tubeWall T ↔ ‖p.2‖ = 1 := by
  rw [tubeWall, mem_iUnion]
  exact ⟨fun ⟨_, h⟩ => (T.apply_mem_boundaryTorus_iff.1 h).2,
    fun h => ⟨i, T.apply_mem_boundaryTorus_iff.2 ⟨rfl, h⟩⟩⟩

/-- The collar charts of the pieces. -/
def tubeCollar (s : Fin n → ℤ) (i : Option (Fin n)) : Set (ℝ × ℝ × ℝ → M) :=
  i.elim (range (turnedCollar T s)) fun j => {innerCollar T j}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The pieces of a tube. -/
theorem isPieces_tube [T2Space M] : IsPieces (tubePiece T) (tubeWall T) where
  isClosed i := by
    cases i with
    | none => exact T.isClosed_exterior
    | some j => exact (T.isCompact_image_closedBall j 1).isClosed
  isClosed_wall := by
    rw [tubeWall, ← T.frontier_exterior]
    exact isClosed_frontier
  exists_mem x := by
    have hx : x ∈ T.exterior ∪ T.closedTube := by
      rw [T.exterior_union_closedTube]
      trivial
    rcases hx with hx | hx
    · exact ⟨none, hx⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact ⟨some j, hj⟩
  mem_wall {i j x} hi hj hij := by
    have h1 : ∀ k, x ∈ T.exterior → x ∈ solidTorus T k → x ∈ tubeWall T := fun k hE hk => by
      rw [tubeWall, ← T.exterior_inter_closedTube]
      exact ⟨hE, mem_iUnion.2 ⟨k, hk⟩⟩
    cases i with
    | none =>
      cases j with
      | none => exact absurd rfl hij
      | some k => exact h1 k hi hj
    | some k =>
      cases j with
      | none => exact h1 k hj hi
      | some m =>
        obtain ⟨p, -, rfl⟩ := hi
        obtain ⟨q, -, e⟩ := hj
        exact absurd (congrArg some (T.injective e).1.symm) hij

/-- **The pieces of a tube.**  The exterior and the solid tori meet in the boundary tori, with
collars and tangent fields along them. -/
theorem isWall_tube [T2Space M] [Nonempty M] (hE : IsPreconnected T.exterior) (s : Fin n → ℤ) :
    IsWall (tubePiece T) (tubeWall T) (tubeCollar T s)
      (fun i => i.elim (tangentField T 0 (-1)) fun _ => tangentField T 1 0)
      (fun t => tangentField T (Real.cos (Real.pi * t) + Real.sin (Real.pi * t))
        (Real.cos (Real.pi * t) - Real.sin (Real.pi * t))) where
  toIsPieces := isPieces_tube T
  isPreconnected i := by
    cases i with
    | none => exact hE
    | some j => exact T.isPreconnected_solidTorus j
  nonempty i := by
    cases i with
    | none =>
      rcases isEmpty_or_nonempty (Fin n) with h | ⟨⟨j⟩⟩
      · obtain ⟨x⟩ := ‹Nonempty M›
        exact ⟨x, by simp [tubePiece, Knot.Tube.exterior, Knot.Tube.openTube], by simp [tubeWall]⟩
      · exact ⟨T j (0, 2), T.apply_mem_exterior_iff.2 (by norm_num), fun h => by
          have := (apply_mem_tubeWall_iff T).1 h
          norm_num at this⟩
    | some j =>
      exact ⟨T j (0, 0), ⟨(0, 0), ⟨mem_univ _, by simp⟩, rfl⟩, fun h => by
        have := (apply_mem_tubeWall_iff T).1 h
        norm_num at this⟩
  notMem_wall {i x} hx hS := by
    cases i with
    | none =>
      have h1 : x ∈ T.exterior ∩ T.closedTube := by
        rw [T.exterior_inter_closedTube]
        exact hS
      have h2 : x ∈ interior T.exterior := hx
      rw [T.interior_exterior] at h2
      exact h2 h1.2
    | some j =>
      obtain ⟨p, -, rfl⟩ := interior_subset hx
      have h1 : ‖p.2‖ < 1 := (T.mem_interior_solidTorus_iff j).1 hx
      exact h1.ne ((apply_mem_tubeWall_iff T).1 hS)
  exists_collar {i x} hx hS := by
    have hpol : ∀ (j : Fin n) (t : ℝ) (w : ℂ) (b : ℝ), ‖w‖ = 1 →
        T j (polarMap 1 b (t, Complex.arg w, 0)) = T j (t, w) := fun j t w b hw =>
      congrArg (T j) (polarMap_arg (q := (t, w)) (by rw [hw]; ring))
    cases i with
    | none =>
      obtain ⟨j, ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩⟩ := mem_iUnion.1 hS
      refine ⟨turnedCollar T s j, ⟨j, rfl⟩, (-Complex.arg w - s j * t, t, 0), rfl, ?_⟩
      have h1 : turnMap (s j) (-Complex.arg w - s j * t, t, 0) = (t, Complex.arg w, 0) := by
        rw [turnMap_apply]
        exact Prod.ext rfl (Prod.ext (by ring) rfl)
      rw [turnedCollar, h1, hpol j t w (1 / 2) (by simpa using hw)]
    | some j =>
      obtain ⟨⟨t, w⟩, -, rfl⟩ := hx
      exact ⟨innerCollar T j, rfl, (t, Complex.arg w, 0), rfl,
        (congrArg (T j) (by simp [polarMap])).trans
          (hpol j t w (-1 / 2) ((apply_mem_tubeWall_iff T).1 hS))⟩
  injective {i c} hc p hp := by
    have h0 := hp.1
    have h1 := hp.2
    cases i with
    | none =>
      obtain ⟨j, rfl⟩ := hc
      intro (v : ℝ × ℝ × ℝ) (v' : ℝ × ℝ × ℝ) h
      have h2 := T.mfderiv_comp_polarMap_injective j (a := 1) (b := 1 / 2) (by norm_num)
        (p := turnMap (s j) p) (by rw [turnMap_apply]; positivity)
        ((mfderiv_turnedCollar T s j p v).symm.trans (h.trans (mfderiv_turnedCollar T s j p v')))
      obtain ⟨h3, h4, h5⟩ : v.2.1 = v'.2.1 ∧ -v.1 - s j * v.2.1 = -v'.1 - s j * v'.2.1 ∧
          v.2.2 = v'.2.2 := by
        have h3 : (v.2.1, -v.1 - s j * v.2.1, v.2.2) = (v'.2.1, -v'.1 - s j * v'.2.1, v'.2.2) := h2
        simpa only [Prod.mk.injEq] using h3
      rw [h3] at h4
      exact Prod.ext (by linarith) (Prod.ext h3 h5)
    | some j =>
      obtain rfl : c = innerCollar T j := hc
      rw [innerCollar, Knot.SphereTube.collar_eq_polar]
      exact T.mfderiv_comp_polarMap_injective j (by norm_num) (by linarith)
  continuous_side i := by
    have h : ∀ a b : ℝ, Continuous fun x => (⟨x, tangentField T a b x⟩ : TangentBundle (𝓡 3) M) :=
      fun a b => (continuous_tangentField T (Z := Unit) (a := fun _ => a) (b := fun _ => b)
        continuous_const continuous_const).comp (Continuous.prodMk_right ())
    cases i with
    | none => exact h _ _
    | some j => exact h _ _
  side_collar {i c} hc p hp := by
    cases i with
    | none =>
      obtain ⟨j, rfl⟩ := hc
      refine ⟨bump (1 + 1 / 2 * p.2.2), bump_nonneg _, fun h0 => ?_, ?_⟩
      · rw [h0, mul_zero, add_zero, bump_one]
        exact one_pos
      · have h1 := tangentField_turnedCollar T 0 (-1) s j hp
        simpa using h1
    | some j =>
      obtain rfl : c = innerCollar T j := hc
      refine ⟨bump (1 + -1 / 2 * p.2.2), bump_nonneg _, fun h0 => ?_, ?_⟩
      · rw [h0, mul_zero, add_zero, bump_one]
        exact one_pos
      · have h1 := tangentField_innerCollar T 1 0 j hp
        simpa using h1
  side_off {i x} hx hc := by
    cases i with
    | none =>
      refine tangentField_eq_zero T fun j q e => Or.inr (not_lt.1 fun hq => ?_)
      subst e
      have h1 : 1 ≤ ‖q.2‖ := T.apply_mem_exterior_iff.1 hx
      refine hc _ ⟨j, rfl⟩ (-Complex.arg q.2 - s j * q.1, q.1, 2 * (‖q.2‖ - 1))
        ⟨by linarith, by show 2 * (‖q.2‖ - 1) ≤ 1; linarith⟩ ?_
      have h2 : turnMap (s j) (-Complex.arg q.2 - s j * q.1, q.1, 2 * (‖q.2‖ - 1)) =
          (q.1, Complex.arg q.2, 2 * (‖q.2‖ - 1)) := by
        rw [turnMap_apply]
        exact Prod.ext rfl (Prod.ext (by ring) rfl)
      rw [turnedCollar, h2, polarMap_arg (by ring)]
    | some j =>
      obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hx
      rw [mem_closedBall_zero_iff] at hq
      refine tangentField_eq_zero T fun k q' e => Or.inl (not_lt.1 fun hq' => ?_)
      obtain ⟨rfl, h1, -⟩ := T.injective e
      rw [h1] at hq'
      refine hc _ rfl (q.1, Complex.arg q.2, 2 * (1 - ‖q.2‖))
        ⟨by linarith, by show 2 * (1 - ‖q.2‖) ≤ 1; linarith⟩ ?_
      rw [innerCollar, Knot.SphereTube.collar_eq_polar]
      exact (congrArg (T k) (polarMap_arg (by ring))).symm
  continuous_turn := continuous_tangentField T
    (a := fun t => Real.cos (Real.pi * t) + Real.sin (Real.pi * t))
    (b := fun t => Real.cos (Real.pi * t) - Real.sin (Real.pi * t)) (by fun_prop) (by fun_prop)
  turn_one x := by
    simp only [mul_one, Real.cos_pi, Real.sin_pi, mul_zero, Real.cos_zero, Real.sin_zero, add_zero,
      sub_zero]
    exact tangentField_neg T 1 1 x
  turn_collar {i c} hc p hp t ht := by
    have hp' : p.2.2 ∈ Icc (0 : ℝ) 1 := by rw [hp]; exact ⟨le_rfl, zero_le_one⟩
    have h1 := Real.sin_sq_add_cos_sq (Real.pi * t)
    have h2 : t = 1 / 2 → Real.cos (Real.pi * t) = 0 ∧ Real.sin (Real.pi * t) = 1 := by
      rintro rfl
      rw [mul_one_div, Real.cos_pi_div_two, Real.sin_pi_div_two]
      exact ⟨rfl, rfl⟩
    set a := Real.cos (Real.pi * t)
    set b := Real.sin (Real.pi * t)
    cases i with
    | none =>
      obtain ⟨j, rfl⟩ := hc
      refine ⟨-(a - b) - s j * (a + b), a + b, ?_, fun h => Or.inr ?_, ?_⟩
      · by_contra! h
        obtain ⟨h3, h4⟩ := h
        rw [h4, mul_zero, sub_zero] at h3
        nlinarith
      · rw [(h2 h).1, (h2 h).2]
        norm_num
      · have h3 := tangentField_turnedCollar T (a + b) (a - b) s j hp'
        rw [hp, mul_zero, add_zero, bump_one, mul_one, mul_one] at h3
        exact h3
    | some j =>
      obtain rfl : c = innerCollar T j := hc
      refine ⟨a + b, a - b, ?_, fun h => Or.inl ?_, ?_⟩
      · by_contra! h
        nlinarith
      · rw [(h2 h).1, (h2 h).2]
        norm_num
      · have h3 := tangentField_innerCollar T (a + b) (a - b) j hp'
        rw [hp, mul_zero, add_zero, bump_one, mul_one, mul_one] at h3
        exact h3

end FurtherTheory.ChargeChern
