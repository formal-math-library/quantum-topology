/-
Coordinates and cells of the Moore spaces of cyclic groups.
-/
import Canon.Lemmas.Topology.CubeDisc
import Canon.Published3.StableHomotopy.CyclicMooreSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.CWComplex.Classical.Finite

/-!
# The cells of the Moore space of a cyclic group

The quotient of the closed unit disc by `Published3.mooreSetoid m` has three continuous
coordinates: the norm of a point, its `m`-th power, and the point itself scaled so that it is zero
on the boundary.  They separate the points, so the quotient is a Hausdorff space.  For `m ≥ 1` it
is a CW complex with one cell in each of the dimensions `0`, `1` and `2`.

## Main results

* `Published3.CyclicMoore.ext`: the coordinates separate the points.
* `Published3.CyclicMoore.t2Space`: the quotient is Hausdorff.
* `Published3.CyclicMoore.cwComplex`: the cell structure.
-/

open Metric Set Topology Real Canon.CubeBall

noncomputable section

namespace Published3.CyclicMoore

/-- The quotient of the closed disc that is the Moore space of `ℤ / m`. -/
abbrev Space (m : ℕ) : Type := Quotient (mooreSetoid m)

variable (m : ℕ)

/-- The projection of the closed disc onto the Moore space. -/
def proj : C(closedBall (0 : ℂ) 1, Space m) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

/-- Two points of the disc have the same class exactly when they are equal or are boundary points
with the same power. -/
theorem proj_eq_iff {u v : closedBall (0 : ℂ) 1} : proj m u = proj m v ↔
    u = v ∨ ‖(u : ℂ)‖ = 1 ∧ ‖(v : ℂ)‖ = 1 ∧ (u : ℂ) ^ m = (v : ℂ) ^ m :=
  Quotient.eq (r := mooreSetoid m)

theorem proj_surjective : Function.Surjective (proj m) := Quotient.mk_surjective

/-- The norm of a point of the Moore space. -/
def radius : C(Space m, ℝ) :=
  ⟨Quotient.lift (fun z => ‖(z : ℂ)‖) (by
      rintro u v (rfl | ⟨hu, hv, -⟩)
      · rfl
      · exact hu.trans hv.symm),
    Continuous.quotient_lift (by fun_prop) _⟩

/-- The `m`-th power of a point of the Moore space. -/
def power : C(Space m, ℂ) :=
  ⟨Quotient.lift (fun z => (z : ℂ) ^ m) (by
      rintro u v (rfl | ⟨-, -, h⟩)
      · rfl
      · exact h),
    Continuous.quotient_lift (by fun_prop) _⟩

/-- The point `(1 - ‖z‖) z` of the plane, for a point `z` of the Moore space. -/
def core : C(Space m, ℂ) :=
  ⟨Quotient.lift (fun z => (1 - ‖(z : ℂ)‖) • (z : ℂ)) (by
      rintro u v (rfl | ⟨hu, hv, -⟩)
      · rfl
      · simp [hu, hv]),
    Continuous.quotient_lift (by fun_prop) _⟩

@[simp] theorem radius_proj (z : closedBall (0 : ℂ) 1) : radius m (proj m z) = ‖(z : ℂ)‖ := rfl

@[simp] theorem power_proj (z : closedBall (0 : ℂ) 1) : power m (proj m z) = (z : ℂ) ^ m := rfl

@[simp] theorem core_proj (z : closedBall (0 : ℂ) 1) :
    core m (proj m z) = (1 - ‖(z : ℂ)‖) • (z : ℂ) := rfl

variable {m}

theorem radius_le_one (p : Space m) : radius m p ≤ 1 := by
  obtain ⟨z, rfl⟩ := proj_surjective m p
  exact mem_closedBall_zero_iff.1 z.2

/-- Points of the Moore space with the same norm and the same value of `(1 - ‖z‖) z` are equal if
they are inside, and on the boundary if they have the same power. -/
theorem ext {p q : Space m} (hr : radius m p = radius m q) (hc : core m p = core m q)
    (hp : power m p = power m q) : p = q := by
  obtain ⟨u, rfl⟩ := proj_surjective m p
  obtain ⟨v, rfl⟩ := proj_surjective m q
  simp only [radius_proj, core_proj, power_proj] at hr hc hp
  rw [proj_eq_iff]
  by_cases hu : ‖(u : ℂ)‖ = 1
  · exact Or.inr ⟨hu, hr ▸ hu, hp⟩
  · refine Or.inl (Subtype.ext ?_)
    rw [hr] at hc hu
    exact smul_right_injective ℂ (sub_ne_zero.2 (Ne.symm hu)) hc

/-- Boundary points of the Moore space with the same power are equal. -/
theorem ext_of_radius_eq_one {p q : Space m} (h : radius m p = 1) (h' : radius m q = 1)
    (hp : power m p = power m q) : p = q := by
  refine ext (h.trans h'.symm) ?_ hp
  obtain ⟨u, rfl⟩ := proj_surjective m p
  obtain ⟨v, rfl⟩ := proj_surjective m q
  rw [radius_proj] at h h'
  rw [core_proj, core_proj, h, h', sub_self, zero_smul, zero_smul]

instance t2Space : T2Space (Space m) :=
  T2Space.of_injective_continuous
    (f := fun p => ((radius m p, core m p, power m p) : ℝ × ℂ × ℂ))
    (fun _ _ h => by
      simp only [Prod.mk.injEq] at h
      exact ext h.1 h.2.1 h.2.2)
    ((radius m).continuous.prodMk ((core m).continuous.prodMk (power m).continuous))

/-- The nearest point of the closed disc. -/
def clamp : C(ℂ, closedBall (0 : ℂ) 1) :=
  ⟨fun z => ⟨(max 1 ‖z‖)⁻¹ • z, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_le_one₀ (by positivity)]
    exact le_max_right _ _⟩, by
    refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀
      (continuous_const.max continuous_norm) fun z => ?_) continuous_id) _
    positivity⟩

theorem coe_clamp {z : ℂ} (hz : ‖z‖ ≤ 1) : (clamp z : ℂ) = z := by
  change (max 1 ‖z‖)⁻¹ • z = z
  rw [max_eq_left hz, inv_one, one_smul]

theorem clamp_coe (z : closedBall (0 : ℂ) 1) : clamp z = z :=
  Subtype.ext (coe_clamp (mem_closedBall_zero_iff.1 z.2))

/-- The inside of the Moore space is the open disc: the radial coordinates of a point. -/
theorem inside_eq {p : Space m} (hp : radius m p < 1) :
    ‖(1 - radius m p)⁻¹ • core m p‖ = radius m p ∧
      proj m (clamp ((1 - radius m p)⁻¹ • core m p)) = p := by
  obtain ⟨u, rfl⟩ := proj_surjective m p
  rw [radius_proj] at hp ⊢
  rw [core_proj, smul_smul, inv_mul_cancel₀ (sub_pos.2 hp).ne', one_smul, clamp_coe]
  exact ⟨rfl, rfl⟩

/-- The characteristic map of the cell of dimension two: the square onto the disc. -/
def face (m : ℕ) : PartialEquiv (Fin 2 → ℝ) (Space m) where
  toFun v := proj m (clamp (cubeToDisc v))
  invFun p := cubeToDisc.symm ((1 - radius m p)⁻¹ • core m p)
  source := ball 0 1
  target := {p | radius m p < 1}
  map_source' v hv := by
    rw [mem_ball_zero_iff, ← norm_cubeToDisc] at hv
    change ‖(clamp (cubeToDisc v) : ℂ)‖ < 1
    rwa [coe_clamp hv.le]
  map_target' p hp := by
    rw [mem_ball_zero_iff, ← norm_cubeToDisc, Homeomorph.apply_symm_apply, (inside_eq hp).1]
    exact hp
  left_inv' v hv := by
    rw [mem_ball_zero_iff, ← norm_cubeToDisc] at hv
    rw [radius_proj, core_proj, coe_clamp hv.le, smul_smul, inv_mul_cancel₀ (sub_pos.2 hv).ne',
      one_smul, Homeomorph.symm_apply_apply]
  right_inv' p hp := by
    rw [Homeomorph.apply_symm_apply]
    exact (inside_eq hp).2

theorem continuous_face : Continuous (face m) :=
  (proj m).continuous.comp (clamp.continuous.comp cubeToDisc.continuous)

theorem continuousOn_face_symm : ContinuousOn (face m).symm (face m).target := by
  refine cubeToDisc.symm.continuous.comp_continuousOn (ContinuousOn.smul (ContinuousOn.inv₀
    (continuous_const.sub (radius m).continuous).continuousOn fun p hp => ?_)
    (core m).continuous.continuousOn)
  exact (sub_pos.2 hp).ne'

/-- The closed cell of dimension two is the whole space. -/
theorem exists_face_eq (p : Space m) : ∃ v ∈ closedBall (0 : Fin 2 → ℝ) 1, face m v = p := by
  obtain ⟨u, rfl⟩ := proj_surjective m p
  refine ⟨cubeToDisc.symm u, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, ← norm_cubeToDisc, Homeomorph.apply_symm_apply]
    exact mem_closedBall_zero_iff.1 u.2
  · change proj m (clamp (cubeToDisc (cubeToDisc.symm u))) = _
    rw [Homeomorph.apply_symm_apply, clamp_coe]

theorem radius_face_of_mem_sphere {v : Fin 2 → ℝ} (hv : v ∈ sphere (0 : Fin 2 → ℝ) 1) :
    radius m (face m v) = 1 := by
  rw [mem_sphere_zero_iff_norm, ← norm_cubeToDisc] at hv
  change ‖(clamp (cubeToDisc v) : ℂ)‖ = 1
  rw [coe_clamp hv.le, hv]

/-- The point `exp (i θ)` of the closed disc. -/
def rim (θ : ℝ) : closedBall (0 : ℂ) 1 :=
  ⟨Complex.exp (θ * Complex.I), by
    rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]⟩

theorem continuous_rim : Continuous rim := by
  unfold rim
  fun_prop

theorem radius_rim (θ : ℝ) : radius m (proj m (rim θ)) = 1 := Complex.norm_exp_ofReal_mul_I θ

variable [NeZero m]

/-- The power of the point of the boundary at the position `x` of the edge. -/
theorem power_rim (x : ℝ) : power m (proj m (rim ((x + 1) * π / m))) =
    -Complex.exp ((x * π : ℝ) * Complex.I) := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  change Complex.exp (((x + 1) * π / m : ℝ) * Complex.I) ^ m = _
  rw [← Complex.exp_nat_mul]
  have : (m : ℂ) * ((((x + 1) * π / m : ℝ) : ℂ) * Complex.I) =
      ((x * π : ℝ) : ℂ) * Complex.I + π * Complex.I := by
    push_cast
    field_simp
  rw [this, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

omit [NeZero m] in
theorem norm_power {p : Space m} (hp : radius m p = 1) : ‖power m p‖ = 1 := by
  obtain ⟨u, rfl⟩ := proj_surjective m p
  rw [radius_proj] at hp
  rw [power_proj, norm_pow, hp, one_pow]

theorem rim_arg {p : Space m} (hp : radius m p = 1) :
    proj m (rim ((Complex.arg (-power m p) / π + 1) * π / m)) = p := by
  refine ext_of_radius_eq_one (radius_rim _) hp ?_
  rw [power_rim, div_mul_cancel₀ _ pi_ne_zero]
  have h := Complex.norm_mul_exp_arg_mul_I (-power m p)
  rw [norm_neg, norm_power hp, Complex.ofReal_one, one_mul] at h
  rw [h, neg_neg]

omit [NeZero m] in
theorem arg_mem {p : Space m} (h1 : power m p ≠ 1) (hp : radius m p = 1) :
    |Complex.arg (-power m p) / π| < 1 := by
  rw [abs_div, abs_of_pos pi_pos, div_lt_one pi_pos]
  refine lt_of_le_of_ne (Complex.abs_arg_le_pi _) fun h => h1 ?_
  have h' := Complex.norm_mul_exp_arg_mul_I (-power m p)
  rw [norm_neg, norm_power hp, Complex.ofReal_one, one_mul] at h'
  rcases (abs_eq pi_pos.le).1 h with h | h
  · rw [h, Complex.exp_pi_mul_I] at h'
    exact (neg_injective h').symm
  · exact absurd h (Complex.neg_pi_lt_arg _).ne'

omit [NeZero m] in
theorem mem_Ioc {x : ℝ} (hx : |x| < 1) : x * π ∈ Ioc (-π) (-π + 2 * π) := by
  rw [abs_lt] at hx
  constructor <;> nlinarith [pi_pos]

/-- The characteristic map of the edge: an `m`-th part of the boundary circle. -/
def edge (m : ℕ) [NeZero m] : PartialEquiv (Fin 1 → ℝ) (Space m) where
  toFun x := proj m (rim ((x 0 + 1) * π / m))
  invFun p := fun _ => Complex.arg (-power m p) / π
  source := ball 0 1
  target := {p | radius m p = 1 ∧ power m p ≠ 1}
  map_source' x hx := by
    have hx' : |x 0| < 1 := lt_of_le_of_lt (norm_le_pi_norm x 0) (mem_ball_zero_iff.1 hx)
    refine ⟨radius_rim _, fun h => ?_⟩
    rw [power_rim, neg_eq_iff_eq_neg, ← Complex.exp_pi_mul_I] at h
    have h' := congrArg Complex.arg h
    rw [Complex.arg_exp_mul_I, Complex.arg_exp_mul_I, (toIocMod_eq_self _).2 (mem_Ioc hx'),
      (toIocMod_eq_self _).2 ⟨by linarith [pi_pos], by linarith⟩] at h'
    exact absurd (mul_right_cancel₀ pi_ne_zero (h'.trans (one_mul π).symm)) (abs_lt.1 hx').2.ne
  map_target' p hp := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    exact fun _ => arg_mem hp.2 hp.1
  left_inv' x hx := by
    have hx' : |x 0| < 1 := lt_of_le_of_lt (norm_le_pi_norm x 0) (mem_ball_zero_iff.1 hx)
    funext i
    rw [power_rim, neg_neg, Complex.arg_exp_mul_I, (toIocMod_eq_self _).2 (mem_Ioc hx'),
      mul_div_cancel_right₀ _ pi_ne_zero, Subsingleton.elim i 0]
  right_inv' p hp := rim_arg hp.1

theorem continuous_edge : Continuous (edge m) :=
  (proj m).continuous.comp (continuous_rim.comp (by fun_prop))

theorem continuousOn_edge_symm : ContinuousOn (edge m).symm (edge m).target := by
  refine continuousOn_pi.2 fun _ => ContinuousOn.div_const (fun p hp => ?_) _
  have hs : -power m p ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    have h := arg_mem hp.2 hp.1
    rw [abs_div, abs_of_pos pi_pos, div_lt_one pi_pos, abs_lt] at h
    refine ⟨h.2.ne, neg_ne_zero.2 (norm_ne_zero_iff.1 ?_)⟩
    rw [norm_power hp.1]
    exact one_ne_zero
  exact (ContinuousAt.comp (f := fun p => -power m p) (Complex.continuousAt_arg hs)
    (power m).continuous.neg.continuousAt).continuousWithinAt

/-- The closed edge is the image of the boundary. -/
theorem exists_edge_eq {p : Space m} (hp : radius m p = 1) :
    ∃ x ∈ closedBall (0 : Fin 1 → ℝ) 1, edge m x = p := by
  refine ⟨fun _ => Complex.arg (-power m p) / π, ?_, rim_arg hp⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro _
  rw [Real.norm_eq_abs, abs_div, abs_of_pos pi_pos, div_le_one pi_pos]
  exact Complex.abs_arg_le_pi _

/-- The two ends of the edge are the class of `1`. -/
theorem edge_of_mem_sphere {x : Fin 1 → ℝ} (hx : x ∈ sphere (0 : Fin 1 → ℝ) 1) :
    edge m x = proj m (rim 0) := by
  refine ext_of_radius_eq_one (radius_rim _) (radius_rim _) ?_
  have h0 : power m (proj m (rim 0)) = 1 := by simp [rim]
  have hx' : |x 0| = 1 := by
    rw [mem_sphere_zero_iff_norm] at hx
    rw [← hx, ← Real.norm_eq_abs]
    refine le_antisymm (norm_le_pi_norm x 0)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
    rw [Subsingleton.elim i 0]
  refine (power_rim (x 0)).trans (h0 ▸ ?_)
  rcases (abs_eq zero_le_one).1 hx' with h | h
  · rw [h, one_mul, Complex.exp_pi_mul_I, neg_neg]
  · rw [h, neg_one_mul, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

/-- The cells of the Moore space: one in each of the dimensions `0`, `1` and `2`. -/
def Cell : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | 2 => Unit
  | _ + 3 => Empty

/-- The characteristic maps of the cells. -/
def cellMap (m : ℕ) [NeZero m] : (n : ℕ) → Cell n → PartialEquiv (Fin n → ℝ) (Space m)
  | 0, _ => PartialEquiv.single 0 (proj m (rim 0))
  | 1, _ => edge m
  | 2, _ => face m
  | _ + 3, i => i.elim

/-- The dimension of the open cell of a point of the image of an open ball. -/
theorem mem_image_ball {n : ℕ} (i : Cell n) {p : Space m} (hp : p ∈ cellMap m n i '' ball 0 1) :
    (n = 2 ↔ radius m p < 1) ∧ (n = 0 ↔ radius m p = 1 ∧ power m p = 1) := by
  obtain ⟨v, hv, rfl⟩ := hp
  match n, i with
  | 0, _ =>
    have h0 : power m (proj m (rim 0)) = 1 := by simp [rim]
    have h1 := radius_rim (m := m) 0
    exact ⟨iff_of_false (by decide) h1.not_lt, iff_of_true rfl ⟨h1, h0⟩⟩
  | 1, _ =>
    have h := (edge m).map_source hv
    exact ⟨iff_of_false (by decide) h.1.not_lt, iff_of_false (by decide) fun h' => h.2 h'.2⟩
  | 2, _ =>
    have h : radius m (face m v) < 1 := (face m).map_source hv
    exact ⟨iff_of_true rfl h, iff_of_false (by decide) fun h' => h.ne h'.1⟩

/-- The cell structure of the Moore space of `ℤ / m`, for `m ≥ 1`: one cell in each of the
dimensions `0`, `1` and `2`. -/
@[reducible] def cwComplex (m : ℕ) [NeZero m] : CWComplex (univ : Set (Space m)) :=
  CWComplex.mkFinite univ Cell (cellMap m)
    (Filter.eventually_atTop.2 ⟨3, fun n hn => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [add_comm]
      exact inferInstanceAs (IsEmpty Empty)⟩)
    (fun n => match n with
      | 0 => inferInstanceAs (Finite Unit)
      | 1 => inferInstanceAs (Finite Unit)
      | 2 => inferInstanceAs (Finite Unit)
      | _ + 3 => inferInstanceAs (Finite Empty))
    (fun n i => match n with
      | 0 => by simp [cellMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => i.elim)
    (fun n i => match n with
      | 0 => continuousOn_const
      | 1 => continuous_edge.continuousOn
      | 2 => continuous_face.continuousOn
      | _ + 3 => i.elim)
    (fun n i => match n with
      | 0 => continuousOn_const
      | 1 => continuousOn_edge_symm
      | 2 => continuousOn_face_symm
      | _ + 3 => i.elim)
    (by
      rintro ⟨n, i⟩ - ⟨n', i'⟩ - hne
      refine disjoint_left.2 fun p hp hp' => hne ?_
      have h := mem_image_ball i hp
      have h' := mem_image_ball i' hp'
      match n, i, n', i' with
      | 0, (), 0, () => rfl
      | 1, (), 1, () => rfl
      | 2, (), 2, () => rfl
      | 0, (), 1, () => exact absurd (h'.2.2 (h.2.1 rfl)) (by decide)
      | 0, (), 2, () => exact absurd (h'.2.2 (h.2.1 rfl)) (by decide)
      | 1, (), 0, () => exact absurd (h.2.2 (h'.2.1 rfl)) (by decide)
      | 1, (), 2, () => exact absurd (h.1.2 (h'.1.1 rfl)) (by decide)
      | 2, (), 0, () => exact absurd (h.2.2 (h'.2.1 rfl)) (by decide)
      | 2, (), 1, () => exact absurd (h'.1.2 (h.1.1 rfl)) (by decide))
    (fun n i => match n with
      | 0 => by simp [sphere_eq_empty_of_subsingleton]
      | 1 => fun x hx => mem_iUnion₂.2 ⟨0, one_pos, mem_iUnion.2 ⟨(), 0,
          mem_closedBall_self zero_le_one, (edge_of_mem_sphere hx).symm⟩⟩
      | 2 => fun v hv => mem_iUnion₂.2 ⟨1, one_lt_two, mem_iUnion.2 ⟨(),
          exists_edge_eq (radius_face_of_mem_sphere hv)⟩⟩
      | _ + 3 => i.elim)
    (eq_univ_of_forall fun p => mem_iUnion₂.2 ⟨2, (), exists_face_eq p⟩)

end Published3.CyclicMoore

end
