/-
Two points of the torus with an angle around them.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Planar
import Canon.Lemmas.FurtherTheorems.GraphHQFT.TorusTiles

/-!
# Two points of the torus with an angle around them

The angle turns once around each of the two points, in opposite directions.

## Main definitions

* `FurtherTheory.GraphHQFT.TorusPoles.poles`: the two points.
* `FurtherTheory.GraphHQFT.TorusPoles.angle`: the angle around them.
* `FurtherTheory.GraphHQFT.TorusPoles.longitude`: the angle of the first coordinate of the torus.

## Main results

* `FurtherTheory.GraphHQFT.TorusPoles.eventually_angle`: near the upper point it is the angle of the
  chart.
* `FurtherTheory.GraphHQFT.TorusPoles.eventually_rises`: it rises by full turns along loops around
  the points.
-/

open Set Filter Topology DefectTQFT.SurfaceModel Manifold
open scoped Manifold
open FurtherTheorems.GraphHQFT.Dipole (tile coord coord_tile coord_zero norm_coe)

noncomputable section

namespace FurtherTheory.GraphHQFT.TorusPoles

/-- The side of the base point on which a marked point lies. -/
def side (e : Bool) : ℝ :=
  bif e then -1 else 1

theorem side_mul_self (e : Bool) : side e * side e = 1 := by
  cases e <;> simp [side]

theorem abs_side_mul (e : Bool) {t : ℝ} (h : 0 ≤ t) : |side e * t| = t := by
  cases e <;> simp [side, abs_of_nonneg h]

/-- The point of the torus at the height `t` on one side of the base point. -/
def upright (e : Bool) (t : ℝ) : FlatTorus 2 :=
  FlatTorus.proj !₂[0, side e * t]

theorem coord_upright (e : Bool) {t : ℝ} (h : t ∈ Icc (0 : ℝ) (1 / 4)) :
    coord (upright e t) = (1 / 4 - t : ℝ) := by
  have e₀ : (upright e t 0 : UnitAddCircle) = 0 := rfl
  have e₁ : (upright e t 1 : UnitAddCircle) = (side e * t : ℝ) := rfl
  have n₁ : ‖(upright e t 1 : UnitAddCircle)‖ = t := by
    rw [e₁, norm_coe (by rw [abs_side_mul e h.1]; linarith [h.2]), abs_side_mul e h.1]
  have h₁ : ‖((1 / 4 : ℝ) : UnitAddCircle)‖ = 1 / 4 := by
    rw [norm_coe (by rw [abs_of_pos] <;> norm_num), abs_of_pos (by norm_num)]
  rw [coord, n₁, e₀, norm_zero, zero_add, h₁, max_eq_right h.1]
  apply Complex.ext <;> simp

theorem upright_injective : Function.Injective fun e => upright e (1 / 4) := by
  have h : ∀ {e e'}, upright e (1 / 4) = upright e' (1 / 4) → side e = side e' := fun {e e'} h => by
    obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 h 1
    have hn : side e' * (1 / 4) - side e * (1 / 4) = (n : ℝ) := by simpa using hn
    have h₀ : |(n : ℝ)| < 1 := by
      rw [← hn]
      cases e <;> cases e' <;> norm_num [side]
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h₀
    rw [h₀] at hn
    linarith
  intro e e' h'
  have := h h'
  cases e <;> cases e' <;> first | rfl | norm_num [side] at this

/-- The marked points. -/
def poles : Set torus.M :=
  range fun e => upright e (1 / 4)

theorem tile_eq_upright (e : Bool) : tile e (1 / 2, 0) = upright e (1 / 4) :=
  congrArg FlatTorus.proj (by
    ext i
    fin_cases i <;> simp [FurtherTheorems.GraphHQFT.Dipole.place, side])

theorem notMem_poles {m : FlatTorus 2} (h : coord m ≠ 0) : m ∉ poles := by
  rintro ⟨e, rfl⟩
  exact h ((coord_upright e ⟨by norm_num, le_rfl⟩).trans (by simp))

theorem coord_ne_zero (m : ↥polesᶜ) : coord m.1 ≠ 0 := fun h => by
  obtain ⟨e, h⟩ := FurtherTheorems.GraphHQFT.Dipole.eq_of_coord_eq_zero h
  exact m.2 ⟨e, (tile_eq_upright e).symm.trans h⟩

/-- The angle around the marked points. -/
def angle : C(↥polesᶜ, Real.Angle) where
  toFun m := (coord m.1).arg
  continuous_toFun := continuous_iff_continuousAt.2 fun m =>
    (Complex.continuousAt_arg_coe_angle (coord_ne_zero m)).comp (f := fun m : ↥polesᶜ => coord m.1)
      (FurtherTheorems.GraphHQFT.Dipole.continuous_coord.comp continuous_subtype_val).continuousAt

theorem zero_notMem_poles : (0 : FlatTorus 2) ∉ poles :=
  notMem_poles (by rw [coord_zero]; norm_num)

theorem angle_eq {m : ↥polesᶜ} {z : ℂ} (h : coord m.1 = z) : angle m = (z.arg : Real.Angle) :=
  congrArg (fun z : ℂ => (z.arg : Real.Angle)) h

theorem angle_eq_zero {m : ↥polesᶜ} {t : ℝ} (ht : 0 ≤ t) (h : coord m.1 = t) :
    angle m = ((0 : ℝ) : Real.Angle) := by
  rw [angle_eq h, Complex.arg_ofReal_of_nonneg ht]

/-- The tangent direction of a marked point, towards the base point. -/
def towards (e : Bool) : EuclideanSpace ℝ (Fin 2) :=
  !₂[0, -side e]

theorem towards_ne_zero (e : Bool) : towards e ≠ 0 := fun h => by
  have := congrArg (· 1) h
  cases e <;> norm_num [towards, side] at this

/-- The ray of a vector has this direction. -/
theorem normalize_someVector {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    NormedSpace.normalize (rayOfNeZero ℝ v hv).someVector = NormedSpace.normalize v := by
  obtain ⟨r, hr, h⟩ := ((ray_eq_iff _ _).1 (rayOfNeZero ℝ v hv).someVector_ray).exists_pos_right
    (rayOfNeZero ℝ v hv).someVector_ne_zero hv
  rw [h, NormedSpace.normalize_smul_of_pos hr]

/-- The straight path to one of the points. -/
def straight (e : Bool) : Path (0 : FlatTorus 2) (upright e (1 / 4)) where
  toFun t := upright e (t / 4)
  continuous_toFun := FlatTorus.continuous_proj.comp (by fun_prop)
  source' := (congrArg FlatTorus.proj (by ext i; fin_cases i <;> simp)).trans FlatTorus.proj_zero
  target' := rfl

theorem straight_notMem (e : Bool) : ∀ t < 1, straight e t ∉ poles := fun t ht => notMem_poles (by
  have h : (t : ℝ) < 1 := ht
  exact ne_of_eq_of_ne (coord_upright e ⟨by linarith [t.2.1], by linarith⟩)
    (Complex.ofReal_ne_zero.2 (by linarith)))

/-- Near the point the turns of the torus about it are those of the plane, and the straight path
arrives from its direction. -/
theorem eventually_straight (e : Bool) : ∀ᶠ t in 𝓝[<] 1,
    let c := extChartAt (𝓡 2) (upright e (1 / 4))
    c (straight e t) - c (upright e (1 / 4)) = ((1 - t) / 4 : ℝ) • towards e := by
  let w (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[0, side e * (t / 4)]
  have hc : Continuous fun t : unitInterval => w t := by fun_prop
  have h₁ : upright e (1 / 4) = FlatTorus.proj (w 1) := rfl
  filter_upwards [((hc.tendsto' 1 (w 1) rfl).mono_left nhdsWithin_le_nhds).eventually
    (FlatTorus.eventually_extChartAt_proj (FlatTorus.proj (w 1)) (mem_extChartAt_source _))]
    with t h
  have e₁ (A : EuclideanSpace ℝ (Fin 2)) : w t + (A - w 1) - A = w t - w 1 := by abel
  refine (congrArg (· - _) h).trans ((e₁ _).trans ?_)
  ext i
  fin_cases i
  · simp [w, towards]
  · simp [w, towards]
    ring

theorem eventually_normalize_straight (e : Bool) : ∀ᶠ t in 𝓝[<] 1,
    let c := extChartAt (𝓡 2) (upright e (1 / 4))
    NormedSpace.normalize (c (straight e t) - c (upright e (1 / 4))) =
      NormedSpace.normalize (towards e) := by
  filter_upwards [eventually_straight e, self_mem_nhdsWithin] with t h ht
  have ht : (t : ℝ) < 1 := ht
  exact (congrArg _ h).trans (NormedSpace.normalize_smul_of_pos (by linarith) _)

/-- The coordinate near a marked point. -/
theorem coord_near (e : Bool) {v : EuclideanSpace ℝ (Fin 2)} (h₀ : |v 0| ≤ 1 / 16)
    (h₁ : |v 1| ≤ 1 / 16) :
    coord (FlatTorus.proj (!₂[0, side e * (1 / 4)] + v)) = ⟨-side e * v 1, v 0⟩ := by
  have hs : side e * side e = 1 := side_mul_self e
  have hv₀ := abs_le.1 h₀
  have hv₁ := abs_le.1 (show |side e * v 1| ≤ 1 / 16 by
    rw [abs_mul]
    cases e <;> simpa [side] using h₁)
  have e₀ : FlatTorus.proj (!₂[0, side e * (1 / 4)] + v) =
      tile e (1 / 2 - 8 * v 0, -16 * (side e * v 1)) := congrArg FlatTorus.proj (by
    ext i
    fin_cases i
    · simp [FurtherTheorems.GraphHQFT.Dipole.place]
      ring
    · change side e * (1 / 4) + v 1 = side e * (1 / 4 - -16 * (side e * v 1) / 16)
      linear_combination -v 1 * hs)
  rw [e₀, coord_tile e ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩]
  apply Complex.ext <;> simp
  ring

theorem angle_proj {v : EuclideanSpace ℝ (Fin 2)} (h₀ : |v 0| ≤ 1 / 16) (h₁ : |v 1| ≤ 1 / 16)
    {m : ↥polesᶜ} (h : m.1 = FlatTorus.proj (!₂[0, side false * (1 / 4)] + v)) :
    angle m = (toComplex v).arg + (Real.pi / 2 : ℝ) := by
  have e : coord m.1 = Complex.I * toComplex v := by
    rw [h, coord_near false h₀ h₁]
    apply Complex.ext <;> simp [side]
  have hv : toComplex v ≠ 0 := fun h₀ => coord_ne_zero m (by rw [e, h₀, mul_zero])
  rw [angle_eq e, Complex.arg_mul_coe_angle Complex.I_ne_zero hv, Complex.arg_I, add_comm]

/-- Near the upper point the angle is that of the chart and a quarter of a turn. -/
theorem eventually_angle : ∀ᶠ m in 𝓝 (upright false (1 / 4)), ∀ h : m ∈ polesᶜ,
    angle ⟨m, h⟩ = chartAngle (upright false (1 / 4)) m + (Real.pi / 2 : ℝ) := by
  let w : EuclideanSpace ℝ (Fin 2) := !₂[0, side false * (1 / 4)]
  have hs (i : Fin 2) : ∀ᶠ z in 𝓝 w, |(z - w) i| ≤ 1 / 16 :=
    (Continuous.tendsto' (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin 2) => |(z - w) i|)
      w 0 (by rw [sub_self]; exact abs_zero)).eventually (ge_mem_nhds (by norm_num))
  refine (FlatTorus.isLocalHomeomorph_proj.map_nhds_eq _).ge (mem_map.2 ?_)
  filter_upwards [FlatTorus.eventually_extChartAt_proj (FlatTorus.proj w)
    (mem_extChartAt_source _), hs 0, hs 1] with z hz h₀ h₁
  intro h
  refine (angle_proj h₀ h₁ (congrArg FlatTorus.proj (add_sub_cancel w z).symm)).trans ?_
  refine congrArg (fun v => ((toComplex v).arg : Real.Angle) + (Real.pi / 2 : ℝ)) ?_
  have e (A : EuclideanSpace ℝ (Fin 2)) : z - w = z + (A - w) - A := by abel
  exact (e _).trans (congrArg (· - _) hz).symm

/-- The coordinate of a point that is turned about a marked point. -/
theorem coord_rot (e : Bool) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 16)) (θ : ℝ) :
    coord (FlatTorus.proj (!₂[0, side e * (1 / 4)] + rot θ (r • towards e))) =
      r * (Real.cos (side e * θ) + Real.sin (side e * θ) * Complex.I) := by
  have h₀ : rot θ (r • towards e) 0 = r * Real.sin (side e * θ) := by
    cases e <;> simp [rot, towards, side] <;> ring
  have h₁ : -side e * rot θ (r • towards e) 1 = r * Real.cos (side e * θ) := by
    cases e <;> simp [rot, towards, side] <;> ring
  have h₂ : |side e| = 1 := by cases e <;> simp [side]
  rw [coord_near, h₀, h₁]
  · apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  · rw [h₀, abs_mul, abs_of_nonneg hr.1]
    nlinarith [Real.abs_sin_le_one (side e * θ), hr.1, hr.2]
  · have h := congrArg abs h₁
    rw [abs_mul, abs_neg, h₂, one_mul, abs_mul, abs_of_nonneg hr.1] at h
    rw [h]
    nlinarith [Real.abs_cos_le_one (side e * θ), hr.1, hr.2]

/-- Along a turn about the point by the angle `κ` from the straight path, the angle rises from `0`
to `κ` or `-κ`. -/
theorem eventually_rises_turn (e : Bool) : ∀ᶠ t in 𝓝[<] (1 : unitInterval), ∀ {q q' : ↥polesᶜ}
    {c : Path q q'} {κ : ℝ}, (∀ s : unitInterval, (c s).1 =
      (extChartAt (𝓡 2) (upright e (1 / 4))).symm (extChartAt (𝓡 2) (upright e (1 / 4))
        (upright e (1 / 4)) + rot (κ * s) (extChartAt (𝓡 2) (upright e (1 / 4)) (straight e t) -
          extChartAt (𝓡 2) (upright e (1 / 4)) (upright e (1 / 4))))) →
    Rises angle c 0 (side e * κ) := by
  filter_upwards [eventually_straight e, Ioo_mem_nhdsLT
    (show (⟨3 / 4, by norm_num, by norm_num⟩ : unitInterval) < 1 from
      Subtype.mk_lt_mk.2 (by norm_num))] with t hw ht q q' c κ hc
  have ht₀ : (3 / 4 : ℝ) < t := ht.1
  have ht₁ : (t : ℝ) < 1 := ht.2
  refine ⟨⟨⟨fun s => side e * (κ * s), by fun_prop⟩, by simp, by simp⟩, fun s => ?_⟩
  have hθ : (c s).1 = FlatTorus.proj (!₂[0, side e * (1 / 4)] +
      rot (κ * s) (((1 - t) / 4 : ℝ) • towards e)) := by
    rw [hc s, hw, FlatTorus.extChartAt_symm_apply, FlatTorus.proj_add, FlatTorus.proj_add,
      FlatTorus.proj_extChartAt _ (mem_extChartAt_source _)]
    rfl
  have h := angle_eq (m := c s) ((congrArg coord hθ).trans
    (coord_rot e (r := (1 - t) / 4) ⟨by linarith, by linarith⟩ (κ * s)))
  rw [Complex.arg_real_mul _ (by linarith : 0 < (1 - (t : ℝ)) / 4)] at h
  exact (h.trans (Complex.arg_cos_add_sin_mul_I_coe_angle
    ((side e * (κ * s) : ℝ) : Real.Angle))).symm

/-- **A loop that leaves the straight path to go `N` times around the point.**  The angle rises by
`N` turns or by `-N` turns along it. -/
theorem eventually_rises (e : Bool) : ∀ᶠ t in 𝓝[<] (1 : unitInterval), ∀ {z q : ↥polesᶜ}
    {δ : Path z q} {c : Path q q} {N : ℤ}, (∀ s, (δ s).1 = straight e (t * s)) →
    (∀ s : unitInterval, (c s).1 = (extChartAt (𝓡 2) (upright e (1 / 4))).symm
      (extChartAt (𝓡 2) (upright e (1 / 4)) (upright e (1 / 4)) + rot (N * (2 * Real.pi) * s)
        (extChartAt (𝓡 2) (upright e (1 / 4)) (straight e t) -
          extChartAt (𝓡 2) (upright e (1 / 4)) (upright e (1 / 4))))) →
    Rises angle ((δ.trans c).trans δ.symm) 0 ((bif e then -N else N : ℤ) * (2 * Real.pi)) := by
  filter_upwards [eventually_rises_turn e, self_mem_nhdsWithin] with t h ht z q δ c N hδ hc
  have ht₁ : (t : ℝ) < 1 := ht
  let K : ℤ := bif e then -N else N
  have hδ' : Rises angle δ 0 0 := ⟨.refl 0, fun s => by
    have hs : ((t * s : unitInterval) : ℝ) / 4 ∈ Icc (0 : ℝ) (1 / 4) :=
      ⟨by linarith [(t * s).2.1], by linarith [(t * s).2.2]⟩
    exact (angle_eq_zero (by linarith [hs.2]) ((congrArg coord (hδ s)).trans
      (coord_upright e hs))).symm⟩
  have hK : side e * (N * (2 * Real.pi)) = K * (2 * Real.pi) := by cases e <;> simp [K, side]
  have hs : Rises angle δ.symm (K * (2 * Real.pi)) (K * (2 * Real.pi)) := by
    simpa using hδ'.symm.add K
  exact (hδ'.trans (hK ▸ h hc)).trans hs

theorem coord_upright_ne_zero {t : ℝ} (h : t ∈ Icc (0 : ℝ) (3 / 16)) :
    coord (upright false t) ≠ 0 :=
  ne_of_eq_of_ne (coord_upright false ⟨h.1, by linarith [h.2]⟩)
    (Complex.ofReal_ne_zero.2 (by linarith [h.2]))

/-- The base point. -/
def base : ↥polesᶜ :=
  ⟨(0 : FlatTorus 2), zero_notMem_poles⟩

/-- A point close to the upper point. -/
def near : ↥polesᶜ :=
  ⟨upright false (3 / 16), notMem_poles (coord_upright_ne_zero ⟨by norm_num, le_rfl⟩)⟩

theorem exists_rises_near : ∃ δ : Path base near, Rises angle δ 0 0 := by
  have hs (s : unitInterval) : 3 / 16 * (s : ℝ) ∈ Icc (0 : ℝ) (3 / 16) :=
    ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  let f (s : unitInterval) : ↥polesᶜ :=
    ⟨upright false (3 / 16 * s), notMem_poles (coord_upright_ne_zero (hs s))⟩
  have hf : Continuous f := (FlatTorus.continuous_proj.comp (by fun_prop)).subtype_mk _
  have h₀ : f 0 = base := Subtype.ext ((congrArg FlatTorus.proj (by
    ext i
    fin_cases i <;> simp)).trans FlatTorus.proj_zero)
  have h₁ : f 1 = near := Subtype.ext (congrArg (upright false) (mul_one _))
  have h₂ (s) : angle (f s) = ((0 : ℝ) : Real.Angle) :=
    angle_eq_zero (by linarith [(hs s).2]) (coord_upright false ⟨(hs s).1, by linarith [(hs s).2]⟩)
  exact ⟨⟨⟨f, hf⟩, h₀, h₁⟩, .refl 0, fun s => (h₂ s).symm⟩

/-- A circle around the upper point. -/
def circle (s : ℝ) : FlatTorus 2 :=
  FlatTorus.proj (!₂[0, side false * (1 / 4)] +
    rot (2 * Real.pi * s) ((1 / 16 : ℝ) • towards false))

theorem coord_circle (s : ℝ) : coord (circle s) =
    (1 / 16 : ℝ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) := by
  have h := coord_rot false (r := 1 / 16) ⟨by norm_num, le_rfl⟩ (2 * Real.pi * s)
  have e : side false * (2 * Real.pi * s) = 2 * Real.pi * s := one_mul _
  rw [e] at h
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  exact h

theorem circle_notMem (s : ℝ) : circle s ∉ poles := notMem_poles (by
  rw [coord_circle]
  exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))

theorem continuous_circle : Continuous circle :=
  FlatTorus.continuous_proj.comp (continuous_const.add (continuous_rot.comp
    (f := fun s : ℝ => (2 * Real.pi * s, (1 / 16 : ℝ) • towards false)) (by fun_prop)))

theorem circle_eq {s : ℝ} (h : s = 0 ∨ s = 1) : circle s = upright false (3 / 16) := by
  refine congrArg FlatTorus.proj ?_
  rcases h with rfl | rfl <;> ext i <;> fin_cases i <;> simp [towards, side] <;> norm_num

theorem exists_rises_circle : ∃ c : Path near near, Rises angle c 0 (2 * Real.pi) := by
  let f (s : unitInterval) : ↥polesᶜ := ⟨circle s, circle_notMem s⟩
  have hf : Continuous f := (continuous_circle.comp continuous_subtype_val).subtype_mk _
  have h₁ : f 0 = near := Subtype.ext (circle_eq (.inl rfl))
  have h₂ : f 1 = near := Subtype.ext (circle_eq (.inr rfl))
  have h₃ (s) : angle (f s) = ((2 * Real.pi * s : ℝ) : Real.Angle) := by
    rw [angle_eq (m := f s) (coord_circle s), Complex.arg_real_mul _ (by norm_num),
      Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod]
  exact ⟨⟨⟨f, hf⟩, h₁, h₂⟩, ⟨⟨fun s => 2 * Real.pi * s, by fun_prop⟩, by simp, by simp⟩,
    fun s => (h₃ s).symm⟩

/-- There is a loop at the base point along which the angle rises by a full turn. -/
theorem exists_rises_loop : ∃ β : Path base base, Rises angle β 0 (2 * Real.pi) := by
  obtain ⟨δ, hδ⟩ := exists_rises_near
  obtain ⟨c, hc⟩ := exists_rises_circle
  exact ⟨_, (hδ.trans hc).trans (by simpa using hδ.symm.add 1)⟩

/-- The first coordinate of a point of the torus, as an angle. -/
def longitude : C(torus.M, Real.Angle) where
  toFun m := AddCircle.equivAddCircle 1 (2 * Real.pi) one_ne_zero (by positivity) (m 0)
  continuous_toFun := FlatTorus.isQuotientMap_proj.continuous_iff.2
    (Real.Angle.continuous_coe.comp
      (f := fun v : EuclideanSpace ℝ (Fin 2) => v 0 * (1⁻¹ * (2 * Real.pi))) (by fun_prop))

theorem longitude_proj (v : EuclideanSpace ℝ (Fin 2)) :
    longitude (FlatTorus.proj v) = ((v 0 * (2 * Real.pi) : ℝ) : Real.Angle) :=
  congrArg (fun t : ℝ => ((v 0 * t : ℝ) : Real.Angle)) (by simp)

/-- There is a loop off the marked points along which the first coordinate rises by a full turn. -/
theorem exists_rises_longitude : ∃ β : Path base base,
    Rises longitude (β.map continuous_subtype_val) 0 (2 * Real.pi) := by
  let f (s : ℝ) : FlatTorus 2 := FlatTorus.proj !₂[s, 0]
  have h (s) : f s ∉ poles := by
    rintro ⟨e, h⟩
    obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 h 1
    have hn : 0 - side e * (1 / 4) = n := by simpa using hn
    have h₀ : |(n : ℝ)| < 1 := by
      rw [← hn]
      cases e <;> norm_num [side]
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h₀
    rw [h₀] at hn
    cases e <;> norm_num [side] at hn
  have hf (n : ℤ) {s : ℝ} (hs : s = n) : f s = 0 :=
    (FlatTorus.proj_eq_proj_iff.2 fun i => by
      fin_cases i
      exacts [⟨-n, by simp [hs]⟩, ⟨0, by simp⟩]).trans FlatTorus.proj_zero
  have hc : Continuous fun s : unitInterval => (⟨f s, h s⟩ : ↥polesᶜ) :=
    (FlatTorus.continuous_proj.comp (by fun_prop)).subtype_mk _
  exact ⟨⟨⟨_, hc⟩, Subtype.ext (hf 0 (by simp)), Subtype.ext (hf 1 (by simp))⟩,
    ⟨⟨fun s => s * (2 * Real.pi), by fun_prop⟩, by simp, by simp⟩,
    fun s => (longitude_proj !₂[(s : ℝ), 0]).symm⟩

end FurtherTheory.GraphHQFT.TorusPoles
