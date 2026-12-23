/-
A flat bundle over the three-torus whose holonomy around the first circle is a reflection.
-/
import Canon.Gauge.FlatConnectionSpace
import Canon.Lemmas.Gauge.HalfTwistTorus.Group
import Canon.Topology.FiberBundle.Principal

/-!
# The half twisted bundle of the three-torus

The torus double covers itself by doubling the first coordinate.  Extended to the isometries of
the circle this cover is a principal bundle over the torus; the differential of the coordinate of
the circle is a flat connection of it, with holonomy a reflection around the first circle and
trivial around the others.

* `Gauge.HalfTwistTorus.bundle`, `Gauge.HalfTwistTorus.isSmooth_bundle`: the bundle.
* `Gauge.HalfTwistTorus.connection`: the flat connection.
-/

open Set Filter MulOpposite
open scoped Manifold ContDiff Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace Gauge.HalfTwistTorus

open Manifold (FlatTorus)

/-- Three-space. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The three-torus. -/
abbrev T3 : Type := FlatTorus 3

/-- The first coordinate vector. -/
def axis₀ : R3 := EuclideanSpace.single 0 1

/-- The map that halves the first coordinate. -/
def halve : R3 →L[ℝ] R3 :=
  ContinuousLinearMap.id ℝ R3 -
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight ((1 / 2 : ℝ) • axis₀)

/-- The map that doubles the first coordinate. -/
def dilate : R3 →L[ℝ] R3 :=
  ContinuousLinearMap.id ℝ R3 + (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight axis₀

theorem halve_apply (y : R3) (i : Fin 3) : halve y i = if i = 0 then y i / 2 else y i := by
  fin_cases i <;> simp [halve, axis₀]
  ring

theorem dilate_apply (y : R3) (i : Fin 3) : dilate y i = if i = 0 then y i + y i else y i := by
  fin_cases i <;> simp [dilate, axis₀]

theorem dilate_halve (y : R3) : dilate (halve y) = y := by
  ext i
  rw [dilate_apply, halve_apply]
  split_ifs <;> ring

theorem halve_dilate (y : R3) : halve (dilate y) = y := by
  ext i
  rw [halve_apply, dilate_apply]
  split_ifs <;> ring

/-! ### The double cover of the torus by itself -/

/-- The double cover. -/
def double (q : T3) : T3 := fun i => if i = 0 then q i + q i else q i

theorem double_proj (y : R3) : double (FlatTorus.proj y) = FlatTorus.proj (dilate y) := by
  funext i
  show (if i = 0 then (y i : AddCircle (1 : ℝ)) + (y i : AddCircle (1 : ℝ)) else _) = _
  show _ = ((dilate y i : ℝ) : AddCircle (1 : ℝ))
  rw [dilate_apply]
  split_ifs <;> rfl

theorem contMDiff_double : ContMDiff (𝓡 3) (𝓡 3) ∞ double := by
  intro q
  obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective q
  refine Manifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (j := FlatTorus.proj (d := 3)) (w := x)
    (FlatTorus.isLocalDiffeomorph_proj ∞ x) ?_
  rw [show double ∘ FlatTorus.proj (d := 3) = FlatTorus.proj ∘ dilate from funext double_proj]
  exact (FlatTorus.contMDiff_proj ∞).contMDiffAt.comp _ dilate.contDiff.contMDiff.contMDiffAt

/-- The translation by which the sheets are exchanged. -/
def halfPoint : T3 := FlatTorus.proj ((1 / 2 : ℝ) • axis₀)

theorem halfPoint_add_halfPoint : halfPoint + halfPoint = 0 := by
  rw [halfPoint, ← FlatTorus.proj_add, ← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    one_smul, ← zero_add axis₀, axis₀, FlatTorus.proj_add_single_one, FlatTorus.proj_zero]

theorem halfPoint_ne_zero : halfPoint ≠ 0 := by
  rw [halfPoint, ← FlatTorus.proj_zero, ne_eq, FlatTorus.proj_eq_proj_iff]
  intro h
  obtain ⟨n, hn⟩ := h 0
  simp [axis₀] at hn
  have h2 : (((2 * n : ℤ)) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_injective h2
  omega

theorem double_add (q r : T3) : double (q + r) = double q + double r := by
  funext i
  show (if i = 0 then (q i + r i) + (q i + r i) else q i + r i) =
    (if i = 0 then q i + q i else q i) + (if i = 0 then r i + r i else r i)
  split_ifs <;> abel

theorem double_halfPoint : double halfPoint = 0 := by
  rw [halfPoint, double_proj, show dilate ((1 / 2 : ℝ) • axis₀) = 0 + axis₀ by
    ext i; rw [dilate_apply]; fin_cases i <;> norm_num [axis₀],
    axis₀, FlatTorus.proj_add_single_one, FlatTorus.proj_zero]

/-- The fibres of the double cover. -/
theorem eq_or_eq_add_halfPoint {q r : T3} (h : double q = double r) :
    q = r ∨ q = r + halfPoint := by
  obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective q
  obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective r
  rw [double_proj, double_proj, FlatTorus.proj_eq_proj_iff] at h
  obtain ⟨n, hn⟩ := h 0
  rw [dilate_apply, dilate_apply, if_pos rfl, if_pos rfl] at hn
  rcases Int.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · refine Or.inl (FlatTorus.proj_eq_proj_iff.2 fun i => ?_)
    by_cases hi : i = 0
    · subst hi
      exact ⟨m, by rw [hm] at hn; push_cast at hn; linarith⟩
    · obtain ⟨k, hk⟩ := h i
      rw [dilate_apply, dilate_apply, if_neg hi, if_neg hi] at hk
      exact ⟨k, hk⟩
  · refine Or.inr ?_
    rw [halfPoint, ← FlatTorus.proj_add]
    refine FlatTorus.proj_eq_proj_iff.2 fun i => ?_
    by_cases hi : i = 0
    · subst hi
      refine ⟨m + 1, ?_⟩
      rw [hm] at hn
      push_cast at hn ⊢
      simp [axis₀]
      linarith
    · obtain ⟨k, hk⟩ := h i
      rw [dilate_apply, dilate_apply, if_neg hi, if_neg hi] at hk
      exact ⟨k, by simpa [axis₀, hi] using hk⟩

/-- The translation that belongs to a sign. -/
def shift (e : ℤˣ) : T3 := if e = 1 then 0 else halfPoint

theorem shift_one : shift 1 = 0 := if_pos rfl

theorem shift_neg_one : shift (-1) = halfPoint := if_neg (by decide)

theorem shift_mul (a b : ℤˣ) : shift (a * b) = shift a + shift b := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp [shift_one, shift_neg_one, halfPoint_add_halfPoint]

theorem double_add_shift (q : T3) (e : ℤˣ) : double (q + shift e) = double q := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [shift_one, add_zero]
  · rw [shift_neg_one, double_add, double_halfPoint, add_zero]

/-! ### The total space -/

/-- The total space. -/
def Total : Type := T3 × T1

/-- The point of the torus under a point of the total space. -/
def Total.point (p : Total) : T3 := (p : T3 × T1).1

/-- The coordinate of the circle of a point of the total space. -/
def Total.turn (p : Total) : T1 := (p : T3 × T1).2

/-- The point of the total space with given coordinates. -/
def Total.mk (q : T3) (w : T1) : Total := (q, w)

theorem Total.ext {p r : Total} (hq : p.point = r.point) (hw : p.turn = r.turn) : p = r :=
  Prod.ext hq hw

instance : TopologicalSpace Total := inferInstanceAs (TopologicalSpace (T3 × T1))

instance : ChartedSpace (ModelProd R3 R1) Total :=
  inferInstanceAs (ChartedSpace (ModelProd R3 R1) (T3 × T1))

/-- The model of the total space. -/
abbrev totalModel : ModelWithCorners ℝ (R3 × R1) (ModelProd R3 R1) := (𝓡 3).prod (𝓡 1)

instance : IsManifold totalModel ∞ Total :=
  inferInstanceAs (IsManifold totalModel ∞ (T3 × T1))

theorem contMDiff_point : ContMDiff totalModel (𝓡 3) ∞ Total.point := contMDiff_fst

theorem contMDiff_totalTurn : ContMDiff totalModel (𝓡 1) ∞ Total.turn := contMDiff_snd

theorem hasMFDerivAt_totalTurn (p : Total) :
    HasMFDerivAt totalModel (𝓡 1) Total.turn p (ContinuousLinearMap.snd ℝ R3 R1) :=
  hasMFDerivAt_snd (M := T3) (M' := T1) p

/-- The right action of the isometries of the circle. -/
def act (g : CircleFlip) (p : Total) : Total :=
  Total.mk (p.point + shift g.sign) ((g.sign : ℤ) • (p.turn + g.turn))

theorem act_one (p : Total) : act 1 p = p :=
  Total.ext (show p.point + shift 1 = p.point by rw [shift_one, add_zero])
    (show ((1 : ℤˣ) : ℤ) • (p.turn + 0) = p.turn by rw [Units.val_one, one_smul, add_zero])

theorem act_mul (g h : CircleFlip) (p : Total) : act (g * h) p = act h (act g p) := by
  refine Total.ext ?_ ?_
  · show p.point + shift (g.sign * h.sign) = p.point + shift g.sign + shift h.sign
    rw [shift_mul, add_assoc]
  · show ((g.sign * h.sign : ℤˣ) : ℤ) • (p.turn + (g.turn + (g.sign : ℤ) • h.turn)) =
      (h.sign : ℤ) • ((g.sign : ℤ) • (p.turn + g.turn) + h.turn)
    rw [mul_comm g.sign h.sign, Units.val_mul, ← smul_smul, ← add_assoc, smul_add (g.sign : ℤ),
      sign_zsmul_zsmul]

theorem contMDiff_act :
    ContMDiff (totalModel.prod groupModel) totalModel ∞ (fun x : Total × CircleFlip =>
      act x.2 x.1) := by
  intro x
  have hev : ∀ᶠ r in 𝓝 x, act r.2 r.1 = Total.mk (r.1.point + shift x.2.sign)
      ((x.2.sign : ℤ) • (r.1.turn + r.2.turn)) := by
    filter_upwards [continuousAt_snd.eventually (eventually_sign_eq x.2)] with r hr
    exact congrArg (fun e : ℤˣ => Total.mk (r.1.point + shift e)
      ((e : ℤ) • (r.1.turn + r.2.turn))) hr
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  exact ((((contMDiff_add_torus 3).comp
    (((contMDiff_point.comp contMDiff_fst)).prodMk contMDiff_const))).prodMk
      ((contMDiff_zsmul_torus 1 _).comp ((contMDiff_add_torus 1).comp
        ((contMDiff_totalTurn.comp contMDiff_fst).prodMk
          (contMDiff_turn.comp contMDiff_snd))))).contMDiffAt

instance : MulAction CircleFlipᵐᵒᵖ Total where
  smul g p := act g.unop p
  one_smul := act_one
  mul_smul a b p := act_mul b.unop a.unop p

instance : ContinuousSMul CircleFlipᵐᵒᵖ Total :=
  ⟨contMDiff_act.continuous.comp
    (continuous_snd.prodMk (continuous_unop.comp continuous_fst))⟩

/-! ### Trivialisations -/

/-- The branch of the inverse of the double cover over the domain of the chart at a point. -/
def branch (b x : T3) : T3 := FlatTorus.proj (halve (extChartAt (𝓡 3) b x))

theorem double_branch {b x : T3} (hx : x ∈ (extChartAt (𝓡 3) b).source) :
    double (branch b x) = x := by
  rw [branch, double_proj, dilate_halve, FlatTorus.proj_extChartAt b hx]

theorem contMDiffOn_branch (b : T3) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (branch b) (extChartAt (𝓡 3) b).source := by
  rw [extChartAt_source]
  exact ((FlatTorus.contMDiff_proj ∞).comp halve.contDiff.contMDiff).comp_contMDiffOn
    contMDiffOn_extChartAt

/-- The sheet of a point relative to a branch. -/
def sheet (b q : T3) : ℤˣ :=
  open scoped Classical in if q = branch b (double q) then 1 else -1

theorem eq_branch_add_sheet {b q : T3} (hq : double q ∈ (extChartAt (𝓡 3) b).source) :
    q = branch b (double q) + shift (sheet b q) := by
  by_cases h : q = branch b (double q)
  · rw [sheet, if_pos h, shift_one, add_zero]
    exact h
  · rw [sheet, if_neg h, shift_neg_one]
    exact (eq_or_eq_add_halfPoint (double_branch hq).symm).resolve_left h

theorem add_shift_left_injective (q : T3) {a c : ℤˣ} (h : q + shift a = q + shift c) : a = c := by
  have h' := add_left_cancel h
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or c with rfl | rfl <;>
    first
    | rfl
    | exact absurd (by simpa [shift_one, shift_neg_one] using h') halfPoint_ne_zero
    | exact absurd (by simpa [shift_one, shift_neg_one] using h'.symm) halfPoint_ne_zero

theorem sheet_eq_iff {b q : T3} (hq : double q ∈ (extChartAt (𝓡 3) b).source) {e : ℤˣ} :
    sheet b q = e ↔ q = branch b (double q) + shift e :=
  ⟨fun h => h ▸ eq_branch_add_sheet hq,
    fun h => add_shift_left_injective _ ((eq_branch_add_sheet hq).symm.trans h)⟩

theorem sheet_add_shift {b q : T3} (a : ℤˣ) (hq : double q ∈ (extChartAt (𝓡 3) b).source) :
    sheet b (q + shift a) = sheet b q * a := by
  rw [sheet_eq_iff (by rw [double_add_shift]; exact hq), double_add_shift, shift_mul, ← add_assoc,
    ← eq_branch_add_sheet hq]

theorem eventually_sheet_eq {b q : T3} (hq : double q ∈ (extChartAt (𝓡 3) b).source) :
    ∀ᶠ r in 𝓝 q, sheet b r = sheet b q := by
  have hS := (isOpen_extChartAt_source (I := 𝓡 3) b).mem_nhds hq
  have hc : ContinuousAt (fun r => r - branch b (double r)) q :=
    continuousAt_id.sub (((contMDiffOn_branch b).continuousOn.continuousAt hS).comp
      contMDiff_double.continuous.continuousAt)
  have hne : q - branch b (double q) ≠ shift (-sheet b q) := fun h => by
    have h1 := (sheet_eq_iff hq (e := -sheet b q)).2 (by rw [← h, add_sub_cancel])
    rcases Int.units_eq_one_or (sheet b q) with h2 | h2 <;> rw [h2] at h1 <;> simp at h1
  filter_upwards [hc.preimage_mem_nhds (isOpen_ne.mem_nhds hne),
    contMDiff_double.continuous.continuousAt.preimage_mem_nhds hS] with r hr hr'
  have h3 := eq_branch_add_sheet (b := b) hr'
  by_contra hne'
  rw [Int.units_ne_iff_eq_neg.1 hne'] at h3
  exact hr (sub_eq_iff_eq_add'.2 h3)

/-- The trivialisation over the domain of a chart. -/
def forward (b : T3) (p : Total) : T3 × CircleFlip :=
  (double p.point,
    CircleFlip.mk ((sheet b p.point : ℤ) • p.turn) (sheet b p.point))

/-- The inverse of the trivialisation. -/
def backward (b : T3) (r : T3 × CircleFlip) : Total :=
  Total.mk (branch b r.1 + shift r.2.sign) ((r.2.sign : ℤ) • r.2.turn)

theorem contMDiffOn_forward (b : T3) :
    ContMDiffOn totalModel ((𝓡 3).prod groupModel) ∞ (forward b)
      {p | double p.point ∈ (extChartAt (𝓡 3) b).source} := by
  intro p hp
  have hev : ∀ᶠ r : Total in 𝓝 p, forward b r = (double r.point,
      CircleFlip.mk ((sheet b p.point : ℤ) • r.turn) (sheet b p.point)) := by
    filter_upwards [contMDiff_point.continuous.continuousAt.eventually
      (eventually_sheet_eq hp)] with r hr
    exact congrArg (fun e : ℤˣ => (double r.point, CircleFlip.mk ((e : ℤ) • r.turn) e)) hr
  refine (ContMDiffAt.congr_of_eventuallyEq ?_ hev).contMDiffWithinAt
  exact (contMDiff_double.comp contMDiff_point).contMDiffAt.prodMk
    (contMDiffWithinAt_mk (((contMDiff_zsmul_torus 1 _).comp contMDiff_totalTurn) p) _)

theorem contMDiffOn_backward (b : T3) :
    ContMDiffOn ((𝓡 3).prod groupModel) totalModel ∞ (backward b)
      ((extChartAt (𝓡 3) b).source ×ˢ univ) := by
  intro r hr
  have hev : ∀ᶠ s : T3 × CircleFlip in 𝓝 r, backward b s =
      Total.mk (branch b s.1 + shift r.2.sign) ((r.2.sign : ℤ) • s.2.turn) := by
    filter_upwards [continuousAt_snd.eventually (eventually_sign_eq r.2)] with s hs
    exact congrArg (fun e : ℤˣ => Total.mk (branch b s.1 + shift e) ((e : ℤ) • s.2.turn)) hs
  refine ContMDiffWithinAt.congr_of_eventuallyEq ?_ (nhdsWithin_le_nhds hev) hev.self_of_nhds
  exact ((contMDiff_add_torus 3).contMDiffAt.comp_contMDiffWithinAt r
    (((contMDiffOn_branch b r.1 hr.1).comp r contMDiffWithinAt_fst fun s hs => hs.1).prodMk
      contMDiffWithinAt_const)).prodMk
    (((contMDiff_zsmul_torus 1 _).comp (contMDiff_turn.comp contMDiff_snd)) r).contMDiffWithinAt

/-- The local trivialisation at a point of the torus. -/
def trivialization (b : T3) :
    Bundle.Trivialization CircleFlip (fun p : Total => double p.point) where
  toFun := forward b
  invFun := backward b
  source := {p | double p.point ∈ (extChartAt (𝓡 3) b).source}
  target := (extChartAt (𝓡 3) b).source ×ˢ univ
  map_source' p hp := ⟨hp, trivial⟩
  map_target' r hr := by
    show double (branch b r.1 + shift r.2.sign) ∈ (extChartAt (𝓡 3) b).source
    rw [double_add_shift, double_branch hr.1]
    exact hr.1
  left_inv' p hp := Total.ext (eq_branch_add_sheet hp).symm (sign_zsmul_zsmul _ _)
  right_inv' r hr := by
    have h1 : double (branch b r.1 + shift r.2.sign) = r.1 := by
      rw [double_add_shift, double_branch hr.1]
    have h2 : sheet b (branch b r.1 + shift r.2.sign) = r.2.sign := by
      rw [sheet_eq_iff (by rw [h1]; exact hr.1), h1]
    refine Prod.ext h1 (CircleFlip.ext ?_ h2)
    show (sheet b (branch b r.1 + shift r.2.sign) : ℤ) • (r.2.sign : ℤ) • r.2.turn = r.2.turn
    rw [h2, sign_zsmul_zsmul]
  open_source := (isOpen_extChartAt_source (I := 𝓡 3) b).preimage
    (contMDiff_double.continuous.comp contMDiff_point.continuous)
  open_target := (isOpen_extChartAt_source (I := 𝓡 3) b).prod isOpen_univ
  continuousOn_toFun := (contMDiffOn_forward b).continuousOn
  continuousOn_invFun := (contMDiffOn_backward b).continuousOn
  baseSet := (extChartAt (𝓡 3) b).source
  open_baseSet := isOpen_extChartAt_source b
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

theorem trivialization_act (b : T3) (p : Total) (hp : p ∈ (trivialization b).source)
    (g : CircleFlip) : (forward b (act g p)).2 = (forward b p).2 * g := by
  have h : sheet b (p.point + shift g.sign) = sheet b p.point * g.sign := sheet_add_shift _ hp
  refine CircleFlip.ext ?_ h
  show (sheet b (p.point + shift g.sign) : ℤ) • (g.sign : ℤ) • (p.turn + g.turn) =
    (sheet b p.point : ℤ) • p.turn + (sheet b p.point : ℤ) • g.turn
  rw [h, Units.val_mul, ← smul_smul, sign_zsmul_zsmul, smul_add]

/-- The bundle. -/
def bundle : PrincipalBundle.{0} CircleFlip T3 where
  E := Total
  proj p := double p.point
  proj_smul g p := double_add_shift p.point g.unop.sign
  exists_trivialization b := ⟨trivialization b, mem_extChartAt_source b, trivialization_act b⟩

instance : ChartedSpace (ModelProd R3 R1) bundle.E :=
  inferInstanceAs (ChartedSpace (ModelProd R3 R1) Total)

instance : IsManifold totalModel ∞ bundle.E := inferInstanceAs (IsManifold totalModel ∞ Total)

theorem isSmooth_bundle : bundle.IsSmooth (𝓡 3) groupModel totalModel where
  contMDiff_proj := contMDiff_double.comp contMDiff_point
  exists_trivialization b :=
    ⟨trivialization b, mem_extChartAt_source b, trivialization_act b, contMDiffOn_forward b,
      contMDiffOn_backward b⟩
  contMDiff_smul := contMDiff_act

/-! ### The connection -/

/-- The differential of the coordinate of the circle, with values in the Lie algebra. -/
def coverForm (p : bundle.E) :
    TangentSpace totalModel p →L[ℝ] GroupLieAlgebra groupModel CircleFlip :=
  ((ContinuousLinearMap.inl ℝ R1 E₀).comp (ContinuousLinearMap.snd ℝ R3 R1) :
    R3 × R1 →L[ℝ] R1 × E₀)

/-- The fibre coordinate of the tangent bundle of a flat torus is smooth. -/
theorem contMDiff_tangentBundle_torus_snd (d : ℕ) :
    ContMDiff (𝓡 d).tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
      (fun v : TangentBundle (𝓡 d) (FlatTorus d) => (v.2 : EuclideanSpace ℝ (Fin d))) := by
  intro p₀
  have h := ((Bundle.contMDiffAt_totalSpace (IB := 𝓡 d)
    (F := EuclideanSpace ℝ (Fin d)) (E := fun q : FlatTorus d => TangentSpace (𝓡 d) q)).1
    (contMDiffAt_id : ContMDiffAt (𝓡 d).tangent (𝓡 d).tangent ∞
      (id : TangentBundle (𝓡 d) (FlatTorus d) → _) p₀)).2
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt (EuclideanSpace ℝ (Fin d))
    (fun q : FlatTorus d => TangentSpace (𝓡 d) q) p₀.proj).open_source.mem_nhds
      (FiberBundle.mem_trivializationAt_proj_source)] with v hv
  have hb : v.proj ∈ (extChartAt (𝓡 d) p₀.proj).source := by
    have := (trivializationAt (EuclideanSpace ℝ (Fin d))
      (fun q : FlatTorus d => TangentSpace (𝓡 d) q) p₀.proj).mem_source.mp hv
    simpa using this
  have h' := FlatTorus.tangentCoordChange_eq_id (x := v.proj) (y := p₀.proj) (z := v.proj)
    (mem_extChartAt_source v.proj) hb
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) => L v.2)
    h').symm

theorem contMDiff_coverForm :
    ContMDiff totalModel.tangent 𝓘(ℝ, R1 × E₀) ∞
      (fun v : TangentBundle totalModel bundle.E => @id (R1 × E₀) (coverForm v.1 v.2)) := by
  have h := (contMDiff_tangentBundle_torus_snd 1).comp
    (contMDiff_totalTurn.contMDiff_tangentMap (m := ∞) (by simp))
  refine ((ContinuousLinearMap.inl ℝ R1 E₀).contDiff.contMDiff.comp h).congr fun v => ?_
  exact (congrArg (fun L : R3 × R1 →L[ℝ] R1 => (ContinuousLinearMap.inl ℝ R1 E₀) (L v.2))
    (hasMFDerivAt_totalTurn v.1).mfderiv).symm

theorem mdifferentiableAt_zsmul_add (n : ℤ) (c a : T1) :
    MDifferentiableAt (𝓡 1) (𝓡 1) (fun q : T1 => c + n • q) a :=
  ((contMDiff_add_torus 1).comp
    (contMDiff_const.prodMk (contMDiff_zsmul_torus 1 n))).mdifferentiable (by simp) _

theorem coverForm_equivariant (g : CircleFlip) (p : bundle.E) (v : TangentSpace totalModel p) :
    coverForm (op g • p) (mfderiv totalModel totalModel (fun q : bundle.E => op g • q) p v) =
      LieGroup.adjoint groupModel CircleFlip g⁻¹ (coverForm p v) := by
  have hop : MDifferentiableAt totalModel totalModel (fun q : bundle.E => op g • q) p :=
    (contMDiff_act.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) p
  have h1 := (hasMFDerivAt_totalTurn (op g • p)).comp p hop.hasMFDerivAt
  have h2 := (mdifferentiableAt_zsmul_add (g.sign : ℤ) ((g.sign : ℤ) • g.turn)
    (Total.turn p)).hasMFDerivAt.comp p (hasMFDerivAt_totalTurn p)
  have hev : (Total.turn ∘ fun q : bundle.E => op g • q) =
      ((fun a : T1 => (g.sign : ℤ) • g.turn + (g.sign : ℤ) • a) ∘ Total.turn) := funext fun q => by
    show (g.sign : ℤ) • (Total.turn q + g.turn) = _
    rw [smul_add, add_comm]
    rfl
  have h3 := congrArg (fun L : R3 × R1 →L[ℝ] R1 => L v) (h1.mfderiv.symm.trans
    (h2.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hev)).mfderiv)
  refine Eq.trans ?_ (adjoint_eq g⁻¹ (coverForm p v)).symm
  refine Prod.ext (h3.trans ?_) (Subsingleton.elim (α := E₀) _ _)
  show (mfderiv (𝓡 1) (𝓡 1) (fun a : T1 => (g.sign : ℤ) • g.turn + (g.sign : ℤ) • a)
    (Total.turn p) : R1 →L[ℝ] R1) (@id (R3 × R1) v).2 = _
  rw [mfderiv_zsmul_add]
  rfl

theorem coverForm_vertical (p : bundle.E) (ξ : lieAlgebra) :
    coverForm p (mfderiv groupModel totalModel (fun a : CircleFlip => op a • p) 1 ξ) = ξ := by
  have hmd : MDifferentiableAt groupModel totalModel (fun a : CircleFlip => op a • p) 1 :=
    (contMDiff_act.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) 1
  have h1 := (hasMFDerivAt_totalTurn (op (1 : CircleFlip) • p)).comp (1 : CircleFlip)
    hmd.hasMFDerivAt
  have h2 := (mdifferentiableAt_zsmul_add 1 (Total.turn p)
    (1 : CircleFlip).turn).hasMFDerivAt.comp (1 : CircleFlip) (hasMFDerivAt_turn 1)
  have hev : (Total.turn ∘ fun a : CircleFlip => op a • p) =ᶠ[𝓝 (1 : CircleFlip)]
      ((fun a : T1 => Total.turn p + (1 : ℤ) • a) ∘ CircleFlip.turn) := by
    filter_upwards [eventually_sign_eq (1 : CircleFlip)] with a ha
    show (a.sign : ℤ) • (Total.turn p + a.turn) = Total.turn p + (1 : ℤ) • a.turn
    rw [ha, sign_one, Units.val_one, one_smul, one_smul]
  have h3 := congrArg (fun L : R1 × E₀ →L[ℝ] R1 => L (@id (R1 × E₀) ξ))
    (h1.mfderiv.symm.trans (h2.congr_of_eventuallyEq hev).mfderiv)
  refine Prod.ext (h3.trans ?_) (Subsingleton.elim (α := E₀) _ _)
  show (mfderiv (𝓡 1) (𝓡 1) (fun a : T1 => Total.turn p + (1 : ℤ) • a)
    (1 : CircleFlip).turn : R1 →L[ℝ] R1) (@id (R1 × E₀) ξ).1 = _
  rw [mfderiv_zsmul_add]
  simp
  rfl

theorem extChartAt_total_symm (p : Total) (y : R3 × R1) :
    (extChartAt totalModel p).symm y =
      Total.mk (FlatTorus.proj y.1) (FlatTorus.proj y.2) := by
  show (extChartAt ((𝓡 3).prod (𝓡 1)) (p : T3 × T1)).symm y = _
  refine (congrArg (fun e : PartialEquiv (T3 × T1) (R3 × R1) => e.symm y)
    (extChartAt_prod (I := 𝓡 3) (I' := 𝓡 1) (p : T3 × T1))).trans ?_
  exact Prod.ext (FlatTorus.extChartAt_symm_apply _ _) (FlatTorus.extChartAt_symm_apply _ _)

theorem formInChart_coverForm (p : bundle.E) (y : R3 × R1) :
    LieGroup.formInChart groupModel totalModel coverForm p y =
      ContinuousAlternatingMap.ofSubsingleton ℝ (R3 × R1) (R1 × E₀) (0 : Fin 1)
        ((ContinuousLinearMap.inl ℝ R1 E₀).comp (ContinuousLinearMap.snd ℝ R3 R1)) := by
  have hd : HasMFDerivAt 𝓘(ℝ, R3 × R1) totalModel
      (fun z : R3 × R1 => (Total.mk (FlatTorus.proj z.1) (FlatTorus.proj z.2) : bundle.E)) y
      (ContinuousLinearMap.id ℝ (R3 × R1)) := by
    have h1 : ∀ {d : ℕ} (z : EuclideanSpace ℝ (Fin d)),
        HasMFDerivAt (𝓡 d) (𝓡 d) (FlatTorus.proj (d := d)) z
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := fun z =>
      ((FlatTorus.contMDiff_proj 1 z).mdifferentiableAt one_ne_zero).hasMFDerivAt.congr_mfderiv
        (FlatTorus.mfderiv_proj z)
    have h2 := (h1 y.1).comp y (ContinuousLinearMap.fst ℝ R3 R1).hasFDerivAt.hasMFDerivAt
    have h3 := (h1 y.2).comp y (ContinuousLinearMap.snd ℝ R3 R1).hasFDerivAt.hasMFDerivAt
    exact (h2.prodMk h3).congr_mfderiv (ContinuousLinearMap.ext fun _ => rfl)
  have he : ((extChartAt totalModel p).symm : R3 × R1 → bundle.E) =
      fun z => Total.mk (FlatTorus.proj z.1) (FlatTorus.proj z.2) :=
    funext (extChartAt_total_symm p)
  have hr : range totalModel = (univ : Set (R3 × R1)) :=
    ModelWithCorners.Boundaryless.range_eq_univ
  show ContinuousAlternatingMap.ofSubsingleton ℝ (R3 × R1) (R1 × E₀) (0 : Fin 1)
    (((ContinuousLinearMap.inl ℝ R1 E₀).comp (ContinuousLinearMap.snd ℝ R3 R1)).comp
      (mfderivWithin 𝓘(ℝ, R3 × R1) totalModel (extChartAt totalModel p).symm (range totalModel) y :
        R3 × R1 →L[ℝ] R3 × R1)) = _
  rw [hr, mfderivWithin_univ, he]
  exact congrArg (fun L : R3 × R1 →L[ℝ] R3 × R1 =>
    ContinuousAlternatingMap.ofSubsingleton ℝ (R3 × R1) (R1 × E₀) (0 : Fin 1)
      (((ContinuousLinearMap.inl ℝ R1 E₀).comp (ContinuousLinearMap.snd ℝ R3 R1)).comp L))
    hd.mfderiv

theorem coverForm_mem_flatConnections :
    coverForm ∈ bundle.flatConnections groupModel totalModel isSmooth_bundle := by
  refine ⟨⟨contMDiff_coverForm, coverForm_equivariant, coverForm_vertical⟩, fun p v w => ?_⟩
  set C : (R3 × R1) [⋀^Fin 1]→L[ℝ] (R1 × E₀) := .ofSubsingleton ℝ (R3 × R1) (R1 × E₀) 0
    ((ContinuousLinearMap.inl ℝ R1 E₀).comp (ContinuousLinearMap.snd ℝ R3 R1))
  have hC : LieGroup.formInChart groupModel totalModel coverForm p = fun _ => C :=
    funext (formInChart_coverForm p)
  have h0 : ∀ u : Fin 2 → R3 × R1, extDerivWithin (fun _ : R3 × R1 => C) (range totalModel)
      (extChartAt totalModel p p) u = 0 := fun u => by
    simp [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  unfold LieGroup.curvatureForm
  rw [lie_eq_zero, add_zero, hC]
  exact h0 _

/-- The connection. -/
def connection : bundle.flatConnections groupModel totalModel isSmooth_bundle :=
  ⟨coverForm, coverForm_mem_flatConnections⟩

end Gauge.HalfTwistTorus

end
