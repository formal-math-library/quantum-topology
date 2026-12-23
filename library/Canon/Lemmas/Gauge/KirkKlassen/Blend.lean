/-
Smooth families of `SU(2)` frames on a knot exterior, blended over a frame cover.
-/
import Canon.Lemmas.Gauge.Holonomy.Section
import Canon.Lemmas.Gauge.KirkKlassen.FrameCover
import Canon.Lemmas.Gauge.TorusSU2
import Canon.Lemmas.Skein.TwoCores.Generic

/-!
# Blended frames

Let `C` be a frame cover of a tube `T`, `c` finitely many classes of loops of the exterior, among
them the loops of `C`, and `x = (a, b, X)` a parameter: two angles in turns and one matrix for
each class.  The vector of the set `i` at `y` is the blend
`∑ j, weight j y • Q(i, j, y) h(j, y) v j`, with `Q(i, j, y)` the matrix of `x` at the loop of `i`
and `j`, `h(j, y) = diag (e^{-2πi(au + bv)}, e^{2πi(au + bv)})` at the lifts `(u, v)` of an inner
set and `1` on an outer one.  It is smooth in all variables.  If `x` holds the values of a
representation `σ` which sends the meridian and the reversed parallel to the angles `a` and `b`,
the frames of these vectors change by `σ` of the loops, and for `v j = (1, 0)` on the inner sets
they are `h(i, y)` where the outer weights vanish.

## Main definitions and results

* `Gauge.torusAngle`: the diagonal element of `SU(2)` of an angle in turns.
* `Gauge.FrameCover.blendVector`, `Gauge.FrameCover.blendFrame`: the vectors and their frames.
* `Gauge.FrameCover.blendFrame_mul`, `Gauge.FrameCover.blendFrame_eq_angleFrame`: the two
  properties above.
* `Gauge.FrameCover.exists_coversLoops`: finitely many classes suffice.
* `Gauge.FrameCover.exists_forall_blendVector_ne_zero`: some vectors give frames at a parameter,
  and `Gauge.FrameCover.isOpen_setOf_forall_blendVector_ne_zero`: so also near it.
-/

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator
open Set Filter FundamentalGroup

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

namespace Gauge

noncomputable section

universe u

/-- The element `diag (e^{2πit}, e^{-2πit})` of `SU(2)`. -/
def torusAngle (t : ℝ) : specialUnitaryGroup (Fin 2) ℂ :=
  torusSU2 (Circle.exp (2 * Real.pi * t))

theorem torusAngle_add (s t : ℝ) : torusAngle (s + t) = torusAngle s * torusAngle t := by
  rw [torusAngle, mul_add, Circle.exp_add, map_mul]
  rfl

theorem torusAngle_intCast_mul (k : ℤ) (t : ℝ) : torusAngle (k * t) = torusAngle t ^ k := by
  rw [torusAngle, show 2 * Real.pi * (k * t) = (k : ℝ) * (2 * Real.pi * t) by ring,
    ← zsmul_eq_mul, torusAngle, ← map_zpow]
  exact congrArg torusSU2 (map_zsmul Circle.expHom k (2 * Real.pi * t))

theorem coe_torusAngle (t : ℝ) : (torusAngle t : Matrix (Fin 2) (Fin 2) ℂ) =
    Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * t),
      Complex.exp (-(2 * Real.pi * Complex.I * t))] := by
  rw [torusAngle, coe_torusSU2_exp]
  congr 1
  funext i
  fin_cases i <;> simp <;> ring_nf

theorem contDiff_coe_torusAngle :
    ContDiff ℝ ∞ fun t => (torusAngle t : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * t) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have h2 : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * t)) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).neg.cexp
  have hd : ContDiff ℝ ∞ fun t : ℝ => ![Complex.exp (2 * Real.pi * Complex.I * t),
      Complex.exp (-(2 * Real.pi * Complex.I * t))] :=
    contDiff_pi.2 (Fin.forall_fin_two.2 ⟨h1, h2⟩)
  simp only [coe_torusAngle]
  exact (LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Fin 2) ℝ ℂ)).contDiff.comp hd

/-- The frame of the first basis vector is `1`. -/
theorem unitFrame_single_zero : unitFrame ![(1 : ℂ), 0] = 1 := by
  refine Subtype.ext ?_
  rw [coe_unitFrame fun h => one_ne_zero (congrFun h 0)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [columnNormSq, columnMatrix]

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {K : Knot.Link (𝓡 3) Y 1}

/-- The points outside the tube of radius `1 / 2`. -/
def outerRegion (T : Knot.Tube K) : Set Y :=
  {y | ∀ s w, T 0 (s, w) = y → 1 / 2 ≤ ‖w‖}

omit [T2Space Y] in
theorem isClosed_outerRegion [IsManifold (𝓡 3) ∞ Y] (T : Knot.Tube K) :
    IsClosed (outerRegion T) := by
  have h : outerRegion T = (T 0 '' (univ ×ˢ Metric.ball (0 : ℂ) (1 / 2)))ᶜ := by
    ext y
    refine ⟨?_, fun h s w he => not_lt.1 fun hw =>
      h ⟨(s, w), ⟨trivial, mem_ball_zero_iff.2 hw⟩, he⟩⟩
    rintro h ⟨⟨s, w⟩, ⟨-, hw⟩, he⟩
    exact not_lt.2 (h s w he) (mem_ball_zero_iff.1 hw)
  rw [h]
  exact (T.isOpenMap 0 _ (isOpen_univ.prod Metric.isOpen_ball)).isClosed_compl

/-- The parameters: two angles in turns and one matrix for each of `N` classes of loops. -/
abbrev FrameParam (N : ℕ) : Type := ℝ × ℝ × (Fin N → Matrix (Fin 2) (Fin 2) ℂ)

variable {T : Knot.Tube K} {x₀ : T.exterior} {N : ℕ}

/-- The parameter `x` holds the values of `σ` on the classes `c`, and the angles of `σ` on the
meridian and on the reversed parallel. -/
structure IsParamOf (h0 : torusPoint T (0, 0) = x₀) (c : Fin N → FundamentalGroup T.exterior x₀)
    (σ : FundamentalGroup T.exterior x₀ →* specialUnitaryGroup (Fin 2) ℂ) (x : FrameParam N) :
    Prop where
  /-- The matrices are the values of the representation. -/
  value : ∀ k, x.2.2 k = σ (c k)
  /-- The angle of the meridian. -/
  meridian : σ (fromPath (Path.Homotopic.Quotient.mk (gridLoop (continuous_torusPoint T)
    (torusPoint_add_one_left T) (torusPoint_add_one_right T) h0 1 0))) = torusAngle x.1
  /-- The angle of the reversed parallel. -/
  parallel : σ (fromPath (Path.Homotopic.Quotient.mk (gridLoop (continuous_torusPoint T)
    (torusPoint_add_one_left T) (torusPoint_add_one_right T) h0 0 1))) = torusAngle x.2.1

open Classical in
/-- The matrix of a parameter at a class; `1` at a class that is not among the chosen ones. -/
def loopValue (c : Fin N → FundamentalGroup T.exterior x₀) (g : FundamentalGroup T.exterior x₀)
    (x : FrameParam N) : Matrix (Fin 2) (Fin 2) ℂ :=
  if h : ∃ k, c k = g then x.2.2 h.choose else 1

omit [T2Space Y] in
theorem loopValue_eq {h0 : torusPoint T (0, 0) = x₀}
    {c : Fin N → FundamentalGroup T.exterior x₀}
    {σ : FundamentalGroup T.exterior x₀ →* specialUnitaryGroup (Fin 2) ℂ} {x : FrameParam N}
    (hx : IsParamOf h0 c σ x) {g : FundamentalGroup T.exterior x₀} (hg : g ∈ range c) :
    loopValue c g x = (σ g : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : ∃ k, c k = g := hg
  rw [loopValue, dif_pos h, hx.value, h.choose_spec]

omit [T2Space Y] in
theorem contDiff_loopValue (c : Fin N → FundamentalGroup T.exterior x₀)
    (g : FundamentalGroup T.exterior x₀) : ContDiff ℝ ∞ fun x => loopValue c g x := by
  unfold loopValue
  split_ifs with h
  · exact (contDiff_apply ℝ (Matrix (Fin 2) (Fin 2) ℂ) h.choose).comp
      (contDiff_snd.comp contDiff_snd)
  · exact contDiff_const

namespace FrameCover

variable (C : FrameCover T x₀)

/-- The classes `c` contain the loops of any two sets at the points of both supports. -/
def CoversLoops (c : Fin N → FundamentalGroup T.exterior x₀) : Prop :=
  ∀ i j (y : K.complement), (y : Y) ∈ tsupport (C.weight i) → (y : Y) ∈ tsupport (C.weight j) →
    C.loop i j y ∈ range c

/-- Finitely many classes cover the loops. -/
theorem exists_coversLoops [CompactSpace Y] :
    ∃ (N : ℕ) (c : Fin N → FundamentalGroup T.exterior x₀), C.CoversLoops c := by
  classical
  have h : ∀ i j : Fin C.size, ∃ S : Finset (FundamentalGroup T.exterior x₀), ∀ y : K.complement,
      (y : Y) ∈ tsupport (C.weight i) → (y : Y) ∈ tsupport (C.weight j) → C.loop i j y ∈ S := by
    intro i j
    have hcpt : IsCompact ((Subtype.val : K.complement → Y) ⁻¹'
        (tsupport (C.weight i) ∩ tsupport (C.weight j))) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' ((isClosed_tsupport _).inter
        (isClosed_tsupport _)).isCompact fun y hy =>
          ⟨⟨y, C.subset_complement i (C.tsupport_subset i hy.1)⟩, rfl⟩
    obtain ⟨t, -, ht⟩ := hcpt.elim_nhds_subcover (fun y => {z | C.loop i j z = C.loop i j y})
      fun y hy => C.eventually_loop_eq i j (C.tsupport_subset i hy.1) (C.tsupport_subset j hy.2)
    refine ⟨t.image fun y => C.loop i j y, fun y hi hj => ?_⟩
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht (show y ∈ _ from ⟨hi, hj⟩))
    exact Finset.mem_image.2 ⟨z, hz, hyz.symm⟩
  choose S hS using h
  let all := Finset.univ.biUnion fun p : Fin C.size × Fin C.size => S p.1 p.2
  refine ⟨all.card, fun k => all.equivFin.symm k, fun i j y hi hj => ?_⟩
  have hmem : C.loop i j y ∈ all := Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _, hS i j y hi hj⟩
  exact ⟨all.equivFin ⟨_, hmem⟩, by simp⟩

open Classical in
/-- The matrix of the parameter at the loop of two sets. -/
def transition (c : Fin N → FundamentalGroup T.exterior x₀) (i j : Fin C.size)
    (x : FrameParam N) (y : Y) : Matrix (Fin 2) (Fin 2) ℂ :=
  if hy : y ∈ K.complement then loopValue c (C.loop i j ⟨y, hy⟩) x else 1

/-- The diagonal frame of an inner set at its lifts; `1` for an outer set. -/
def angleFrame (j : Fin C.size) (x : FrameParam N) (y : Y) : specialUnitaryGroup (Fin 2) ℂ :=
  if C.inner j then torusAngle (-(x.1 * (C.lift j y).1 + x.2.1 * (C.lift j y).2)) else 1

/-- The blend of the vectors `v j`, seen from the set `i`. -/
def blendVector (c : Fin N → FundamentalGroup T.exterior x₀) (v : Fin C.size → Fin 2 → ℂ)
    (i : Fin C.size) (x : FrameParam N) (y : Y) : Fin 2 → ℂ :=
  ∑ j, C.weight j y • (C.transition c i j x y *ᵥ
    ((C.angleFrame j x y : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v j))

/-- The frame of the blend. -/
def blendFrame (c : Fin N → FundamentalGroup T.exterior x₀) (v : Fin C.size → Fin 2 → ℂ)
    (i : Fin C.size) (x : FrameParam N) (y : Y) : specialUnitaryGroup (Fin 2) ℂ :=
  unitFrame (C.blendVector c v i x y)

section Smooth

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P]
  [ChartedSpace H' P]

/-- The blend is smooth in the parameter, the vectors and the point together. -/
theorem contMDiffAt_blendVector (c : Fin N → FundamentalGroup T.exterior x₀) (i : Fin C.size)
    {v : P → Fin C.size → Fin 2 → ℂ} {x : P → FrameParam N} {η : P → Y} {p : P}
    (hv : ContMDiffAt J 𝓘(ℝ, Fin C.size → Fin 2 → ℂ) ∞ v p)
    (hx : ContMDiffAt J 𝓘(ℝ, FrameParam N) ∞ x p) (hη : ContMDiffAt J (𝓡 3) ∞ η p)
    (hi : η p ∈ C.set i) :
    ContMDiffAt J 𝓘(ℝ, Fin 2 → ℂ) ∞ (fun q => C.blendVector c (v q) i (x q) (η q)) p := by
  refine ContMDiffAt.sum fun j _ => ?_
  have hw : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (fun q => C.weight j (η q)) p :=
    (C.contMDiff_weight j).contMDiffAt.comp p hη
  by_cases hj : η p ∈ tsupport (C.weight j)
  swap
  · refine (contMDiffAt_const (c := (0 : Fin 2 → ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hη.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.1 hj)] with q hq
    simp [hq]
  have hyj := C.tsupport_subset j hj
  let y : K.complement := ⟨η p, C.subset_complement i hi⟩
  -- the loop is constant near the point
  have hloop : ∀ᶠ z in 𝓝 (η p), ∀ hz : z ∈ K.complement,
      C.loop i j ⟨z, hz⟩ = C.loop i j y := by
    have h := C.eventually_loop_eq i j (y := y) hi hyj
    rw [nhds_subtype_eq_comap, eventually_comap] at h
    filter_upwards [h] with z hz hzK using hz ⟨z, hzK⟩ rfl
  have hQ : (fun q => C.transition c i j (x q) (η q)) =ᶠ[𝓝 p]
      fun q => loopValue c (C.loop i j y) (x q) := by
    filter_upwards [hη.continuousAt.eventually (hloop.and
      (K.complement.isOpen.mem_nhds y.2))] with q hq
    rw [transition, dif_pos (show η q ∈ K.complement from hq.2), hq.1]
  have hQs : ContMDiffAt J 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      (fun q => C.transition c i j (x q) (η q)) p :=
    ((contDiff_loopValue c _).comp_contMDiff contMDiff_id |>.contMDiffAt.comp p hx)
      |>.congr_of_eventuallyEq hQ
  have hh : ContMDiffAt J 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      (fun q => (C.angleFrame j (x q) (η q) : Matrix (Fin 2) (Fin 2) ℂ)) p := by
    cases hin : C.inner j
    · simp only [angleFrame, hin, Bool.false_eq_true, if_false]
      exact contMDiffAt_const
    · simp only [angleFrame, hin, if_true]
      have hl : ContMDiffAt J 𝓘(ℝ, ℝ × ℝ) ∞ (fun q => C.lift j (η q)) p :=
        (C.contMDiffAt_lift j hin _ hyj).comp p hη
      have hr : ContMDiffAt J 𝓘(ℝ, FrameParam N × (ℝ × ℝ)) ∞
          (fun q => (x q, C.lift j (η q))) p := hx.prodMk_space hl
      have hf : ContDiff ℝ ∞ fun r : FrameParam N × (ℝ × ℝ) =>
          (torusAngle (-(r.1.1 * r.2.1 + r.1.2.1 * r.2.2)) : Matrix (Fin 2) (Fin 2) ℂ) :=
        contDiff_coe_torusAngle.comp (by fun_prop)
      exact ContDiffAt.comp_contMDiffAt (f := fun q => (x q, C.lift j (η q))) hf.contDiffAt hr
  have hvj : ContMDiffAt J 𝓘(ℝ, Fin 2 → ℂ) ∞ (fun q => v q j) p :=
    (contDiff_apply ℝ (Fin 2 → ℂ) j).contDiffAt.comp_contMDiffAt hv
  let mv : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] (Fin 2 → ℂ) →L[ℝ] Fin 2 → ℂ :=
    LinearMap.toContinuousBilinearMap (Matrix.mulVecBilin ℝ ℝ)
  have hmv : ContDiff ℝ ∞ fun r : Matrix (Fin 2) (Fin 2) ℂ × (Fin 2 → ℂ) => r.1 *ᵥ r.2 :=
    mv.isBoundedBilinearMap.contDiff
  exact hw.smul (hmv.contDiffAt.comp_contMDiffAt
    (hQs.prodMk_space (hmv.contDiffAt.comp_contMDiffAt (hh.prodMk_space hvj))))

/-- The frame is smooth where the blend does not vanish. -/
theorem contMDiffAt_blendFrame (c : Fin N → FundamentalGroup T.exterior x₀)
    (v : Fin C.size → Fin 2 → ℂ) (i : Fin C.size) {x : P → FrameParam N} {η : P → Y} {p : P}
    (hx : ContMDiffAt J 𝓘(ℝ, FrameParam N) ∞ x p) (hη : ContMDiffAt J (𝓡 3) ∞ η p)
    (hi : η p ∈ C.set i) (hne : C.blendVector c v i (x p) (η p) ≠ 0) :
    ContMDiffAt J 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      (fun q => (C.blendFrame c v i (x q) (η q) : Matrix (Fin 2) (Fin 2) ℂ)) p :=
  (contDiffAt_unitFrame hne).comp_contMDiffAt (f := fun q => C.blendVector c v i (x q) (η q))
    (C.contMDiffAt_blendVector c i contMDiffAt_const hx hη hi)

end Smooth

variable {h0 : torusPoint T (0, 0) = x₀} {c : Fin N → FundamentalGroup T.exterior x₀}
  {σ : FundamentalGroup T.exterior x₀ →* specialUnitaryGroup (Fin 2) ℂ} {x : FrameParam N}
  {v : Fin C.size → Fin 2 → ℂ}

/-- At the values of a representation the blends change by the values at the loops. -/
theorem blendVector_eq_mulVec (hc : C.CoversLoops c) (hx : IsParamOf h0 c σ x)
    {i k : Fin C.size} (y : K.complement) (hi : (y : Y) ∈ tsupport (C.weight i))
    (hk : (y : Y) ∈ tsupport (C.weight k)) :
    C.blendVector c v k x y =
      (σ (C.loop k i y) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ C.blendVector c v i x y := by
  simp only [blendVector, Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : C.weight j y = 0
  · simp [hj]
  have hj' : (y : Y) ∈ tsupport (C.weight j) := subset_tsupport _ hj
  simp only [transition, dif_pos y.2, Subtype.coe_eta]
  rw [loopValue_eq hx (hc k j y hk hj'), loopValue_eq hx (hc i j y hi hj'), ← C.loop_mul i j k y,
    map_mul, Submonoid.coe_mul, Matrix.mul_assoc]

/-- The frames change by the values at the loops. -/
theorem blendFrame_mul (hc : C.CoversLoops c) (hx : IsParamOf h0 c σ x) {i k : Fin C.size}
    (y : K.complement) (hi : (y : Y) ∈ tsupport (C.weight i))
    (hk : (y : Y) ∈ tsupport (C.weight k)) (hne : C.blendVector c v i x y ≠ 0) :
    C.blendFrame c v k x y = σ (C.loop k i y) * C.blendFrame c v i x y := by
  rw [blendFrame, C.blendVector_eq_mulVec hc hx y hi hk, (unitFrame_mulVec _ hne).2]
  rfl

/-- Where only inner weights live, the blend of an inner set is diagonal. -/
theorem blendVector_eq_angleFrame (hc : C.CoversLoops c) (hx : IsParamOf h0 c σ x)
    (hv : ∀ j, C.inner j → v j = ![1, 0]) {i : Fin C.size} (hin : C.inner i) {y : Y}
    (hi : y ∈ tsupport (C.weight i)) (hout : ∀ j, C.inner j = false → C.weight j y = 0)
    (hy : y ∈ outerRegion T) :
    C.blendVector c v i x y = (C.angleFrame i x y : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0] := by
  have hyK : y ∈ K.complement := C.subset_complement i (C.tsupport_subset i hi)
  rw [blendVector, Finset.sum_congr rfl fun j _ => show _ = C.weight j y •
      ((C.angleFrame i x y : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0]) from ?_,
    ← Finset.sum_smul, C.sum_weight y hy, one_smul]
  by_cases hj : C.weight j y = 0
  · simp [hj]
  have hjin : C.inner j = true := by
    by_contra h
    exact hj (hout j (Bool.eq_false_iff.2 h))
  have hj' : y ∈ tsupport (C.weight j) := subset_tsupport _ hj
  obtain ⟨k, n, hu, hw, hloop⟩ := C.exists_loop_eq hin hjin (y := ⟨y, hyK⟩)
    (C.tsupport_subset i hi) (C.tsupport_subset j hj') h0
  rw [transition, dif_pos hyK, loopValue_eq hx (hc i j ⟨y, hyK⟩ hi hj'), hloop,
    gridLoop_eq_zpow_mul_zpow, map_mul, map_zpow, map_zpow, hx.meridian, hx.parallel,
    ← torusAngle_intCast_mul, ← torusAngle_intCast_mul, ← torusAngle_add, hv j hjin,
    Matrix.mulVec_mulVec, ← Submonoid.coe_mul]
  congr 3
  rw [angleFrame, angleFrame, if_pos hjin, if_pos hin, ← torusAngle_add]
  congr 1
  simp only at hu hw
  rw [hu, hw]
  ring

/-- There the frame is the diagonal one. -/
theorem blendFrame_eq_angleFrame (hc : C.CoversLoops c) (hx : IsParamOf h0 c σ x)
    (hv : ∀ j, C.inner j → v j = ![1, 0]) {i : Fin C.size} (hin : C.inner i) {y : Y}
    (hi : y ∈ tsupport (C.weight i)) (hout : ∀ j, C.inner j = false → C.weight j y = 0)
    (hy : y ∈ outerRegion T) : C.blendFrame c v i x y = C.angleFrame i x y := by
  rw [blendFrame, C.blendVector_eq_angleFrame hc hx hv hin hi hout hy,
    (unitFrame_mulVec _ fun h => one_ne_zero (congrFun h 0)).2, unitFrame_single_zero, mul_one]

/-- The vectors with `(1, 0)` at the inner sets. -/
def withInner (t : Fin C.size → Fin 2 → ℂ) (j : Fin C.size) : Fin 2 → ℂ :=
  if C.inner j then ![1, 0] else t j

theorem withInner_of_inner (t : Fin C.size → Fin 2 → ℂ) {j : Fin C.size} (hj : C.inner j) :
    C.withInner t j = ![1, 0] :=
  if_pos hj

/-- Where a blend vanishes some outer weight does not, and the blend of its set vanishes. -/
theorem exists_outer_of_blendVector_eq_zero (hc : C.CoversLoops c) (hx : IsParamOf h0 c σ x)
    (hv : ∀ j, C.inner j → v j = ![1, 0]) {i : Fin C.size} {y : Y}
    (hi : y ∈ tsupport (C.weight i)) (hy : y ∈ outerRegion T)
    (h : C.blendVector c v i x y = 0) :
    ∃ k, C.inner k = false ∧ C.weight k y ≠ 0 ∧ C.blendVector c v k x y = 0 := by
  have hyK : y ∈ K.complement := C.subset_complement i (C.tsupport_subset i hi)
  have hzero : ∀ k, y ∈ tsupport (C.weight k) → C.blendVector c v k x y = 0 := fun k hk => by
    rw [C.blendVector_eq_mulVec hc hx ⟨y, hyK⟩ hi hk, h, Matrix.mulVec_zero]
  by_contra hne
  push Not at hne
  have hout : ∀ j, C.inner j = false → C.weight j y = 0 := fun j hj =>
    by_contra fun hw => hne j hj hw (hzero j (subset_tsupport _ hw))
  obtain ⟨k, hk⟩ : ∃ k, C.weight k y ≠ 0 := by
    by_contra hall
    push Not at hall
    have := C.sum_weight y hy
    simp [hall] at this
  have hkin : C.inner k = true := by
    by_contra hk'
    exact hk (hout k (Bool.eq_false_iff.2 hk'))
  have hk' : y ∈ tsupport (C.weight k) := subset_tsupport _ hk
  have h1 := (C.blendVector_eq_angleFrame hc hx hv hkin hk' hout hy).symm.trans (hzero k hk')
  exact (unitFrame_mulVec _ fun h => one_ne_zero (congrFun h 0)).1 h1

/-- **Generic vectors.**  At the values of a representation some vectors give blends which
vanish at no point of a support outside the tube of radius `1 / 2`. -/
theorem exists_forall_blendVector_ne_zero [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
    (hc : C.CoversLoops c) (hx : IsParamOf h0 c σ x) :
    ∃ t : Fin C.size → Fin 2 → ℂ, ∀ i, ∀ y ∈ tsupport (C.weight i) ∩ outerRegion T,
      C.blendVector c (C.withInner t) i x y ≠ 0 := by
  classical
  rcases Nat.eq_zero_or_pos C.size with hn | hn
  · exact ⟨0, fun i => absurd i.2 (by omega)⟩
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover
    (fun z : Y => (extChartAt (𝓡 3) z).source) (fun z => isOpen_extChartAt_source z)
    fun z _ => mem_iUnion.2 ⟨z, mem_extChartAt_source z⟩
  have hcard : ∀ k : Fin C.size, Fintype.card {l : Fin C.size // l ≠ k} = C.size - 1 := fun k => by
    simp [Fintype.card_subtype_compl]
  let e := fun k : Fin C.size => (Fintype.equivFinOfCardEq (hcard k)).symm
  let ext : ∀ k : Fin C.size, (Fin (C.size - 1) → Fin 2 → ℂ) →L[ℝ] Fin C.size → Fin 2 → ℂ :=
    fun k => ContinuousLinearMap.pi fun l =>
      if h : l = k then 0 else ContinuousLinearMap.proj ((e k).symm ⟨l, h⟩)
  let f : Fin C.size × J → EuclideanSpace ℝ (Fin 3) × (Fin (C.size - 1) → Fin 2 → ℂ) →
      Fin C.size → Fin 2 → ℂ := fun q p =>
    Function.update (ext q.1 p.2) q.1 (-(C.weight q.1 ((extChartAt (𝓡 3) (q.2 : Y)).symm p.1))⁻¹ •
      C.blendVector c (C.withInner (ext q.1 p.2)) q.1 x
        ((extChartAt (𝓡 3) (q.2 : Y)).symm p.1))
  let D : Fin C.size × J → Set (EuclideanSpace ℝ (Fin 3) × (Fin (C.size - 1) → Fin 2 → ℂ)) :=
    fun q => ((extChartAt (𝓡 3) (q.2 : Y)).target ∩
      (extChartAt (𝓡 3) (q.2 : Y)).symm ⁻¹' {y | C.weight q.1 y ≠ 0}) ×ˢ univ
  have hD : ∀ q, IsOpen (D q) := fun q =>
    ((continuousOn_extChartAt_symm (q.2 : Y)).isOpen_inter_preimage
      (isOpen_extChartAt_target _) (isOpen_ne_fun (C.contMDiff_weight q.1).continuous
        continuous_const)).prod isOpen_univ
  have hf : ∀ q, ContDiffOn ℝ 1 (f q) (D q) := by
    rintro ⟨k, z₀⟩ p ⟨⟨hp, hw⟩, -⟩
    refine (ContDiffAt.of_le ?_ (by norm_cast : (1 : ℕ∞ω) ≤ ∞)).contDiffWithinAt
    have hy : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × (Fin (C.size - 1) → Fin 2 → ℂ))
        (𝓡 3) ∞ (fun p => (extChartAt (𝓡 3) (z₀ : Y)).symm p.1) p :=
      ((contMDiffOn_extChartAt_symm (z₀ : Y)).contMDiffAt
        ((isOpen_extChartAt_target _).mem_nhds hp)).comp p contDiffAt_fst.contMDiffAt
    have hext : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) × (Fin (C.size - 1) → Fin 2 → ℂ) =>
        ext k p.2 := (ext k).contDiff.comp contDiff_snd
    have hwith : ContDiff ℝ ∞ fun t : Fin C.size → Fin 2 → ℂ => C.withInner t := by
      refine contDiff_pi.2 fun j => ?_
      unfold withInner
      split_ifs
      · exact contDiff_const
      · exact contDiff_apply ℝ (Fin 2 → ℂ) j
    have hb := contMDiffAt_iff_contDiffAt.1 (C.contMDiffAt_blendVector c k
      (hwith.comp hext).contDiffAt.contMDiffAt (contMDiffAt_const (c := x)) hy
      (C.tsupport_subset k (subset_tsupport _ hw)))
    have hw' := contMDiffAt_iff_contDiffAt.1 ((C.contMDiff_weight k).contMDiffAt.comp p hy)
    refine contDiffAt_pi.2 fun l => ?_
    by_cases hl : l = k
    · subst hl
      simp only [f, Function.update_self]
      exact (hw'.inv hw).neg.smul hb
    · simp only [f, Function.update_of_ne hl]
      exact ((contDiff_apply ℝ (Fin 2 → ℂ) l).comp hext).contDiffAt
  obtain ⟨t, ht⟩ := (Skein.dense_compl_iUnion_image_of_contDiffOn hD hf (by
    simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin,
      Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
    omega)).nonempty
  refine ⟨t, fun i y ⟨hi, hy⟩ h => ht ?_⟩
  obtain ⟨k, hk, hw, hk0⟩ := C.exists_outer_of_blendVector_eq_zero hc hx
    (fun j hj => C.withInner_of_inner t hj) hi hy h
  obtain ⟨z₀, hz₀, hyz⟩ := mem_iUnion₂.1 (hJ (mem_univ y))
  set φ := extChartAt (𝓡 3) z₀
  have hyK : y ∈ K.complement := C.subset_complement i (C.tsupport_subset i hi)
  refine mem_iUnion.2 ⟨(k, ⟨z₀, hz₀⟩), (φ y, fun q => t (e k q)), ⟨⟨φ.map_source hyz, ?_⟩,
    mem_univ _⟩, ?_⟩
  · show C.weight k (φ.symm (φ y)) ≠ 0
    rwa [φ.left_inv hyz]
  have hex : ext k (fun q => t (e k q)) = Function.update t k 0 := by
    funext l
    by_cases hl : l = k
    · subst hl
      simp [ext]
    · simp [ext, hl]
  show Function.update (ext k _) k (-(C.weight k (φ.symm (φ y)))⁻¹ •
    C.blendVector c (C.withInner (ext k _)) k x (φ.symm (φ y))) = t
  rw [φ.left_inv hyz, hex, Function.update_idem]
  -- the blend of `k` is affine in its own vector
  have hkk : C.transition c k k x y = 1 := by
    have hkt : y ∈ tsupport (C.weight k) := subset_tsupport _ hw
    rw [transition, dif_pos hyK, loopValue_eq hx (hc k k ⟨y, hyK⟩ hkt hkt),
      mul_eq_left.1 (C.loop_mul k k k ⟨y, hyK⟩), map_one, Submonoid.coe_one]
  have hsplit : C.blendVector c (C.withInner t) k x y =
      C.blendVector c (C.withInner (Function.update t k 0)) k x y + C.weight k y • t k := by
    simp only [blendVector]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase (s := Finset.univ) (f := fun j => C.weight j y •
        (C.transition c k j x y *ᵥ ((C.angleFrame j x y : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          C.withInner (Function.update t k 0) j))) (h := Finset.mem_univ k)]
    have hrest : ∀ j ∈ Finset.univ.erase k,
        C.withInner (Function.update t k 0) j = C.withInner t j := fun j hj => by
      simp [withInner, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [Finset.sum_congr rfl fun j hj => by rw [← hrest j hj]]
    simp [withInner, hk, hkk, angleFrame, add_comm]
  rw [hk0] at hsplit
  rw [eq_neg_of_add_eq_zero_left hsplit.symm, neg_smul_neg, smul_smul, inv_mul_cancel₀ hw,
    one_smul, Function.update_eq_self]

/-- The parameters at which no blend vanishes outside the tube of radius `1 / 2` form an open
set. -/
theorem isOpen_setOf_forall_blendVector_ne_zero [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
    (c : Fin N → FundamentalGroup T.exterior x₀) (v : Fin C.size → Fin 2 → ℂ) :
    IsOpen {x : FrameParam N | ∀ i, ∀ y ∈ tsupport (C.weight i) ∩ outerRegion T,
      C.blendVector c v i x y ≠ 0} := by
  refine isOpen_iff_eventually.2 fun x hx => eventually_all.2 fun i => ?_
  refine (((isClosed_tsupport _).inter (isClosed_outerRegion T)).isCompact
    ).eventually_forall_of_forall_eventually fun y hy => ?_
  have h := (C.contMDiffAt_blendVector c i (J := 𝓘(ℝ, FrameParam N).prod (𝓡 3))
    (v := fun _ => v) (x := Prod.fst) (η := Prod.snd) (p := (x, y)) contMDiffAt_const
    contMDiffAt_fst contMDiffAt_snd (C.tsupport_subset i hy.1)).continuousAt
  exact h.eventually_ne (hx i y hy)

end FrameCover

end

end Gauge
