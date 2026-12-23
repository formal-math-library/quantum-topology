/-
A vector field on four slabs of `ℝ³` with one source, one saddle and two sinks.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# A field on four slabs with two sinks

On the open set of the `x` of `ℝ³` with `|x₀ - 4 i| < 1` for some `i < 4`, the field is linear
about the centre of each slab: a source in the first, a saddle with one negative direction in
the second and sinks in the last two.

## Main definitions

* `HeegaardFloer.FourSlabs.slabs`, `HeegaardFloer.FourSlabs.field`: the space and the field.
* `HeegaardFloer.FourSlabs.height`: a function increasing along the field.
* `HeegaardFloer.FourSlabs.low`, `HeegaardFloer.FourSlabs.high`: two sets of points, with two
  common points on trajectories out of the saddle and into the third centre.
-/

open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace

noncomputable section

namespace HeegaardFloer

namespace FourSlabs

/-- The space `ℝ³`. -/
abbrev V : Type :=
  EuclideanSpace ℝ (Fin 3)

/-- The four slabs. -/
def slabs : Opens V :=
  ⟨{x | ∃ i : Fin 4, |x 0 - 4 * (i : ℝ)| < 1}, by
    simp only [ofPred_exists]
    exact isOpen_iUnion fun i => isOpen_lt (by fun_prop) continuous_const⟩

/-- The index of the slab of a point. -/
def slabIndex (x : V) : Fin 4 :=
  if x 0 < 2 then 0 else if x 0 < 6 then 1 else if x 0 < 10 then 2 else 3

/-- The centre of a slab. -/
def centre (i : Fin 4) : V :=
  EuclideanSpace.single 0 (4 * (i : ℝ))

/-- The number of negative directions at a centre. -/
def index (i : Fin 4) : ℕ :=
  ![0, 1, 3, 3] i

/-- The diagonal map with `k` negative entries, then positive ones. -/
def diag (k : ℕ) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun j : Fin 3 => (if (j : ℕ) < k then -1 else 1) * v j
      map_add' := fun v w => by ext j; simp [mul_add]
      map_smul' := fun r v => by ext j; simp [mul_left_comm] }

/-- A coordinate of the diagonal map. -/
theorem diag_apply (k : ℕ) (v : V) (j : Fin 3) :
    diag k v j = (if (j : ℕ) < k then -1 else 1) * v j :=
  rfl

/-- The field, on `ℝ³`. -/
def fieldFun (x : V) : V :=
  diag (index (slabIndex x)) (x - centre (slabIndex x))

/-- The field on the slabs. -/
def field (q : slabs) : TangentSpace (𝓡 3) q :=
  fieldFun q.1

/-- A function increasing along the field, with value zero at the two common points. -/
def height (q : slabs) : ℝ :=
  ![-1, -1, 1, 1] (slabIndex q.1) +
    inner ℝ (q.1 - centre (slabIndex q.1)) (fieldFun q.1)

/-- A point is in the slab of its index. -/
theorem abs_sub_lt (q : slabs) : |q.1 0 - 4 * (slabIndex q.1 : ℝ)| < 1 := by
  obtain ⟨i, hi⟩ := q.2
  have hi' := abs_lt.1 hi
  have e : slabIndex q.1 = i := by
    unfold slabIndex
    fin_cases i <;> norm_num at hi' <;> split_ifs <;> first | rfl | linarith [hi'.1, hi'.2]
  rwa [e]

/-- The index is the one of the slab. -/
theorem slabIndex_eq {x : V} {i : Fin 4} (h : |x 0 - 4 * (i : ℝ)| < 1) : slabIndex x = i := by
  have hi' := abs_lt.1 h
  unfold slabIndex
  fin_cases i <;> norm_num at hi' <;> split_ifs <;> first | rfl | linarith [hi'.1, hi'.2]

/-- The index is constant near a point of the slabs. -/
theorem eventually_slabIndex_eq (q : slabs) :
    ∀ᶠ x in 𝓝 q.1, slabIndex x = slabIndex q.1 :=
  Filter.mem_of_superset
    ((isOpen_lt (f := fun x : V => |x 0 - 4 * (slabIndex q.1 : ℝ)|) (by fun_prop)
      continuous_const).mem_nhds (abs_sub_lt q)) fun _ hx =>
      slabIndex_eq hx

/-- The index is locally constant on the slabs. -/
theorem isLocallyConstant_slabIndex : IsLocallyConstant fun q : slabs => slabIndex q.1 :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun q =>
    (continuous_subtype_val.tendsto q).eventually (eventually_slabIndex_eq q)

/-- A point of a slab, as a point of the space. -/
def point (i : Fin 4) (v : V) (hv : v 0 = 0) : slabs :=
  ⟨centre i + v, ⟨i, by simp [centre, hv]⟩⟩

/-- The index of a point given in a slab. -/
theorem slabIndex_point (i : Fin 4) (v : V) (hv : v 0 = 0) :
    slabIndex (point i v hv).1 = i :=
  slabIndex_eq (by simp [point, centre, hv])

/-- The centre, as a point of the space. -/
def centrePoint (i : Fin 4) : slabs :=
  point i 0 rfl

/-- The common point on the trajectory out of the saddle. -/
def outPoint : slabs :=
  point 1 (EuclideanSpace.single 1 1) (by simp)

/-- The common point on the trajectory into the third centre. -/
def inPoint : slabs :=
  point 2 (EuclideanSpace.single 1 1) (by simp)

/-- The lower set. -/
def low : Set slabs :=
  {centrePoint 0, centrePoint 1, outPoint, inPoint}

/-- The upper set. -/
def high : Set slabs :=
  {centrePoint 2, centrePoint 3, outPoint, inPoint}

/-- The constant lower circle. -/
def lowerCircle : Fin 1 → Circle → slabs :=
  fun _ _ => outPoint

/-- The constant upper circle. -/
def upperCircle : Fin 1 → Circle → slabs :=
  fun _ _ => inPoint

/-- The inclusion has derivative the identity. -/
theorem hasMFDerivAt_val (q : slabs) :
    HasMFDerivAt (𝓡 3) (𝓡 3) (Subtype.val : slabs → V) q
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, mfld_simps]
  refine ((hasFDerivAt_id _).congr_of_eventuallyEq ?_).hasFDerivWithinAt
  filter_upwards [(chartAt V q).open_target.mem_nhds (mem_chart_target V q)] with x hx
  have h : ((chartAt V q) ((chartAt V q).symm x) : V) = x := (chartAt V q).right_inv hx
  exact h

/-- The field is smooth. -/
theorem contMDiff_field :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, field q⟩ : TangentBundle (𝓡 3) slabs)) := by
  intro p
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  have hc : ContMDiffAt (𝓡 3) (𝓡 3) ∞
      (fun q : slabs => diag (index (slabIndex p.1)) (q.1 - centre (slabIndex p.1))) p :=
    (((diag _).contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.comp
      contMDiff_subtype_val) p
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_subtype_val.tendsto p).eventually (eventually_slabIndex_eq p),
    (chartAt V p).open_source.mem_nhds (mem_chart_source V p)] with q hq hqs
  have h1 := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 3) hqs
  have hb : q ∈ (trivializationAt V (TangentSpace (𝓡 3)) p).baseSet := hqs
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hb, h1]
  have hval : mfderiv (𝓡 3) (𝓡 3) (Subtype.val : slabs → V) q =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := (hasMFDerivAt_val q).mfderiv
  show (show V from mfderiv (𝓡 3) (𝓡 3) (Subtype.val : slabs → V) q (field q)) = _
  rw [hval]
  show fieldFun q.1 = _
  rw [fieldFun, hq]

/-- The field vanishes exactly at the four centres. -/
theorem field_eq_zero_iff (q : slabs) : field q = 0 ↔ q = centrePoint (slabIndex q.1) := by
  show diag _ (q.1 - centre _) = 0 ↔ _
  constructor
  · intro h
    refine Subtype.ext ?_
    show q.1 = centre _ + 0
    rw [add_zero, ← sub_eq_zero]
    ext j
    have hj := congrArg (fun v : V => v j) h
    simp only [diag_apply] at hj
    split_ifs at hj <;> simp at hj ⊢ <;> linarith
  · intro h
    generalize hi : slabIndex q.1 = i at h
    subst h
    simp [centrePoint, point]

/-- The height is smooth. -/
theorem contMDiff_height : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ height := by
  intro p
  have hc : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun q : slabs => ![-1, -1, 1, 1] (slabIndex p.1) +
      inner ℝ (q.1 - centre (slabIndex p.1))
        (diag (index (slabIndex p.1)) (q.1 - centre (slabIndex p.1)))) p :=
    ((contDiff_const.add (ContDiff.inner ℝ (contDiff_id.sub contDiff_const)
      ((diag _).contDiff.comp (contDiff_id.sub contDiff_const)))).contMDiff.comp
        contMDiff_subtype_val) p
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_subtype_val.tendsto p).eventually (eventually_slabIndex_eq p)]
    with q hq
  rw [height, fieldFun, hq]

/-- The height increases along the field away from its zeros. -/
theorem height_increases (q : slabs) (hq : field q ≠ 0) :
    0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) height q (field q)) := by
  set L := diag (index (slabIndex q.1)) with hL
  set c := centre (slabIndex q.1) with hc
  let G : V → ℝ := fun x => ![-1, -1, 1, 1] (slabIndex q.1) + inner ℝ (x - c) (L (x - c))
  have hG : HasFDerivAt G ((fderivInnerCLM ℝ (q.1 - c, L (q.1 - c))).comp
      ((ContinuousLinearMap.id ℝ V).prod L)) q.1 := by
    have h1 : HasFDerivAt (fun x : V => x - c) (ContinuousLinearMap.id ℝ V) q.1 :=
      (hasFDerivAt_id q.1).sub_const c
    exact ((h1.inner ℝ (L.hasFDerivAt.comp q.1 h1)).const_add _)
  have he : height =ᶠ[𝓝 q] G ∘ Subtype.val := by
    filter_upwards [(continuous_subtype_val.tendsto q).eventually (eventually_slabIndex_eq q)]
      with x hx
    simp only [height, fieldFun, hx, Function.comp_apply, G, hL, hc]
  rw [(((hG.hasMFDerivAt).comp q (hasMFDerivAt_val q)).congr_of_eventuallyEq he).mfderiv]
  show 0 < inner ℝ (q.1 - c) (L (fieldFun q.1)) + inner ℝ (fieldFun q.1) (L (q.1 - c))
  have hLL : L (fieldFun q.1) = q.1 - c := by
    show L (L (q.1 - c)) = q.1 - c
    ext j
    rw [hL, diag_apply, diag_apply]
    split_ifs <;> ring
  rw [hLL]
  have hn : fieldFun q.1 ≠ 0 := hq
  have hn' : q.1 - c ≠ 0 := fun h => hn (show L (q.1 - c) = 0 by rw [h, map_zero])
  have h1 : 0 < inner ℝ (q.1 - c) (q.1 - c) := real_inner_self_pos.2 hn'
  have h2 : 0 ≤ inner ℝ (fieldFun q.1) (fieldFun q.1) := real_inner_self_nonneg
  exact add_pos_of_pos_of_nonneg h1 h2

/-- The chart centred at a centre, on its slab. -/
theorem exists_chart (i : Fin 4) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ slabs, centrePoint i ∈ e.source ∧
      e (centrePoint i) = 0 ∧ ∀ q ∈ e.source,
        (show V from mfderiv (𝓡 3) (𝓡 3) e q (field q)) = diag (index i) (e q) := by
  have hne : Nonempty slabs := ⟨centrePoint i⟩
  set s : Set slabs := {q | slabIndex q.1 = i} with hs
  set e := ((slabs.openPartialHomeomorphSubtypeCoe hne).trans
    (Homeomorph.addRight (-centre i)).toOpenPartialHomeomorph).restr s with he
  have hso : IsOpen s := isLocallyConstant_slabIndex {i}
  have hsrc : e.source = s := by
    simp [he, hso.interior_eq]
  have hfun : ∀ q : slabs, e q = q.1 + -centre i := fun _ => rfl
  refine ⟨e, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, ?_, ?_, ?_⟩
  · exact ((contDiff_id.add contDiff_const).contMDiff.comp
      contMDiff_subtype_val).contMDiffOn.congr fun q _ => hfun q
  · intro x hx
    have hz : ∀ y ∈ e.target, ((e.symm y : slabs) : V) = y + centre i := fun y hy => by
      have h := e.right_inv hy
      rw [hfun] at h
      rw [← eq_sub_iff_add_eq] at h
      rw [h, sub_neg_eq_add]
    rw [contMDiffWithinAt_iff_target]
    refine ⟨e.continuousAt_symm hx |>.continuousWithinAt, ?_⟩
    exact (((contDiff_id.add contDiff_const).contMDiff (x := x)).contMDiffWithinAt).congr hz
      (hz x hx)
  · rw [hsrc]
    exact slabIndex_point i 0 rfl
  · rw [hfun]
    simp [centrePoint, point]
  · intro q hq
    rw [hsrc] at hq
    have h1 : HasMFDerivAt (𝓡 3) (𝓡 3) (fun q : slabs => q.1 + -centre i) q
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) := by
      have h2 : HasMFDerivAt (𝓡 3) (𝓡 3) (fun x : V => x + -centre i) q.1
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) :=
        ((hasFDerivAt_id q.1).add_const (-centre i)).hasMFDerivAt
      exact h2.comp q (hasMFDerivAt_val q)
    rw [show (e : slabs → V) = fun q => q.1 + -centre i from funext hfun, h1.mfderiv]
    show fieldFun q.1 = _
    rw [fieldFun, show slabIndex q.1 = i from hq]
    show _ = diag (index i) (q.1 + -centre i)
    rw [← sub_eq_add_neg]

/-- A multiple of the second basis vector is horizontal. -/
theorem smul_axis_zero (r : ℝ) : (r • (EuclideanSpace.single 1 1 : V)) 0 = 0 := by simp

/-- A path on the axis through a centre is a trajectory where the field scales it. -/
theorem isMIntegralCurve_point (i : Fin 4) (ρ : ℝ)
    (hρ : (if (1 : ℕ) < index i then (-1 : ℝ) else 1) = ρ) :
    IsMIntegralCurve (fun t => point i (Real.exp (ρ * t) • EuclideanSpace.single 1 1)
      (smul_axis_zero _)) field := by
  intro t
  set γ := fun t => point i (Real.exp (ρ * t) • EuclideanSpace.single 1 1) (smul_axis_zero _)
    with hγ
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ := by
    intro s
    rw [contMDiffAt_iff_target]
    refine ⟨(Continuous.subtype_mk (by fun_prop) _).continuousAt, ?_⟩
    exact (ContDiff.contMDiff (𝕜 := ℝ) (f := fun t : ℝ =>
      centre i + Real.exp (ρ * t) • (EuclideanSpace.single 1 1 : V))
      (contDiff_const.add (((contDiff_const.mul contDiff_id).exp).smul contDiff_const))) s
  have hd := ((hc t).mdifferentiableAt (by simp)).hasMFDerivAt
  have hcomp := (hasMFDerivAt_val (γ t)).comp t hd
  have hs : HasDerivAt (fun t : ℝ => centre i + Real.exp (ρ * t) • EuclideanSpace.single 1 1)
      ((ρ * Real.exp (ρ * t)) • EuclideanSpace.single 1 (1 : ℝ)) t := by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (ρ * t)) (ρ * Real.exp (ρ * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul ρ).exp
    exact (h1.smul_const (EuclideanSpace.single 1 (1 : ℝ) : V)).const_add (centre i)
  have heq := hcomp.mfderiv.symm.trans hs.hasFDerivAt.hasMFDerivAt.mfderiv
  refine hd.congr_mfderiv ?_
  refine (ContinuousLinearMap.id_comp _).symm.trans (heq.trans ?_)
  have hv : field (γ t) = (ρ * Real.exp (ρ * t)) • (EuclideanSpace.single 1 (1 : ℝ) : V) := by
    show fieldFun (γ t).1 = _
    rw [fieldFun, hγ, slabIndex_point]
    show diag _ (centre i + Real.exp (ρ * t) • EuclideanSpace.single 1 1 - centre i) = _
    rw [add_sub_cancel_left]
    ext j
    rw [diag_apply, ← hρ]
    fin_cases j <;> split_ifs <;> simp
  exact congrArg (fun v : V => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v) hv.symm

/-- A path on the axis tends to the centre where its coordinate tends to zero. -/
theorem tendsto_point (i : Fin 4) {l : Filter ℝ} {r : ℝ → ℝ} (hr : Tendsto r l (𝓝 0)) :
    Tendsto (fun t => point i (r t • EuclideanSpace.single 1 1) (smul_axis_zero _)) l
      (𝓝 (centrePoint i)) := by
  rw [tendsto_subtype_rng]
  simpa [centrePoint, point] using
    (hr.smul_const (EuclideanSpace.single 1 (1 : ℝ) : V)).const_add (centre i)

/-- The trajectory from the saddle through the first common point. -/
theorem exists_curve_out : ∃ γ : ℝ → slabs, IsMIntegralCurve γ field ∧ γ 0 = outPoint ∧
    Tendsto γ atBot (𝓝 (centrePoint 1)) :=
  ⟨_, isMIntegralCurve_point 1 1 (by simp [index]),
    Subtype.ext (by simp [outPoint, point]),
    tendsto_point 1 (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot one_pos))⟩

/-- The trajectory into the third centre through the second common point. -/
theorem exists_curve_in : ∃ γ : ℝ → slabs, IsMIntegralCurve γ field ∧ γ 0 = inPoint ∧
    Tendsto γ atTop (𝓝 (centrePoint 2)) :=
  ⟨_, isMIntegralCurve_point 2 (-1) (by simp [index]),
    Subtype.ext (by simp [inPoint, point]),
    tendsto_point 2 (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0)))⟩

end FourSlabs

end HeegaardFloer
