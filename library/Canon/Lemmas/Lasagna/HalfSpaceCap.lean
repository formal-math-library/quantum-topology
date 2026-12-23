/-
A paraboloid in the half-space, bounded by the unit circle of the boundary plane.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Lasagna.FlatDisc
import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# A cap in the half-space

The paraboloid `x ↦ (1 - ‖x‖², x₀, x₁, 0)` over the unit disc, with the constant field `e₃`, and
the circle in which it meets the boundary plane, run anticlockwise.
-/

noncomputable section

namespace Lasagna.HalfSpaceCap

open scoped Manifold ContDiff
open Metric Module Set FlatDisc
open Kirby.UnknotZeroTrace hiding disc

/-- The half-space is Hausdorff. -/
theorem t2Space : T2Space (EuclideanHalfSpace 4) :=
  Topology.IsEmbedding.subtypeVal.t2Space

local instance : T2Space (EuclideanHalfSpace 4) := t2Space

/-- The paraboloid over the unit disc. -/
def capFun (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  (1 - (x 0 ^ 2 + x 1 ^ 2)) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
    x 0 • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) +
    x 1 • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)

/-- The coordinates of the paraboloid. -/
theorem capFun_apply (x : EuclideanSpace ℝ (Fin 2)) :
    capFun x 0 = 1 - (x 0 ^ 2 + x 1 ^ 2) ∧ capFun x 1 = x 0 ∧ capFun x 2 = x 1 ∧
      capFun x 3 = 0 := by
  simp [capFun]

theorem contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x i :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

/-- The paraboloid is smooth. -/
theorem contDiff_capFun : ContDiff ℝ ∞ capFun :=
  (((contDiff_const.sub (((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2))).smul
    contDiff_const).add ((contDiff_coord 0).smul contDiff_const)).add
    ((contDiff_coord 1).smul contDiff_const)

/-- The differential of the paraboloid. -/
theorem fderiv_capFun (x u : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ capFun x u 0 = -2 * (x 0 * u 0 + x 1 * u 1) ∧ fderiv ℝ capFun x u 1 = u 0 ∧
      fderiv ℝ capFun x u 2 = u 1 ∧ fderiv ℝ capFun x u 3 = 0 := by
  have h0 := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    (x := x)
  have h1 := (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    (x := x)
  have h := (((((h0.pow 2).add (h1.pow 2)).const_sub 1).smul_const
    (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).add
    (h0.smul_const (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)))).add
    (h1.smul_const (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)))
  rw [show fderiv ℝ capFun x = _ from h.fderiv]
  simp
  ring

/-- A map into the half-space is smooth when it is smooth as a map to space. -/
theorem contMDiff_half {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → EuclideanHalfSpace 4} (hf : ContMDiff I (𝓡 4) ∞ fun x => (f x).1) :
    ContMDiff I (𝓡∂ 4) ∞ f := fun x =>
  contMDiffAt_iff_target.2 ⟨(hf.continuous.subtype_mk fun y => (f y).2).continuousAt, hf x⟩

/-- The differential of a map into the half-space is that of the map to space. -/
theorem mfderiv_half {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → EuclideanHalfSpace 4} (hf : ContMDiff I (𝓡 4) ∞ fun x => (f x).1) (x : M) :
    mfderiv I (𝓡∂ 4) f x = mfderiv I (𝓡 4) (fun y => (f y).1) x :=
  HasMFDerivAt.mfderiv ⟨(contMDiff_half hf).continuous.continuousAt,
    ((hf.mdifferentiable (by simp)) x).hasMFDerivAt.2⟩

/-- The paraboloid in the half-space. -/
def cap (s : Disc) : EuclideanHalfSpace 4 :=
  ⟨capFun s.val, by
    rw [(capFun_apply _).1]
    have h := s.norm_val_le
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one] at h
    simpa [Fin.sum_univ_two] using h⟩

theorem contMDiff_coe_cap : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ fun s => (cap s).1 :=
  contDiff_capFun.contMDiff.comp Disc.contMDiff_val

/-- The differential of the paraboloid in the half-space. -/
theorem mfderiv_cap (s : Disc) (w : TangentSpace (𝓡∂ 2) s) :
    mfderiv (𝓡∂ 2) (𝓡∂ 4) cap s w =
      fderiv ℝ capFun s.val (mvfderiv (𝓡∂ 2) (Disc.val : Disc → EuclideanSpace ℝ (Fin 2)) s w) := by
  rw [mfderiv_half contMDiff_coe_cap]
  have h := HasMFDerivAt.comp s
    ((contDiff_capFun.differentiable (by simp)) s.val).hasFDerivAt.hasMFDerivAt
    ((Disc.contMDiff_val.mdifferentiable (by simp)) s).hasMFDerivAt
  have e : (fun y => (cap y).1) = capFun ∘ (Disc.val : Disc → EuclideanSpace ℝ (Fin 2)) := rfl
  rw [e, h.mfderiv]
  rfl

/-- The paraboloid is injective. -/
theorem cap_injective : Function.Injective cap := fun s t h => by
  have h' := congrArg (fun y : EuclideanHalfSpace 4 => (y.1 1, y.1 2)) h
  simp only [cap, (capFun_apply _).2.1, (capFun_apply _).2.2.1, Prod.mk.injEq] at h'
  refine Disc.ext ?_
  ext i
  fin_cases i
  exacts [h'.1, h'.2]

/-- The paraboloid is immersed. -/
theorem mfderiv_cap_injective (s : Disc) :
    Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 4) cap s) := fun u w h => by
  rw [mfderiv_cap, mfderiv_cap] at h
  refine (bijective_mvfderiv_val s).1 ?_
  have h' := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => (y 1, y 2)) h
  simp only [(fderiv_capFun _ _).2.1, (fderiv_capFun _ _).2.2.1, Prod.mk.injEq] at h'
  ext i
  fin_cases i
  exacts [h'.1, h'.2]

/-- The fourth coordinate vector, the framing. -/
def up : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single (3 : Fin 4) (1 : ℝ)

/-- The constant field along a map into the half-space is smooth. -/
theorem contMDiff_field {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → EuclideanHalfSpace 4} (hf : ContMDiff I (𝓡 4) ∞ fun x => (f x).1) :
    ContMDiff I (𝓡∂ 4).tangent ∞ fun x =>
      (⟨f x, up⟩ : TangentBundle (𝓡∂ 4) (EuclideanHalfSpace 4)) := by
  intro x
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiff_half hf x, ?_⟩
  exact contMDiffAt_const (c := up) |>.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => by simp)

/-- The anticlockwise unit circle in the boundary plane. -/
def circle (t : ℝ) : EuclideanHalfSpace 4 :=
  ⟨Real.cos t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) +
    Real.sin t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ), by simp⟩

theorem contMDiff_coe_circle : ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ fun t => (circle t).1 :=
  ((Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)).contMDiff

/-- The velocity of the circle. -/
theorem mfderiv_circle (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) circle t (1 : ℝ) =
      -Real.sin t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) +
        Real.cos t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) := by
  rw [mfderiv_half contMDiff_coe_circle, mfderiv_eq_fderiv]
  have h := ((Real.hasDerivAt_cos t).smul_const (EuclideanSpace.single (1 : Fin 4) (1 : ℝ))).add
    ((Real.hasDerivAt_sin t).smul_const (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)))
  rw [show fderiv ℝ (fun t => (circle t).1) t = _ from h.hasFDerivAt.fderiv]
  exact one_smul ℝ (-Real.sin t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) +
    Real.cos t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ))

/-- The rim of the paraboloid is the circle, its only meeting with the boundary plane. -/
theorem cap_boundary :
    cap '' (𝓡∂ 2).boundary Disc = range circle ∧ range cap ∩ {x | x.1 0 = 0} = range circle := by
  have key : ∀ s : Disc, ‖s.val‖ = 1 → ∃ t, cap s = circle t := fun s hs => by
    let z : ℂ := ⟨s.val 0, s.val 1⟩
    have hn : ‖z‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simpa [EuclideanSpace.norm_eq, Fin.sum_univ_two, z] using hs
    have h0 : z ≠ 0 := fun h => by simp [h] at hn
    have hsq : s.val 0 ^ 2 + s.val 1 ^ 2 = 1 := by
      simpa [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_one] using hs
    refine ⟨z.arg, Subtype.ext ?_⟩
    show capFun s.val = Real.cos z.arg • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) +
      Real.sin z.arg • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
    rw [Complex.cos_arg h0, Complex.sin_arg, hn, div_one,
      div_one, capFun, hsq, sub_self, zero_smul, zero_add]
  have mem : ∀ t, ∃ s : Disc, ‖s.val‖ = 1 ∧ cap s = circle t := fun t => by
    have hn : ‖(!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
    refine ⟨Disc.mk _ hn.le, by rw [Disc.val_mk]; exact hn, Subtype.ext ?_⟩
    show capFun (Disc.mk _ _).val = _
    rw [Disc.val_mk]
    simp [capFun, circle, Real.cos_sq_add_sin_sq]
  constructor
  · rw [show (𝓡∂ 2).boundary Disc = {s | ‖s.val‖ = 1} from
      Set.ext fun s => (Disc.norm_val_eq_one_iff s).symm]
    ext x
    exact ⟨fun ⟨s, hs, e⟩ => e ▸ (key s hs).imp fun t h => h.symm,
      fun ⟨t, e⟩ => e ▸ mem t⟩
  · ext x
    constructor
    · rintro ⟨⟨s, rfl⟩, hx⟩
      refine (key s ?_).imp fun t h => h.symm
      have : capFun s.val 0 = 0 := hx
      rw [(capFun_apply _).1] at this
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
      simp [Fin.sum_univ_two]
      linarith
    · rintro ⟨t, rfl⟩
      exact ⟨(mem t).imp fun s h => h.2, by simp [circle]⟩

/-- A vector pointing up is interior to the tangent cone of the half-space. -/
theorem mem_interior_cone {x : EuclideanHalfSpace 4} {a : EuclideanSpace ℝ (Fin 4)}
    (ha : 0 < a 0) :
    a ∈ interior (posTangentConeAt (range (𝓡∂ 4)) (extChartAt (𝓡∂ 4) x x)) := by
  refine interior_maximal (fun v hv => ?_)
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 4)).continuous) ha
  rw [range_modelWithCornersEuclideanHalfSpace]
  refine mem_posTangentConeAt_of_segment_subset ((EuclideanHalfSpace.convex (n := 4)).segment_subset
    x.2 ?_)
  show 0 ≤ (x.1 + v) 0
  have h : 0 < v 0 := hv
  simp
  linarith [x.2]

/-- A positive basis of the cap at a point, by its projection. -/
theorem frames_mem {x u w : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ 1)
    (hd : 0 < u 0 * w 1 - u 1 * w 0) :
    ∃ (s : Disc) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (Disc.orientation.toFun s) ∧
        s.val = x ∧ mfderiv (𝓡∂ 2) (𝓡∂ 4) cap s (b 0) = fderiv ℝ capFun x u ∧
        mfderiv (𝓡∂ 2) (𝓡∂ 4) cap s (b 1) = fderiv ℝ capFun x w := by
  obtain ⟨s, b, hb, rfl, h0, h1⟩ := exists_basis hx hd
  exact ⟨s, b, hb, rfl, by rw [mfderiv_cap, h0], by rw [mfderiv_cap, h1]⟩

/-- A positive basis of the disc has positive determinant. -/
theorem frames_det (s : Disc) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s))
    (hb : b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (Disc.orientation.toFun s)) :
    0 < (mvfderiv (𝓡∂ 2) (Disc.val : Disc → EuclideanSpace ℝ (Fin 2)) s (b 0)) 0 *
          (mvfderiv (𝓡∂ 2) (Disc.val : Disc → EuclideanSpace ℝ (Fin 2)) s (b 1)) 1 -
        (mvfderiv (𝓡∂ 2) (Disc.val : Disc → EuclideanSpace ℝ (Fin 2)) s (b 0)) 1 *
          (mvfderiv (𝓡∂ 2) (Disc.val : Disc → EuclideanSpace ℝ (Fin 2)) s (b 1)) 0 := by
  obtain ⟨x, u, v, -, hd, e⟩ := frames_eq.subset
    (show _ ∈ _ from ⟨s, b, hb, (rfl :
      ((⟨disc s, mfderiv (𝓡∂ 2) (𝓡 4) disc s (b 0)⟩, ⟨disc s, mfderiv (𝓡∂ 2) (𝓡 4) disc s (b 1)⟩) :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ×
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) = _)⟩)
  obtain ⟨e0, e1⟩ := Prod.ext_iff.1 e
  rwa [plane_injective ((mfderiv_disc s (b 0)).symm.trans
      (eq_of_heq (Bundle.TotalSpace.ext_iff.1 e0).2)),
    plane_injective ((mfderiv_disc s (b 1)).symm.trans
      (eq_of_heq (Bundle.TotalSpace.ext_iff.1 e1).2))]

/-- The circle as a link. -/
def link : Knot.Link (𝓡∂ 4) (EuclideanHalfSpace 4) 1 where
  toFun _ := circle
  contMDiff' _ := contMDiff_half contMDiff_coe_circle
  periodic' _ t := Subtype.ext (by simp [circle])
  mfderiv_ne_zero' _ t h := by
    have h0 : -Real.sin t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) +
        Real.cos t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) = (0 : EuclideanSpace ℝ (Fin 4)) :=
      (mfderiv_circle t).symm.trans
        (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) => L 1) h)
    have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => (y 1, y 2)) h0
    simp at h1
    have h2 := Real.sin_sq_add_cos_sq t
    simp [h1.1, h1.2] at h2
  injective' i j s t h := by
    refine ⟨Subsingleton.elim _ _, ?_⟩
    have h1 := congrArg (fun y : EuclideanHalfSpace 4 => (y.1 1, y.1 2)) h
    simp [circle] at h1
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj h1.1 h1.2)
    exact ⟨k, by rw [hk]; ring⟩

/-- The framing is nowhere tangent to the paraboloid. -/
theorem up_ne_mfderiv_cap (s : Disc) (w : TangentSpace (𝓡∂ 2) s) :
    (⟨cap s, up⟩ : TangentBundle (𝓡∂ 4) (EuclideanHalfSpace 4)) ≠
      ⟨cap s, mfderiv (𝓡∂ 2) (𝓡∂ 4) cap s w⟩ := fun e => by
  have e2 : up = mfderiv (𝓡∂ 2) (𝓡∂ 4) cap s w := eq_of_heq (Bundle.TotalSpace.ext_iff.1 e).2
  rw [mfderiv_cap] at e2
  have e3 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 3) e2
  simp only [(fderiv_capFun _ _).2.2.2] at e3
  simp [up] at e3

/-- The boundary of the half-space is the plane `x₀ = 0`. -/
theorem boundary_eq : (𝓡∂ 4).boundary (EuclideanHalfSpace 4) = {x | x.1 0 = 0} := by
  ext x
  show extChartAt (𝓡∂ 4) x x ∈ frontier (range (𝓡∂ 4)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  exact eq_comm

end Lasagna.HalfSpaceCap

end
