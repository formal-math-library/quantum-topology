/-
The sphere consists of two discs.
-/
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Radius
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Ring
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Joined
import Canon.Lemmas.RiemannSurface.SphereDiscs
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The sphere as two discs

The Riemann sphere without a disc is an open disc, with the coordinate `1 / (z - c)`.  The inverses
of the two stereographic projections take it to the two halves of the unit sphere, which are joined
in a neck around the equator.

## Main results

* `FurtherProofs.InstantonKnot.exists_isTwoDiscs`: the sphere consists of two surfaces with a hole
  and a circle.
* `FurtherProofs.InstantonKnot.contractibleSpace_holedSurface_oneDisc`: these are contractible.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Metric TopologicalSpace Function
open Manifold (FlatTorus)
open Canon.Models.RiemannSphereOnePoint SphereFourDiscs

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The unit sphere. -/
private abbrev Sph : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The stereographic coordinates around the poles. -/
private theorem exists_stereographic {s : ℝ} (hs : s * s = 1) : ∃ f : ℂ → Sph,
    (∀ u, (f u).1 = !₂[2 * u.re / (1 + ‖u‖ ^ 2), -s * (2 * u.im) / (1 + ‖u‖ ^ 2),
      s * (1 - ‖u‖ ^ 2) / (1 + ‖u‖ ^ 2)]) ∧
    Injective f ∧ IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ f ∧
    ∀ x : Sph, 1 + s * x.1 2 ≠ 0 → x ∈ range f := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have h0 (u : ℂ) : (1 : ℝ) + ‖u‖ ^ 2 ≠ 0 := by positivity
  have h1 (u : ℂ) : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  let F (u : ℂ) : EuclideanSpace ℝ (Fin 3) := !₂[2 * u.re / (1 + ‖u‖ ^ 2),
    -s * (2 * u.im) / (1 + ‖u‖ ^ 2), s * (1 - ‖u‖ ^ 2) / (1 + ‖u‖ ^ 2)]
  have hF (u : ℂ) : F u ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    have h := h0 u
    simp [F, Fin.sum_univ_three]
    field_simp
    linear_combination (4 * u.im ^ 2 + (1 - ‖u‖ ^ 2) ^ 2) * hs - 4 * h1 u
  have hF' : ContDiff ℝ ∞ F := by
    have hn : ContDiff ℝ ∞ fun u : ℂ => ‖u‖ ^ 2 := contDiff_norm_sq ℝ
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    · exact (contDiff_const.mul Complex.reCLM.contDiff).div (contDiff_const.add hn) h0
    · exact (contDiff_const.mul (contDiff_const.mul Complex.imCLM.contDiff)).div
        (contDiff_const.add hn) h0
    · exact (contDiff_const.mul (contDiff_const.sub hn)).div (contDiff_const.add hn) h0
  let g (x : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨x 0 / (1 + s * x 2), -s * x 1 / (1 + s * x 2)⟩
  have h2 (u : ℂ) : 1 + s * F u 2 = 2 / (1 + ‖u‖ ^ 2) := by
    have h := h0 u
    simp [F]
    field_simp
    linear_combination (1 - ‖u‖ ^ 2) * hs
  have hg (u : ℂ) : g (F u) = u := by
    have h := h0 u
    simp only [g, h2]
    apply Complex.ext <;> simp [F] <;> field_simp
    linear_combination u.im * hs
  have hg' (x : Sph) (hx : 1 + s * x.1 2 ≠ 0) : F (g x.1) = x.1 := by
    have h3 : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
      have h := norm_eq_of_mem_sphere x
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
      simpa [Fin.sum_univ_three] using h
    have h4 : 1 + ‖g x.1‖ ^ 2 = 2 / (1 + s * x.1 2) := by
      rw [h1]
      simp [g]
      field_simp
      linear_combination h3 + (x.1 1 ^ 2 + x.1 2 ^ 2) * hs
    have h5 : 1 - ‖g x.1‖ ^ 2 = 2 - 2 / (1 + s * x.1 2) := by rw [← h4]; ring
    ext j
    fin_cases j
    · simp only [F, h4]
      simp [g]
      field_simp
    · simp only [F, h4]
      simp [g]
      field_simp
      linear_combination x.1 1 * hs
    · simp [F, h4, h5]
      field_simp
      linear_combination x.1 2 * hs
  let f : ℂ → Sph := codRestrict F _ hF
  have hf : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ f := ContMDiff.codRestrict_sphere (n := 2) hF'.contMDiff _
  refine ⟨f, fun u => rfl, fun u v h => ?_, fun u => ?_, fun x hx =>
    ⟨g x.1, Subtype.ext (hg' x hx)⟩⟩
  · rw [← hg u, ← hg v]
    exact congrArg (fun x : Sph => g x.1) h
  · refine ⟨{ toFun := f
              invFun x := g x.1
              source := univ
              target := {x | 1 + s * x.1 2 ≠ 0}
              map_source' u _ := ?_
              map_target' _ _ := trivial
              left_inv' u _ := hg u
              right_inv' x hx := Subtype.ext (hg' x hx)
              open_source := isOpen_univ
              open_target := isOpen_ne_fun (by fun_prop) (by fun_prop)
              contMDiffOn_toFun := hf.contMDiffOn
              contMDiffOn_invFun x hx := ?_ }, trivial, fun _ _ => rfl⟩
    · show 1 + s * F u 2 ≠ 0
      rw [h2]
      have := h0 u
      positivity
    · have h6 : ContDiffAt ℝ ∞ g x.1 := by
        have h7 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) => 1 + s * y 2) x.1 := by
          fun_prop
        exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x.1
          (ContDiffAt.prodMk (ContDiffAt.div (by fun_prop) h7 hx)
            (ContDiffAt.div (by fun_prop) h7 hx))
      exact (h6.comp_contMDiffAt (contMDiff_coe_sphere (n := 2) x)).contMDiffWithinAt

/-- The coordinate `1 / (z - c)` of the Riemann sphere. -/
private def invCoord (c : ℂ) (x : OnePoint ℂ) : ℂ := x.elim 0 fun z => (z - c)⁻¹

private theorem invCoord_infty (c : ℂ) : invCoord c OnePoint.infty = 0 := rfl

private theorem invCoord_coe (c z : ℂ) : invCoord c (z : OnePoint ℂ) = (z - c)⁻¹ := rfl

private theorem isLocalDiffeomorphAt_invCoord {c : ℂ} {x : OnePoint ℂ} (hx : x ≠ c) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (invCoord c) x := by
  have key (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ) (he : e ∈ atlas ℂ (OnePoint ℂ))
      (hxe : x ∈ e.source) (h1 : AnalyticAt ℂ (invCoord c ∘ e.symm) (e x))
      (h2 : deriv (invCoord c ∘ e.symm) (e x) ≠ 0) :
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (invCoord c) x := by
    have h3 := isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorphAt_chart_symm
      (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) he) (e.map_source hxe))
      (isLocalDiffeomorphAt_of_analyticAt h1 h2)
    rwa [e.left_inv hxe] at h3
  induction x using OnePoint.rec with
  | infty =>
    have h1 : chartInfty (OnePoint.infty : OnePoint ℂ) = 0 := by
      rw [chartInfty_apply, sphereInv_infty, chartZero_coe]
    have h2 : invCoord c ∘ chartInfty.symm = fun v => v / (1 - c * v) := by
      funext v
      rcases eq_or_ne v 0 with rfl | hv
      · simp [chartInfty_symm_apply, invCoord_infty]
      · rw [comp_apply, chartInfty_symm_apply, sphereInv_coe_of_ne hv, invCoord_coe, ← one_div,
          ← mul_div_mul_left _ _ hv, mul_one, mul_sub, mul_inv_cancel₀ hv, mul_comm v]
    have h3 : HasDerivAt (fun v => v / (1 - c * v)) 1 (0 : ℂ) :=
      ((hasDerivAt_id (0 : ℂ)).div (((hasDerivAt_id (0 : ℂ)).const_mul c).const_sub 1)
        (by simp)).congr_deriv (by simp)
    refine key chartInfty chartInfty_mem_atlas (by simp [chartInfty_source]) ?_ ?_
    · rw [h1, h2]
      exact analyticAt_id.div (by fun_prop) (by simp)
    · rw [h1, h2, h3.deriv]
      exact one_ne_zero
  | coe z =>
    have h0 : z - c ≠ 0 := sub_ne_zero.2 fun h => hx (congrArg _ h)
    refine key chartZero chartZero_mem_atlas (by simp [chartZero_source]) ?_ ?_
    · rw [chartZero_coe]
      exact AnalyticAt.inv (f := fun w => w - c) (by fun_prop) h0
    · rw [chartZero_coe]
      have h3 : HasDerivAt (fun w => (w - c)⁻¹) _ z := ((hasDerivAt_id z).sub_const c).inv h0
      rw [show invCoord c ∘ chartZero.symm = fun w => (w - c)⁻¹ from rfl, h3.deriv]
      simpa using h0

private theorem coord_oneDisc_symm (w : ℂ) :
    (oneDisc.coord 0).symm w = ((w + centre 2 : ℂ) : OnePoint ℂ) := shiftChart_symm_apply _ w

private theorem ne_centre (x : holedSurface oneDisc 0) : x.1 ≠ centre 2 := fun h =>
  x.2 ⟨0, by simp, by rw [coord_oneDisc_symm, zero_add, h]⟩

private theorem norm_invCoord (x : holedSurface oneDisc 0) : ‖invCoord (centre 2) x‖ < 1 := by
  obtain ⟨x, hx⟩ := x
  induction x using OnePoint.rec with
  | infty => simp [invCoord_infty]
  | coe z =>
    have h : 1 < ‖z - centre 2‖ := by
      by_contra! h
      exact hx ⟨z - centre 2, by simpa using h, by rw [coord_oneDisc_symm, sub_add_cancel]⟩
    rw [invCoord_coe, norm_inv]
    exact inv_lt_one_of_one_lt₀ h

private theorem injective_invCoord :
    Injective fun x : holedSurface oneDisc 0 => invCoord (centre 2) x := by
  classical
  have key (x : OnePoint ℂ) (hx : x ≠ centre 2) : x = if invCoord (centre 2) x = 0 then
      OnePoint.infty else (((invCoord (centre 2) x)⁻¹ + centre 2 : ℂ) : OnePoint ℂ) := by
    induction x using OnePoint.rec with
    | infty => rw [invCoord_infty, if_pos rfl]
    | coe z =>
      have h : z - centre 2 ≠ 0 := sub_ne_zero.2 fun h => hx (congrArg _ h)
      rw [invCoord_coe, if_neg (inv_ne_zero h), inv_inv, sub_add_cancel]
  intro x y h
  refine Subtype.ext ((key x (ne_centre x)).trans (Eq.trans ?_ (key y (ne_centre y)).symm))
  simp only at h
  rw [h]

private theorem exists_invCoord_eq {u : ℂ} (hu : ‖u‖ < 1) :
    ∃ x : holedSurface oneDisc 0, invCoord (centre 2) x = u := by
  rcases eq_or_ne u 0 with rfl | hu'
  · refine ⟨⟨OnePoint.infty, ?_⟩, rfl⟩
    rintro ⟨w, -, h⟩
    rw [coord_oneDisc_symm] at h
    exact OnePoint.coe_ne_infty _ h
  · refine ⟨⟨((u⁻¹ + centre 2 : ℂ) : OnePoint ℂ), ?_⟩, ?_⟩
    · rintro ⟨w, hw, h⟩
      rw [coord_oneDisc_symm] at h
      have h1 : w = u⁻¹ := add_right_cancel (OnePoint.coe_injective h)
      rw [h1, mem_closedBall_zero_iff, norm_inv] at hw
      exact (one_lt_inv₀ (norm_pos_iff.2 hu')).2 hu |>.not_ge hw
    · rw [invCoord_coe, add_sub_cancel_right, inv_inv]

private theorem isLocalDiffeomorph_invCoord : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
    fun x : holedSurface oneDisc 0 => invCoord (centre 2) x := fun x =>
  (isLocalDiffeomorph_subtype_val _ x).comp _ _ (isLocalDiffeomorphAt_invCoord (ne_centre x))

/-- The sphere with a hole is contractible. -/
instance contractibleSpace_holedSurface_oneDisc : ContractibleSpace (holedSurface oneDisc 0) := by
  have h1 : Topology.IsOpenEmbedding fun x : holedSurface oneDisc 0 => invCoord (centre 2) x :=
    .of_continuous_injective_isOpenMap isLocalDiffeomorph_invCoord.contMDiff.continuous
      injective_invCoord isLocalDiffeomorph_invCoord.isOpenMap
  have h2 : range (fun x : holedSurface oneDisc 0 => invCoord (centre 2) x) = ball 0 1 :=
    Subset.antisymm (range_subset_iff.2 fun x => mem_ball_zero_iff.2 (norm_invCoord x))
      fun u hu => exists_invCoord_eq (mem_ball_zero_iff.1 hu)
  have : ContractibleSpace (range fun x : holedSurface oneDisc 0 => invCoord (centre 2) x) :=
    h2 ▸ (convex_ball 0 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  exact h1.isEmbedding.toHomeomorph.contractibleSpace

/-- A half of the sphere. -/
private theorem exists_hemisphere {s : ℝ} (hs : s * s = 1) : ∃ f : ℂ → Sph,
    (∀ ρ θ : ℝ, (f (Complex.exp (ρ + θ * Complex.I))).1 =
      !₂[Real.cos θ / Real.cosh ρ, -s * Real.sin θ / Real.cosh ρ, -s * Real.tanh ρ]) ∧
    Injective f ∧ IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ f ∧
    range (fun x : holedSurface oneDisc 0 => f (invCoord (centre 2) x)) = {x | 0 < s * x.1 2} ∧
    ∀ x : Sph, x.1 2 = 0 → ∃ θ : ℝ, f (Complex.exp (θ * Complex.I)) = x := by
  obtain ⟨f, hf, hi, hd, hr⟩ := exists_stereographic hs
  have h1 (u : ℂ) : s * (f u).1 2 = (1 - ‖u‖ ^ 2) / (1 + ‖u‖ ^ 2) := by
    rw [hf]
    simp
    linear_combination (1 - ‖u‖ ^ 2) / (1 + ‖u‖ ^ 2) * hs
  refine ⟨f, fun ρ θ => ?_, hi, hd, ?_, fun x hx => ?_⟩
  · have h2 : ‖Complex.exp (ρ + θ * Complex.I)‖ = Real.exp ρ := by simp [Complex.norm_exp]
    have h3 := Real.exp_pos ρ
    rw [hf, h2, Complex.exp_re, Complex.exp_im, Real.tanh_eq_sinh_div_cosh, Real.cosh_eq,
      Real.sinh_eq, Real.exp_neg]
    ext j
    fin_cases j <;> simp <;> field_simp <;> ring
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, rfl⟩
      show 0 < s * (f _).1 2
      rw [h1]
      have := norm_invCoord x
      exact div_pos (by nlinarith [norm_nonneg (invCoord (centre 2) x)]) (by positivity)
    · obtain ⟨u, rfl⟩ := hr x (by linarith [mem_ofPred.1 hx])
      rw [mem_ofPred, h1] at hx
      obtain ⟨x, hx⟩ := exists_invCoord_eq (u := u) (by
        have := (div_pos_iff_of_pos_right (by positivity)).1 hx
        nlinarith [norm_nonneg u])
      exact ⟨x, congrArg f hx⟩
  · obtain ⟨u, rfl⟩ := hr x (by rw [hx]; norm_num)
    have h2 := h1 u
    rw [hx, mul_zero, eq_comm, div_eq_zero_iff, or_iff_left (by positivity), sub_eq_zero] at h2
    have h3 : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
    exact ⟨u.arg, congrArg f (by simpa [h3] using u.norm_mul_exp_arg_mul_I)⟩

/-- The point of the unit sphere with the coordinates `s` and `y` of the Mercator projection, which
is a map of a cylinder of circumference one: its height is `tanh s`, and the angle is `-2 π y`. -/
def mercator (s y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (2 * Real.pi * y) / Real.cosh s, -Real.sin (2 * Real.pi * y) / Real.cosh s,
    Real.tanh s]

/-- The unit sphere consists of two discs and the equator: `a` is the part above the equator, `a'`
the part below it, and `γ` is the neck between them. -/
structure IsTwoDiscs {r : ℝ} (S : HoledMetric oneDisc 0 r 1) (S' : HoledMetric oneDisc 0 r (-1))
    (a a' : holedSurface oneDisc 0 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (γ : ℝ × FlatTorus 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Prop
    extends IsJoined (𝓡 2) (M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (fun _ : Unit => S.toEnd (one_mul 1)) (fun _ : Unit => S'.toEnd (by norm_num))
      (fun _ => .refl (FlatTorus 1)) a a' fun _ => γ where
  pos_left (x : holedSurface oneDisc 0) : 0 < (a x).1 2
  neg_right (x : holedSurface oneDisc 0) : (a' x).1 2 < 0
  left_apply (t : ℝ) (y : EuclideanSpace ℝ (Fin 1)) : -2 < t →
    (a (S.map (t, FlatTorus.proj y))).1 = mercator (r * holeRadius t) (y 0)
  right_apply (t : ℝ) (y : EuclideanSpace ℝ (Fin 1)) : t < 2 →
    (a' (S'.map (t, FlatTorus.proj y))).1 = mercator (-(r * holeRadius (-t))) (y 0)
  neck_apply (t : ℝ) (y : EuclideanSpace ℝ (Fin 1)) : (γ (t, FlatTorus.proj y)).1 =
    mercator (-(r * (t / (1 + √(1 + t ^ 2))))) (y 0)

/-- **The sphere consists of two discs** and a circle. -/
theorem exists_isTwoDiscs {r : ℝ} (hr : 0 < r) (S : HoledMetric oneDisc 0 r 1)
    (S' : HoledMetric oneDisc 0 r (-1)) : ∃ a a' γ, IsTwoDiscs S S' a a' γ := by
  obtain ⟨f, hf, hfi, hfd, hfr, hfs⟩ := exists_hemisphere (one_mul (1 : ℝ))
  obtain ⟨f', hf', hfi', hfd', hfr', -⟩ := exists_hemisphere (s := -1) (by norm_num)
  have hε : (-1 : ℝ) * -1 = 1 := by norm_num
  let g (t : ℝ) : ℝ := r * (t / (1 + √(1 + t ^ 2)))
  have hg0 : g 0 = 0 := by simp [g]
  let c (p : ℝ × FlatTorus 1) : ℂ := ringPoint (-1) (g p.1, p.2)
  have hc (t : ℝ) (y : EuclideanSpace ℝ (Fin 1)) : c (t, FlatTorus.proj y) =
      Complex.exp (g t + (2 * Real.pi * y 0 : ℝ) * Complex.I) :=
    (ringPoint_proj hε _ _).trans (congrArg Complex.exp (by push_cast; ring))
  have hγ (t : ℝ) (y : EuclideanSpace ℝ (Fin 1)) : (f (c (t, FlatTorus.proj y))).1 =
      mercator (-g t) (y 0) := by
    rw [hc, hf]
    simp [mercator]
  have hl (t : ℝ) (y : EuclideanSpace ℝ (Fin 1)) (ht : -2 < t) :
      (f (invCoord (centre 2) (S.map (t, FlatTorus.proj y)))).1 =
        mercator (r * holeRadius t) (y 0) := by
    rw [S.apply_eq _ _ (by linarith), coord_oneDisc_symm, invCoord_coe, add_sub_cancel_right,
      ← Complex.exp_neg]
    refine (congrArg (fun u => (f (Complex.exp u)).1) ?_).trans ((hf (-(r * holeRadius t))
      (2 * Real.pi * y 0)).trans ?_)
    · push_cast
      ring_nf
    · simp [mercator]
  have hl' (t : ℝ) (y : EuclideanSpace ℝ (Fin 1)) (ht : t < 2) :
      (f' (invCoord (centre 2) (S'.map (t, FlatTorus.proj y)))).1 =
        mercator (-(r * holeRadius (-t))) (y 0) := by
    rw [S'.apply_eq _ _ (by linarith), coord_oneDisc_symm, invCoord_coe, add_sub_cancel_right,
      ← Complex.exp_neg]
    refine (congrArg (fun u => (f' (Complex.exp u)).1) ?_).trans ((hf' (-(r * holeRadius (-t)))
      (-(2 * Real.pi * y 0))).trans ?_)
    · push_cast
      ring_nf
    · simp [mercator]
  have he : {x : Sph | x.1 2 = 0} = range fun y => f (c (0, y)) := by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · obtain ⟨θ, rfl⟩ := hfs x hx
      refine ⟨FlatTorus.proj (EuclideanSpace.single 0 (θ / (2 * Real.pi))), congrArg f ?_⟩
      rw [hc]
      simp [hg0, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
    · rintro _ ⟨y, rfl⟩
      obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective y
      rw [mem_ofPred, hγ]
      simp [hg0, mercator]
  have ht {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < 1 / t - 1 := sub_pos.2 (one_lt_one_div h0 h1)
  refine ⟨fun x => f (invCoord (centre 2) x), fun x => f' (invCoord (centre 2) x), f ∘ c,
    { disjoint_left := Subsingleton.pairwise
      disjoint_right := Subsingleton.pairwise
      sign_eq _ := rfl
      isIdentification _ := MetricFrame.isIdentification_refl_iff.2 rfl
      isLocalDiffeomorph_left x := (isLocalDiffeomorph_invCoord x).comp _ _ (hfd _)
      isLocalDiffeomorph_right x := (isLocalDiffeomorph_invCoord x).comp _ _ (hfd' _)
      injective_left := hfi.comp injective_invCoord
      injective_right := hfi'.comp injective_invCoord
      disjoint := ?_
      isLocalDiffeomorphAt_neck _ y := (isLocalDiffeomorphAt_ringPoint_comp hε
        (.of_forall fun t => (contDiff_const.mul contDiff_neckRadius).contDiffAt)
          ((hasDerivAt_neckRadius.const_mul r).deriv.trans_ne (by simp [hr.ne'])) y).comp _ _
            (hfd _)
      injective_neck := fun x y h =>
        Sigma.ext rfl (heq_of_eq (Prod.ext_iff.1 (injective_ringPoint hε (hfi h))).2)
      compl_eq := ?_
      neck_left := ?_
      neck_right := ?_ }, fun x => ?_, fun x => ?_, hl, hl', hγ⟩
  · rw [hfr, hfr']
    exact Set.disjoint_left.2 fun x hx hx' => by
      rw [mem_ofPred] at hx hx'
      linarith
  · rw [hfr, hfr', iUnion_const]
    refine Eq.trans (Set.ext fun x => ?_) he
    simp only [mem_compl_iff, mem_union, mem_ofPred]
    constructor <;> intro h
    · push Not at h
      linarith
    · simp [h]
  · intro _ t y h0 h1
    obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective y
    refine Subtype.ext ((hγ _ _).trans (Eq.trans ?_
      (hl (1 * (1 / t - 1)) y (by linarith [ht h0 h1])).symm))
    show mercator (-g (-1 * t)) _ = mercator (r * holeRadius (1 * (1 / t - 1))) _
    rw [one_mul, holeRadius_one_div_sub_one h0]
    simp [g, neg_div]
  · intro _ t y h0 h1
    obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective y
    refine Subtype.ext ((hγ _ _).trans (Eq.trans ?_
      (hl' (-1 * (1 / t - 1)) y (by linarith [ht h0 h1])).symm))
    show mercator (-g (1 * t)) _ = mercator (-(r * holeRadius (-(-1 * (1 / t - 1))))) _
    rw [neg_one_mul, neg_neg, holeRadius_one_div_sub_one h0, one_mul]
  · simpa using hfr.subset (mem_range_self x)
  · simpa using hfr'.subset (mem_range_self x)

end FurtherProofs.InstantonKnot
