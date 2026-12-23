/-
Functions on the plane that have the signs of a checkerboard colouring and the height of the link.
-/
import Canon.Lemmas.Analysis.ConvexDerivative
import Canon.Lemmas.Manifold.ChartFunctions
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.PlaneSaddle
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Directed
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.EdgeSurface
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Turns

/-!
# Functions on the plane of a link diagram

Let the plane have a checkerboard colouring for the diagram of a link.  There is a smooth function
on the plane that is positive on black, negative on white and zero on the diagram, and regular away
from the crossings.  There is another one that gives the height of the link over the diagram.  In
the charts at the crossings both can be taken to be the functions that describe the saddles there.

## Main definitions and results

* `FurtherProofs.SingularCube.colourSign`: the colour of a point as a sign.
* `FurtherProofs.SingularCube.IsPlaneBase`: the properties of the two functions.
* `FurtherProofs.SingularCube.IsColouredSystem.exists_isPlaneBase`: there are such functions.
-/

open Set Filter Topology Diagram Metric
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

variable {n : ℕ}

/-- A vector of the plane in the directions of another one and of its quarter turn. -/
theorem planeDet_leftTurn_smul (v w : EuclideanSpace ℝ (Fin 2)) : planeDet v (leftTurn v) • w =
    planeDet w (leftTurn v) • v + planeDet v w • leftTurn v := by
  ext k
  fin_cases k <;> simp [planeDet, leftTurn] <;> ring

/-- A linear form that vanishes on a vector with black on its left, and that is the differential of
a function which is not negative on black, is positive on the left of the vector. -/
theorem HasBlackLeft.apply_leftTurn_pos {c : EuclideanSpace ℝ (Fin 2) → Bool}
    {x v : EuclideanSpace ℝ (Fin 2)} (hv : HasBlackLeft c x v) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} (hg : HasFDerivAt g l x) (h0 : g x = 0)
    (hc : ∀ᶠ y in 𝓝 x, c y = true → 0 ≤ g y) (hl : l ≠ 0) (hlv : l v = 0) :
    0 < l (leftTurn v) := by
  obtain ⟨ε, hε, hv⟩ := hv
  have hv0 : v ≠ 0 := fun h0 => by
    have h1 := hv (ε / 2) ⟨half_pos hε, half_lt_self hε⟩
    have h2 : leftTurn (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
      simpa using leftTurn_smul 0 (0 : EuclideanSpace ℝ (Fin 2))
    rw [h0, h2, smul_zero, add_zero, sub_zero, h1.1] at h1
    simp at h1
  have hne : l (leftTurn v) ≠ 0 := fun h1 => hl <| by
    ext w
    have h3 := congrArg l (planeDet_leftTurn_smul v w)
    rw [map_smul, map_add, map_smul, map_smul, hlv, h1, smul_zero, smul_zero, add_zero] at h3
    simpa using (smul_eq_zero.1 h3).resolve_left (planeDet_leftTurn hv0).ne'
  refine hne.lt_or_gt.resolve_left fun hneg => ?_
  have hline : HasDerivAt (fun r : ℝ => x + r • leftTurn v) (leftTurn v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (leftTurn v)).const_add x
  have hx : x + (0 : ℝ) • leftTurn v = x := by simp
  have hd : HasDerivAt (fun r : ℝ => g (x + r • leftTurn v)) (l (leftTurn v)) 0 := by
    rw [← hx] at hg
    exact hg.comp_hasDerivAt 0 hline
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_neg (hd.deriv.symm ▸ hneg) (by rw [hx, h0])
  have hc' := hline.continuousAt.tendsto.eventually (p := fun y => c y = true → 0 ≤ g y)
    (by rwa [hx])
  obtain ⟨r, ⟨h1, h2⟩, h3⟩ := (((hs.and hc').filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT hε)).exists
  rw [zero_sub, Left.sign_neg, sign_pos h3.1] at h1
  exact absurd (h2 (hv r h3).1) (not_le.2 (sign_eq_neg_one_iff.1 h1))

open scoped Classical in
/-- The colour of a point of the plane as a sign, and zero on the diagram. -/
def colourSign (D : PlaneDiagram n) (c : EuclideanSpace ℝ (Fin 2) → Bool)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if ∃ i t, D i t = x then 0 else if c x then 1 else -1

variable {D : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2) → Bool}

/-- On the diagram the sign is zero. -/
theorem colourSign_apply (i : Fin n) (t : ℝ) : colourSign D c (D i t) = 0 := if_pos ⟨i, t, rfl⟩

/-- Off the diagram the sign tells the colour. -/
theorem colourSign_of_forall_ne {x : EuclideanSpace ℝ (Fin 2)} (hx : ∀ i t, D i t ≠ x) :
    colourSign D c x = if c x then 1 else -1 := if_neg fun ⟨i, t, h⟩ => hx i t h

/-- On black the sign is not negative. -/
theorem colourSign_nonneg {x : EuclideanSpace ℝ (Fin 2)} (hx : c x = true) :
    0 ≤ colourSign D c x := by
  rw [colourSign, if_pos hx]
  split_ifs <;> norm_num

/-- The linear forms that are positive on the left of the directions of the diagram with black on
their left. -/
def blackForms (D : PlaneDiagram n) (c : EuclideanSpace ℝ (Fin 2) → Bool)
    (x : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
  {l | ∀ (j : Fin n) (s r : ℝ), D j s = x → HasBlackLeft c x (r • deriv (D j) s) →
    0 < l (leftTurn (r • deriv (D j) s))}

/-- These linear forms are a convex set. -/
theorem convex_blackForms (x : EuclideanSpace ℝ (Fin 2)) : Convex ℝ (blackForms D c x) :=
  convex_iff_forall_pos.2 fun _ hl _ hl' _ _ ha hb _ j s r hs hr =>
    add_pos (mul_pos ha (hl j s r hs hr)) (mul_pos hb (hl' j s r hs hr))

/-- The differential of a function with the signs of the colours, if it is not zero. -/
theorem fderiv_mem_blackForms {g : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ᶠ y in 𝓝 x, ∃ a > 0, g y = a * colourSign D c y) (hd : DifferentiableAt ℝ g x)
    (hne : fderiv ℝ g x ≠ 0) : fderiv ℝ g x ∈ blackForms D c x := by
  rintro j s r rfl hr
  refine hr.apply_leftTurn_pos hd.hasFDerivAt ?_ ?_ hne ?_
  · obtain ⟨a, -, ha⟩ := hg.self_of_nhds
    rw [ha, colourSign_apply, mul_zero]
  · filter_upwards [hg] with y ⟨a, ha, hy⟩ hcy
    rw [hy]
    exact mul_nonneg ha.le (colourSign_nonneg hcy)
  · rw [map_smul, smul_eq_zero]
    refine Or.inr ((hd.hasFDerivAt.comp_hasDerivAt s
      ((D.contDiff j).differentiable (by simp) s).hasDerivAt).unique
        ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_))
    filter_upwards [(D.contDiff j).continuous.continuousAt.eventually hg] with u ⟨a, _, ha⟩
    exact ha.trans (by rw [colourSign_apply, mul_zero])

/-- Near a point of a chart there is a function with the signs of the colours, if there is one in
the chart. -/
theorem exists_eventually_colourSign {Ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {p₀ : ℝ × ℝ}
    (hΨ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ Ψ p₀)
    (hΨd : Differentiable ℝ Ψ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {Z : Set (EuclideanSpace ℝ (Fin 2))}
    (h : ∀ᶠ p in 𝓝 p₀, (∃ a > 0, f p = a * colourSign D c (Ψ p)) ∧ (Ψ p ∈ Z → fderiv ℝ f p ≠ 0)) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → ℝ, ∀ᶠ y in 𝓝 (Ψ p₀), ContDiffAt ℝ ∞ g y ∧
      (∃ a > 0, g y = a * colourSign D c y) ∧ (y ∈ Z → fderiv ℝ g y ∈ blackForms D c y) ∧
        ∃ p, Ψ p = y ∧ g y = f p := by
  obtain ⟨g, hg⟩ := Manifold.exists_comp_eventuallyEq hΨ hf h
  have hs : ∀ᶠ y in 𝓝 (Ψ p₀), ∃ a > 0, g y = a * colourSign D c y := by
    filter_upwards [hg] with y ⟨_, p, ⟨⟨a, ha, hp⟩, _⟩, hy, hgp⟩
    exact ⟨a, ha, by rw [← hy, ← hp]; exact hgp.self_of_nhds⟩
  refine ⟨g, ?_⟩
  filter_upwards [hg, hs.eventually_nhds] with y ⟨h1, p, ⟨_, h2⟩, hy, hgp⟩ h3
  have hd : DifferentiableAt ℝ g y := h1.differentiableAt (by simp)
  refine ⟨h1, h3.self_of_nhds, fun hyZ => fderiv_mem_blackForms h3 hd fun h0 => ?_, p, hy, ?_⟩
  · refine h2 (hy ▸ hyZ) ?_
    subst hy
    rw [← hgp.fderiv_eq, fderiv_comp p hd (hΨd p), h0, ContinuousLinearMap.zero_comp]
  · rw [← hy]
    exact hgp.self_of_nhds

/-- The points on the lines across a curve of the diagram. -/
def bandChart (D : PlaneDiagram n) (j : Fin n) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  D j p.1 + p.2 • leftTurn (deriv (D j) p.1)

/-- The lines across a curve move smoothly. -/
theorem contDiff_bandChart (j : Fin n) : ContDiff ℝ ∞ (bandChart D j) :=
  ((D.contDiff j).comp contDiff_fst).add (contDiff_snd.smul ((contDiff_leftTurn.comp
    (contDiff_infty_iff_deriv.1 (D.contDiff j)).2).comp contDiff_fst))

/-- The lines across a curve are coordinates near the curve. -/
theorem isLocalDiffeomorphAt_bandChart (j : Fin n) (s : ℝ) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ)
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (bandChart D j) (s, 0) := by
  obtain ⟨A, -, hA⟩ := exists_hasStrictFDerivAt D j s
  exact Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (.of_forall fun _ => (contDiff_bandChart j).contDiffAt) hA.hasFDerivAt A.bijective

/-- **The colours near a curve** are told by the side of the curve. -/
theorem IsColouring.exists_bandChart (hc : IsColouring D c) {j : Fin n} {s₀ : ℝ}
    (hs : ∀ i t, D i t = D j s₀ → SameParam i j t s₀) : ∃ e : ℝ, e ≠ 0 ∧
      ∀ᶠ p in 𝓝 (s₀, (0 : ℝ)), ∃ a > 0, e * p.2 = a * colourSign D c (bandChart D j p) := by
  obtain ⟨ε, hε, h⟩ := exists_band D hs
  have h2 : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε
  have hoff : ∀ p : ℝ × ℝ, |p.1 - s₀| < ε → |p.2| < ε → p.2 ≠ 0 → ∀ i t, D i t ≠ bandChart D j p :=
    fun p h1 h2 h3 i t ht => h3 (h p.1 p.2 h1 h2 i t ht).1
  set y := bandChart D j (s₀, ε / 2) with hy
  have hy0 : ∀ i t, D i t ≠ y := hoff _ (by simpa using hε) h2 (half_pos hε).ne'
  have hcont : ContinuousAt (fun p : ℝ × ℝ => bandChart D j (p.1, ε / 2)) (s₀, 0) :=
    ((contDiff_bandChart j).continuous.comp (by fun_prop)).continuousAt
  refine ⟨colourSign D c y, ?_, ?_⟩
  · rw [colourSign_of_forall_ne hy0]
    split_ifs <;> norm_num
  · filter_upwards [hcont.eventually (hc.eventually_eq hy0),
      Metric.ball_mem_nhds (s₀, (0 : ℝ)) hε] with p hp hpε
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] at hpε
    have hb := fun {r r'} => hc.band (h p.1 · hpε.1) (r := r) (r' := r')
    rcases lt_trichotomy p.2 0 with h0 | h0 | h0
    · have h3 : -p.2 < ε := (neg_le_abs _).trans_lt hpε.2
      obtain ⟨h4, -, h5⟩ := hb (neg_pos.2 h0) h3 (half_pos hε) (half_lt_self hε)
      refine ⟨-p.2, neg_pos.2 h0, ?_⟩
      have h6 : c (bandChart D j p) = !c y := by
        rw [← hp]
        rw [h4, neg_smul, sub_neg_eq_add] at h5
        exact Bool.eq_not.2 h5.symm
      rw [colourSign_of_forall_ne hy0, colourSign_of_forall_ne (hoff p hpε.1 hpε.2 h0.ne), h6]
      rcases c y with _ | _ <;> simp
    · refine ⟨1, one_pos, ?_⟩
      rw [h0, bandChart, h0, zero_smul, add_zero, colourSign_apply, mul_zero, mul_zero]
    · have h3 : p.2 < ε := (le_abs_self _).trans_lt hpε.2
      refine ⟨p.2, h0, ?_⟩
      have h6 : c (bandChart D j p) = c y := by
        rw [← hp]
        exact (hb h0 h3 (half_pos hε) (half_lt_self hε)).1
      rw [colourSign_of_forall_ne hy0, colourSign_of_forall_ne (hoff p hpε.1 hpε.2 h0.ne'), h6,
        mul_comm]

/-- **Far away the plane has one colour.** -/
theorem IsColouring.exists_far (hc : IsColouring D c) {R : ℝ} (hR : 0 < R)
    (h : ∀ i t, ‖D i t‖ < R) : ∃ e : ℝ, e ≠ 0 ∧ ∀ x, R ≤ ‖x‖ → colourSign D c x = e := by
  have hoff : ∀ {x}, R ≤ ‖x‖ → ∀ i t, D i t ≠ x := fun hx i t ht => (h i t).not_ge (ht ▸ hx)
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast one_lt_two
  have hS := (isPathConnected_sphere hrank 0 zero_le_one).isConnected.isPreconnected.prod
    (isPreconnected_Ici (a := R))
  have hn : ∀ p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ici R, R ≤ ‖p.2 • p.1‖ := by
    rintro p ⟨h1, h2⟩
    rw [norm_smul, mem_sphere_zero_iff_norm.1 h1, mul_one]
    exact h2.trans (le_abs_self _)
  have hsm : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.2 • p.1 := by fun_prop
  have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => c (p.2 • p.1))
      (sphere 0 1 ×ˢ Ici R) := fun p hp =>
    ContinuousAt.continuousWithinAt (tendsto_nhds_of_eventually_eq
      (hsm.continuousAt.eventually (hc.eventually_eq (hoff (hn p hp)))))
  have hx : ∀ x : EuclideanSpace ℝ (Fin 2), R ≤ ‖x‖ →
      (‖x‖⁻¹ • x, ‖x‖) ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ici R ∧ ‖x‖ • ‖x‖⁻¹ • x = x :=
    fun x hx => by
      have h0 : ‖x‖ ≠ 0 := (hR.trans_le hx).ne'
      exact ⟨⟨by simp [norm_smul, h0], hx⟩, by rw [smul_smul, mul_inv_cancel₀ h0, one_smul]⟩
  set x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 R
  have hx₀ : R ≤ ‖x₀‖ := by
    rw [PiLp.norm_single]
    exact le_abs_self R
  refine ⟨colourSign D c x₀, ?_, fun x hxR => ?_⟩
  · rw [colourSign_of_forall_ne (hoff hx₀)]
    split_ifs <;> norm_num
  · have h1 := hS.constant hcont (hx x hxR).1 (hx x₀ hx₀).1
    dsimp only at h1
    rw [(hx x hxR).2, (hx x₀ hx₀).2] at h1
    rw [colourSign_of_forall_ne (hoff hxR), colourSign_of_forall_ne (hoff hx₀), h1]

namespace IsColumnChart

variable {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hφ : IsColumnChart φ)
include hφ

/-- The chart of the plane is smooth. -/
theorem contDiff_planeChart : ContDiff ℝ ∞ (planeChart φ) := by
  refine vertProjL.contDiff.comp ((contMDiff_iff_contDiff.1 hφ.isOrientedBall.1).comp
    (contDiff_euclidean.2 fun i => ?_))
  fin_cases i
  · exact contDiff_const
  · exact contDiff_fst
  · exact contDiff_snd

/-- The chart of the plane is a local diffeomorphism. -/
theorem isLocalDiffeomorph_planeChart : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ)
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (planeChart φ) := fun p => by
  obtain ⟨A, hA, -⟩ := hφ.exists_hasStrictFDerivAt_planeChart p
  exact Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (.of_forall fun _ => hφ.contDiff_planeChart.contDiffAt) hA.hasFDerivAt A.bijective

/-- The points over the chart of the plane lie in the chart of space. -/
theorem exists_eq_apply {x : EuclideanSpace ℝ (Fin 3)} {p : ℝ × ℝ}
    (h : vertProj x = planeChart φ p) : ∃ r : ℝ, x = φ !₂[r, p.1, p.2] := by
  obtain ⟨a, ha, hsh⟩ := hφ.exists_shift
  refine ⟨(x 2 - φ !₂[0, p.1, p.2] 2) / a, eq_of_vertProj_eq_of_apply_two_eq ?_ ?_⟩
  · rw [h, hφ.vertProj_apply]
    simp
  · have e : (!₂[(x 2 - φ !₂[0, p.1, p.2] 2) / a, p.1, p.2] : EuclideanSpace ℝ (Fin 3)) =
        !₂[0, p.1, p.2] + ((x 2 - φ !₂[0, p.1, p.2] 2) / a) • EuclideanSpace.single 0 1 := by
      ext k
      fin_cases k <;> simp
    rw [e, hsh]
    simp
    field_simp
    ring

end IsColumnChart

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {ι : Type*} {φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {σ : ι → ℝ}

/-- The charts of the plane do not overlap. -/
theorem IsChartSystem.eq_of_planeChart_eq (hφ : IsChartSystem K φ) {i j : ι} {p q : ℝ × ℝ}
    (h : planeChart (φ i) p = planeChart (φ j) q) : i = j ∧ p = q := by
  obtain rfl := hφ.eq_of_vertProj i j _ _ h
  exact ⟨rfl, (hφ.isCrossingChart i).injective_planeChart h⟩

/-- The function `U` on the plane has the signs of the colours and is regular on the diagram away
from the crossings, and the function `H` gives the height of the link over the diagram.  In the
middle parts of the charts both are the functions of the saddles, and far away they are constant. -/
structure IsPlaneBase (D : PlaneDiagram n)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (c : EuclideanSpace ℝ (Fin 2) → Bool)
    (φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (σ : ι → ℝ)
    (U H : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop where
  contDiff_level : ContDiff ℝ ∞ U
  contDiff_height : ContDiff ℝ ∞ H
  level_planeChart : ∀ i, ∀ p ∈ closedBall (0 : ℝ × ℝ) 2,
    U (planeChart (φ i) p) = σ i * chartLevel 0 p
  height_planeChart : ∀ i, ∀ p ∈ closedBall (0 : ℝ × ℝ) 2,
    H (planeChart (φ i) p) = φ i !₂[chartHeight p, p.1, p.2] 2
  exists_colourSign : ∀ x, ∃ a > 0, U x = a * colourSign D c x
  fderiv_ne_zero : ∀ j s, (∀ i, planeChart (φ i) 0 ≠ D j s) → fderiv ℝ U (D j s) ≠ 0
  height_apply : ∀ j s, D j s ∉ ⋃ i, planeChart (φ i) '' closedBall (0 : ℝ × ℝ) 2 →
    H (D j s) = K j s 2
  exists_far : ∃ R e : ℝ, e ≠ 0 ∧ ∀ x, R ≤ ‖x‖ → U x = e ∧ H x = 0

namespace IsColouredSystem

variable (h : IsColouredSystem D K c φ σ)
include h

/-- In a chart the equation of the diagonals has the signs of the colours. -/
theorem exists_colourSign_planeChart (i : ι) (p : ℝ × ℝ) :
    ∃ a > 0, σ i * chartLevel 0 p = a * colourSign D c (planeChart (φ i) p) := by
  have hi := h.isChartSystem.isCrossingChart i
  have e : σ i * chartLevel 0 p = 3 * (σ i * (p.2 ^ 2 - p.1 ^ 2)) := by
    rw [chartLevel]
    ring
  by_cases hp : p.1 ^ 2 = p.2 ^ 2
  · obtain ⟨j, t, ht⟩ := hi.exists_apply_eq h.isProjectionOf hp
    refine ⟨1, one_pos, ?_⟩
    rw [e, hp, ← ht, colourSign_apply]
    ring
  · have hoff : ∀ j t, D j t ≠ planeChart (φ i) p := fun j t ht =>
      hp (hi.sq_eq_sq h.isProjectionOf ht)
    have hσ : σ i ≠ 0 := fun h0 => by simpa [h0] using h.sq_eq_one i
    have h0 : σ i * (p.2 ^ 2 - p.1 ^ 2) ≠ 0 := mul_ne_zero hσ (sub_ne_zero.2 (Ne.symm hp))
    refine ⟨|σ i * chartLevel 0 p|, abs_pos.2 (by rw [e]; exact mul_ne_zero three_ne_zero h0), ?_⟩
    have hc := h.colour_iff i p hp
    rw [colourSign_of_forall_ne hoff]
    rcases h0.lt_or_gt with h1 | h1
    · rw [if_neg fun h2 => h1.not_gt (hc.1 h2), abs_of_neg (by rw [e]; linarith)]
      ring
    · rw [if_pos (hc.2 h1), abs_of_pos (by rw [e]; linarith), mul_one]

/-- The points of the diagram that are no crossings. -/
theorem sameParam_of_forall_ne {j : Fin n} {s : ℝ} (hs : ∀ i, planeChart (φ i) 0 ≠ D j s)
    (i : Fin n) (t : ℝ) (ht : D i t = D j s) : SameParam i j t s := by
  by_contra hne
  obtain ⟨a, ha⟩ := h.exists_vertProj_eq (D j s) ⟨i, j, t, s, ht, rfl, hne⟩
  rw [(h.isChartSystem.isCrossingChart a).vertProj_apply] at ha
  exact hs a ha

/-- The diagram and the middle parts of the charts are bounded. -/
theorem exists_norm_lt [Finite ι] : ∃ R > (0 : ℝ), (∀ i t, ‖D i t‖ < R) ∧
    ∀ i, ∀ p ∈ closedBall (0 : ℝ × ℝ) 2, ‖planeChart (φ i) p‖ < R := by
  have h1 : IsCompact (vertProjL '' K.carrier ∪ ⋃ i, planeChart (φ i) '' closedBall 0 2) :=
    (K.isCompact_carrier.image vertProjL.continuous).union (isCompact_iUnion fun i =>
      (isCompact_closedBall _ _).image
        (h.isChartSystem.isCrossingChart i).contDiff_planeChart.continuous)
  obtain ⟨R, hR, hs⟩ := h1.isBounded.subset_ball_lt 0 0
  refine ⟨R, hR, fun i t => mem_ball_zero_iff.1 (hs (Or.inl ⟨K i t, ?_, ?_⟩)), fun i p hp =>
    mem_ball_zero_iff.1 (hs (Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hp⟩)))⟩
  · exact mem_iUnion.2 ⟨i, mem_range_self t⟩
  · rw [vertProjL_apply, h.isProjectionOf.1]

/-- The middle parts of the charts are closed. -/
theorem isClosed_iUnion_planeChart [Finite ι] :
    IsClosed (⋃ i, planeChart (φ i) '' closedBall (0 : ℝ × ℝ) 2) :=
  isClosed_iUnion_of_finite fun i => ((isCompact_closedBall _ _).image
    (h.isChartSystem.isCrossingChart i).contDiff_planeChart.continuous).isClosed

/-- There is a function with the signs of the colours. -/
private theorem exists_level [Finite ι] : ∃ U : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ U ∧
    (∀ i, ∀ p ∈ closedBall (0 : ℝ × ℝ) 2, U (planeChart (φ i) p) = σ i * chartLevel 0 p) ∧
      (∀ x, ∃ a > 0, U x = a * colourSign D c x) ∧
        (∀ j s, (∀ i, planeChart (φ i) 0 ≠ D j s) → fderiv ℝ U (D j s) ≠ 0) ∧
          ∃ R e : ℝ, e ≠ 0 ∧ ∀ x, R ≤ ‖x‖ → U x = e := by
  obtain ⟨R, hR, hDR, hφR⟩ := h.exists_norm_lt
  obtain ⟨e, he, hfar⟩ := h.isColouring.exists_far hR hDR
  let Z : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | (∃ j s, D j s = x) ∧ ∀ i, planeChart (φ i) 0 ≠ x}
  let T : EuclideanSpace ℝ (Fin 2) → Set ℝ := fun x => {u | (∃ a > 0, u = a * colourSign D c x) ∧
    (∀ i, ∀ p ∈ closedBall (0 : ℝ × ℝ) 2, planeChart (φ i) p = x → u = σ i * chartLevel 0 p) ∧
      (R ≤ ‖x‖ → u = e)}
  have hT : ∀ x, Convex ℝ (T x) := fun x => by
    refine convex_iff_forall_pos.2 ?_
    rintro u ⟨⟨a, ha, hu⟩, hu1, hu2⟩ w ⟨⟨b, hb, hw⟩, hw1, hw2⟩ k l hk hl hkl
    refine ⟨⟨k * a + l * b, by positivity, ?_⟩, fun i p hp hx => ?_, fun hx => ?_⟩
    · rw [hu, hw, smul_eq_mul, smul_eq_mul]
      ring
    · rw [hu1 i p hp hx, hw1 i p hp hx, Convex.combo_self hkl]
    · rw [hu2 hx, hw2 hx, Convex.combo_self hkl]
  have hlt : ∀ {x : EuclideanSpace ℝ (Fin 2)}, ‖x‖ < R → ∀ᶠ y in 𝓝 x, ‖y‖ < R := fun hx =>
    continuous_norm.continuousAt.eventually_lt_const hx
  have hex := exists_contDiff_forall_mem_convex_of_local (t := T) (d := blackForms D c) (Z := Z) hT
    convex_blackForms ?_ fun x => ?_
  · obtain ⟨U, hU, hUT⟩ := hex
    refine ⟨U, hU, fun i p hp => (hUT _).1.2.1 i p hp rfl, fun x => (hUT x).1.1,
      fun j s hs h0 => ?_, R, e, he, fun x => (hUT x).1.2.2⟩
    have hl := (hUT (D j s)).2 ⟨⟨j, s, rfl⟩, hs⟩
    rw [h0] at hl
    rcases h.isColouring.hasBlackLeft_or (h.sameParam_of_forall_ne hs) with hb | hb
    · exact lt_irrefl _ (hl j s 1 rfl (by rwa [one_smul]))
    · exact lt_irrefl _ (hl j s (-1) rfl (by rwa [neg_one_smul]))
  · rintro _ ⟨⟨j, s, rfl⟩, -⟩ u ⟨⟨a, -, hu⟩, -⟩
    rw [hu, colourSign_apply, mul_zero]
    rfl
  by_cases hx : x ∈ ⋃ i, planeChart (φ i) '' closedBall (0 : ℝ × ℝ) 2
  · obtain ⟨i, p₀, hp₀, rfl⟩ := mem_iUnion.1 hx
    have hi := h.isChartSystem.isCrossingChart i
    have hex := exists_eventually_colourSign (D := D) (c := c) (Z := Z)
      (hi.isLocalDiffeomorph_planeChart p₀) (hi.contDiff_planeChart.differentiable (by simp))
      (contDiff_const.mul (contDiff_chartLevel 0)) (.of_forall fun p =>
        ⟨h.exists_colourSign_planeChart i p, fun hp h0 => ?_⟩)
    · obtain ⟨g, hg⟩ := hex
      refine ⟨g, ?_⟩
      filter_upwards [hg, hlt (hφR i p₀ hp₀)] with y ⟨h1, h2, h3, p, hp, hgp⟩ hyR
      refine ⟨h1, ⟨h2, fun j q _ hq => ?_, fun hy => absurd hyR hy.not_gt⟩, h3⟩
      obtain ⟨rfl, rfl⟩ := h.isChartSystem.eq_of_planeChart_eq (hq.trans hp.symm)
      exact hgp
    · obtain ⟨⟨j, s, hs⟩, hp0⟩ := hp
      have hd := ((contDiff_chartLevel 0).differentiable (by simp) p).hasFDerivAt.const_mul (σ i)
      rw [hd.fderiv, smul_eq_zero] at h0
      have hσ : σ i ≠ 0 := fun h0 => by simpa [h0] using h.sq_eq_one i
      have h1 := chartHeight_det_pos (s := 0) (p := p) (fun h1 => hp0 i (by rw [h1])) (by
        rw [chartLevel, hi.sq_eq_sq h.isProjectionOf hs]
        ring)
      rw [h0.resolve_left hσ] at h1
      simp at h1
  have hoff := h.isClosed_iUnion_planeChart.isOpen_compl.mem_nhds hx
  by_cases hxD : ∃ j s, D j s = x
  · obtain ⟨j, s, rfl⟩ := hxD
    obtain ⟨e', he', hb⟩ := h.isColouring.exists_bandChart (h.sameParam_of_forall_ne (j := j)
      (s := s) fun i hi => hx (mem_iUnion.2 ⟨i, 0, by simp, hi⟩))
    have h0 : bandChart D j (s, 0) = D j s := by simp [bandChart]
    have hex := exists_eventually_colourSign (D := D) (c := c) (Z := Z)
      (isLocalDiffeomorphAt_bandChart j s) ((contDiff_bandChart j).differentiable (by simp))
      (contDiff_const.mul contDiff_snd) (hb.mono fun p hp => ⟨hp, fun _ h0 => ?_⟩)
    · rw [h0] at hex
      obtain ⟨g, hg⟩ := hex
      refine ⟨g, ?_⟩
      filter_upwards [hg, hlt (hDR j s), hoff] with y ⟨h1, h2, h3, _⟩ hyR hy
      exact ⟨h1, ⟨h2, fun i p hp hpy => (hy (mem_iUnion.2 ⟨i, p, hp, hpy⟩)).elim,
        fun hy => absurd hyR hy.not_gt⟩, h3⟩
    · have hd := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul e'
      rw [hd.fderiv, smul_eq_zero] at h0
      have h1 := congrArg (fun l : ℝ × ℝ →L[ℝ] ℝ => l (0, 1)) (h0.resolve_left he')
      simp at h1
  · push Not at hxD
    refine ⟨fun _ => colourSign D c x, ?_⟩
    filter_upwards [hoff, h.isColouring.eventually_eq hxD,
      (isClosed_diagram D).isOpen_compl.mem_nhds (by rintro ⟨i, t, ht⟩; exact hxD i t ht)]
      with y hy hcy hyD
    have hyx : colourSign D c x = colourSign D c y := by
      rw [colourSign_of_forall_ne hxD, colourSign_of_forall_ne fun i t ht => hyD ⟨i, t, ht⟩, hcy]
    exact ⟨contDiffAt_const, ⟨⟨1, one_pos, by rw [one_mul, hyx]⟩,
      fun i p hp hpy => (hy (mem_iUnion.2 ⟨i, p, hp, hpy⟩)).elim, fun hyR => by
        rw [hyx, hfar y hyR]⟩, fun hyZ => absurd hyZ.1 hyD⟩

/-- Outside the balls the link has the height of the saddles. -/
theorem apply_eq_of_notMem {i : ι} {j : Fin n} {s : ℝ} {p : ℝ × ℝ}
    (hp : p ∉ closedBall (0 : ℝ × ℝ) 2) (hs : D j s = planeChart (φ i) p) :
    K j s = φ i !₂[chartHeight p, p.1, p.2] := by
  obtain ⟨q, hq, rfl, hK⟩ := (h.isChartSystem.isCrossingChart i).exists_mem_longArcs
    h.isProjectionOf hs
  have hq1 : 1 ≤ ‖q‖ := by
    by_contra h1
    refine hp (mem_closedBall_zero_iff.2 ?_)
    have h2 := fun k => (PiLp.norm_apply_le q k).trans (not_le.1 h1).le
    exact (max_le (h2 1) (h2 2)).trans one_le_two
  have h1 := ((turnEquation_one_eq_zero_iff 0 q).1 ((turnEquation_eq_zero_iff_of_one_le 1 0 hq1).2
    ((turnEquation_eq_zero_iff_of_one_le 2 0 hq1).1 hq))).1
  rw [hK, ← h1]
  congr 1
  ext k
  fin_cases k <;> rfl

/-- There is a function with the height of the link. -/
private theorem exists_height [Finite ι] : ∃ H : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ H ∧
    (∀ i, ∀ p ∈ closedBall (0 : ℝ × ℝ) 2,
      H (planeChart (φ i) p) = φ i !₂[chartHeight p, p.1, p.2] 2) ∧
      (∀ j s, D j s ∉ ⋃ i, planeChart (φ i) '' closedBall (0 : ℝ × ℝ) 2 → H (D j s) = K j s 2) ∧
        ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → H x = 0 := by
  obtain ⟨R, -, hDR, hφR⟩ := h.exists_norm_lt
  set B := ⋃ i, planeChart (φ i) '' closedBall (0 : ℝ × ℝ) 2 with hB
  let T : EuclideanSpace ℝ (Fin 2) → Set ℝ := fun x =>
    {u | (∀ i, ∀ p ∈ closedBall (0 : ℝ × ℝ) 2, planeChart (φ i) p = x →
      u = φ i !₂[chartHeight p, p.1, p.2] 2) ∧ (∀ j s, D j s = x → x ∉ B → u = K j s 2) ∧
        (R ≤ ‖x‖ → u = 0)}
  have hT : ∀ x, Convex ℝ (T x) := fun x => by
    refine convex_iff_forall_pos.2 ?_
    rintro u ⟨hu1, hu2, hu3⟩ w ⟨hw1, hw2, hw3⟩ k l hk hl hkl
    refine ⟨fun i p hp hx => ?_, fun j s hs hx => ?_, fun hx => ?_⟩
    · rw [hu1 i p hp hx, hw1 i p hp hx, Convex.combo_self hkl]
    · rw [hu2 j s hs hx, hw2 j s hs hx, Convex.combo_self hkl]
    · rw [hu3 hx, hw3 hx, Convex.combo_self hkl]
  have hlt : ∀ {x : EuclideanSpace ℝ (Fin 2)}, ‖x‖ < R → ∀ᶠ y in 𝓝 x, ‖y‖ < R := fun hx =>
    continuous_norm.continuousAt.eventually_lt_const hx
  have hex := exists_contDiff_forall_mem_convex_of_local (t := T) (d := fun _ => univ) (Z := ∅) hT
    (fun _ => convex_univ) (fun _ hx => hx.elim) fun x => ?_
  · obtain ⟨H, hH, hHT⟩ := hex
    exact ⟨H, hH, fun i p hp => (hHT _).1.1 i p hp rfl, fun j s hs => (hHT _).1.2.1 j s rfl hs,
      R, fun x => (hHT x).1.2.2⟩
  by_cases hx : x ∈ B
  · obtain ⟨i, p₀, hp₀, rfl⟩ := mem_iUnion.1 hx
    have hi := h.isChartSystem.isCrossingChart i
    have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => φ i !₂[chartHeight p, p.1, p.2] 2 := by
      refine (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp
        ((contMDiff_iff_contDiff.1 hi.isOrientedBall.1).comp (contDiff_euclidean.2 fun k => ?_))
      fin_cases k
      · exact contDiff_chartHeight
      · exact contDiff_fst
      · exact contDiff_snd
    obtain ⟨g, hg⟩ := Manifold.exists_comp_eventuallyEq (hi.isLocalDiffeomorph_planeChart p₀) hf
      univ_mem
    refine ⟨g, ?_⟩
    filter_upwards [hg, hlt (hφR i p₀ hp₀)] with y ⟨h1, p, _, hp, hgp⟩ hyR
    have hgp := hgp.self_of_nhds
    rw [Function.comp_apply, hp] at hgp
    refine ⟨h1, ⟨fun j q _ hq => ?_, fun j s hs hy => ?_, fun hy => absurd hyR hy.not_gt⟩,
      fun _ => mem_univ _⟩
    · obtain ⟨rfl, rfl⟩ := h.isChartSystem.eq_of_planeChart_eq (hq.trans hp.symm)
      exact hgp
    · rw [hgp, h.apply_eq_of_notMem (fun hp' => hy (mem_iUnion.2 ⟨i, p, hp', hp⟩))
        (hs.trans hp.symm)]
  have hoff := h.isClosed_iUnion_planeChart.isOpen_compl.mem_nhds hx
  by_cases hxD : ∃ j s, D j s = x
  · obtain ⟨j, s, rfl⟩ := hxD
    obtain ⟨ε, hε, hb⟩ := exists_band D (h.sameParam_of_forall_ne (j := j) (s := s)
      fun i hi => hx (mem_iUnion.2 ⟨i, 0, by simp, hi⟩))
    have h0 : bandChart D j (s, 0) = D j s := by simp [bandChart]
    have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => K j p.1 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp ((K.contDiff j).comp contDiff_fst)
    obtain ⟨g, hg⟩ := Manifold.exists_comp_eventuallyEq (isLocalDiffeomorphAt_bandChart j s) hf
      (Metric.ball_mem_nhds _ hε)
    rw [h0] at hg
    refine ⟨g, ?_⟩
    filter_upwards [hg, hlt (hDR j s), hoff] with y ⟨h1, p, hpε, hp, hgp⟩ hyR hy
    have hgp := hgp.self_of_nhds
    rw [Function.comp_apply, hp] at hgp
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] at hpε
    refine ⟨h1, ⟨fun i p hp hpy => (hy (mem_iUnion.2 ⟨i, p, hp, hpy⟩)).elim, fun i t ht _ => ?_,
      fun hy => absurd hyR hy.not_gt⟩, fun _ => mem_univ _⟩
    rw [hgp, PlaneDiagram.link_apply_eq_of_sameParam K
      (hb p.1 p.2 hpε.1 hpε.2 i t (ht.trans hp.symm)).2]
  · push Not at hxD
    refine ⟨fun _ => 0, ?_⟩
    filter_upwards [hoff,
      (isClosed_diagram D).isOpen_compl.mem_nhds (by rintro ⟨i, t, ht⟩; exact hxD i t ht)]
      with y hy hyD
    exact ⟨contDiffAt_const, ⟨fun i p hp hpy => (hy (mem_iUnion.2 ⟨i, p, hp, hpy⟩)).elim,
      fun j s hs _ => (hyD ⟨j, s, hs⟩).elim, fun _ => rfl⟩, fun _ => mem_univ _⟩

/-- **Functions on the plane** with the signs of the colours and the height of the link. -/
theorem exists_isPlaneBase [Finite ι] : ∃ U H, IsPlaneBase D K c φ σ U H := by
  obtain ⟨U, hU, hUp, hUc, hUd, R, e, he, hR⟩ := h.exists_level
  obtain ⟨H, hH, hHp, hHK, R', hR'⟩ := h.exists_height
  exact ⟨U, H, hU, hH, hUp, hHp, hUc, hUd, hHK, max R R', e, he, fun x hx =>
    ⟨hR x ((le_max_left _ _).trans hx), hR' x ((le_max_right _ _).trans hx)⟩⟩

end IsColouredSystem

end FurtherProofs.SingularCube
