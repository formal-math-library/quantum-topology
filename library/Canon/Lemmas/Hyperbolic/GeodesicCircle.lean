/-
The hyperbolic circles.
-/
import Canon.Lemmas.Hyperbolic.HyperbolicLine
import Canon.Lemmas.Hyperbolic.QuotientLoops
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Hyperbolic circles

The hyperbolic line `U¹` divided by the group of the powers of the dilation by `exp L` is the
hyperbolic circle of length `L > 0`, a closed hyperbolic manifold of dimension 1. At each of its
points a loop of length `L` is not contractible, and stretching maps the circle of length `L`
onto the circle of length `L'` with the constant factor `L' / L` on hyperbolic lengths.

## Main definitions and results

* `Hyperbolic.GeodesicCircle.hypStructure hL`: the structure of the circle of length `L`.
* `Hyperbolic.GeodesicCircle.exists_loop`: the loop of length `L`.
* `Hyperbolic.GeodesicCircle.exists_charts_stretch`: the stretching map in charts.
-/

open Set Topology Filter Metric unitInterval
open scoped ENNReal ContDiff

noncomputable section

namespace Hyperbolic.GeodesicCircle

/-- The point of the hyperbolic line at the signed distance `u` from the point of height 1. -/
def linePoint (u : ℝ) : HalfSpaceModel 0 :=
  HalfSpaceModel.axisPoint 0 (Real.exp u) (Real.exp_pos u)

/-- The signed distance from the point of height 1. -/
def logHeight (p : HalfSpaceModel 0) : ℝ :=
  Real.log p.height

theorem logHeight_linePoint (u : ℝ) : logHeight (linePoint u) = u := by
  rw [logHeight, linePoint, HalfSpaceModel.height_axisPoint, Real.log_exp]

theorem edist_eq (p q : HalfSpaceModel 0) : edist p q = edist (logHeight p) (logHeight q) :=
  HalfSpaceModel.edist_eq_edist_log p q

theorem dist_eq (p q : HalfSpaceModel 0) : dist p q = |logHeight p - logHeight q| := by
  rw [← Real.dist_eq, dist_edist, dist_edist, edist_eq]

theorem ext_logHeight {p q : HalfSpaceModel 0} (h : logHeight p = logHeight q) : p = q :=
  dist_eq_zero.1 <| by rw [dist_eq, h, sub_self, abs_zero]

theorem linePoint_logHeight (p : HalfSpaceModel 0) : linePoint (logHeight p) = p :=
  ext_logHeight (logHeight_linePoint _)

theorem isometry_linePoint : Isometry linePoint :=
  Isometry.of_dist_eq fun u v => by
    rw [dist_eq, logHeight_linePoint, logHeight_linePoint, Real.dist_eq]

theorem isometry_logHeight : Isometry logHeight := fun p q => (edist_eq p q).symm

/-- The group of the powers of the translation by `L` of the hyperbolic line. -/
def group (L : ℝ) : Subgroup (HalfSpaceModel 0 ≃ᵢ HalfSpaceModel 0) :=
  Subgroup.zpowers (HalfSpaceModel.dilation (Real.exp L) (Real.exp_pos L))

theorem logHeight_zpow (L : ℝ) (k : ℤ) (p : HalfSpaceModel 0) :
    logHeight ((HalfSpaceModel.dilation (Real.exp L) (Real.exp_pos L) ^ k) p) =
      k * L + logHeight p := by
  set γ : HalfSpaceModel 0 ≃ᵢ HalfSpaceModel 0 :=
    HalfSpaceModel.dilation (Real.exp L) (Real.exp_pos L) with hγdef
  have h1 : ∀ q, logHeight (γ q) = L + logHeight q := fun q => by
    change Real.log ((Real.exp L • q.1) (Fin.last 0)) = _
    rw [PiLp.smul_apply, smul_eq_mul, Real.log_mul (Real.exp_ne_zero L) (ne_of_gt q.2),
      Real.log_exp]
    rfl
  induction k using Int.induction_on generalizing p with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, IsometryEquiv.mul_apply, ih, h1]
    push_cast
    ring
  | pred k ih =>
    rw [zpow_sub_one, IsometryEquiv.mul_apply, ih]
    have h2 := h1 (γ⁻¹ p)
    rw [IsometryEquiv.apply_inv_self] at h2
    push_cast at h2 ⊢
    linarith

theorem mem_group_iff {L : ℝ} {g : HalfSpaceModel 0 ≃ᵢ HalfSpaceModel 0} :
    g ∈ group L ↔ ∃ k : ℤ, ∀ p, logHeight (g p) = k * L + logHeight p := by
  refine ⟨fun hg => ?_, fun ⟨k, hk⟩ => ?_⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    exact ⟨k, logHeight_zpow L k⟩
  · exact Subgroup.mem_zpowers_iff.2 ⟨k, IsometryEquiv.ext fun p =>
      ext_logHeight ((logHeight_zpow L k p).trans (hk p).symm)⟩

variable {L L' : ℝ}

theorem free : ∀ g ∈ group L, ∀ p : HalfSpaceModel 0, g p = p → g = 1 := by
  intro g hg p hp
  obtain ⟨k, hk⟩ := mem_group_iff.1 hg
  have hk0 : (k : ℝ) * L = 0 := by
    have := hk p
    rw [hp] at this
    linarith
  exact IsometryEquiv.ext fun q => ext_logHeight (by rw [hk q, hk0, zero_add]; rfl)

theorem finite_setOf (hL : 0 < L) (c : HalfSpaceModel 0) (r : ℝ) :
    {g : HalfSpaceModel 0 ≃ᵢ HalfSpaceModel 0 |
      g ∈ group L ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite := by
  refine ((Set.finite_Icc (-⌈2 * r / L⌉) ⌈2 * r / L⌉).image
    fun k : ℤ => HalfSpaceModel.dilation (Real.exp L) (Real.exp_pos L) ^ k).subset ?_
  rintro g ⟨hg, _, ⟨q, hq, rfl⟩, hq'⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  refine ⟨k, ?_, rfl⟩
  rw [mem_closedBall, dist_eq] at hq hq'
  rw [logHeight_zpow] at hq'
  have habs : |(k : ℝ)| * L ≤ 2 * r := by
    rw [← abs_of_pos hL, ← abs_mul]
    have := abs_sub (k * L + logHeight q - logHeight c) (logHeight q - logHeight c)
    rw [show k * L + logHeight q - logHeight c - (logHeight q - logHeight c) = k * L by ring]
      at this
    linarith
  have h1 : |(k : ℝ)| ≤ (⌈2 * r / L⌉ : ℝ) :=
    ((le_div_iff₀ hL).2 habs).trans (Int.le_ceil _)
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  exact ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩

/-- The projection of the hyperbolic line onto the circle of length `L`. -/
def proj (L : ℝ) (u : ℝ) : QuotientManifold (group L) :=
  QuotientManifold.mk _ (linePoint u)

theorem proj_eq_proj_iff {u v : ℝ} : proj L u = proj L v ↔ ∃ k : ℤ, u = k * L + v := by
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ => ?_⟩
  · obtain ⟨⟨g, hg⟩, hgv⟩ := Quotient.exact h
    obtain ⟨k, hk⟩ := mem_group_iff.1 hg
    have hgv : g (linePoint v) = linePoint u := hgv
    exact ⟨k, by rw [← logHeight_linePoint u, ← hgv, hk, logHeight_linePoint]⟩
  · refine Quotient.sound ⟨⟨_, zpow_mem (Subgroup.mem_zpowers
      (HalfSpaceModel.dilation (Real.exp L) (Real.exp_pos L))) k⟩, ext_logHeight ?_⟩
    change logHeight ((HalfSpaceModel.dilation (Real.exp L) (Real.exp_pos L) ^ k)
      (linePoint v)) = _
    rw [logHeight_zpow, logHeight_linePoint, logHeight_linePoint, hk]

theorem continuous_proj : Continuous (proj L) :=
  continuous_quotient_mk'.comp isometry_linePoint.continuous

theorem proj_surjective : Function.Surjective (proj L) := by
  intro x
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  exact ⟨logHeight p, congrArg (QuotientManifold.mk _) (linePoint_logHeight p)⟩

theorem compactSpace (hL : 0 < L) : CompactSpace (QuotientManifold (group L)) := by
  refine ⟨?_⟩
  convert (isCompact_Icc (a := (0 : ℝ)) (b := L)).image (continuous_proj (L := L))
  refine (eq_univ_of_forall fun x => ?_).symm
  obtain ⟨u, rfl⟩ := proj_surjective x
  refine ⟨u - ⌊u / L⌋ * L, ⟨?_, ?_⟩, proj_eq_proj_iff.2 ⟨-⌊u / L⌋, by push_cast; ring⟩⟩
  · linarith [(le_div_iff₀ hL).1 (Int.floor_le (u / L))]
  · linarith [(div_lt_iff₀ hL).1 (Int.lt_floor_add_one (u / L))]

/-- The hyperbolic structure of the circle of length `L`. -/
def hypStructure (hL : 0 < L) : ManifoldStructure 1 (QuotientManifold (group L)) :=
  QuotientManifold.manifoldStructure (free (L := L)) (finite_setOf hL)

/-- A circle is connected. -/
theorem connectedSpace : ConnectedSpace (QuotientManifold (group L)) :=
  proj_surjective.connectedSpace continuous_proj

/-- At each point of the circle of length `L` some loop of length `L` is not contractible. -/
theorem exists_loop (hL : 0 < L) (x : QuotientManifold (group L)) :
    ∃ γ : Path x x, ¬ γ.Homotopic (Path.refl x) ∧
      eVariationOn (fun t => show (hypStructure hL).Metrized from γ t) univ =
        ENNReal.ofReal L := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  have h := logHeight_zpow L 1 p
  rw [zpow_one, Int.cast_one, one_mul] at h
  have hne : HalfSpaceModel.dilation (Real.exp L) (Real.exp_pos L) ≠
      (1 : HalfSpaceModel 0 ≃ᵢ HalfSpaceModel 0) := fun h1 => by
    rw [h1] at h
    have h3 : logHeight p = L + logHeight p := h
    linarith
  obtain ⟨γ, hγ, hlen⟩ := QuotientManifold.exists_loop (free (L := L)) (finite_setOf hL)
    (Subgroup.mem_zpowers _) hne p
  refine ⟨γ, hγ, hlen.trans ?_⟩
  rw [edist_dist, dist_eq, h, sub_add_cancel_right, abs_neg, abs_of_pos hL]

/-- Around each parameter some chart of the circle sends `proj u` to `linePoint u`. -/
theorem exists_chart_proj (hL : 0 < L) (u : ℝ) :
    ∃ φ ∈ (hypStructure hL).atlas, proj L u ∈ φ.source ∧
      ∀ᶠ v in 𝓝 u, φ (proj L v) = linePoint v := by
  obtain ⟨φ, hφ, hs, hev⟩ :=
    QuotientManifold.exists_chart_mk (free (L := L)) (finite_setOf hL) (linePoint u)
  exact ⟨φ, hφ, hs, isometry_linePoint.continuous.continuousAt.eventually hev⟩

/-- Near each parameter the distance in the circle is that of the parameters. -/
theorem eventually_pathEDist_proj (hL : 0 < L) (u : ℝ) :
    ∀ᶠ v in 𝓝 u, (hypStructure hL).pathEDist (proj L u) (proj L v) = edist u v := by
  obtain ⟨φ, hφ, hs, hev⟩ := exists_chart_proj hL u
  obtain ⟨W, hW, -, heq⟩ := (hypStructure hL).exists_mem_nhds_pathEDist_eq hφ hs
  filter_upwards [hev, continuous_proj.continuousAt.preimage_mem_nhds hW] with v hv hvW
  rw [heq _ (mem_of_mem_nhds hW) _ hvW, hev.self_of_nhds, hv]
  exact isometry_linePoint.edist_eq u v

section Stretch

/-- The stretching of the hyperbolic line by the factor `s` in the distance from the point of
height 1. -/
def stretchLine (s : ℝ) (p : HalfSpaceModel 0) : HalfSpaceModel 0 :=
  linePoint (s * logHeight p)

/-- The stretching map from the circle of length `L` to the circle of length `L'`. -/
def stretch (hL : L ≠ 0) (L' : ℝ) : QuotientManifold (group L) → QuotientManifold (group L') :=
  Quotient.lift (fun p => proj L' (L' / L * logHeight p)) fun p q hpq => by
    obtain ⟨⟨g, hg⟩, hgq⟩ := hpq
    obtain ⟨k, hk⟩ := mem_group_iff.1 hg
    have hgq : g q = p := hgq
    refine proj_eq_proj_iff.2 ⟨k, ?_⟩
    rw [← hgq, hk, mul_add, ← mul_assoc, mul_comm (L' / L) (k : ℝ), mul_assoc,
      div_mul_cancel₀ L' hL]

theorem stretch_proj (hL : L ≠ 0) (u : ℝ) : stretch hL L' (proj L u) = proj L' (L' / L * u) := by
  change proj L' (L' / L * logHeight (linePoint u)) = _
  rw [logHeight_linePoint]

theorem continuous_stretch (hL : L ≠ 0) : Continuous (stretch hL L') :=
  (continuous_proj.comp (continuous_const.mul isometry_logHeight.continuous)).quotient_lift _

theorem stretch_stretch (hL : L ≠ 0) (hL' : L' ≠ 0) (x : QuotientManifold (group L)) :
    stretch hL' L (stretch hL L' x) = x := by
  obtain ⟨u, rfl⟩ := proj_surjective x
  rw [stretch_proj, stretch_proj]
  congr 1
  field_simp

/-- The stretching homeomorphism between two circles. -/
def stretchHomeomorph (hL : L ≠ 0) (hL' : L' ≠ 0) :
    QuotientManifold (group L) ≃ₜ QuotientManifold (group L') where
  toFun := stretch hL L'
  invFun := stretch hL' L
  left_inv := stretch_stretch hL hL'
  right_inv := stretch_stretch hL' hL
  continuous_toFun := continuous_stretch hL
  continuous_invFun := continuous_stretch hL'

/-- The stretching map read in the charts has the derivative `L' / L` in the hyperbolic
lengths `‖v‖ / height` of tangent vectors. -/
theorem exists_charts_stretch (hL : 0 < L) (hL' : 0 < L') (x : QuotientManifold (group L)) :
    ∃ (φ : OpenPartialHomeomorph (QuotientManifold (group L)) (HalfSpaceModel 0))
      (ψ : OpenPartialHomeomorph (QuotientManifold (group L')) (HalfSpaceModel 0))
      (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      φ ∈ (hypStructure hL).atlas ∧ ψ ∈ (hypStructure hL').atlas ∧
      x ∈ φ.source ∧ stretch hL.ne' L' x ∈ ψ.source ∧
      Function.extend Subtype.val (fun p => (ψ (stretch hL.ne' L' (φ.symm p))).1) 0 =ᶠ[𝓝 (φ x).1]
        F ∧
      ContDiffAt ℝ ∞ F (φ x).1 ∧
      ∀ v, ‖fderiv ℝ F (φ x).1 v‖ / (ψ (stretch hL.ne' L' x)).height =
        L' / L * (‖v‖ / (φ x).height) := by
  obtain ⟨u, rfl⟩ := proj_surjective x
  set s := L' / L with hs_def
  have hs : 0 < s := div_pos hL' hL
  obtain ⟨φ, hφ, hφu, hevφ⟩ : ∃ φ : OpenPartialHomeomorph (QuotientManifold (group L))
      (HalfSpaceModel 0), φ ∈ (hypStructure hL).atlas ∧ proj L u ∈ φ.source ∧
        ∀ᶠ v in 𝓝 u, φ (proj L v) = linePoint v := exists_chart_proj hL u
  obtain ⟨ψ, hψ, hψu, hevψ⟩ : ∃ ψ : OpenPartialHomeomorph (QuotientManifold (group L'))
      (HalfSpaceModel 0), ψ ∈ (hypStructure hL').atlas ∧ proj L' (s * u) ∈ ψ.source ∧
        ∀ᶠ v in 𝓝 (s * u), ψ (proj L' v) = linePoint v := exists_chart_proj hL' (s * u)
  have hφp : φ (proj L u) = linePoint u := hevφ.self_of_nhds
  have hψp : ψ (proj L' (s * u)) = linePoint (s * u) := hevψ.self_of_nhds
  let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun v =>
    (v (Fin.last 0)) ^ s • EuclideanSpace.single (Fin.last 0) (1 : ℝ)
  have hcoord : ∀ w : ℝ, (linePoint w).1 =
      Real.exp w • EuclideanSpace.single (Fin.last 0) (1 : ℝ) := fun w => by
    ext i
    obtain rfl : i = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
    change (linePoint w).height = _
    simp [linePoint, HalfSpaceModel.height_axisPoint]
  have hread : Function.extend Subtype.val
      (fun p => (ψ (stretch hL.ne' L' (φ.symm p))).1) 0 =ᶠ[𝓝 (φ (proj L u)).1] F := by
    rw [← HalfSpaceModel.isOpenEmbedding_val.map_nhds_eq (φ (proj L u)), EventuallyEq,
      eventually_map]
    rw [hφp]
    have hev : ∀ᶠ p : HalfSpaceModel 0 in 𝓝 (linePoint u),
        φ (proj L (logHeight p)) = linePoint (logHeight p) ∧
          proj L (logHeight p) ∈ φ.source ∧
          ψ (proj L' (s * logHeight p)) = linePoint (s * logHeight p) := by
      have hc : Tendsto logHeight (𝓝 (linePoint u)) (𝓝 u) := by
        have := isometry_logHeight.continuous.tendsto (linePoint u)
        rwa [logHeight_linePoint] at this
      exact (hc.eventually hevφ).and ((hc.eventually
        (continuous_proj.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hφu))).and
        ((((continuous_const.mul continuous_id).tendsto u).comp hc).eventually hevψ))
    filter_upwards [hev] with p ⟨h1, h2, h3⟩
    rw [Subtype.val_injective.extend_apply]
    have h4 : φ.symm p = proj L (logHeight p) := by
      exact (congrArg φ.symm (h1.trans (linePoint_logHeight p))).symm.trans (φ.left_inv h2)
    have hp : 0 < HalfSpaceModel.height p := p.2
    rw [h4, stretch_proj, ← hs_def, h3, hcoord]
    change _ = (HalfSpaceModel.height p) ^ s • EuclideanSpace.single (Fin.last 0) (1 : ℝ)
    rw [Real.rpow_def_of_pos hp, mul_comm (Real.log _)]
    rfl
  have hz : (φ (proj L u)).1 = Real.exp u • EuclideanSpace.single (Fin.last 0) (1 : ℝ) :=
    by rw [hφp, hcoord]
  have hz0 : (φ (proj L u)).1 (Fin.last 0) = Real.exp u := by
    rw [hz]
    simp
  have hF : HasFDerivAt F (((s * Real.exp u ^ (s - 1)) •
      (EuclideanSpace.proj (Fin.last 0) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single (Fin.last 0) (1 : ℝ))) ((φ (proj L u)).1) := by
    have h1 := (EuclideanSpace.proj (Fin.last 0) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
      (x := (φ (proj L u)).1)
    have h2 := h1.rpow_const (p := s) (Or.inl <| by
      change (φ (proj L u)).1 (Fin.last 0) ≠ 0
      rw [hz0]
      exact Real.exp_ne_zero u)
    simp only [PiLp.proj_apply, hz0] at h2
    exact h2.smul_const (EuclideanSpace.single (Fin.last 0) (1 : ℝ))
  refine ⟨φ, ψ, F, hφ, hψ, hφu, by rw [stretch_proj]; exact hψu, hread, ?_, fun v => ?_⟩
  · refine ContDiffAt.smul (ContDiffAt.rpow_const_of_ne ?_ ?_) contDiffAt_const
    · exact (EuclideanSpace.proj (Fin.last 0)
        : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.contDiffAt
    · rw [hz0]
      exact Real.exp_ne_zero u
  · rw [hF.fderiv, stretch_proj]
    change _ / (ψ (proj L' (s * u))).1 (Fin.last 0) = s * (_ / (φ (proj L u)).1 (Fin.last 0))
    rw [hψp, hz0, hcoord]
    have hv : ‖v‖ = |v (Fin.last 0)| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      rfl
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, PiLp.proj_apply,
      smul_eq_mul, PiLp.smul_apply, PiLp.single_apply, if_true, mul_one, norm_smul, hv,
      PiLp.norm_single, norm_one, Real.norm_eq_abs]
    rw [abs_mul, abs_of_pos (mul_pos hs (Real.rpow_pos_of_pos (Real.exp_pos u) _)),
      Real.rpow_sub (Real.exp_pos u), Real.rpow_one, ← Real.exp_mul, mul_comm u s]
    field_simp

end Stretch

end Hyperbolic.GeodesicCircle

end
