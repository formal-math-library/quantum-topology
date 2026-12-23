/-
Compression of a surface of Euclidean three-space along a disc, in product coordinates.
-/
import Canon.Lemmas.Knot.ChartNormal
import Canon.Lemmas.Knot.SurfaceLocal
import Canon.Lemmas.Knot.SeifertLevelSet
import Canon.Lemmas.Knot.SeifertNormal
import Canon.Lemmas.Knot.Spanning
import Canon.Lemmas.Topology.BruschlinskySurgery
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Compression of a surface along a disc

Let `F` be a compact smooth surface of `ℝ³` with boundary curve `C` and a continuous unit normal,
and suppose that in a slab `|x - a| < ε`, inside an open union `U` of lines parallel to the
first axis, `F` is a cylinder `g = 0` over a closed plane curve that bounds a disc `g ≤ 0` of the
plane `x = a`.  The compression of `F` along this disc replaces the band `|x - a| ≤ δ` of the
cylinder by two caps: in the slab the new surface is the zero set of `g + M β(x - a)`, where `β`
is a bump that vanishes for `|t| ≥ δ` and `M β(0)` exceeds `-g` on the disc, so that the new
surface has no point on the plane `x = a` over the disc.

## Main definitions

* `Knot.levelBump δ`: the bump `t ↦ expNegInvGlue (δ² - t²)` of the level coordinate.

## Main results

* `Knot.exists_compression`: the compressed surface is compact, smooth with the same boundary
  curve, has a continuous unit normal, agrees with `F` off the piece `|x - a| ≤ δ`, `g ≤ 0` of
  `U`, has no point on the plane `x = a` in `U`, keeps the plane transverse, and its group of
  classes of maps to the circle is finitely generated of rank at most that of `F`.
* `Knot.compression_rank`, `Knot.compression_charts`, `Knot.compression_normal`: the three parts
  of the proof, for any set that is `F` off the piece and the zero set of `g + M β(x - a)` in
  the slab.
* `Knot.IsUnitNormal.exists_of_levelSet`: a unit normal of a surface extends over a part that
  is replaced by a regular level set.
* `Knot.exists_compression_levelSet`: the compressed set itself, with the half-width `δ` of the
  bump and the factor `M` named.
* `Knot.nonempty_homeomorph_cap`, `Knot.isNull_of_cap`: the caps are graphs over the disc,
  homeomorphic to it, so all their maps to the circle are null.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace Knot

/-! ### A bump of the level coordinate -/

/-- The bump `t ↦ expNegInvGlue (δ² - t²)`: a smooth even function which is positive for
`|t| < δ` and zero elsewhere, strictly decreasing on `[0, δ]`. -/
def levelBump (δ t : ℝ) : ℝ := expNegInvGlue (δ ^ 2 - t ^ 2)

/-- The bump is smooth. -/
theorem contDiff_levelBump (δ : ℝ) : ContDiff ℝ ∞ (levelBump δ) :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

/-- The bump is nowhere negative. -/
theorem levelBump_nonneg (δ t : ℝ) : 0 ≤ levelBump δ t := expNegInvGlue.nonneg _

/-- The bump is even. -/
theorem levelBump_neg (δ t : ℝ) : levelBump δ (-t) = levelBump δ t := by
  rw [levelBump, levelBump, neg_sq]

/-- The bump vanishes exactly off the open interval `|t| < δ`. -/
theorem levelBump_eq_zero_iff {δ t : ℝ} (hδ : 0 < δ) : levelBump δ t = 0 ↔ δ ≤ |t| := by
  rw [levelBump, expNegInvGlue.zero_iff_nonpos, sub_nonpos, ← sq_abs t,
    pow_le_pow_iff_left₀ hδ.le (abs_nonneg t) two_ne_zero]

/-- The bump is positive on the open interval `|t| < δ`. -/
theorem levelBump_pos {δ t : ℝ} (hδ : 0 < δ) (ht : |t| < δ) : 0 < levelBump δ t :=
  lt_of_le_of_ne (levelBump_nonneg δ t) fun h =>
    absurd ((levelBump_eq_zero_iff hδ).1 h.symm) (not_le.2 ht)

/-- The function `expNegInvGlue` is strictly increasing on the non-negative half-line. -/
theorem expNegInvGlue_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    expNegInvGlue x < expNegInvGlue y := by
  have hy : 0 < y := lt_of_le_of_lt hx hxy
  rcases hx.eq_or_lt with rfl | hx'
  · rw [expNegInvGlue.zero]
    exact expNegInvGlue.pos_of_pos hy
  · simp only [expNegInvGlue, not_le.2 hx', not_le.2 hy, if_false]
    exact Real.exp_lt_exp.2 (neg_lt_neg ((inv_lt_inv₀ hy hx').2 hxy))

/-- The bump is strictly decreasing on `[0, δ]`. -/
theorem levelBump_lt {δ s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ δ) :
    levelBump δ t < levelBump δ s := by
  refine expNegInvGlue_lt ?_ ?_
  · nlinarith
  · nlinarith

/-- The derivative of the bump at a point of the open interval `|t| < δ`. -/
theorem hasDerivAt_levelBump {δ t : ℝ} (ht : t ^ 2 < δ ^ 2) :
    HasDerivAt (levelBump δ)
      (Real.exp (-(δ ^ 2 - t ^ 2)⁻¹) * (((δ ^ 2 - t ^ 2) ^ 2)⁻¹ * (-(2 * t)))) t := by
  have hpos : 0 < δ ^ 2 - t ^ 2 := sub_pos.2 ht
  have h1 : HasDerivAt (fun s : ℝ => δ ^ 2 - s ^ 2) (-(2 * t)) t := by
    have := ((hasDerivAt_id t).pow 2).const_sub (δ ^ 2)
    simpa using this
  have h2 : HasDerivAt (fun s : ℝ => -(δ ^ 2 - s ^ 2)⁻¹)
      (((δ ^ 2 - t ^ 2) ^ 2)⁻¹ * (-(2 * t))) t :=
    ((h1.inv hpos.ne').neg).congr_deriv (by ring)
  have h3 := h2.exp
  refine h3.congr_of_eventuallyEq ?_
  have hopen : ∀ᶠ s in nhds t, 0 < δ ^ 2 - s ^ 2 :=
    (continuous_const.sub (continuous_id.pow 2)).continuousAt.eventually (lt_mem_nhds hpos)
  filter_upwards [hopen] with s hs
  simp only [levelBump, expNegInvGlue, not_le.2 hs, if_false]

/-- The derivative of the bump does not vanish on the open interval `|t| < δ` off its centre. -/
theorem deriv_levelBump_ne_zero {δ t : ℝ} (ht0 : t ≠ 0) (ht : |t| < δ) :
    deriv (levelBump δ) t ≠ 0 := by
  have h2 : t ^ 2 < δ ^ 2 := by
    rw [← sq_abs t]
    exact pow_lt_pow_left₀ ht (abs_nonneg t) two_ne_zero
  rw [(hasDerivAt_levelBump h2).deriv]
  have hpos : 0 < δ ^ 2 - t ^ 2 := sub_pos.2 h2
  have h3 : ((δ ^ 2 - t ^ 2) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hpos.ne')
  exact mul_ne_zero (Real.exp_pos _).ne'
    (mul_ne_zero h3 (neg_ne_zero.2 (mul_ne_zero two_ne_zero ht0)))

/-- The derivative of the bump vanishes where the bump does. -/
theorem deriv_levelBump_eq_zero {δ t : ℝ} (h : levelBump δ t = 0) :
    deriv (levelBump δ) t = 0 := by
  have hmin : IsLocalMin (levelBump δ) t :=
    Filter.Eventually.of_forall fun s => by rw [h]; exact levelBump_nonneg δ s
  exact hmin.deriv_eq_zero


/-! ### Translations along the first axis -/

/-- The first coordinate of a point moved along the first axis. -/
theorem add_smul_single_apply_zero (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (p + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = p 0 + t := by
  simp

/-- The second coordinate of a point moved along the first axis. -/
theorem add_smul_single_apply_one (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (p + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1 = p 1 := by
  simp

/-- The third coordinate of a point moved along the first axis. -/
theorem add_smul_single_apply_two (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (p + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = p 2 := by
  simp

/-- The derivative of a function that does not depend on the first coordinate vanishes on the
first coordinate vector. -/
theorem fderiv_apply_single_eq_zero {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hginv : ∀ p q : EuclideanSpace ℝ (Fin 3), q 1 = p 1 → q 2 = p 2 → g q = g p)
    {p : EuclideanSpace ℝ (Fin 3)} (hd : DifferentiableAt ℝ g p) :
    fderiv ℝ g p (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => p + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add p
  have hd' : HasFDerivAt g (fderiv ℝ g p)
      (p + (0 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
    rw [zero_smul, add_zero]
    exact hd.hasFDerivAt
  have h2 := hd'.comp_hasDerivAt (0 : ℝ) h1
  have h3 : (g ∘ fun t : ℝ => p + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      fun _ => g p :=
    funext fun t => hginv p _ (add_smul_single_apply_one p t) (add_smul_single_apply_two p t)
  rw [h3] at h2
  exact h2.unique (hasDerivAt_const (0 : ℝ) (g p))

/-- The derivative of the bump of the first coordinate. -/
theorem hasFDerivAt_levelBump_comp (δ a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => levelBump δ (q 0 - a))
      (deriv (levelBump δ) (p 0 - a) •
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p := by
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 0 - a)
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.sub_const a
  have h2 : HasDerivAt (levelBump δ) (deriv (levelBump δ) (p 0 - a)) (p 0 - a) :=
    ((contDiff_levelBump δ).differentiable (by simp)).differentiableAt.hasDerivAt
  exact HasDerivAt.comp_hasFDerivAt (h₂ := levelBump δ) p h2 h1

/-- The derivative of a function of the form `g + M β(x - a)`, with `β` the bump. -/
theorem hasFDerivAt_add_levelBump {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hd : DifferentiableAt ℝ g p) (M δ a : ℝ) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => g q + M * levelBump δ (q 0 - a))
      (fderiv ℝ g p + (M * deriv (levelBump δ) (p 0 - a)) •
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p := by
  have h := hd.hasFDerivAt.add ((hasFDerivAt_levelBump_comp δ a p).const_mul M)
  rwa [smul_smul] at h

/-- The part `|x - a| ≤ δ` of a set of `ℝ³` that is a union of lines parallel to the first axis
is compact when its section by the plane `x = a` is. -/
theorem isCompact_slab {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hUinv : ∀ p q : EuclideanSpace ℝ (Fin 3), p ∈ U → q 1 = p 1 → q 2 = p 2 → q ∈ U)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hginv : ∀ p q : EuclideanSpace ℝ (Fin 3), q 1 = p 1 → q 2 = p 2 → g q = g p) {a : ℝ}
    (hK : IsCompact {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p ≤ 0}) (δ : ℝ) :
    IsCompact {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0} := by
  have hc : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      q.2 + q.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by fun_prop
  have himg : {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0} =
      (fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
        q.2 + q.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ''
        (Icc (-δ) δ ×ˢ {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p ≤ 0}) := by
    ext p
    constructor
    · rintro ⟨hpU, hpδ, hpg⟩
      refine ⟨(p 0 - a, p + (a - p 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)),
        ⟨abs_le.1 hpδ, ?_, ?_, ?_⟩, ?_⟩
      · exact hUinv p _ hpU (add_smul_single_apply_one p _) (add_smul_single_apply_two p _)
      · rw [add_smul_single_apply_zero]
        ring
      · rw [hginv p _ (add_smul_single_apply_one p _) (add_smul_single_apply_two p _)]
        exact hpg
      · change p + (a - p 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (p 0 - a) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = p
        rw [add_assoc, ← add_smul]
        simp
    · rintro ⟨⟨t, k⟩, ⟨ht, hkU, hka, hkg⟩, rfl⟩
      refine ⟨hUinv k _ hkU (add_smul_single_apply_one k t) (add_smul_single_apply_two k t), ?_, ?_⟩
      · change |(k + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 - a| ≤ δ
        rw [add_smul_single_apply_zero, hka, add_sub_cancel_left]
        exact abs_le.2 ht
      · change g (k + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ≤ 0
        rw [hginv k _ (add_smul_single_apply_one k t) (add_smul_single_apply_two k t)]
        exact hkg
  rw [himg]
  exact (isCompact_Icc.prod hK).image hc

/-! ### The caps -/

/-- The bump at a point `σ t` with `σ = ± 1`. -/
theorem levelBump_sign_mul {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (δ t : ℝ) :
    levelBump δ (σ * t) = levelBump δ t := by
  rcases hσ with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, levelBump_neg]

/-- **The caps of a compression are copies of the disc.**  Let `g` be a function on a union `U`
of lines parallel to the first axis which does not depend on the first coordinate.  Then the
graph `g + M β(x - a) = 0` over the part `g ≤ 0` of the plane `x = a` in `U`, on one side
`σ = ± 1` of the plane, is homeomorphic to that part of the plane, by the projection along the
first axis. -/
theorem nonempty_homeomorph_cap {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hUinv : ∀ p q : EuclideanSpace ℝ (Fin 3), p ∈ U → q 1 = p 1 → q 2 = p 2 → q ∈ U)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hginv : ∀ p q : EuclideanSpace ℝ (Fin 3), q 1 = p 1 → q 2 = p 2 → g q = g p)
    {a δ M σ : ℝ} (hδ : 0 < δ) (hM : 0 < M) (hσ : σ = 1 ∨ σ = -1)
    (hbig : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ U → p 0 = a → g p ≤ 0 →
      -g p < M * levelBump δ 0)
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD : D = {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ 0 ≤ σ * (p 0 - a) ∧ σ * (p 0 - a) ≤ δ ∧
      g p ≤ 0 ∧ g p + M * levelBump δ (p 0 - a) = 0})
    (hDc : IsCompact D) :
    Nonempty (↥D ≃ₜ ↥{p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p ≤ 0}) := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have : CompactSpace ↥D := isCompact_iff_compactSpace.1 hDc
  -- the points of the cap
  have hmem : ∀ p : ↥D, (p : EuclideanSpace ℝ (Fin 3)) ∈ U ∧
      0 ≤ σ * ((p : EuclideanSpace ℝ (Fin 3)) 0 - a) ∧
      σ * ((p : EuclideanSpace ℝ (Fin 3)) 0 - a) ≤ δ ∧ g p ≤ 0 ∧
      g p + M * levelBump δ (σ * ((p : EuclideanSpace ℝ (Fin 3)) 0 - a)) = 0 := by
    intro p
    have hp : (p : EuclideanSpace ℝ (Fin 3)) ∈ {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧
        0 ≤ σ * (p 0 - a) ∧ σ * (p 0 - a) ≤ δ ∧ g p ≤ 0 ∧
        g p + M * levelBump δ (p 0 - a) = 0} := hD ▸ p.2
    obtain ⟨h1, h2, h3, h4, h5⟩ := hp
    exact ⟨h1, h2, h3, h4, by rw [levelBump_sign_mul hσ]; exact h5⟩
  -- the projection to the plane
  let π : ↥D → ↥{p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p ≤ 0} := fun p =>
    ⟨(p : EuclideanSpace ℝ (Fin 3)) + (a - (p : EuclideanSpace ℝ (Fin 3)) 0) •
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
      hUinv _ _ (hmem p).1 (add_smul_single_apply_one _ _) (add_smul_single_apply_two _ _),
      by rw [add_smul_single_apply_zero]; ring,
      by
        rw [hginv _ _ (add_smul_single_apply_one _ _) (add_smul_single_apply_two _ _)]
        exact (hmem p).2.2.2.1⟩
  have hπc : Continuous π := by
    refine Continuous.subtype_mk ?_ _
    have h0 : Continuous fun p : ↥D => (p : EuclideanSpace ℝ (Fin 3)) 0 :=
      (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val
    exact continuous_subtype_val.add ((continuous_const.sub h0).smul continuous_const)
  have hπ1 : ∀ p : ↥D, ((π p : EuclideanSpace ℝ (Fin 3))) 1 = (p : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun p => add_smul_single_apply_one _ _
  have hπ2 : ∀ p : ↥D, ((π p : EuclideanSpace ℝ (Fin 3))) 2 = (p : EuclideanSpace ℝ (Fin 3)) 2 :=
    fun p => add_smul_single_apply_two _ _
  have hπinj : Function.Injective π := by
    intro p q hpq
    have h1 : (p : EuclideanSpace ℝ (Fin 3)) 1 = (q : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [← hπ1 p, ← hπ1 q, hpq]
    have h2 : (p : EuclideanSpace ℝ (Fin 3)) 2 = (q : EuclideanSpace ℝ (Fin 3)) 2 := by
      rw [← hπ2 p, ← hπ2 q, hpq]
    have hg : g q = g p := hginv _ _ h1.symm h2.symm
    obtain ⟨-, hp0, hpδ, -, hph⟩ := hmem p
    obtain ⟨-, hq0, hqδ, -, hqh⟩ := hmem q
    have hb : levelBump δ (σ * ((p : EuclideanSpace ℝ (Fin 3)) 0 - a)) =
        levelBump δ (σ * ((q : EuclideanSpace ℝ (Fin 3)) 0 - a)) := by
      rw [hg] at hqh
      have h3 : M * levelBump δ (σ * ((p : EuclideanSpace ℝ (Fin 3)) 0 - a)) =
          M * levelBump δ (σ * ((q : EuclideanSpace ℝ (Fin 3)) 0 - a)) := by linarith
      exact mul_left_cancel₀ hM.ne' h3
    have ht : σ * ((p : EuclideanSpace ℝ (Fin 3)) 0 - a) =
        σ * ((q : EuclideanSpace ℝ (Fin 3)) 0 - a) := by
      rcases lt_trichotomy (σ * ((p : EuclideanSpace ℝ (Fin 3)) 0 - a))
        (σ * ((q : EuclideanSpace ℝ (Fin 3)) 0 - a)) with h | h | h
      · exact absurd hb (ne_of_gt (levelBump_lt hp0 h hqδ))
      · exact h
      · exact absurd hb (ne_of_lt (levelBump_lt hq0 h hpδ))
    have h0 : (p : EuclideanSpace ℝ (Fin 3)) 0 = (q : EuclideanSpace ℝ (Fin 3)) 0 := by
      have := mul_left_cancel₀ hσ0 ht
      linarith
    apply Subtype.ext
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hπsurj : Function.Surjective π := by
    rintro ⟨k, hkU, hka, hkg⟩
    have hcont : ContinuousOn (fun t : ℝ => M * levelBump δ t) (Icc 0 δ) :=
      (continuous_const.mul (contDiff_levelBump δ).continuous).continuousOn
    have hend : levelBump δ δ = 0 := (levelBump_eq_zero_iff hδ).2 (le_abs_self δ)
    have hmemI : -g k ∈ Icc (M * levelBump δ δ) (M * levelBump δ 0) := by
      rw [hend, mul_zero]
      exact ⟨by linarith, (hbig k hkU hka hkg).le⟩
    obtain ⟨t, ht, htk⟩ := intermediate_value_Icc' hδ.le hcont hmemI
    have htk' : M * levelBump δ t = -g k := htk
    have hpU : k + (σ * t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ U :=
      hUinv k _ hkU (add_smul_single_apply_one k _) (add_smul_single_apply_two k _)
    have hpg : g (k + (σ * t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = g k :=
      hginv k _ (add_smul_single_apply_one k _) (add_smul_single_apply_two k _)
    have hp0 : (k + (σ * t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 - a = σ * t := by
      rw [add_smul_single_apply_zero, hka, add_sub_cancel_left]
    have hσt : σ * (σ * t) = t := by rw [← mul_assoc, hσσ, one_mul]
    have hpD : k + (σ * t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ D := by
      rw [hD]
      refine ⟨hpU, ?_, ?_, ?_, ?_⟩
      · rw [hp0, hσt]
        exact ht.1
      · rw [hp0, hσt]
        exact ht.2
      · rw [hpg]
        exact hkg
      · rw [hpg, hp0, levelBump_sign_mul hσ, htk']
        ring
    refine ⟨⟨_, hpD⟩, Subtype.ext ?_⟩
    change k + (σ * t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (a - (k + (σ * t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0) •
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = k
    rw [add_smul_single_apply_zero, hka, add_assoc, ← add_smul]
    simp
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective π ⟨hπinj, hπsurj⟩) hπc⟩

/-- **The caps of a compression are discs.**  Let `g` be a function on a union `U` of lines
parallel to the first axis which does not depend on the first coordinate, and let the part
`g ≤ 0` of the plane `x = a` in `U` be compact, with only null maps to the circle.  Then the
graph `g + M β(x - a) = 0` over this part, on one side `σ = ± 1` of the plane, has only null
maps to the circle: the projection along the first axis is a homeomorphism onto the part of the
plane. -/
theorem isNull_of_cap {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hUinv : ∀ p q : EuclideanSpace ℝ (Fin 3), p ∈ U → q 1 = p 1 → q 2 = p 2 → q ∈ U)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hginv : ∀ p q : EuclideanSpace ℝ (Fin 3), q 1 = p 1 → q 2 = p 2 → g q = g p)
    {a δ M σ : ℝ} (hδ : 0 < δ) (hM : 0 < M) (hσ : σ = 1 ∨ σ = -1)
    (hKnull : ∀ u : C(↥{p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p ≤ 0}, Circle),
      Bruschlinsky.IsNull u)
    (hbig : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ U → p 0 = a → g p ≤ 0 →
      -g p < M * levelBump δ 0)
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD : D = {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ 0 ≤ σ * (p 0 - a) ∧ σ * (p 0 - a) ≤ δ ∧
      g p ≤ 0 ∧ g p + M * levelBump δ (p 0 - a) = 0})
    (hDc : IsCompact D) (u : C(↥D, Circle)) : Bruschlinsky.IsNull u := by
  obtain ⟨e⟩ := nonempty_homeomorph_cap hUinv hginv hδ hM hσ hbig hD hDc
  have hu : u = (u.comp ⟨e.symm, e.symm.continuous⟩).comp ⟨e, e.continuous⟩ := by
    ext p
    simp
  rw [hu]
  exact (hKnull _).comp _

/-! ### Curves in a level set -/

/-- The derivative of a function that vanishes on the part of a set `S` in an open set `V`
vanishes on the velocity of every curve of `S` that starts at a point of `V`. -/
theorem fderiv_apply_eq_zero_of_curve {S V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} {f' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hS : ∀ q ∈ S, q ∈ V → f q = 0) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} (hγ : ∀ s, 0 ≤ s → γ s ∈ S) (hγV : γ 0 ∈ V)
    (hf : HasFDerivAt f f' (γ 0)) (hw : HasDerivWithinAt γ w (Ici 0) 0) : f' w = 0 := by
  have h1 : HasDerivWithinAt (f ∘ γ) (f' w) (Ici 0) 0 := hf.comp_hasDerivWithinAt (0 : ℝ) hw
  have hev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ici 0), γ s ∈ V :=
    hw.continuousWithinAt.eventually (hV.mem_nhds hγV)
  have h2 : (f ∘ γ) =ᶠ[nhdsWithin (0 : ℝ) (Ici 0)] fun _ => (0 : ℝ) := by
    filter_upwards [hev, self_mem_nhdsWithin] with s hs hs0
    exact hS _ (hγ s hs0) hs
  have h3 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (f' w) (Ici 0) 0 :=
    h1.congr_of_eventuallyEq h2.symm (by
      change (0 : ℝ) = f (γ 0)
      exact (hS _ (hγ 0 le_rfl) hγV).symm)
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h3 (hasDerivWithinAt_const _ _ _)

/-- A curve of a set `S` that starts in an open set `O` can be replaced by a curve with the
same starting point and velocity that stays in the part of `S` in `O`. -/
theorem exists_curve_of_mem_open {S T O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O)
    (hST : ∀ q ∈ S, q ∈ O → q ∈ T) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} (hγ : ∀ s, 0 ≤ s → γ s ∈ S) (hγO : γ 0 ∈ O)
    (hw : HasDerivWithinAt γ w (Ici 0) 0) :
    ∃ γ' : ℝ → EuclideanSpace ℝ (Fin 3), (∀ s, 0 ≤ s → γ' s ∈ T) ∧ γ' 0 = γ 0 ∧
      HasDerivWithinAt γ' w (Ici 0) 0 := by
  have hev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ici 0), γ s ∈ O :=
    hw.continuousWithinAt.eventually (hO.mem_nhds hγO)
  obtain ⟨s₀, hs₀, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (show (0 : ℝ) < 1 by norm_num)).1 hev
  have hs₀' : (0 : ℝ) < s₀ := hs₀
  refine ⟨fun s => γ (min s (s₀ / 2)), fun s hs => ?_, ?_, ?_⟩
  · have h1 : 0 ≤ min s (s₀ / 2) := le_min hs (by linarith)
    have h2 : min s (s₀ / 2) < s₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    exact hST _ (hγ _ h1) (hsub ⟨h1, h2⟩)
  · change γ (min 0 (s₀ / 2)) = γ 0
    rw [min_eq_left (by linarith)]
  · refine hw.congr_of_eventuallyEq ?_ ?_
    · have hmem : Iio (s₀ / 2) ∈ nhdsWithin (0 : ℝ) (Ici 0) :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
      filter_upwards [hmem] with s hs
      rw [min_eq_left (le_of_lt hs)]
    · rw [min_eq_left (by linarith)]

/-! ### Regularity of the compressed level set -/

/-- The function `g + M β(x - a)` is regular on its zero set, when `g` is regular on its zero
set, does not depend on the first coordinate, and `M β(0)` is larger than `-g` on the part
`g ≤ 0` of the plane `x = a`. -/
theorem fderiv_add_levelBump_ne_zero {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : ContDiffOn ℝ ∞ g U)
    (hginv : ∀ p q : EuclideanSpace ℝ (Fin 3), q 1 = p 1 → q 2 = p 2 → g q = g p)
    (hreg : ∀ p ∈ U, g p = 0 → fderiv ℝ g p ≠ 0) {a δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    (hbig : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ U → p 0 = a → g p ≤ 0 →
      -g p < M * levelBump δ 0)
    {p : EuclideanSpace ℝ (Fin 3)} (hpU : p ∈ U)
    (hp : g p + M * levelBump δ (p 0 - a) = 0) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) => g q + M * levelBump δ (q 0 - a)) p ≠ 0 := by
  have hd : DifferentiableAt ℝ g p :=
    (hg.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hpU)
  rw [(hasFDerivAt_add_levelBump hd M δ a).fderiv]
  by_cases hβ : levelBump δ (p 0 - a) = 0
  · have hg0 : g p = 0 := by
      rw [hβ, mul_zero, add_zero] at hp
      exact hp
    rw [deriv_levelBump_eq_zero hβ, mul_zero, zero_smul, add_zero]
    exact hreg p hpU hg0
  · have hlt : |p 0 - a| < δ := by
      by_contra hge
      exact hβ ((levelBump_eq_zero_iff hδ).2 (not_lt.1 hge))
    have hβpos : 0 < levelBump δ (p 0 - a) := levelBump_pos hδ hlt
    have hgneg : g p < 0 := by nlinarith [mul_pos hM hβpos]
    have hne : p 0 - a ≠ 0 := by
      intro h0
      have hlt' := hbig p hpU (sub_eq_zero.1 h0) hgneg.le
      rw [h0] at hp
      linarith
    intro hzero
    have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
      L (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) hzero
    simp only [add_apply, smul_apply,
      zero_apply] at h1
    rw [fderiv_apply_single_eq_zero hginv hd, zero_add] at h1
    have h2 : (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 1 := by simp
    rw [h2, smul_eq_mul, mul_one] at h1
    exact mul_ne_zero hM.ne' (deriv_levelBump_ne_zero hne hlt) h1

/-- The function `g + M β(x - a)` is smooth where `g` is. -/
theorem contDiffOn_add_levelBump {V : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : ContDiffOn ℝ ∞ g V) (M δ a : ℝ) :
    ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => g q + M * levelBump δ (q 0 - a)) V := by
  have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 0 - a := by fun_prop
  exact hg.add (contDiffOn_const.mul ((contDiff_levelBump δ).comp h1).contDiffOn)

/-! ### The unit normal of a regular level set -/

/-- The gradient of a function does not vanish where its derivative does not. -/
theorem gradient_ne_zero_of_fderiv_ne_zero {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : fderiv ℝ f p ≠ 0) : gradient f p ≠ 0 := by
  intro h
  apply hp
  rw [← toDual_gradient, h, map_zero]

/-- The normalised gradient of a function has length one where the derivative does not
vanish. -/
theorem norm_inv_norm_smul_gradient {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : fderiv ℝ f p ≠ 0) :
    ‖‖gradient f p‖⁻¹ • gradient f p‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (gradient_ne_zero_of_fderiv_ne_zero hp))]

/-- The normalised gradient of a smooth function on an open set is continuous at the points
where the derivative does not vanish. -/
theorem continuousAt_inv_norm_smul_gradient {V : Set (EuclideanSpace ℝ (Fin 3))}
    (hV : IsOpen V) {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiffOn ℝ ∞ f V)
    {p : EuclideanSpace ℝ (Fin 3)} (hpV : p ∈ V) (hp : fderiv ℝ f p ≠ 0) :
    ContinuousAt (fun q => ‖gradient f q‖⁻¹ • gradient f q) p := by
  have h1 : ContinuousAt (fderiv ℝ f) p :=
    (hf.continuousOn_fderiv_of_isOpen hV (by simp)).continuousAt (hV.mem_nhds hpV)
  have h2 : ContinuousAt (gradient f) p :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.continuousAt.comp h1
  exact (h2.norm.inv₀ (norm_ne_zero_iff.2 (gradient_ne_zero_of_fderiv_ne_zero hp))).smul h2

/-- The normalised gradient of a function that vanishes on the part of a set `S` in an open set
`V` is orthogonal to the velocity of every curve of `S` that starts at a point of `V`. -/
theorem inner_inv_norm_smul_gradient_eq_zero {S V : Set (EuclideanSpace ℝ (Fin 3))}
    (hV : IsOpen V) {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hS : ∀ q ∈ S, q ∈ V → f q = 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {w : EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ s, 0 ≤ s → γ s ∈ S) (hγV : γ 0 ∈ V) (hf : DifferentiableAt ℝ f (γ 0))
    (hw : HasDerivWithinAt γ w (Ici 0) 0) :
    inner ℝ (‖gradient f (γ 0)‖⁻¹ • gradient f (γ 0)) w = 0 := by
  rw [real_inner_smul_left, inner_gradient_left,
    fderiv_apply_eq_zero_of_curve hV hS hγ hγV hf.hasFDerivAt hw, mul_zero]

/-- At a point of a regular level set, a field of unit normals is the normalised gradient of the
defining function or its opposite. -/
theorem IsUnitNormal.eq_or_eq_neg_of_levelSet {S V : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : IsUnitNormal S ν)
    (hV : IsOpen V) {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiffOn ℝ ∞ f V)
    (hS : ∀ q ∈ V, (q ∈ S ↔ f q = 0)) {p : EuclideanSpace ℝ (Fin 3)} (hpV : p ∈ V)
    (hpS : p ∈ S) (hp : fderiv ℝ f p ≠ 0) :
    ν p = ‖gradient f p‖⁻¹ • gradient f p ∨ ν p = -(‖gradient f p‖⁻¹ • gradient f p) := by
  have hsurf : IsSurfaceAt S p := by
    refine isSurfaceAt_of_levelSet hV hpV (contMDiffOn_iff_contDiffOn.2 hf) ?_ ?_
    · rw [mfderiv_eq_fderiv]
      exact hp
    · ext q
      constructor
      · rintro ⟨hqS, hqV⟩
        exact ⟨(hS q hqV).1 hqS, hqV⟩
      · rintro ⟨hq0, hqV⟩
        exact ⟨(hS q hqV).2 hq0, hqV⟩
  have hd : DifferentiableAt ℝ f p :=
    (hf.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hpV)
  refine normal_eq_or_eq_neg (C := ∅) hpS (Or.inl hsurf) (norm_inv_norm_smul_gradient hp)
    (hν.norm_eq_one p hpS) (fun γ w hγ h0 hw => ?_) (fun γ w hγ h0 hw => ?_)
  · subst h0
    exact inner_inv_norm_smul_gradient_eq_zero hV (fun q hq hqV => (hS q hqV).1 hq) hγ hpV hd hw
  · subst h0
    exact hν.inner_eq_zero γ w hγ hw

/-- On a preconnected part of a regular level set, a field of unit normals is the normalised
gradient of the defining function up to one sign. -/
theorem IsUnitNormal.exists_sign_of_levelSet {S V Z : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : IsUnitNormal S ν)
    (hV : IsOpen V) {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiffOn ℝ ∞ f V)
    (hS : ∀ q ∈ V, (q ∈ S ↔ f q = 0)) (hZ : IsPreconnected Z) (hZV : Z ⊆ V) (hZS : Z ⊆ S)
    (hreg : ∀ q ∈ Z, fderiv ℝ f q ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ q ∈ Z, ν q = σ • (‖gradient f q‖⁻¹ • gradient f q) := by
  have hval : ∀ q ∈ Z, inner ℝ (ν q) (‖gradient f q‖⁻¹ • gradient f q) = 1 ∧
      ν q = ‖gradient f q‖⁻¹ • gradient f q ∨
      inner ℝ (ν q) (‖gradient f q‖⁻¹ • gradient f q) = -1 ∧
      ν q = -(‖gradient f q‖⁻¹ • gradient f q) := by
    intro q hq
    have h1 := norm_inv_norm_smul_gradient (hreg q hq)
    rcases hν.eq_or_eq_neg_of_levelSet hV hf hS (hZV hq) (hZS hq) (hreg q hq) with h | h
    · refine Or.inl ⟨?_, h⟩
      rw [h, real_inner_self_eq_norm_sq, h1, one_pow]
    · refine Or.inr ⟨?_, h⟩
      rw [h, inner_neg_left, real_inner_self_eq_norm_sq, h1, one_pow]
  have hcont : ContinuousOn (fun q => inner ℝ (ν q) (‖gradient f q‖⁻¹ • gradient f q)) Z :=
    fun q hq => ((hν.continuousOn.mono hZS) q hq).inner
      (continuousAt_inv_norm_smul_gradient hV hf (hZV hq) (hreg q hq)).continuousWithinAt
  have hmaps : MapsTo (fun q => inner ℝ (ν q) (‖gradient f q‖⁻¹ • gradient f q)) Z
      ({1, -1} : Set ℝ) := by
    intro q hq
    rcases hval q hq with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  rcases Z.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · exact ⟨1, Or.inl rfl, fun q hq => absurd hq (notMem_empty q)⟩
  · refine ⟨inner ℝ (ν q₀) (‖gradient f q₀‖⁻¹ • gradient f q₀), hmaps hq₀, fun q hq => ?_⟩
    rw [← hZ.constant_of_mapsTo (Set.toFinite ({1, -1} : Set ℝ)).isDiscrete hcont hmaps hq hq₀]
    rcases hval q hq with h | h
    · rw [h.1, one_smul]
      exact h.2
    · rw [h.1, neg_one_smul]
      exact h.2

/-- The part `|x - a| < ε` of a set of `ℝ³` that is a union of lines parallel to the first axis
is preconnected when its section by the plane `x = a` is. -/
theorem isPreconnected_slab {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hUinv : ∀ p q : EuclideanSpace ℝ (Fin 3), p ∈ U → q 1 = p 1 → q 2 = p 2 → q ∈ U)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hginv : ∀ p q : EuclideanSpace ℝ (Fin 3), q 1 = p 1 → q 2 = p 2 → g q = g p) {a : ℝ}
    (hZ : IsPreconnected {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p = 0}) (ε : ℝ) :
    IsPreconnected {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ |p 0 - a| < ε ∧ g p = 0} := by
  have hc : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      q.2 + q.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by fun_prop
  have himg : {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ |p 0 - a| < ε ∧ g p = 0} =
      (fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
        q.2 + q.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ''
        (Ioo (-ε) ε ×ˢ {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p = 0}) := by
    ext p
    constructor
    · rintro ⟨hpU, hpε, hpg⟩
      refine ⟨(p 0 - a, p + (a - p 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)),
        ⟨abs_lt.1 hpε, ?_, ?_, ?_⟩, ?_⟩
      · exact hUinv p _ hpU (add_smul_single_apply_one p _) (add_smul_single_apply_two p _)
      · rw [add_smul_single_apply_zero]
        ring
      · rw [hginv p _ (add_smul_single_apply_one p _) (add_smul_single_apply_two p _)]
        exact hpg
      · change p + (a - p 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (p 0 - a) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = p
        rw [add_assoc, ← add_smul]
        simp
    · rintro ⟨⟨t, k⟩, ⟨ht, hkU, hka, hkg⟩, rfl⟩
      refine ⟨hUinv k _ hkU (add_smul_single_apply_one k t) (add_smul_single_apply_two k t), ?_, ?_⟩
      · change |(k + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 - a| < ε
        rw [add_smul_single_apply_zero, hka, add_sub_cancel_left]
        exact abs_lt.2 ht
      · change g (k + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0
        rw [hginv k _ (add_smul_single_apply_one k t) (add_smul_single_apply_two k t)]
        exact hkg
  rw [himg]
  exact (isPreconnected_Ioo.prod hZ).image _ hc.continuousOn

/-- **Gluing a unit normal.**  Let the set `S'` agree with `S` off a closed set `B`, and be the
regular zero set of a smooth function `h` in an open set `V` that contains `B`.  If a field `ν`
of unit normals along `S` is, at the points of `S'` in `V` off `B`, the normalised gradient of
`h` up to one sign, then `S'` has a field of unit normals: that multiple of the normalised
gradient in `V`, and `ν` elsewhere. -/
theorem IsUnitNormal.exists_of_levelSet {S S' V B : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : IsUnitNormal S ν)
    (hV : IsOpen V) (hB : IsClosed B) (hBV : B ⊆ V) {h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hh : ContDiffOn ℝ ∞ h V) (hout : ∀ p, p ∉ B → (p ∈ S' ↔ p ∈ S))
    (hin : ∀ p ∈ V, (p ∈ S' ↔ h p = 0)) (hreg : ∀ p ∈ V, h p = 0 → fderiv ℝ h p ≠ 0)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hσν : ∀ p ∈ V, p ∈ S' → p ∉ B → ν p = σ • (‖gradient h p‖⁻¹ • gradient h p)) :
    ∃ ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsUnitNormal S' ν' := by
  classical
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  obtain ⟨ν', hν'V, hν'out⟩ : ∃ ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      (∀ p ∈ V, ν' p = σ • (‖gradient h p‖⁻¹ • gradient h p)) ∧ ∀ p, p ∉ V → ν' p = ν p :=
    ⟨fun p => if p ∈ V then σ • (‖gradient h p‖⁻¹ • gradient h p) else ν p,
      fun p hp => if_pos hp, fun p hp => if_neg hp⟩
  -- off `B` the new field is the old one
  have heq : ∀ p ∈ S', p ∉ B → ν' p = ν p := by
    intro p hp hpB
    by_cases hpV : p ∈ V
    · rw [hν'V p hpV, hσν p hpV hp hpB]
    · exact hν'out p hpV
  refine ⟨ν', ⟨fun p hp => ?_, fun p hp => ?_, fun γ w hγ hw => ?_⟩⟩
  · by_cases hpV : p ∈ V
    · have h1 : ContinuousAt (fun q => σ • (‖gradient h q‖⁻¹ • gradient h q)) p :=
        (continuousAt_inv_norm_smul_gradient hV hh hpV
          (hreg p hpV ((hin p hpV).1 hp))).const_smul σ
      have h2 : ν' =ᶠ[nhds p] fun q => σ • (‖gradient h q‖⁻¹ • gradient h q) := by
        filter_upwards [hV.mem_nhds hpV] with q hq using hν'V q hq
      exact (h1.congr h2.symm).continuousWithinAt
    · have hpB : p ∉ B := fun hpB => hpV (hBV hpB)
      have hpS : p ∈ S := (hout p hpB).1 hp
      have h1 : ContinuousWithinAt ν (S' ∩ Bᶜ) p :=
        (hν.continuousOn p hpS).mono fun q hq => (hout q hq.2).1 hq.1
      have h2 : ContinuousWithinAt ν' (S' ∩ Bᶜ) p :=
        h1.congr (fun q hq => heq q hq.1 hq.2) (heq p hp hpB)
      exact (continuousWithinAt_inter (hB.isOpen_compl.mem_nhds hpB)).1 h2
  · by_cases hpV : p ∈ V
    · rw [hν'V p hpV, norm_smul, Real.norm_eq_abs, hσ1, one_mul]
      exact norm_inv_norm_smul_gradient (hreg p hpV ((hin p hpV).1 hp))
    · have hpB : p ∉ B := fun hpB => hpV (hBV hpB)
      rw [heq p hp hpB]
      exact hν.norm_eq_one p ((hout p hpB).1 hp)
  · by_cases hpV : γ 0 ∈ V
    · have hd : DifferentiableAt ℝ h (γ 0) :=
        (hh.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hpV)
      rw [hν'V _ hpV, real_inner_smul_left, inner_inv_norm_smul_gradient_eq_zero hV
        (fun q hq hqV => (hin q hqV).1 hq) hγ hpV hd hw, mul_zero]
    · have hpB : γ 0 ∉ B := fun hpB => hpV (hBV hpB)
      obtain ⟨γ', hγ', h0, hw'⟩ := exists_curve_of_mem_open hB.isOpen_compl
        (S := S') (T := S) (fun q hq hqB => (hout q hqB).1 hq) hγ hpB hw
      rw [heq _ (hγ 0 le_rfl) hpB, ← h0]
      exact hν.inner_eq_zero γ' w hγ' hw'

/-! ### The three parts of the compression -/

/-- **The rank under a compression.**  The rank does not grow under a compression: the new
surface `F'`, which agrees with `F` off the part `B = {|x - a| ≤ δ, g ≤ 0}` of `U` and is the
zero set of `g + M β(x - a)` in `B`, is obtained from `F` by replacing the band `F ∩ B` by two
caps. -/
theorem compression_rank {F F' : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsCompact F)
    (hF' : IsCompact F') {a δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hUinv : ∀ p q : EuclideanSpace ℝ (Fin 3), p ∈ U → q 1 = p 1 → q 2 = p 2 → q ∈ U)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hginv : ∀ p q : EuclideanSpace ℝ (Fin 3), q 1 = p 1 → q 2 = p 2 → g q = g p)
    (hFU : ∀ p ∈ U, |p 0 - a| ≤ δ → (p ∈ F ↔ g p = 0))
    (hK : IsCompact {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p ≤ 0})
    (hKnull : ∀ u : C(↥{p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p ≤ 0}, Circle),
      Bruschlinsky.IsNull u)
    (hZ : IsPreconnected {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p = 0})
    (hbig : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ U → p 0 = a → g p ≤ 0 →
      -g p < M * levelBump δ 0)
    (hout : ∀ p, ¬ (p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0) → (p ∈ F' ↔ p ∈ F))
    (hin : ∀ p ∈ U, |p 0 - a| ≤ δ → g p ≤ 0 →
      (p ∈ F' ↔ g p + M * levelBump δ (p 0 - a) = 0))
    [Module.Finite ℤ (Bruschlinsky.H1 ↥F)] :
    Module.Finite ℤ (Bruschlinsky.H1 ↥F') ∧
      finrank ℤ (Bruschlinsky.H1 ↥F') ≤ finrank ℤ (Bruschlinsky.H1 ↥F) := by
  classical
  have hBc : IsCompact {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0} :=
    isCompact_slab hUinv hginv hK δ
  have hBcl := hBc.isClosed
  have hc0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous
  -- the two caps, in the form of `isNull_of_cap`, are the two halves of `F'` in the piece
  have hcap : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ 0 ≤ σ * (p 0 - a) ∧ σ * (p 0 - a) ≤ δ ∧
        g p ≤ 0 ∧ g p + M * levelBump δ (p 0 - a) = 0} =
      F' ∩ {p | p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0} ∩ {p | 0 ≤ σ * (p 0 - a)} := by
    intro σ hσ
    ext p
    constructor
    · rintro ⟨hpU, h0, h1, hpg, hh⟩
      have habs : |p 0 - a| ≤ δ := by
        rcases hσ with rfl | rfl
        · exact abs_le.2 ⟨by linarith, by linarith⟩
        · exact abs_le.2 ⟨by linarith, by linarith⟩
      exact ⟨⟨(hin p hpU habs hpg).2 hh, hpU, habs, hpg⟩, h0⟩
    · rintro ⟨⟨hpF', hpU, habs, hpg⟩, h0⟩
      refine ⟨hpU, h0, ?_, hpg, (hin p hpU habs hpg).1 hpF'⟩
      rcases hσ with rfl | rfl
      · linarith [(abs_le.1 habs).2]
      · linarith [(abs_le.1 habs).1]
  have hcl : ∀ σ : ℝ, IsClosed {p : EuclideanSpace ℝ (Fin 3) | 0 ≤ σ * (p 0 - a)} := fun σ =>
    isClosed_le continuous_const (continuous_const.mul (hc0.sub continuous_const))
  have hcapc : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      IsCompact {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ 0 ≤ σ * (p 0 - a) ∧
        σ * (p 0 - a) ≤ δ ∧ g p ≤ 0 ∧ g p + M * levelBump δ (p 0 - a) = 0} := by
    intro σ hσ
    rw [hcap σ hσ]
    exact (hF'.inter_right hBcl).inter_right (hcl σ)
  have hnull : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      ∀ u : C(↥{p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ 0 ≤ σ * (p 0 - a) ∧
        σ * (p 0 - a) ≤ δ ∧ g p ≤ 0 ∧ g p + M * levelBump δ (p 0 - a) = 0}, Circle),
        Bruschlinsky.IsNull u :=
    fun σ hσ u => isNull_of_cap hUinv hginv hδ hM hσ hKnull hbig rfl (hcapc σ hσ) u
  -- each cap meets `F` in a translate of the curve `g = 0` of the plane `x = a`
  have hconn : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      IsPreconnected ({p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ 0 ≤ σ * (p 0 - a) ∧
        σ * (p 0 - a) ≤ δ ∧ g p ≤ 0 ∧ g p + M * levelBump δ (p 0 - a) = 0} ∩ F) := by
    intro σ hσ
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have himg : {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ 0 ≤ σ * (p 0 - a) ∧
        σ * (p 0 - a) ≤ δ ∧ g p ≤ 0 ∧ g p + M * levelBump δ (p 0 - a) = 0} ∩ F =
        (fun p : EuclideanSpace ℝ (Fin 3) =>
          p + (σ * δ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ''
          {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p = 0} := by
      ext p
      constructor
      · rintro ⟨⟨hpU, h0, h1, hpg, hh⟩, hpF⟩
        have habs : |p 0 - a| ≤ δ := by
          rcases hσ with rfl | rfl
          · exact abs_le.2 ⟨by linarith, by linarith⟩
          · exact abs_le.2 ⟨by linarith, by linarith⟩
        have hg0 : g p = 0 := (hFU p hpU habs).1 hpF
        have hb0 : levelBump δ (p 0 - a) = 0 := by
          rw [hg0, zero_add] at hh
          exact (mul_eq_zero.1 hh).resolve_left hM.ne'
        have hle : δ ≤ |p 0 - a| := (levelBump_eq_zero_iff hδ).1 hb0
        have hpa : p 0 - a = σ * δ := by
          rcases hσ with rfl | rfl
          · rw [one_mul] at h0 h1 ⊢
            rw [abs_of_nonneg h0] at hle
            linarith
          · rw [neg_one_mul] at h0 h1 ⊢
            rw [abs_of_nonpos (by linarith)] at hle
            linarith
        refine ⟨p + (-(σ * δ)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ), ⟨?_, ?_, ?_⟩, ?_⟩
        · exact hUinv p _ hpU (add_smul_single_apply_one p _) (add_smul_single_apply_two p _)
        · rw [add_smul_single_apply_zero]
          linarith
        · rw [hginv p _ (add_smul_single_apply_one p _) (add_smul_single_apply_two p _)]
          exact hg0
        · change p + (-(σ * δ)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
            (σ * δ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = p
          rw [add_assoc, ← add_smul]
          simp
      · rintro ⟨z, ⟨hzU, hza, hzg⟩, rfl⟩
        have hqU : z + (σ * δ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ U :=
          hUinv z _ hzU (add_smul_single_apply_one z _) (add_smul_single_apply_two z _)
        have hqg : g (z + (σ * δ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 := by
          rw [hginv z _ (add_smul_single_apply_one z _) (add_smul_single_apply_two z _)]
          exact hzg
        have hq0 : (z + (σ * δ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 - a = σ * δ := by
          rw [add_smul_single_apply_zero, hza]
          ring
        have hmul : σ * (σ * δ) = δ := by rw [← mul_assoc, hσσ, one_mul]
        have habs : |(z + (σ * δ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 - a| ≤ δ := by
          rw [hq0, abs_mul, abs_of_pos hδ]
          rcases hσ with rfl | rfl <;> norm_num
        have hb0 : levelBump δ (σ * δ) = 0 := by
          rw [levelBump_sign_mul hσ]
          exact (levelBump_eq_zero_iff hδ).2 (le_abs_self δ)
        refine ⟨⟨hqU, ?_, ?_, ?_, ?_⟩, (hFU _ hqU habs).2 hqg⟩
        · change 0 ≤ σ * ((z + (σ * δ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 - a)
          rw [hq0, hmul]
          exact hδ.le
        · change σ * ((z + (σ * δ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 - a) ≤ δ
          rw [hq0, hmul]
        · change g (z + (σ * δ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ≤ 0
          rw [hqg]
        · change g (z + (σ * δ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
            M * levelBump δ ((z + (σ * δ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 - a) = 0
          rw [hqg, hq0, hb0]
          ring
    rw [himg]
    have hcont : Continuous fun p : EuclideanSpace ℝ (Fin 3) =>
        p + (σ * δ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by fun_prop
    exact hZ.image _ hcont.continuousOn
  have hm1 : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  refine Bruschlinsky.finite_and_finrank_le_of_surgery
    (A := F ∩ {p | p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0}) hF hF' (hF.inter_right hBcl)
    (hcapc (-1) hm1) (hcapc 1 h1) ?_ ?_ ?_ ?_ ?_ (hnull (-1) hm1) (hnull 1 h1)
    (hconn (-1) hm1) (hconn 1 h1)
  · intro p hp
    by_cases hpB : p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0
    · exact Or.inr ⟨hp, hpB⟩
    · exact Or.inl ((hout p hpB).2 hp)
  · intro p hp
    by_cases hpB : p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0
    · rcases le_total (p 0) a with h | h
      · refine Or.inr (Or.inl ?_)
        rw [hcap (-1) hm1]
        exact ⟨⟨hp, hpB⟩, by show 0 ≤ -1 * (p 0 - a); linarith⟩
      · refine Or.inr (Or.inr ?_)
        rw [hcap 1 h1]
        exact ⟨⟨hp, hpB⟩, by show 0 ≤ 1 * (p 0 - a); linarith⟩
    · exact Or.inl ((hout p hpB).1 hp)
  · rintro p (hp | hp)
    · rw [hcap (-1) hm1] at hp
      exact hp.1.1
    · rw [hcap 1 h1] at hp
      exact hp.1.1
  · rintro p ⟨⟨-, hpB⟩, hpF'⟩
    rcases le_total (p 0) a with h | h
    · refine Or.inl ?_
      rw [hcap (-1) hm1]
      exact ⟨⟨hpF', hpB⟩, by show 0 ≤ -1 * (p 0 - a); linarith⟩
    · refine Or.inr ?_
      rw [hcap 1 h1]
      exact ⟨⟨hpF', hpB⟩, by show 0 ≤ 1 * (p 0 - a); linarith⟩
  · rw [Set.disjoint_left]
    rintro p ⟨hpU, h0, -, hpg, hh⟩ ⟨-, h0', -, -, -⟩
    have hpa : p 0 = a := by linarith
    rw [hpa, sub_self] at hh
    have h4 := hbig p hpU hpa hpg
    linarith

/-- **The charts of a compressed surface.**  The compressed surface is a smooth surface with
the same boundary curve: in the slab it is the regular zero set of `g + M β(x - a)`, and off the
compact part `B = {|x - a| ≤ δ, g ≤ 0}` of `U` it is `F`. -/
theorem compression_charts {F F' C : Set (EuclideanSpace ℝ (Fin 3))}
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    {a ε δ M : ℝ} (hδ : 0 < δ) (hδε : δ < ε) (hM : 0 < M)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hUinv : ∀ p q : EuclideanSpace ℝ (Fin 3), p ∈ U → q 1 = p 1 → q 2 = p 2 → q ∈ U)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : ContDiffOn ℝ ∞ g U)
    (hginv : ∀ p q : EuclideanSpace ℝ (Fin 3), q 1 = p 1 → q 2 = p 2 → g q = g p)
    (hreg : ∀ p ∈ U, g p = 0 → fderiv ℝ g p ≠ 0)
    (hCU : ∀ p ∈ C, |p 0 - a| < ε → p ∉ U)
    (hK : IsCompact {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p ≤ 0})
    (hbig : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ U → p 0 = a → g p ≤ 0 →
      -g p < M * levelBump δ 0)
    (hout : ∀ p, ¬ (p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0) → (p ∈ F' ↔ p ∈ F))
    (hin : ∀ p ∈ U, |p 0 - a| < ε → (p ∈ F' ↔ g p + M * levelBump δ (p 0 - a) = 0)) :
    (∀ p ∈ F' \ C, IsSurfaceAt F' p) ∧ ∀ p ∈ C, IsSurfaceWithEdgeAt F' C p := by
  have hc0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => |p 0 - a| := by fun_prop
  have hVo : IsOpen {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ |p 0 - a| < ε} :=
    hU.inter (isOpen_lt hc0 continuous_const)
  have hBo : IsOpen {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0}ᶜ :=
    (isCompact_slab hUinv hginv hK δ).isClosed.isOpen_compl
  have hFB : F ∩ {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0}ᶜ =
      F' ∩ {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0}ᶜ := by
    ext p
    constructor
    · rintro ⟨hpF, hpB⟩
      exact ⟨(hout p hpB).2 hpF, hpB⟩
    · rintro ⟨hpF', hpB⟩
      exact ⟨(hout p hpB).1 hpF', hpB⟩
  constructor
  · rintro p ⟨hpF', hpC⟩
    by_cases hpB : p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0
    · have hpV : p ∈ U ∧ |p 0 - a| < ε := ⟨hpB.1, lt_of_le_of_lt hpB.2.1 hδε⟩
      have hh : g p + M * levelBump δ (p 0 - a) = 0 := (hin p hpV.1 hpV.2).1 hpF'
      have hhs : ContDiffOn ℝ ∞
          (fun q : EuclideanSpace ℝ (Fin 3) => g q + M * levelBump δ (q 0 - a))
          {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ |p 0 - a| < ε} :=
        contDiffOn_add_levelBump (hg.mono fun q hq => hq.1) M δ a
      refine isSurfaceAt_of_levelSet hVo hpV (contMDiffOn_iff_contDiffOn.2 hhs) ?_ ?_
      · rw [mfderiv_eq_fderiv]
        exact fderiv_add_levelBump_ne_zero hU hg hginv hreg hδ hM hbig hpB.1 hh
      · ext q
        constructor
        · rintro ⟨hqF', hqV⟩
          exact ⟨(hin q hqV.1 hqV.2).1 hqF', hqV⟩
        · rintro ⟨hq0, hqV⟩
          exact ⟨(hin q hqV.1 hqV.2).2 hq0, hqV⟩
    · exact (hint p ⟨(hout p hpB).1 hpF', hpC⟩).of_inter_eq hBo hpB hFB
  · intro p hpC
    have hpB : ¬ (p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0) := fun hpB =>
      hCU p hpC (lt_of_le_of_lt hpB.2.1 hδε) hpB.1
    exact (hedge p hpC).of_inter_eq hBo hpB hFB rfl

/-- **The unit normal of a compressed surface.**  The compressed surface has a continuous unit
normal: the normal of `F`
off the slab, and in the slab the normalised gradient of `g + M β(x - a)` with the sign that
the normal of `F` has against the gradient of `g` on the cylinder `g = 0`, which is connected. -/
theorem compression_normal {F F' : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : IsUnitNormal F ν)
    {a ε δ M : ℝ} (hδ : 0 < δ) (hδε : δ < ε) (hM : 0 < M)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hUinv : ∀ p q : EuclideanSpace ℝ (Fin 3), p ∈ U → q 1 = p 1 → q 2 = p 2 → q ∈ U)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : ContDiffOn ℝ ∞ g U)
    (hginv : ∀ p q : EuclideanSpace ℝ (Fin 3), q 1 = p 1 → q 2 = p 2 → g q = g p)
    (hreg : ∀ p ∈ U, g p = 0 → fderiv ℝ g p ≠ 0)
    (hFU : ∀ p ∈ U, |p 0 - a| < ε → (p ∈ F ↔ g p = 0))
    (hK : IsCompact {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p ≤ 0})
    (hZ : IsPreconnected {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p = 0})
    (hbig : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ U → p 0 = a → g p ≤ 0 →
      -g p < M * levelBump δ 0)
    (hout : ∀ p, ¬ (p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0) → (p ∈ F' ↔ p ∈ F))
    (hin : ∀ p ∈ U, |p 0 - a| < ε → (p ∈ F' ↔ g p + M * levelBump δ (p 0 - a) = 0)) :
    ∃ ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsUnitNormal F' ν' := by
  have hc0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => |p 0 - a| := by fun_prop
  have hVo : IsOpen {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ |p 0 - a| < ε} :=
    hU.inter (isOpen_lt hc0 continuous_const)
  have hgV : ContDiffOn ℝ ∞ g {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ |p 0 - a| < ε} :=
    hg.mono fun q hq => hq.1
  -- the sign of the normal of `F` against the gradient of `g` on the cylinder
  obtain ⟨σ, hσ, hσν⟩ := hν.exists_sign_of_levelSet hVo hgV (fun q hq => hFU q hq.1 hq.2)
    (isPreconnected_slab hUinv hginv hZ ε) (fun q hq => ⟨hq.1, hq.2.1⟩)
    (fun q hq => (hFU q hq.1 hq.2.1).2 hq.2.2) (fun q hq => hreg q hq.1 hq.2.2)
  refine hν.exists_of_levelSet hVo (isCompact_slab hUinv hginv hK δ).isClosed
    (fun p hp => ⟨hp.1, lt_of_le_of_lt hp.2.1 hδε⟩) (contDiffOn_add_levelBump hgV M δ a) hout
    (fun p hp => hin p hp.1 hp.2)
    (fun p hp hp0 => fderiv_add_levelBump_ne_zero hU hg hginv hreg hδ hM hbig hp.1 hp0) hσ
    (fun p hpV hpF' hpB => ?_)
  -- off the slab part the two gradients agree
  have hpF : p ∈ F := (hout p hpB).1 hpF'
  have hg0 : g p = 0 := (hFU p hpV.1 hpV.2).1 hpF
  have hβ : levelBump δ (p 0 - a) = 0 := by
    rw [levelBump_eq_zero_iff hδ]
    by_contra hlt
    exact hpB ⟨hpV.1, le_of_lt (not_le.1 hlt), hg0.le⟩
  have hd : DifferentiableAt ℝ g p :=
    (hg.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hpV.1)
  have hfd : fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) => g q + M * levelBump δ (q 0 - a)) p =
      fderiv ℝ g p := by
    rw [(hasFDerivAt_add_levelBump hd M δ a).fderiv, deriv_levelBump_eq_zero hβ, mul_zero,
      zero_smul, add_zero]
  have hgrad : gradient (fun q : EuclideanSpace ℝ (Fin 3) => g q + M * levelBump δ (q 0 - a)) p =
      gradient g p := by
    rw [gradient, hfd, gradient]
  rw [hgrad]
  exact hσν p ⟨hpV.1, hpV.2, hg0⟩

/-! ### The compression -/

/-- **The compressed set.**  Let the compact set `F` be, in the slab `|x - a| < ε` and inside an
open union `U` of lines parallel to the `x`-axis, the cylinder `g = 0` of a continuous function
`g` on `U` that does not depend on `x`, and let the part `g ≤ 0` of the plane `x = a` in `U` be
compact.  Then for some `δ < ε` and some `M` with `M β(0) > -g` on that part, `β` being the bump
of half-width `δ`, there is a compact set `F'` which agrees with `F` outside the part
`|x - a| ≤ δ`, `g ≤ 0` of `U` and is the zero set of `g + M β(x - a)` in the slab inside `U`.  It
has no point on the plane `x = a` inside `U`, and the plane stays transverse if it was. -/
theorem exists_compression_levelSet {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsCompact F)
    {a ε : ℝ} (hε : 0 < ε) {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hUinv : ∀ p q : EuclideanSpace ℝ (Fin 3), p ∈ U → q 1 = p 1 → q 2 = p 2 → q ∈ U)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hgc : ContinuousOn g U)
    (hginv : ∀ p q : EuclideanSpace ℝ (Fin 3), q 1 = p 1 → q 2 = p 2 → g q = g p)
    (hFU : ∀ p ∈ U, |p 0 - a| < ε → (p ∈ F ↔ g p = 0))
    (hK : IsCompact {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p ≤ 0}) :
    ∃ (F' : Set (EuclideanSpace ℝ (Fin 3))) (δ M : ℝ), 0 < δ ∧ δ < ε ∧ 0 < M ∧
      (∀ p : EuclideanSpace ℝ (Fin 3), p ∈ U → p 0 = a → g p ≤ 0 → -g p < M * levelBump δ 0) ∧
      (∀ p, ¬ (p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0) → (p ∈ F' ↔ p ∈ F)) ∧
      (∀ p ∈ U, |p 0 - a| < ε → (p ∈ F' ↔ g p + M * levelBump δ (p 0 - a) = 0)) ∧
      IsCompact F' ∧ (∀ p ∈ F', p 0 = a → p ∉ U) ∧
      ∀ C : Set (EuclideanSpace ℝ (Fin 3)), IsRegularLevel C F a → IsRegularLevel C F' a := by
  classical
  -- a bound of `-g` on the disc
  obtain ⟨Bd, hBd⟩ : ∃ Bd : ℝ, ∀ p : EuclideanSpace ℝ (Fin 3),
      p ∈ U → p 0 = a → g p ≤ 0 → -g p ≤ Bd := by
    have hKU : {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p ≤ 0} ⊆ U :=
      fun p hp => hp.1
    obtain ⟨Bd, hBd⟩ := (hK.image_of_continuousOn (hgc.neg.mono hKU)).bddAbove
    exact ⟨Bd, fun p hpU hpa hpg => hBd (mem_image_of_mem _ ⟨hpU, hpa, hpg⟩)⟩
  have hδ : 0 < ε / 2 := by positivity
  have hδε : ε / 2 < ε := by linarith
  have hβ0 : 0 < levelBump (ε / 2) 0 := levelBump_pos hδ (by simpa using hδ)
  have hM : 0 < (|Bd| + 1) / levelBump (ε / 2) 0 := by positivity
  have hbig : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ U → p 0 = a → g p ≤ 0 →
      -g p < (|Bd| + 1) / levelBump (ε / 2) 0 * levelBump (ε / 2) 0 := by
    intro p hpU hpa hpg
    rw [div_mul_cancel₀ _ hβ0.ne']
    linarith [hBd p hpU hpa hpg, le_abs_self Bd]
  generalize (|Bd| + 1) / levelBump (ε / 2) 0 = M at hM hbig
  generalize ε / 2 = δ at hδ hδε hβ0 hbig
  -- the new surface
  have hc0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => |p 0 - a| := by fun_prop
  have hVo : IsOpen {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ |p 0 - a| < ε} :=
    hU.inter (isOpen_lt hc0 continuous_const)
  have hB : IsCompact {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0} :=
    isCompact_slab hUinv hginv hK δ
  have hzero : ∀ p : EuclideanSpace ℝ (Fin 3), ¬ (p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0) →
      p ∈ U → (g p + M * levelBump δ (p 0 - a) = 0 ↔ g p = 0) := by
    intro p hpB hpU
    by_cases hpδ : |p 0 - a| < δ
    · have hgpos : 0 < g p := by
        by_contra hg0
        exact hpB ⟨hpU, hpδ.le, not_lt.1 hg0⟩
      have hβ : 0 ≤ M * levelBump δ (p 0 - a) := mul_nonneg hM.le (levelBump_nonneg _ _)
      constructor
      · intro hh
        linarith
      · intro hg0
        linarith
    · rw [(levelBump_eq_zero_iff hδ).2 (not_lt.1 hpδ), mul_zero, add_zero]
  refine ⟨{p | (p ∈ U ∧ |p 0 - a| < ε) ∧ g p + M * levelBump δ (p 0 - a) = 0 ∨
    ¬ (p ∈ U ∧ |p 0 - a| < ε) ∧ p ∈ F}, ?_⟩
  have hin : ∀ p ∈ U, |p 0 - a| < ε →
      (p ∈ {p : EuclideanSpace ℝ (Fin 3) | (p ∈ U ∧ |p 0 - a| < ε) ∧
        g p + M * levelBump δ (p 0 - a) = 0 ∨ ¬ (p ∈ U ∧ |p 0 - a| < ε) ∧ p ∈ F} ↔
        g p + M * levelBump δ (p 0 - a) = 0) := by
    intro p hpU hpε
    have hpV : p ∈ U ∧ |p 0 - a| < ε := ⟨hpU, hpε⟩
    simp only [mem_ofPred_eq, hpV, not_true_eq_false, false_and, or_false, true_and]
  have hout : ∀ p, ¬ (p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0) →
      (p ∈ {p : EuclideanSpace ℝ (Fin 3) | (p ∈ U ∧ |p 0 - a| < ε) ∧
        g p + M * levelBump δ (p 0 - a) = 0 ∨ ¬ (p ∈ U ∧ |p 0 - a| < ε) ∧ p ∈ F} ↔ p ∈ F) := by
    intro p hpB
    by_cases hpV : p ∈ U ∧ |p 0 - a| < ε
    · rw [hin p hpV.1 hpV.2, hzero p hpB hpV.1, hFU p hpV.1 hpV.2]
    · simp only [mem_ofPred_eq, hpV, false_and, not_false_eq_true, true_and, false_or]
  generalize {p : EuclideanSpace ℝ (Fin 3) | (p ∈ U ∧ |p 0 - a| < ε) ∧
    g p + M * levelBump δ (p 0 - a) = 0 ∨ ¬ (p ∈ U ∧ |p 0 - a| < ε) ∧ p ∈ F} = F' at hin hout
  -- compactness
  have hF' : IsCompact F' := by
    have hsub : F' ⊆ F ∪ {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0} := by
      intro p hp
      by_cases hpB : p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0
      · exact Or.inr hpB
      · exact Or.inl ((hout p hpB).1 hp)
    refine (hF.union hB).of_isClosed_subset ?_ hsub
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro p hp
    by_cases hpV : p ∈ U ∧ |p 0 - a| < ε
    · have hhp : g p + M * levelBump δ (p 0 - a) ≠ 0 := fun hh => hp ((hin p hpV.1 hpV.2).2 hh)
      have hhc : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 3) =>
          g q + M * levelBump δ (q 0 - a)) p := by
        have h1 : ContinuousAt g p := hgc.continuousAt (hU.mem_nhds hpV.1)
        have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => M * levelBump δ (q 0 - a) :=
          continuous_const.mul ((contDiff_levelBump δ).continuous.comp (by fun_prop))
        exact h1.add h2.continuousAt
      filter_upwards [hVo.mem_nhds hpV, hhc.eventually_ne hhp] with q hqV hq
      exact fun hqF' => hq ((hin q hqV.1 hqV.2).1 hqF')
    · have hpB : ¬ (p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0) := fun hpB =>
        hpV ⟨hpB.1, lt_of_le_of_lt hpB.2.1 hδε⟩
      have hpF : p ∉ F := fun hpF => hp ((hout p hpB).2 hpF)
      filter_upwards [hB.isClosed.isOpen_compl.mem_nhds hpB,
        hF.isClosed.isOpen_compl.mem_nhds hpF] with q hqB hqF
      exact fun hqF' => hqF ((hout q hqB).1 hqF')
  -- the new surface misses the plane in `U`
  have hlevel : ∀ p ∈ F', p 0 = a → p ∉ U := by
    intro p hp hpa hpU
    have hpε : |p 0 - a| < ε := by
      rw [hpa, sub_self, abs_zero]
      linarith
    have hh := (hin p hpU hpε).1 hp
    rw [hpa, sub_self] at hh
    have hg0 : g p ≤ 0 := by nlinarith [mul_pos hM hβ0]
    have := hbig p hpU hpa hg0
    linarith
  -- the plane stays transverse
  have hregl : ∀ C : Set (EuclideanSpace ℝ (Fin 3)),
      IsRegularLevel C F a → IsRegularLevel C F' a := by
    intro C hr
    refine ⟨fun p hp hpa => ?_, hr.2⟩
    have hpB : ¬ (p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0) := fun hpB => hlevel p hp hpa hpB.1
    obtain ⟨w, ⟨γ, h0, hγ, hd⟩, hw⟩ := hr.1 p ((hout p hpB).1 hp) hpa
    obtain ⟨γ', hγ', h0', hd'⟩ := exists_curve_of_mem_open hB.isClosed.isOpen_compl
      (S := F) (T := F') (fun q hq hqB => (hout q hqB).2 hq) hγ (by rw [h0]; exact hpB) hd
    exact ⟨w, ⟨γ', h0'.trans h0, hγ', hd'⟩, hw⟩
  exact ⟨δ, M, hδ, hδε, hM, hbig, hout, hin, hF', hlevel, hregl⟩

/-- **Compression of a surface along a disc, in product coordinates.**  Let `F` be a compact
smooth surface of `ℝ³` with boundary curve `C` and a continuous unit normal `ν`.  Suppose that
in the slab `|x - a| < ε`, inside an open set `U` that is a union of lines parallel to the
`x`-axis, `F` is the cylinder `g = 0` over a plane curve, where `g` is a smooth function on `U`
that does not depend on `x` and is regular on its zero set, and that `C` does not meet this part
of the slab.  Suppose that the part `g ≤ 0` of the plane `x = a` in `U` is compact, that every
map from it to the circle is null, and that its curve `g = 0` is connected (a disc and its
boundary circle).  Then some compact smooth surface `F'` with the same boundary curve and with a
continuous unit normal agrees with `F` outside the part `|x - a| ≤ δ`, `g ≤ 0` of `U`, for some
`δ < ε`, has no point on the plane `x = a` inside `U`, keeps the plane `x = a` transverse if it
was, and its group of classes of maps to the circle is finitely generated of rank at most that
of `F`: the band `|x - a| ≤ δ` of the cylinder has been replaced by two discs. -/
theorem exists_compression {F C : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hν : IsUnitNormal F ν) {a ε : ℝ} (hε : 0 < ε) {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U)
    (hUinv : ∀ p q : EuclideanSpace ℝ (Fin 3), p ∈ U → q 1 = p 1 → q 2 = p 2 → q ∈ U)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : ContDiffOn ℝ ∞ g U)
    (hginv : ∀ p q : EuclideanSpace ℝ (Fin 3), q 1 = p 1 → q 2 = p 2 → g q = g p)
    (hreg : ∀ p ∈ U, g p = 0 → fderiv ℝ g p ≠ 0)
    (hFU : ∀ p ∈ U, |p 0 - a| < ε → (p ∈ F ↔ g p = 0))
    (hCU : ∀ p ∈ C, |p 0 - a| < ε → p ∉ U)
    (hK : IsCompact {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p ≤ 0})
    (hKnull : ∀ u : C(↥{p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p ≤ 0}, Circle),
      Bruschlinsky.IsNull u)
    (hZ : IsPreconnected {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p = 0})
    [Module.Finite ℤ (Bruschlinsky.H1 ↥F)] :
    ∃ (F' : Set (EuclideanSpace ℝ (Fin 3)))
      (ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
      0 < δ ∧ δ < ε ∧ IsCompact F' ∧ (∀ p ∈ F' \ C, IsSurfaceAt F' p) ∧
        (∀ p ∈ C, IsSurfaceWithEdgeAt F' C p) ∧ IsUnitNormal F' ν' ∧
        (∀ p, ¬ (p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0) → (p ∈ F' ↔ p ∈ F)) ∧
        (∀ p ∈ F', p 0 = a → p ∉ U) ∧ (IsRegularLevel C F a → IsRegularLevel C F' a) ∧
        Module.Finite ℤ (Bruschlinsky.H1 ↥F') ∧
        finrank ℤ (Bruschlinsky.H1 ↥F') ≤ finrank ℤ (Bruschlinsky.H1 ↥F) := by
  obtain ⟨F', δ, M, hδ, hδε, hM, hbig, hout, hin, hF', hlevel, hregl⟩ :=
    exists_compression_levelSet hF hε hU hUinv hg.continuousOn hginv hFU hK
  obtain ⟨hch1, hch2⟩ := compression_charts hint hedge hδ hδε hM hU hUinv hg hginv hreg hCU hK
    hbig hout hin
  obtain ⟨ν', hν'⟩ := compression_normal hν hδ hδε hM hU hUinv hg hginv hreg hFU hK hZ hbig
    hout hin
  obtain ⟨hfin, hrank⟩ := compression_rank hF hF' hδ hM hUinv hginv
    (fun p hpU hpδ => hFU p hpU (lt_of_le_of_lt hpδ hδε)) hK hKnull hZ hbig hout
    (fun p hpU hpδ _ => hin p hpU (lt_of_le_of_lt hpδ hδε))
  exact ⟨F', ν', δ, hδ, hδε, hF', hch1, hch2, hν', hout, hlevel, hregl C, hfin, hrank⟩

end Knot
