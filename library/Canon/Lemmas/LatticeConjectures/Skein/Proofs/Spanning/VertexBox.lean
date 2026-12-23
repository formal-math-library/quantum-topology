/-
The coordinates of the box of a vertex in a thickened ribbon graph.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.Core
import Canon.Lemmas.LatticeConjectures.Skein.Spanning.Interpolation

/-!
# The box of a vertex

The cube of a ribbon diagram is carried into the chart of a vertex with its rows along the first
coordinate, its height along the second and its first coordinate across the sheets, so that the
framing of a row points to the top sheet. The map undoes the bending of the upper legs of a
coupon: these become straight and the coupon a rectangle.

## Main definitions

* `LatticeConjectures.Skein.BoxProfile`: the three functions that define the coordinates.
* `LatticeConjectures.Skein.BoxProfile.coords`: the coordinates.

## Main results

* `LatticeConjectures.Skein.exists_boxProfile`: profiles with given increasing positions.
* `LatticeConjectures.Skein.BoxProfile.isPositiveMap_coords`,
  `LatticeConjectures.Skein.BoxProfile.isPositiveMap_vertexBox`.
* `LatticeConjectures.Skein.BoxProfile.coords_leg`,
  `LatticeConjectures.Skein.BoxProfile.coords_square`.
-/

open CombinatorialMapB Set RibbonGraphB RibbonDiagramB
open scoped ContDiff

noncomputable section

namespace LatticeConjectures.Skein

/-- The functions of the coordinates of a vertex box: along the row, along the height and across
the sheets. -/
structure BoxProfile where
  /-- The position along the row. -/
  across : ℝ → ℝ
  /-- The position along the height. -/
  height : ℝ → ℝ
  /-- The position across the sheets. -/
  depth : ℝ → ℝ
  contDiff_across : ContDiff ℝ ∞ across
  contDiff_height : ContDiff ℝ ∞ height
  contDiff_depth : ContDiff ℝ ∞ depth
  deriv_across_pos : ∀ r, 0 < deriv across r
  deriv_height_pos : ∀ h, 0 < deriv height h
  deriv_depth_pos : ∀ d, 0 < deriv depth d
  across_mem : ∀ r, across r ∈ Ioo (-(3 / 2) : ℝ) (3 / 2)
  height_mem : ∀ h, height h ∈ Ioo (-(1 / 2) : ℝ) (5 / 4)
  depth_mem : ∀ d, depth d ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)
  height_third : height (1 / 3) = 1 / 4
  height_twoThirds : height (2 / 3) = 3 / 4
  height_one : height 1 = 19 / 16
  depth_half : depth (1 / 2) = 0

/-- Profiles send increasing places of the row to given increasing positions, the bottom of the
cube to a given height and its two sides to given heights across the sheets. -/
theorem exists_boxProfile (l : List (ℝ × ℝ))
    (hl : l.Pairwise fun p q => p.1 < q.1 ∧ p.2 < q.2)
    (hmem : ∀ p ∈ l, p.2 ∈ Ioo (-(3 / 2) : ℝ) (3 / 2)) {y₀ δ : ℝ}
    (hy₀ : y₀ ∈ Ioo (-(1 / 2) : ℝ) (1 / 4)) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 4)) :
    ∃ P : BoxProfile, (∀ p ∈ l, P.across p.1 = p.2) ∧ P.height 0 = y₀ ∧
      P.depth 0 = -δ ∧ P.depth 1 = δ := by
  obtain ⟨a, ha, ha', ham, hal⟩ := exists_bounded_interpolation (by norm_num) l hl hmem
  obtain ⟨b, hb, hb', hbm, hbl⟩ := exists_bounded_interpolation
    (lo := -(1 / 2)) (hi := 5 / 4) (by norm_num)
    [(0, y₀), (1 / 3, 1 / 4), (2 / 3, 3 / 4), (1, 19 / 16)]
    (by norm_num; repeat' constructor
        all_goals linarith [hy₀.1, hy₀.2])
    (by simp; norm_num; constructor <;> linarith [hy₀.1, hy₀.2])
  obtain ⟨c, hc, hc', hcm, hcl⟩ := exists_bounded_interpolation
    (lo := -(1 / 4)) (hi := 1 / 4) (by norm_num) [(0, -δ), (1 / 2, 0), (1, δ)]
    (by norm_num; linarith [hδ.1])
    (by simp only [one_div, List.mem_cons, List.not_mem_nil, or_false, mem_Ioo, forall_eq_or_imp,
      neg_lt_neg_iff, Left.neg_neg_iff, inv_pos, Nat.ofNat_pos, and_self, forall_eq,
      true_and]; norm_num; repeat' constructor
        all_goals linarith [hδ.1, hδ.2])
  exact ⟨⟨a, b, c, ha, hb, hc, ha', hb', hc', ham, hbm, hcm, hbl (1 / 3, 1 / 4) (by simp),
    hbl (2 / 3, 3 / 4) (by simp), hbl (1, 19 / 16) (by simp), hcl (1 / 2, 0) (by simp)⟩, hal,
    hbl (0, y₀) (by simp), hcl (0, -δ) (by simp), hcl (1, δ) (by simp)⟩

/-- The weight of the bending of the upper legs of a coupon at a height. -/
def bendWeight (h : ℝ) : ℝ :=
  1 - smoothStep (1 / 3) (2 / 3) (3 * h - 2)

/-- The row coordinate with the bending of the upper legs undone. -/
def unbend (h r : ℝ) : ℝ :=
  (r - bendWeight h / 4) / (1 - bendWeight h / 2)

/-- Half the weight of the bending is less than one. -/
theorem one_sub_bendWeight_pos (h : ℝ) : 0 < 1 - bendWeight h / 2 := by
  have := smoothStep_nonneg (1 / 3) (2 / 3) (3 * h - 2)
  simp only [bendWeight]
  linarith

namespace BoxProfile

variable (P : BoxProfile)

/-- The coordinates in the chart of a vertex of a point of the cube. -/
def coords (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (P.across (unbend p.2.2 p.2.1), P.height p.2.2, P.depth p.1)

/-- The coordinates lie in the core of the chart. -/
theorem coords_mem (p : ℝ × ℝ × ℝ) : P.coords p ∈ vertexCoreDom :=
  ⟨P.across_mem _, P.height_mem _, P.depth_mem _⟩

/-- The coordinates are smooth. -/
theorem contDiff_coords : ContDiff ℝ ∞ P.coords := by
  have hk : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => bendWeight p.2.2 :=
    contDiff_const.sub ((contDiff_smoothStep _ _).comp
      ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).sub contDiff_const))
  exact (P.contDiff_across.comp
    (((contDiff_fst.comp contDiff_snd).sub (hk.div_const 4)).div
      (contDiff_const.sub (hk.div_const 2)) fun p => (one_sub_bendWeight_pos _).ne')).prodMk
    ((P.contDiff_height.comp (contDiff_snd.comp contDiff_snd)).prodMk
      (P.contDiff_depth.comp contDiff_fst))

/-- The coordinates change only across the sheets along the first direction. -/
theorem fderiv_coords_depth (p : ℝ × ℝ × ℝ) :
    fderiv ℝ P.coords p (1, 0, 0) = (0, 0, deriv P.depth p.1) := by
  have h1 := ((P.contDiff_coords.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt p.1
    (((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)))
  have h2 : HasDerivAt (fun d => P.coords (d, p.2)) (0, 0, deriv P.depth p.1) p.1 :=
    (hasDerivAt_const p.1 (P.across (unbend p.2.2 p.2.1))).prodMk
      ((hasDerivAt_const p.1 (P.height p.2.2)).prodMk
        ((P.contDiff_depth.differentiable (by simp)) p.1).hasDerivAt)
  exact h1.unique h2

/-- The coordinates are a positive map. -/
theorem isPositiveMap_coords : IsPositiveMap P.coords univ where
  contDiffOn := P.contDiff_coords.contDiffOn
  injOn p _ q _ h := by
    obtain ⟨d, r, z⟩ := p
    obtain ⟨d', r', z'⟩ := q
    simp only [coords, Prod.mk.injEq] at h
    obtain ⟨hr, hz, hd⟩ := h
    obtain rfl := (strictMono_of_deriv_pos P.deriv_height_pos).injective hz
    obtain rfl := (strictMono_of_deriv_pos P.deriv_depth_pos).injective hd
    have hr' := (strictMono_of_deriv_pos P.deriv_across_pos).injective hr
    rw [unbend, unbend, div_left_inj' (one_sub_bendWeight_pos z).ne'] at hr'
    simp [sub_left_inj.1 hr']
  det_pos p _ := by
    obtain ⟨d, r, z⟩ := p
    have hf := ((P.contDiff_coords.differentiable (by simp)) (d, r, z)).hasFDerivAt
    have hr := hf.comp_hasDerivAt r ((hasDerivAt_const r d).prodMk
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r z)))
    have hA := ((P.contDiff_across.differentiable (by simp)) (unbend z r)).hasDerivAt.comp r
      (((hasDerivAt_id r).sub_const (bendWeight z / 4)).div_const (1 - bendWeight z / 2))
    have hr' : HasDerivAt (fun x => P.coords (d, x, z))
        (deriv P.across (unbend z r) * (1 / (1 - bendWeight z / 2)), 0, 0) r :=
      hA.prodMk ((hasDerivAt_const r (P.height z)).prodMk (hasDerivAt_const r (P.depth d)))
    have hz := hf.comp_hasDerivAt z ((hasDerivAt_const z d).prodMk
      ((hasDerivAt_const z r).prodMk (hasDerivAt_id z)))
    have hz2 : (fderiv ℝ P.coords (d, r, z) (0, 0, 1)).2.1 = deriv P.height z :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt z hz)).unique
          ((P.contDiff_height.differentiable (by simp)) z).hasDerivAt
    rw [P.fderiv_coords_depth, hr.unique hr']
    simp only [det3, hz2]
    have := P.deriv_across_pos (unbend z r)
    have := P.deriv_height_pos z
    have := P.deriv_depth_pos d
    have := one_sub_bendWeight_pos z
    simp only [zero_mul, sub_zero, zero_add]
    positivity

/-- The upper legs of a coupon become straight. -/
theorem coords_leg {y s : ℝ} :
    P.coords (leg true y s) = (P.across y, P.height (2 / 3 + s / 3), 0) := by
  have h : 3 * (2 / 3 + s / 3) - 2 = s := by ring
  have hne := (one_sub_bendWeight_pos (2 / 3 + s / 3)).ne'
  simp only [coords, leg, if_true, P.depth_half, unbend, bendWeight, h] at hne ⊢
  congr 2
  rw [div_eq_iff hne]
  ring

/-- The square of a coupon becomes a rectangle. -/
theorem coords_square {q : ℝ × ℝ} (hq : q.2 ≤ 1) :
    P.coords (square q) = (P.across q.1, P.height (1 / 3 + q.2 / 3), 0) := by
  have h : smoothStep (1 / 3) (2 / 3) (3 * (1 / 3 + q.2 / 3) - 2) = 0 :=
    smoothStep_of_le (by norm_num) (by linarith)
  simp only [coords, square, P.depth_half, unbend, bendWeight, h]
  congr 2
  ring

universe u

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} (G : ThickGraph Γ)

/-- The box of a vertex with the profile `P`. -/
def vertexBox (v : V) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  G.vertexMap v ∘ P.coords

/-- The box of a vertex lies in the core. -/
theorem vertexBox_mem_core (v : V) (p : ℝ × ℝ × ℝ) : P.vertexBox G v p ∈ G.core :=
  G.vertexMap_mem_core (P.coords_mem p)

/-- The box of a vertex is a positive map. -/
theorem isPositiveMap_vertexBox (v : V) : IsPositiveMap (P.vertexBox G v) univ where
  contDiffOn := (G.vertexMap_positive v).contDiffOn.comp P.contDiff_coords.contDiffOn
    fun p _ => vertexCoreDom_subset (P.coords_mem p)
  injOn := fun p hp q hq h => P.isPositiveMap_coords.injOn hp hq
    ((G.vertexMap_positive v).injOn (vertexCoreDom_subset (P.coords_mem p))
      (vertexCoreDom_subset (P.coords_mem q)) h)
  det_pos p hp := by
    have hm := ((G.vertexMap_positive v).contDiffOn.contDiffAt (isOpen_vertexDom.mem_nhds
      (vertexCoreDom_subset (P.coords_mem p)))).differentiableAt (by simp)
    rw [vertexBox, fderiv_comp p hm (P.contDiff_coords.differentiable (by simp) p)]
    simp only [ContinuousLinearMap.comp_apply]
    rw [det3_map]
    exact mul_pos ((G.vertexMap_positive v).det_pos _ (vertexCoreDom_subset (P.coords_mem p)))
      (P.isPositiveMap_coords.det_pos p hp)

end BoxProfile

end LatticeConjectures.Skein
