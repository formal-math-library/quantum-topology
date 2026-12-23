/-
The closed curves of the line and their words on the second side.
-/
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Line

/-!
# The closed line

The line and its small translates are knots on the surface of genus two which cross the braid
once.  As paths of the chart their words on the second side are the products of the passes at
whole turns: `x₀` in type IX and `x₀ x₁` in type X.

## Main results

* `FloerLinks.Greene.Sporadic.Model.IsLine.lineKnot`: the knot, with `lineKnot_apply`.
* `Model.IsLine.lineKnot_mem_braid_iff`: its one crossing with the braid.
* `chartReading_linePath_modelIX`, `chartReading_linePath_modelX`: the words.
-/

open Set Manifold3 Manifold3.TunnelOne
open scoped unitInterval Manifold ContDiff

noncomputable section

namespace FloerLinks.Greene.Sporadic

open SolidTorusBraid
open Knot.SphereTunnel (S3)

namespace Model

variable (M : Model)

/-- The turns along the core at the parameter `t` of the closed line. -/
def lineTurns (t : ℝ) : ℝ := 2 + M.line.length * t / (2 * Real.pi)

/-- The height and the coordinate along the axis of a translate of the line. -/
def lineVector (lam t : ℝ) : ℝ × ℝ :=
  (surfaceHeight (M.lineAngle (M.lineTurns t) + lam) (M.lineTurns t),
    axial (M.lineAngle (M.lineTurns t) + lam))

/-- The pass of the line at the start of the strand over the turn `2 + i`. -/
def linePass (i : ℤ) : FreeGroup (Fin 2) :=
  if M.InRim ((M.lineStrand i).bottom - (M.lineStrand i).width) then FreeGroup.of 1
  else FreeGroup.of 0

variable {M} {lam : ℝ}

/-! ### The knot -/

/-- The vector of a small translate of the line is smooth. -/
theorem IsLine.contDiff_lineVector (h : M.IsLine) (hlam : |lam| ≤ M.slant) :
    ContDiff ℝ ∞ (M.lineVector lam) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hx : ContDiff ℝ ∞ M.lineTurns := by unfold lineTurns; fun_prop
  have ha : ContDiff ℝ ∞ fun t => M.lineAngle (M.lineTurns t) + lam :=
    (M.contDiff_lineAngle.comp hx).add contDiff_const
  exact ((contDiffAt_surfaceHeight (p := (M.lineAngle (M.lineTurns t) + lam, M.lineTurns t))
    (h.onLine_lineAngle _ hlam).1).comp (f := fun s => (M.lineAngle (M.lineTurns s) + lam,
      M.lineTurns s)) t (ha.prodMk hx).contDiffAt).prodMk (contDiff_axial.comp ha).contDiffAt

/-- The vector is periodic, as the line gains whole turns after its length. -/
theorem IsLine.periodic_lineVector (h : M.IsLine) :
    Function.Periodic (M.lineVector lam) (2 * Real.pi) := fun t => by
  have hx : M.lineTurns (t + 2 * Real.pi) = M.lineTurns t + ((1 : ℤ) : ℝ) * M.line.length := by
    rw [lineTurns, lineTurns, Int.cast_one, one_mul]
    field_simp
    ring
  have e := h.lineAngle_add (M.lineTurns t) 1
  rw [← hx] at e
  obtain ⟨h1, h2, -⟩ := surfacePoint_eq_iff.1
    (surfacePoint_add_periods (M.lineAngle (M.lineTurns t) + lam) (M.lineTurns t) 1 M.line.length)
  simp only [lineVector]
  rw [e, add_right_comm, axial_congr h2, hx]
  refine Prod.ext ?_ rfl
  simpa using h1

/-- The vectors over one angle of different turns differ. -/
theorem IsLine.lineVector_ne (h : M.IsLine) (hlam : |lam| ≤ M.slant) (t : ℝ) (j : ℕ) (h0 : 0 < j)
    (h1 : j < M.line.length) :
    M.lineVector lam (t + j * (2 * Real.pi / M.line.length)) ≠ M.lineVector lam t := by
  intro he
  have hx : M.lineTurns (t + j * (2 * Real.pi / M.line.length)) = M.lineTurns t + j := by
    have : (M.line.length : ℝ) ≠ 0 := by exact_mod_cast h.length_pos.ne'
    rw [lineTurns, lineTurns]
    field_simp
    ring
  simp only [lineVector, hx, Prod.mk.injEq] at he
  obtain ⟨-, k, hk⟩ := h.eq_of_surfacePoint_eq hlam hlam (surfacePoint_eq_iff.2
    ⟨he.1, cos_eq_of_axial_eq he.2, j, by push_cast; rfl⟩)
  have hk' : (j : ℤ) = k * M.line.length := by exact_mod_cast add_left_cancel hk
  have hdvd := Int.natCast_dvd_natCast.1 (⟨k, hk'.trans (mul_comm _ _)⟩ :
    (M.line.length : ℤ) ∣ (j : ℤ))
  exact absurd (Nat.le_of_dvd h0 hdvd) h1.not_ge

/-- The closed curve of a small translate of the line. -/
def IsLine.lineKnot (h : M.IsLine) (hlam : |lam| ≤ M.slant) : Knot.Link (𝓡 3) S3 1 :=
  windingKnot M.line.length h.length_pos (M.lineVector lam) (h.contDiff_lineVector hlam)
    h.periodic_lineVector (h.lineVector_ne hlam)

/-- The knot in the coordinates of the surface. -/
theorem IsLine.lineKnot_apply (h : M.IsLine) (hlam : |lam| ≤ M.slant) (t : ℝ) :
    h.lineKnot hlam 0 t =
      surfacePoint (M.lineAngle (M.lineTurns t) + lam) (M.lineTurns t) := by
  refine Subtype.ext ?_
  show windingPoint _ (M.lineVector lam t) t = surfaceUnit _ _
  rw [surfaceUnit_eq_doubledPoint, windingPoint, lineVector, doubledPoint, doubledPoint,
    doubledVec, doubledVec]
  rw [show 2 * (Real.pi * M.lineTurns t) = 2 * ((M.line.length : ℝ) * t / 2) +
      ((2 : ℤ) : ℝ) * (2 * Real.pi) by rw [lineTurns]; push_cast; field_simp; ring,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The knot lies on the surface. -/
theorem IsLine.lineKnot_mem_frontier (h : M.IsLine) (hlam : |lam| ≤ M.slant) (t : ℝ) :
    h.lineKnot hlam 0 t ∈ frontier sideOne := by
  have hpos := (h.onLine_lineAngle (M.lineTurns t) hlam).1
  rw [h.lineKnot_apply]
  exact mem_frontier_of_mem_sides (surfacePoint_mem_sideOne hpos.le)
    (surfacePoint_mem_sideTwo (Or.inl hpos))

/-- **It crosses the braid once.** -/
theorem IsLine.lineKnot_mem_braid_iff (h : M.IsLine) (hlam : |lam| ≤ M.slant)
    (hlam' : |lam| ≤ M.slant / 4) {t : ℝ} :
    h.lineKnot hlam 0 t ∈ M.braid.carrier ↔
      ∃ k : ℤ, t = 2 * Real.pi * lam / (M.slant * M.line.length) + k * (2 * Real.pi) := by
  have hL : (M.line.length : ℝ) ≠ 0 := by exact_mod_cast h.length_pos.ne'
  have hs := h.slant_spec.1.ne'
  rw [h.lineKnot_apply, h.mem_braid_iff hlam']
  refine exists_congr fun k => ?_
  rw [lineTurns]
  constructor <;> intro e
  · field_simp at e ⊢
    linear_combination e
  · rw [e]
    field_simp
    ring

/-! ### The line in the chart -/

/-- A translate of the line in the chart. -/
def IsLine.linePoint (h : M.IsLine) (hlam : |lam| ≤ M.slant) : C(ℝ, ↥chartDomain) :=
  ⟨fun x => ⟨(M.lineAngle x + lam, x), Or.inl (h.onLine_lineAngle x hlam).1⟩,
    ((M.contDiff_lineAngle.continuous.add continuous_const).prodMk continuous_id).subtype_mk _⟩

/-- The piece of a translate of the line over the turns between `x` and `y`. -/
def IsLine.linePath (h : M.IsLine) (hlam : |lam| ≤ M.slant) (x y : ℝ) :
    Path (h.linePoint hlam x) (h.linePoint hlam y) :=
  (Path.segment x y).map (h.linePoint hlam).continuous

/-- Pieces of the line join by adding their words. -/
theorem IsLine.chartReading_linePath_trans (h : M.IsLine) (hlam : |lam| ≤ M.slant) (x y z : ℝ) :
    chartReading (h.linePath hlam x z) =
      chartReading (h.linePath hlam x y) * chartReading (h.linePath hlam y z) := by
  rw [← chartReading_trans, linePath, linePath, linePath, ← Path.map_trans]
  exact chartReading_congr ((SimplyConnectedSpace.paths_homotopic _ _).map _)

/-- **Over one turn the word is the pass at its end.** -/
theorem IsLine.chartReading_linePath_succ (h : M.IsLine) (hlam : |lam| ≤ M.slant) (i : ℤ)
    {u v : ℝ} (hu : u = i) (hv : v = i + 1) :
    chartReading (h.linePath hlam u v) = M.linePass (i - 1) := by
  subst hu hv
  have hx : ∀ t, ((h.linePath hlam i (i + 1)) t).1.2 ∈ Icc (i : ℝ) (i + 1) := fun t => by
    show Path.segment (i : ℝ) (i + 1) t ∈ _
    rw [Path.segment_apply, AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul]
    constructor <;> nlinarith [t.2.1, t.2.2]
  rw [chartReading_up _ hx rfl rfl]
  obtain ⟨r, hr, q, e, ho⟩ := h.exists_over ((i : ℝ) + 1) hlam
  rw [show ((i : ℝ) + 1) = ((i + 1 : ℤ) : ℝ) by push_cast; rfl, Int.floor_intCast] at e
  have hstrand : M.lineStrand (i - 1) = M.lineStrand r := by
    rw [show i - 1 = (r : ℤ) + q * M.line.length by linarith, lineStrand_add]
  obtain ⟨hlo, -⟩ := h.inBand _ (M.lineStrand_mem hr).1
  set b := M.lineAngle ((i : ℝ) + 1) + lam - 2 * Real.pi * q with hb
  have hmem : b ∈ Icc (M.toScale.angle ((M.lineStrand r).bottom - (M.lineStrand r).width))
      (M.toScale.angle ((M.lineStrand r).bottom + (M.lineStrand r).width)) := by
    rw [Scale.Over, blendAt_low (i := i + 1) (by push_cast; linarith) (by push_cast; linarith)]
      at ho
    simpa using ho
  obtain ⟨c1, c2⟩ := M.cos_of_inBand hlo hmem
  have hcos : Real.cos b = Real.cos (M.lineAngle ((i : ℝ) + 1) + lam) := by
    rw [hb, mul_comm (2 * Real.pi), Real.cos_sub_int_mul_two_pi]
  rw [hcos] at c1 c2
  rw [linePass, hstrand]
  split_ifs with hr'
  · exact (passWord_outerRadius_rim (Or.inl (c1 hr')) _).1
  · exact (passWord_outerRadius_centre (Or.inl (c2 hr')) _).1

end Model

/-- **The word of the line of type IX** is the inner pass. -/
theorem chartReading_linePath_modelIX {lam : ℝ} (hlam : |lam| ≤ modelIX.slant) :
    chartReading (modelIX_isLine.linePath hlam 2 3) = FreeGroup.of 0 := by
  rw [modelIX_isLine.chartReading_linePath_succ hlam 2 (by norm_num) (by norm_num), Model.linePass,
    if_neg (by decide)]

/-- **The word of the line of type X** is an inner pass and an outer one. -/
theorem chartReading_linePath_modelX {lam : ℝ} (hlam : |lam| ≤ modelX.slant) :
    chartReading (modelX_isLine.linePath hlam 2 4) = FreeGroup.of 0 * FreeGroup.of 1 := by
  rw [modelX_isLine.chartReading_linePath_trans hlam 2 3 4,
    modelX_isLine.chartReading_linePath_succ hlam 2 (by norm_num) (by norm_num),
    modelX_isLine.chartReading_linePath_succ hlam 3 (by norm_num) (by norm_num),
    Model.linePass, Model.linePass, if_neg (by decide), if_pos (by decide)]

end FloerLinks.Greene.Sporadic

end
