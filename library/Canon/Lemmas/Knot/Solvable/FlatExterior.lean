/-
The exterior of a flat disc in the 4-ball is a 4-manifold.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.ConnectedSum.Glue
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.TopManifold.EuclideanEmbedding
import Canon.Lemmas.TopManifold.TwoPieceChart

/-!
# The exterior of a flat disc

Let `ν : D² × ℂ → B⁴` be an open embedding: a flat disc `ν (D² × {0})` in the 4-ball with a
trivialised neighbourhood.  What remains of the ball when the open unit disc bundle is removed is a
compact topological 4-manifold.  Its boundary is made up of the remaining part of the 3-sphere and
of the circle bundle `ν (D² × S¹)`, which meet in a torus: the corners there are smoothed.

## Main definitions and results

* `Knot.FlatDisc.exterior ν`: the exterior.
* `Knot.FlatDisc.isTopologicalManifold_exterior`, `Knot.FlatDisc.mem_boundary_exterior_iff`.
* `Knot.FlatDisc.nonempty_orientation_exterior`.
-/

open Metric Set Topology TopManifold
open scoped NNReal

noncomputable section

namespace Knot.FlatDisc

variable {ν : closedBall (0 : ℂ) 1 × ℂ → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The exterior of a flat disc: the complement of the open unit disc bundle. -/
def exterior (ν : closedBall (0 : ℂ) 1 × ℂ → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (ν '' {p | ‖p.2‖ < 1})ᶜ

/-- A point of the disc bundle lies in the exterior when its fibre coordinate is not in the open
unit disc. -/
theorem apply_mem_exterior_iff (hν : IsOpenEmbedding ν) {p : closedBall (0 : ℂ) 1 × ℂ} :
    ν p ∈ exterior ν ↔ 1 ≤ ‖p.2‖ := by
  rw [exterior, mem_compl_iff, hν.injective.mem_set_image, mem_ofPred_eq, not_lt]

/-- The disc bundle meets the 3-sphere over the boundary of the disc. -/
theorem norm_apply_eq_one_iff (hν : IsOpenEmbedding ν) (p : closedBall (0 : ℂ) 1 × ℂ) :
    ‖(ν p : EuclideanSpace ℝ (Fin 4))‖ = 1 ↔ ‖(p.1 : ℂ)‖ = 1 := by
  have h2 := mem_boundary_iff_of_isOpenEmbedding (n := 4) hν p
  have h3 := mem_boundary_prod_iff (k := 2) (m := 2) (Manifold3.exists_complexClosedBall_chart p.1)
    ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, mem_univ p.2⟩
  rw [boundary_closedBall] at h2
  rw [boundary_complexClosedBall] at h3
  exact h2.trans h3

/-- The exterior is closed. -/
theorem isClosed_exterior (hν : IsOpenEmbedding ν) : IsClosed (exterior ν) :=
  (hν.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl

/-- The exterior is compact. -/
theorem compactSpace_exterior (hν : IsOpenEmbedding ν) : CompactSpace (exterior ν) :=
  isCompact_iff_compactSpace.1 (isClosed_exterior hν).isCompact

/-! ### The shell around the disc bundle -/

/-- The direction of a vector of length at least one. -/
def direction (w : {w : ℂ // 1 ≤ ‖w‖}) : Circle :=
  ⟨w.1 / ‖w.1‖, by
    have h : ‖w.1‖ ≠ 0 := (one_pos.trans_le w.2).ne'
    simp [Submonoid.unitSphere, h]⟩

theorem continuous_direction : Continuous direction := by
  refine Continuous.subtype_mk (continuous_subtype_val.div (by fun_prop) fun w => ?_) _
  exact Complex.ofReal_ne_zero.2 (one_pos.trans_le w.2).ne'

/-- The part of the disc bundle that lies in the exterior is a collar of `D² × S¹`. -/
def shellHomeomorph (hν : IsOpenEmbedding ν) :
    (closedBall (0 : ℂ) 1 × Circle) × ℝ≥0 ≃ₜ ν ⁻¹' exterior ν where
  toFun q := ⟨(q.1.1, ((1 + q.2 : ℝ) : ℂ) * q.1.2), by
    rw [mem_preimage, apply_mem_exterior_iff hν]
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp⟩
  invFun p := ((p.1.1, direction ⟨p.1.2, (apply_mem_exterior_iff hν).1 p.2⟩),
    ⟨‖p.1.2‖ - 1, sub_nonneg.2 ((apply_mem_exterior_iff hν).1 p.2)⟩)
  left_inv q := by
    have h : ‖((1 + q.2 : ℝ) : ℂ) * q.1.2‖ = 1 + q.2 := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have h0 : ((1 + q.2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    refine Prod.ext (Prod.ext rfl (Circle.ext ?_)) (NNReal.eq ?_)
    · show ((1 + q.2 : ℝ) : ℂ) * q.1.2 / (‖((1 + q.2 : ℝ) : ℂ) * q.1.2‖ : ℝ) = q.1.2
      rw [h, mul_div_cancel_left₀ _ h0]
    · show ‖((1 + q.2 : ℝ) : ℂ) * q.1.2‖ - 1 = q.2
      rw [h, add_sub_cancel_left]
  right_inv p := by
    have h := (apply_mem_exterior_iff hν).1 p.2
    have h0 : (‖p.1.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (one_pos.trans_le h).ne'
    refine Subtype.ext (Prod.ext rfl ?_)
    show ((1 + (‖p.1.2‖ - 1) : ℝ) : ℂ) * (p.1.2 / ‖p.1.2‖) = p.1.2
    rw [add_sub_cancel, mul_div_cancel₀ _ h0]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.prodMk (by fun_prop)
      (continuous_direction.comp (Continuous.subtype_mk (by fun_prop) _))) ?_
    exact Continuous.subtype_mk (by fun_prop) _

/-- The collar of `D² × S¹` in the exterior. -/
def shell (hν : IsOpenEmbedding ν) (q : (closedBall (0 : ℂ) 1 × Circle) × ℝ≥0) : exterior ν :=
  (exterior ν).restrictPreimage ν (shellHomeomorph hν q)

theorem coe_shell (hν : IsOpenEmbedding ν) (q : (closedBall (0 : ℂ) 1 × Circle) × ℝ≥0) :
    (shell hν q : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      ν (q.1.1, ((1 + q.2 : ℝ) : ℂ) * q.1.2) := rfl

theorem isOpenEmbedding_shell (hν : IsOpenEmbedding ν) : IsOpenEmbedding (shell hν) :=
  (hν.restrictPreimage _).comp (shellHomeomorph hν).isOpenEmbedding

theorem mem_range_shell_iff (hν : IsOpenEmbedding ν) {x : exterior ν} :
    x ∈ range (shell hν) ↔ (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range ν := by
  rw [show shell hν = (exterior ν).restrictPreimage ν ∘ shellHomeomorph hν from rfl,
    (shellHomeomorph hν).surjective.range_comp, range_restrictPreimage, mem_preimage]

/-! ### The part away from the disc bundle -/

/-- The points away from the closed unit disc bundle. -/
def outer (ν : closedBall (0 : ℂ) 1 × ℂ → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (ν '' {p | ‖p.2‖ ≤ 1})ᶜ

theorem isOpen_outer (hν : IsOpenEmbedding ν) : IsOpen (outer ν) := by
  have h : {p : closedBall (0 : ℂ) 1 × ℂ | ‖p.2‖ ≤ 1} = univ ×ˢ closedBall 0 1 := by
    ext p
    simp
  rw [outer, h]
  exact ((isCompact_univ.prod (isCompact_closedBall _ _)).image hν.continuous).isClosed.isOpen_compl

theorem outer_subset : outer ν ⊆ exterior ν :=
  compl_subset_compl.2 (image_mono fun _ hp => (mem_ofPred_eq ▸ hp : _ < _).le)

theorem isOpenEmbedding_outer (hν : IsOpenEmbedding ν) :
    IsOpenEmbedding (inclusion (outer_subset (ν := ν))) :=
  ⟨.inclusion _, by
    rw [range_inclusion]
    exact (isOpen_outer hν).preimage continuous_subtype_val⟩

/-- A point of the exterior lies in the shell or away from the disc bundle. -/
theorem mem_range_shell_or (hν : IsOpenEmbedding ν) (x : exterior ν) :
    x ∈ range (shell hν) ∨ (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ outer ν := by
  refine or_iff_not_imp_left.2 fun h h' => h ((mem_range_shell_iff hν).2 ?_)
  exact image_subset_range _ _ h'

/-! ### The manifold -/

/-- **The exterior of a flat disc is a 4-manifold.** -/
theorem isTopologicalManifold_exterior (hν : IsOpenEmbedding ν) :
    IsTopologicalManifold 4 (exterior ν) := by
  refine isTopologicalManifold_of_cover
    ((isTopologicalManifold_complexClosedBall.prod (k := 2) (m := 1) exists_chart_circle).prod_one
      isTopologicalManifold_nnreal)
    (isTopologicalManifold_closedBall.of_isOpenEmbedding
      (isOpen_outer hν).isOpenEmbedding_subtypeVal)
    (isOpenEmbedding_shell hν) (isOpenEmbedding_outer hν) (eq_univ_of_forall fun x => ?_)
  rw [range_inclusion]
  exact mem_range_shell_or hν x

/-- **The boundary of the exterior of a flat disc**: the remaining part of the 3-sphere and the
unit circle bundle. -/
theorem mem_boundary_exterior_iff (hν : IsOpenEmbedding ν) (x : exterior ν) :
    x ∈ boundary 4 (exterior ν) ↔
      ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 ∨ ∃ p, ‖p.2‖ = 1 ∧ ν p = x := by
  by_cases hx : x ∈ range (shell hν)
  · obtain ⟨⟨⟨z, u⟩, r⟩, rfl⟩ := hx
    have h1 : ((z, u), r) ∈ boundary (3 + 1) ((closedBall (0 : ℂ) 1 × Circle) × ℝ≥0) ↔
        (z, u) ∈ boundary 3 (closedBall (0 : ℂ) 1 × Circle) ∨ r ∈ boundary 1 ℝ≥0 :=
      mem_boundary_prod_iff_of_halfSpace_charts
        ((isTopologicalManifold_complexClosedBall.prod (k := 2) (m := 1)
          exists_chart_circle).exists_halfSpace_chart _)
        (isTopologicalManifold_nnreal.exists_halfSpace_chart _)
    have h2 : (z, u) ∈ boundary (2 + 1) (closedBall (0 : ℂ) 1 × Circle) ↔ z ∈ boundary 2 _ :=
      mem_boundary_prod_iff (k := 2) (m := 1) (Manifold3.exists_complexClosedBall_chart z)
        (exists_chart_circle u)
    rw [mem_boundary_iff_of_isOpenEmbedding (n := 4) (isOpenEmbedding_shell hν)]
    refine h1.trans (or_congr (h2.trans ?_) ?_)
    · rw [boundary_complexClosedBall, coe_shell, norm_apply_eq_one_iff hν]
      rfl
    · rw [boundary_nnreal, mem_singleton_iff, coe_shell]
      have h3 : ‖((1 + r : ℝ) : ℂ) * u‖ = 1 + r := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      constructor
      · rintro rfl
        exact ⟨_, by rw [h3, NNReal.coe_zero, add_zero], rfl⟩
      · rintro ⟨p, hp, hpx⟩
        rw [hν.injective hpx, h3] at hp
        exact NNReal.eq (by simpa using hp)
  · have ho : (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ outer ν :=
      (mem_range_shell_or hν x).resolve_left hx
    have h1 := mem_boundary_iff_of_isOpenEmbedding (n := 4) (isOpenEmbedding_outer hν) ⟨x, ho⟩
    have h2 := mem_boundary_iff_of_isOpenEmbedding (n := 4)
      (isOpen_outer hν).isOpenEmbedding_subtypeVal ⟨x, ho⟩
    rw [boundary_closedBall] at h2
    refine (h1.trans h2.symm).trans ((or_iff_left ?_).symm)
    rintro ⟨p, hp, hpx⟩
    exact ho ⟨p, hp.le, hpx⟩

/-- **The exterior of a flat disc is orientable**: its interior lies in `ℝ⁴`. -/
theorem nonempty_orientation_exterior (hν : IsOpenEmbedding ν) :
    Nonempty (Orientation 4 (exterior ν)) := by
  refine nonempty_orientation_of_isOpenEmbedding_euclidean
    (fun x => ((x : exterior ν) : EuclideanSpace ℝ (Fin 4))) ?_
  refine ⟨IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal), ?_⟩
  have h : IsOpen (Subtype.val '' (Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 4)) 1 ∩
      outer ν)) := by
    obtain ⟨U, hU, hUo⟩ := isOpen_induced_iff.1 (isOpen_outer hν)
    rw [← hUo, ← preimage_inter, Subtype.image_preimage_coe, inter_eq_right.2
      (inter_subset_left.trans ball_subset_closedBall)]
    exact isOpen_ball.inter hU
  convert h using 1
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have hx : (x : exterior ν) ∉ boundary 4 _ := x.2
    rw [mem_boundary_exterior_iff hν, not_or] at hx
    refine ⟨_, ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.1.1.2) hx.1), ?_⟩,
      rfl⟩
    rintro ⟨p, hp, hpx⟩
    refine hx.2 ⟨p, le_antisymm hp ((apply_mem_exterior_iff hν).1 ?_), hpx⟩
    rw [hpx]
    exact x.1.2
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨⟨⟨x, outer_subset hx2⟩, fun hb => ?_⟩, rfl⟩
    rcases (mem_boundary_exterior_iff hν _).1 hb with h1 | ⟨p, hp, hpx⟩
    · exact (mem_ball_zero_iff.1 hx1).ne h1
    · exact hx2 ⟨p, hp.le, hpx⟩

end Knot.FlatDisc
