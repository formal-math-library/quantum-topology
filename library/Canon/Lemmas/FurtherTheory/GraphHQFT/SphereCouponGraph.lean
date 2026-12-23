/-
A coupon without arcs in the sphere.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConstantGraph
import Canon.Lemmas.FurtherTheory.GraphHQFT.Drawn.Box

/-!
# A coupon without arcs in the sphere

One coupon without arcs is a graph that is not upright.

## Main definitions

* `FurtherTheory.GraphHQFT.sphereCoupon`: the ribbon graph.
* `FurtherTheory.GraphHQFT.sphereCouponGraph`: the `G`-graph, with the constant map.
-/

open DefectTQFT Set FieldTheoryResults.SurgeryHQFT ShortProofs.SurgeryHQFT
open scoped Manifold ContDiff

universe v'

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] (x : X)

/-- A flat box beside a page without strands, at the place `a`. -/
def flatBox (a : ℝ) (q : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint 0 ((a + q.1 * (1 / 8) : ℝ) - (q.2.2 / 8 : ℝ) * Complex.I)
    (Real.pi / 4 * (1 - 2 * q.2.1))

theorem flatBox_apply_two (a : ℝ) (q : ℝ × ℝ × ℝ) : flatBox a q 2 = q.2.2 / 8 := by
  simp [flatBox, spacePoint_apply_two]

/-- A coupon without arcs in the sphere, at the place `a`. -/
def flatCoupon {a : ℝ} (ha : a < -(1 / 8)) : RibbonGraph sphereBare.toCobordism where
  arcs := 0
  coupons := 1
  legs _ _ := []
  arc := Fin.elim0
  coupon _ q := spaceSphere (flatBox a q)
  isThick_arc r := r.elim0
  isThick_coupon _ := .of_isBoxEmbedding (isBoxEmbedding_page (by norm_num) (by
    rw [Nat.cast_zero]
    linarith))
  arc_eq_coupon _ _ i := i.elim0
  coupon_disjoint c c' h := absurd (Subsingleton.elim c c') h
  arc_disjoint r := r.elim0
  arc_coupon r := r.elim0
  end_notMem r := r.elim0

theorem flatCoupon_low {a : ℝ} (ha : a < -(1 / 8)) (e) (q) (hq : q ∈ box) :
    ∃ p : EuclideanSpace ℝ (Fin 3), p 2 < 1 ∧ (flatCoupon ha).thick e q = spaceSphere p := by
  rcases e with r | c
  · exact r.elim0
  · exact ⟨flatBox a q, by rw [flatBox_apply_two]; linarith [hq.2.2.2], rfl⟩

theorem nonempty_support_flatCoupon {a : ℝ} (ha : a < -(1 / 8)) :
    (flatCoupon ha).support.Nonempty :=
  ⟨_, .inl (mem_iUnion.2 ⟨(0 : Fin 1), mem_image_of_mem _ (x := (0, 0, 0)) (by simp)⟩)⟩

/-- The place of the coupon that is drawn. -/
abbrev besidePage : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  flatBox (-(5 / 8))

/-- A coupon without arcs in the sphere. -/
abbrev sphereCoupon : RibbonGraph sphereBare.toCobordism :=
  flatCoupon (a := -(5 / 8)) (by norm_num)

/-- The points above the coupon are off it. -/
theorem sphereCoupon_above {p : EuclideanSpace ℝ (Fin 3)} (hp : 0 < p 2) :
    spaceSphere p ∈ sphereCoupon.supportᶜ := by
  rintro (h | h)
  · obtain ⟨c, ⟨s, t, z⟩, ⟨-, -, rfl : z = 0⟩, h⟩ := mem_iUnion.1 h
    obtain rfl := spaceSphere_injective h
    simp [flatBox_apply_two] at hp
  · exact (mem_iUnion.1 h).choose.elim0

/-- The viewer stands above the coupon. -/
def sphereCouponViewer : EuclideanSpace ℝ (Fin 3) :=
  besidePage (1 / 2, 1 / 2, 8)

theorem sphereCouponViewer_apply_two : sphereCouponViewer 2 = 1 := by
  norm_num [sphereCouponViewer, flatBox_apply_two]

/-- The straight track of the coupon, from above. -/
def sphereCouponTrack (c : Fin sphereCoupon.coupons) :
    Path (⟨spaceSphere sphereCouponViewer,
      sphereCoupon_above (sphereCouponViewer_apply_two ▸ one_pos)⟩ : ↥sphereCoupon.supportᶜ)
        (sphereCoupon.copy (.inr c)) where
  toFun s := ⟨spaceSphere (besidePage (1 / 2, 1 / 2, 8 - 7 * s)), sphereCoupon_above
    (by rw [flatBox_apply_two]; linarith [s.2.2])⟩
  continuous_toFun := by
    refine .subtype_mk (contMDiff_spaceSphere.continuous.comp ?_) _
    unfold besidePage flatBox spacePoint Braid.ClosedBraid.cyl
    fun_prop
  source' := by simp [sphereCouponViewer]
  target' := by
    refine Subtype.ext (congrArg spaceSphere (congrArg besidePage ?_))
    norm_num [RibbonGraph.centre]

/-- The sphere with this coupon and the constant map. -/
def sphereCouponGraph : GGraph X x :=
  constantGraph (Γ := sphereCoupon) (flatCoupon_low _) sphereCouponViewer_apply_two.ge x
    (nonempty_support_flatCoupon _)

theorem not_isUpright_sphereCoupon : ¬ sphereCoupon.IsUpright := fun h =>
  (h.2 (0 : Fin 1)).2.ne rfl

end FurtherTheory.GraphHQFT

end
