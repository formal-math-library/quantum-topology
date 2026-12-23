/-
A coupon in an upright foot, with its legs given by frames.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.FootCube
import Canon.Lemmas.FurtherNotions.KirbyValue.FrameFigure
import Canon.Lemmas.FurtherNotions.KirbyValue.ShellStep

/-!
# A coupon in an upright foot

The ribbon graph of a coupon with radial legs (`KirbyValue.FootCube`) in the ball of an
upright foot, when all legs have the same colour.

## Main results

* `FurtherNotions.RelativeHandlebody.IsFootProfile.exists_footDiagram`: the ribbon graph has the colour
  of the coupon as value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Metric
open scoped ContDiff Topology

universe v₀ u₀

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The places and directions of the points of a boundary of colour `X`. -/
def endPlaces {C : Type u₀} (X : C) (A : Boundary C) : Set (ℝ × Bool) :=
  {x | ((1 / 2, x.1), (1, 0), X, x.2) ∈ A.pts}

variable {C : Type u₀} [Category.{v₀} C] {X : C} {A B : Boundary C} {φ : AttachingMap} {e : Bool}
  {r c H : ℝ} {b : Bool → ℝ} {a : Arrow C}

/-- The legs of a coupon in an upright foot. -/
theorem footFigure_eq (hφ : IsUprightFoot φ e r) (hA : A.IsCentred) (hB : B.IsCentred)
    (hX : ∀ d : Bool, ∀ x ∈ (if d then B else A).pts, x.2.2.1 = X) (hc : c ∈ Icc 0 2)
    (hb : ∀ d, b d ≤ 2) : footFigure H (φ e 0) r c b A B a =
      (frameFigure H X fun p τ ν => ∃ d : Bool,
        IsRadialLeg φ e d (endPlaces X (if d then B else A)) (Icc c (b d)) p τ ν,
      {(unitSquare.domRestrict fun q => toCube H (φ e (couponSquare c e q)), a)}) := by
  have hpt : ∀ (d : Bool) (j : Fin (if d then B else A).pointList.length),
      (if d then B else A).pointList.get j = ((1 / 2, ((if d then B else A).pointList.get j).1.2),
        (1, 0), X, ((if d then B else A).pointList.get j).2.2.2) := fun d j => by
    have h1 := (if d then B else A).get_pointList_mem j
    have h2 : (if d then B else A).IsCentred := by cases d <;> assumption
    exact Prod.ext (Prod.ext (h2 _ h1).1 rfl) (Prod.ext (h2 _ h1).2 (Prod.ext (hX d _ h1) rfl))
  have hplace : ∀ (D : Space) (ρ : ℝ), ‖D‖ = 1 → ρ ∈ Icc 0 2 →
      φ e (mirror e (ρ • D)) = φ e 0 + (r * ρ) • D := fun D ρ hD hρ => by
    rw [hφ.2 _ (mem_closedBall_zero_iff.2 _), mirror_mirror, smul_smul]
    rw [norm_mirror, norm_smul, hD, mul_one, Real.norm_of_nonneg hρ.1]
    exact hρ.2
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · simp only [footFigure, Prod.fst_sup, Prod.fst_iSup, Set.sup_eq_union, Set.iSup_eq_iUnion,
      union_empty, mem_iUnion]
    constructor
    · rintro ⟨d, j, ρ, hρ, x, hx, w, hw, k, rfl⟩
      have h1 := (if d then B else A).get_pointList_mem j
      rw [hpt d j] at h1
      refine ⟨_, _, _, ⟨d, (((if d then B else A).pointList.get j).1.2,
        ((if d then B else A).pointList.get j).2.2.2), h1, ρ, hρ, rfl, rfl, rfl⟩, x, hx, w, hw,
        k * (outward ((if d then B else A).pointList.get j).2.2.2 * outward d), ?_⟩
      rw [hplace _ ρ (norm_boxDirection _ _) ⟨hc.1.trans hρ.1, hρ.2.trans (hb d)⟩, map_smul,
        smul_smul, smul_smul, hX d _ ((if d then B else A).get_pointList_mem j)]
      have h2 := outward_mul_self d
      have h3 := outward_mul_self ((if d then B else A).pointList.get j).2.2.2
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
      · show (x * (_ * _)) • _ = (x * (_ * _)) • _
        rw [mul_comm (outward d)]
      · show _ + k • _ = _ + (k * (_ * _) * (_ * _)) • _
        congr 2
        linear_combination (-k) * h2 - k * outward d ^ 2 * h3
    · rintro ⟨p, τ, ν, ⟨d, ⟨y, σ⟩, hy, ρ, hρ, rfl, rfl, rfl⟩, x, hx, w, hw, k, rfl⟩
      obtain ⟨j, hj⟩ := List.get_of_mem ((if d then B else A).mem_pointList.2 hy)
      refine ⟨d, j, ρ, ?_⟩
      rw [hj]
      refine ⟨hρ, x, hx, w, hw, k * (outward σ * outward d), ?_⟩
      rw [hplace _ ρ (norm_boxDirection _ _) ⟨hc.1.trans hρ.1, hρ.2.trans (hb d)⟩, map_smul,
        smul_smul, smul_smul, mul_comm (outward d)]
  · simp only [footFigure, Prod.snd_sup, Prod.snd_iSup, rayFigure, Set.sup_eq_union,
      Set.iSup_eq_iUnion, iUnion_empty, empty_union]
    refine congrArg (fun w => ({(w, a)} : Set _)) (funext fun q => ?_)
    have h1 := (norm_couponSquare_le hc.1 e q.2).trans hc.2
    show toCube H (φ e 0 + r • couponSquare c false q) = toCube H (φ e (couponSquare c e q))
    rw [hφ.2 _ (mem_closedBall_zero_iff.2 h1), couponSquare_eq c e, mirror_mirror]

variable [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {top : Bool} {k l : ℝ → ℝ}

/-- **The half of the chart that contains the coupon**, in an upright foot.  The legs on the side
`top` are radial, and on the other side there is at most a vertical leg. -/
theorem IsFootProfile.exists_footDiagram {a b : ℝ} (h : IsFootProfile top c a b k l) (ha : a ≤ 2)
    (hφ : IsUprightFoot φ e r) (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)
    (hX : ∀ d : Bool, ∀ x ∈ (if d then B else A).pts, x.2.2.1 = X ∧
      x.1.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ (d = !top → x.1.2 = 1 / 2))
    (f : A.evalObj ⟶ B.evalObj) (H : ℝ) :
    ∃ D : Diagram A B, D.presentedVal hθ hA hB = f ∧
      D.figure.map (footCube H (φ e 0) r k l ∘ squeeze !top) =
        (frameFigure H X fun p τ ν => ∃ d : Bool,
          IsRadialLeg φ e d (endPlaces X (if d then B else A))
            (Icc c (if d = top then a else outward (!top) * l (level !top))) p τ ν,
        {(unitSquare.domRestrict fun q => toCube H (φ e (couponSquare c e q)), Arrow.mk f)}) := by
  obtain ⟨D, hD, hD'⟩ := h.exists_diagram hθ hA hB (fun d x hx => (hX d x hx).2) f H (φ e 0) hφ.1
  obtain ⟨u, v, h1, -⟩ := h.exists_isCouponProfile
  have h2 := h.mem
  refine ⟨D, hD, hD'.trans (footFigure_eq hφ hA hB (fun d x hx => (hX d x hx).1)
    ⟨h1.radius_pos.le, by linarith [h2.1, h2.2]⟩ fun d => ?_)⟩
  split_ifs
  · exact ha
  · exact h2.2.le.trans ha

end FurtherNotions.RelativeHandlebody

end
