import Canon.Lemmas.Links2.Proofs.RibbonSlices.GeneralPosition

/-!
# Elementary pictures of ribbon graphs

Between two horizontal planes a ribbon graph may be drawn as an elementary one: a crossing, a
minimum, a maximum or a coupon.  Officially, in `Published2.RibbonSlices.IsPiece`, this is read off
from the rows in which horizontal planes cut the graph.  The proofs describe its picture by strands,
in `Canon.Skein.IsElementary`.

Officially the picture is in general position.  For the proofs a ribbon may be tangent to the planes
at the two ends, and the ribbons of a crossing may touch instead of passing one another
transversely.  This is the only difference for pictures with flat coupons, and a horizontal move
removes it.  Officially a coupon need not be flat.

## Main statements

* `Published2.Links.RibbonLayers.isPiece_pictureFigure_iff`: each version in terms of the other one.
* `Published2.Links.RibbonLayers.exists_not_isPiece_bottom`,
  `Published2.Links.RibbonLayers.exists_not_isPiece_top`,
  `Published2.Links.RibbonLayers.exists_not_isPiece_touching`,
  `Published2.Links.RibbonLayers.exists_not_isElementary`: pictures for which they differ.
-/

noncomputable section

open CategoryTheory Set
open Canon (SlicedTangle TangleEnd)
open Canon.Skein (IsElementary IsFramedLeft SpacePicture)
open Published2.Links.RibbonLevel (Coupon piece)
open Published2.RibbonSlices (IsPiece IsRegularCurve IsTransverseLevel IsRowAt IsTransverse)

universe v u

namespace Published2.Links.RibbonLayers

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- **Elementary pieces**: the official version `IsPiece` in terms of the version `IsElementary` of
the proofs, and conversely.

* A flat picture is officially the crossing, minimum, maximum or coupon `g` if and only if it is `g`
  for the proofs, the planes at both ends are transverse and the ribbons cross transversely.
* Any picture is `g` for the proofs if and only if its framing is on the left and a horizontal move
  makes it from a flat picture that is `g` officially. -/
theorem isPiece_pictureFigure_iff {P : SpacePicture V (Coupon V)} {a b : ℝ}
    {g : SlicedTangle.Generator V (Coupon V)} :
    (IsFlatPicture P a b → (IsPiece (pictureFigure P) a b (piece g) ↔
      IsElementary P a b g ∧ IsTransverseLevel (pictureFigure P) a ∧
        IsTransverseLevel (pictureFigure P) b ∧ IsTransverse (pictureFigure P))) ∧
    (IsElementary P a b g ↔ (∀ d ∈ P.ribbons, IsFramedLeft d) ∧ ∃ Q f,
      IsFlatPicture Q a b ∧ IsPiece (pictureFigure Q) a b (piece g) ∧ IsHorizontalMove f Q P) :=
  ⟨fun hP => hP.isPiece_iff, isElementary_iff_exists⟩

/-- **A tangent plane at the lower end**: a flat picture that is a crossing for the proofs, but not
officially, because its ribbons are tangent to the lowest plane. -/
theorem exists_not_isPiece_bottom (x y : TangleEnd V) (o : Bool) :
    ∃ (P : SpacePicture V (Coupon V)) (a b : ℝ), IsFlatPicture P a b ∧
      IsElementary P a b (.crossing x y o) ∧
      ¬IsPiece (pictureFigure P) a b (piece (.crossing x y o)) ∧
      IsTransverseLevel (pictureFigure P) b ∧ IsTransverse (pictureFigure P) := by
  have hπ := Real.pi_pos
  have h := isRise_wave (p := -(Real.pi / 2)) (q := Real.pi / 4) le_rfl (by linarith) (by linarith)
    (by linarith)
  have hab := (h.mem_Ioo.1.trans h.mem_Ioo.2).le
  refine ⟨mirrorPicture ![x, y] o id Real.sin _ _, _, _, h.isFlatPicture _ o, h.isElementary o,
    fun H => ?_, ?_, ?_⟩
  · have := ((h.isFlatPicture _ o).isPiece_iff.1 H).2.1
    rw [h.isTransverseLevel_iff _ o ⟨le_rfl, hab⟩] at this
    simp at this
  · rw [h.isTransverseLevel_iff _ o ⟨hab, le_rfl⟩, (h.mem_of_mem _ ⟨h.lt.le, le_rfl⟩).2]
    simp
  · rw [h.isTransverse_iff]
    simp

/-- **A tangent plane at the upper end**: a flat picture that is a crossing for the proofs, but not
officially, because its ribbons are tangent to the highest plane. -/
theorem exists_not_isPiece_top (x y : TangleEnd V) (o : Bool) :
    ∃ (P : SpacePicture V (Coupon V)) (a b : ℝ), IsFlatPicture P a b ∧
      IsElementary P a b (.crossing x y o) ∧
      ¬IsPiece (pictureFigure P) a b (piece (.crossing x y o)) ∧
      IsTransverseLevel (pictureFigure P) a ∧ IsTransverse (pictureFigure P) := by
  have hπ := Real.pi_pos
  have h := isRise_wave (p := -(Real.pi / 4)) (q := Real.pi / 2) (by linarith) (by linarith)
    (by linarith) le_rfl
  have hab := (h.mem_Ioo.1.trans h.mem_Ioo.2).le
  refine ⟨mirrorPicture ![x, y] o id Real.sin _ _, _, _, h.isFlatPicture _ o, h.isElementary o,
    fun H => ?_, ?_, ?_⟩
  · have := ((h.isFlatPicture _ o).isPiece_iff.1 H).2.2.1
    rw [h.isTransverseLevel_iff _ o ⟨hab, le_rfl⟩] at this
    simp at this
  · rw [h.isTransverseLevel_iff _ o ⟨le_rfl, hab⟩, (h.mem_of_mem _ ⟨le_rfl, h.lt.le⟩).2]
    simp
  · rw [h.isTransverse_iff]
    simp

/-- **Touching ribbons**: a flat picture that is a crossing for the proofs, but not officially,
because its ribbons have the same slope where one passes behind the other. -/
theorem exists_not_isPiece_touching (x y : TangleEnd V) (o : Bool) :
    ∃ (P : SpacePicture V (Coupon V)) (a b : ℝ), IsFlatPicture P a b ∧
      IsElementary P a b (.crossing x y o) ∧
      ¬IsPiece (pictureFigure P) a b (piece (.crossing x y o)) ∧
      IsTransverseLevel (pictureFigure P) a ∧ IsTransverseLevel (pictureFigure P) b := by
  have h := isRise_cube
  refine ⟨mirrorPicture ![x, y] o _ id _ _, _, _, h.isFlatPicture _ o, h.isElementary o,
    fun H => ?_, ?_, ?_⟩
  · have := ((h.isFlatPicture _ o).isPiece_iff.1 H).2.2.2
    rw [h.isTransverse_iff] at this
    simp at this
  · rw [h.isTransverseLevel_iff _ o ⟨le_rfl, by norm_num⟩]
    simp
  · rw [h.isTransverseLevel_iff _ o ⟨by norm_num, le_rfl⟩]
    simp

/-- **Other coupons**: a tilted coupon without strands is an elementary piece officially, but not
for the proofs, which draw all coupons as flat rectangles. -/
theorem exists_not_isElementary (f : Coupon V [] []) :
    ∃ (P : SpacePicture V (Coupon V)) (a b : ℝ), IsRegularCurve (pictureFigure P) ∧
      (∀ d ∈ P.ribbons, IsFramedLeft d) ∧ (∀ z ∈ P.points, z 1 ∈ Icc a b) ∧
      IsPiece (pictureFigure P) a b (piece (.coupon f)) ∧ ¬IsElementary P a b (.coupon f) := by
  set κ : Icc (0 : ℝ × ℝ) 1 → EuclideanSpace ℝ (Fin 3) := fun q => !₂[q.1.1, q.1.2, q.1.1]
  set P : SpacePicture V (Coupon V) := (∅, {(κ, ⟨[], [], f⟩)})
  have h1 : (pictureFigure P).1 = ∅ := eq_empty_of_forall_notMem fun _ ⟨_, h, _⟩ => h
  have h2 : (pictureFigure P).2 = {(fun q => (q.1.1, q.1.1, q.1.2), Arrow.mk f)} := by
    rw [pictureFigure, image_singleton]
    congr
  have hrow : ∀ t, (∀ q : RibbonGraphB.unitSquare, q.1.2 ≠ t) → IsRowAt (pictureFigure P) t [] := by
    refine fun t ht => Published2.RibbonSlices.isRowAt_nil (by simp [h1]) ?_
    rw [h2]
    rintro _ rfl
    exact ht
  refine ⟨P, -1, 2, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> simp [h1]
  · exact fun _ hd => hd.elim
  · rintro _ (⟨_, hd, -⟩ | hz)
    · exact hd.elim
    · obtain ⟨_, rfl, q, rfl⟩ := mem_iUnion₂.1 hz
      have h3 : (0 : ℝ) ≤ q.1.2 := q.2.1.2
      have h4 : q.1.2 ≤ (1 : ℝ) := q.2.2.2
      exact ⟨(by linarith : (-1 : ℝ) ≤ q.1.2), (by linarith : q.1.2 ≤ (2 : ℝ))⟩
  · refine ⟨by simp [h1], 0, 1, by norm_num, by norm_num, by norm_num,
      fun t ht => hrow t fun q hq => ht.2.not_ge (hq ▸ q.2.2.1),
      fun t ht => hrow t fun q hq => ht.1.not_ge (hq ▸ q.2.2.2), by norm_num,
      fun q => (q.1.1, q.1.1, q.1.2), by rw [h2]; rfl, fun k hk _ => by rwa [h2] at hk,
      fun _ => ⟨id, id⟩, fun _ _ => Iff.rfl, fun _ _ _ h => h, by simp [h1]⟩
  · rintro ⟨c, r, h, _, hr, -, -, -, hc, -⟩
    have h3 := congrArg Prod.fst (singleton_injective hc)
    have h4 := congrArg (fun z => z 2) (congrFun h3 ⟨(0, 0), le_rfl, zero_le_one⟩)
    have h5 := congrArg (fun z => z 2) (congrFun h3 ⟨(1, 1), zero_le_one, le_rfl⟩)
    simp [κ, Canon.Skein.RibbonExamples.flatCoupon_apply] at h4 h5
    linarith

end Published2.Links.RibbonLayers
