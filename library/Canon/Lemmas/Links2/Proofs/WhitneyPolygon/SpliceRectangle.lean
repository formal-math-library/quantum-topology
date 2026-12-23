/-
Whitney disks spliced with Whitney rectangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleDiscs
import Canon.Lemmas.Links2.Proofs.WhitneyPolygon.RectangleHeights
import Canon.Lemmas.Links2.Proofs.WhitneyPolygon.SpliceTriangle

/-!
# Disks at the vertices of a rectangle

The proofs splice a class of Whitney disks with a class of rectangles at a vertex of the rectangle.
Each of these operations is the official splice of Whitney polygons, with the vertices moved back to
those of the rectangle.

## Main results

* `rectangleClassEquiv_spliceFirst`, `rectangleClassEquiv_spliceSecond`,
  `rectangleClassEquiv_spliceLast`: the splices at the first, the second and the last vertex.
-/

open Complex Metric Set Published2 Published2.WhitneyPolygon HeegaardFloer FloerAnalysis

open scoped Real

noncomputable section

namespace Published2.Links.PolygonSplice

open Links.WhitneyPolygon

variable {X : Type*} [TopologicalSpace X] {Ta Tb Tc Td : Set X} {x x' y y' z v v' : X} {l m m' : ℝ}

/-!
### The first and the last vertex
-/

/-- An incoming neck below the left vertices splices disks to the first vertex of rectangles. -/
theorem splicesPolygons_rectangle_first {α : ℝ} {f g : ShiftProfile} (hn : IsIncomingNeck α f g)
    (h : -1 < l ∧ l < m ∧ m < 1) (hg : ∀ t ∈ Icc l 1, g.toFun t = 0) :
    SplicesPolygons (n := 0) (hn.pinch 1 1) (rectanglePolygon h.1 h.2.1 h.2.2) 0 diskVertices
      (rectanglePolygon h.1 h.2.1 h.2.2) := by
  intro Y _ T x y S w U z hs u v e hu hv
  rw [isWhitneyPolygon_rectangle_iff h] at hu ⊢
  rw [isWhitneyPolygon_disk_iff'] at hv
  rw [show T 0 = U 0 from hs.side_outer 0, show T 1 = U 1 from hs.side_outer 1,
    show T 2 = U 2 from hs.side_outer 2, show T 3 = U 3 from hs.side_outer 3,
    show x 1 = z 1 from hs.point_outer 1 (by decide),
    show x 2 = z 2 from hs.point_outer 2 (by decide)] at hu
  rw [show S 0 = U 0 from hs.side_inner 0, show S 1 = U 1 from hs.side_inner 1,
    show w 0 = z 0 from hs.point_inner 0] at hv
  have hf := hn.fits_rectangle_first (Ta := U 0) (Tb := U 1) (Tc := U 2) (Td := U 3) (x := z 0)
    (x' := x 0) (y := z 1) (z := z 2) (v := y) h.2.1.le hg
  exact Pinch.boundaryIn_splice hv hu hf.lower hf.upper

/-- An outgoing neck above the left vertices splices rectangles to the first vertex of disks. -/
theorem splicesPolygons_rectangle_last {α : ℝ} {f g : ShiftProfile} (hn : IsOutgoingNeck α f g)
    (h : -1 < l ∧ l < m ∧ m < 1) (hf : ∀ t ∈ Icc (-1) m, f.toFun t = 0) :
    SplicesPolygons (n := 2) hn.pinch diskVertices 0 (rectanglePolygon h.1 h.2.1 h.2.2)
      (rectanglePolygon h.1 h.2.1 h.2.2) := by
  intro Y _ T x y S w U z hs u v e hu hv
  rw [isWhitneyPolygon_rectangle_iff h] at hv ⊢
  rw [isWhitneyPolygon_disk_iff'] at hu
  rw [show S 0 = U 0 from hs.side_inner 0, show S 1 = U 1 from hs.side_inner 1,
    show S 2 = U 2 from hs.side_inner 2, show S 3 = U 3 from hs.side_inner 3,
    show w 0 = z 0 from hs.point_inner 0, show w 1 = z 1 from hs.point_inner 1,
    show w 2 = z 2 from hs.point_inner 2] at hv
  rw [show T 0 = U 0 from hs.side_outer 0, show T 1 = U 3 from hs.side_outer 1] at hu
  have hf := hn.fits_rectangle_last (Ta := U 0) (Tb := U 1) (Tc := U 2) (Td := U 3) (x := z 0)
    (y := z 1) (z := z 2) (v := y) (v' := x 0) h.2.1.le hf
  exact Pinch.boundaryIn_splice hv hu hf.lower hf.upper

omit [TopologicalSpace X] in
/-- The sides and the points of a rectangle that arises from a disk and a rectangle. -/
theorem isSplice_rectangle_first (Ta Tb Tc Td : Set X) (x x' y z : X) :
    IsSplice (n := 0) 0 ![Ta, Tb, Tc, Td] ![x', y, z] ![Ta, Tb] ![x] ![Ta, Tb, Tc, Td]
      ![x, y, z] where
  side_outer j := by fin_cases j <;> rfl
  side_inner j := by fin_cases j <;> rfl
  point_outer j hj := by
    fin_cases j
    exacts [absurd rfl hj, rfl, rfl]
  point_inner j := by fin_cases j; rfl

omit [TopologicalSpace X] in
/-- The sides and the points of a rectangle that arises from a rectangle and a disk. -/
theorem isSplice_rectangle_last (Ta Tb Tc Td : Set X) (x y z v' : X) :
    IsSplice (n := 2) 0 ![Ta, Td] ![v'] ![Ta, Tb, Tc, Td] ![x, y, z] ![Ta, Tb, Tc, Td]
      ![x, y, z] where
  side_outer j := by fin_cases j <;> rfl
  side_inner j := by fin_cases j <;> rfl
  point_outer j hj := absurd (Subsingleton.elim j 0) hj
  point_inner j := by fin_cases j <;> rfl

/-- A class of disks spliced with a class of rectangles at their first vertex is the official splice
of polygons. -/
theorem rectangleClassEquiv_spliceFirst (φ : WhitneyClass Ta Tb x x')
    (R : RectangleClass Ta Tb Tc Td x' y z v) :
    rectangleClassEquiv Ta Tb Tc Td x y z v (spliceRectangleFirst φ R) =
      pull _ _ _ _ _ (splice (isSplice_rectangle_first Ta Tb Tc Td x x' y z)
        (rectangleClassEquiv Ta Tb Tc Td x' y z v R) (diskClassEquiv Ta Tb x x' φ)) := by
  obtain ⟨⟨f₁, h₁⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨⟨f₂, h₂⟩, rfl⟩ := Quot.exists_rep R
  exact rectangleClass_disk_rectangle standardHeights
    (splicesPolygons_rectangle_first isIncomingNeck_rectangle standardHeights
      fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.2 ht.1)
    (Subtype.ext ((one_mul _).trans ModelDisk.coe_circlePt_pi_div_two.symm))
    (Subtype.ext ((one_mul _).trans ModelDisk.coe_circlePt_neg_pi_div_two.symm)) _ _ _ _ h₁ h₂
    (isWhitneyPolygon_disk_iff.2 h₁) ((boundaryIn_rectangleBoundary_iff _ _ _ _).1 h₂)

/-- A class of rectangles spliced at their last vertex with a class of disks is the official splice
of polygons. -/
theorem rectangleClassEquiv_spliceLast (R : RectangleClass Ta Tb Tc Td x y z v')
    (φ : WhitneyClass Ta Td v' v) :
    rectangleClassEquiv Ta Tb Tc Td x y z v (spliceRectangleLast R φ) =
      pull _ _ _ _ _ (splice (isSplice_rectangle_last Ta Tb Tc Td x y z v')
        (diskClassEquiv Ta Td v' v φ) (rectangleClassEquiv Ta Tb Tc Td x y z v' R)) := by
  obtain ⟨⟨f₁, h₁⟩, rfl⟩ := Quot.exists_rep R
  obtain ⟨⟨f₂, h₂⟩, rfl⟩ := Quot.exists_rep φ
  exact rectangleClass_rectangle_disk standardHeights
    (splicesPolygons_rectangle_last isOutgoingNeck_rectangle standardHeights
      fun t ht => (ShiftProfile.rampDown_apply _ _ _ _ t).2.1 ht.2)
    (Subtype.ext ((one_mul _).trans ModelDisk.coe_circlePt_pi_div_two.symm))
    (Subtype.ext ((one_mul _).trans ModelDisk.coe_circlePt_neg_pi_div_two.symm)) _ _ _ _ h₁ h₂
    ((boundaryIn_rectangleBoundary_iff _ _ _ _).1 h₁) (isWhitneyPolygon_disk_iff.2 h₂)

/-!
### The second vertex
-/

/-- The pinch `N` with the map `p` of the disk after its second map. -/
def pinchComp (N : Pinch) {p : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)}
    (hp : KeepsSides p) : Pinch where
  __ := N
  snd := p.comp N.snd
  node₂ := p N.node₂
  snd_eq z hz := congrArg p (N.snd_eq z hz)
  snd_deformation := by
    obtain ⟨F, h0, h1, hF⟩ := hp.isCircleDeformation
    obtain ⟨G, k0, k1, hG⟩ := N.snd_deformation
    exact ⟨F.comp (.prodMk .fst G), fun z => (h0 _).trans (k0 z),
      fun z => (h1 _).trans (congrArg p (k1 z)), fun s z hz => hF s _ (hG s z hz)⟩
  norm_node₂ := (hp _ N.norm_node₂).1

/-- An incoming neck left of the third vertex, turned by a quarter of the circle, splices disks to
the second vertex of rectangles, which are read through a map that keeps the sides. -/
theorem splicesPolygons_rectangle_second {α n : ℝ} {f g : ShiftProfile} (hf : IsIncomingNeck α f g)
    (h : -1 < l ∧ l < m ∧ m < 1) (hn : n ∈ Ioo (0 : ℝ) 1) (hm : m' ∈ Ioo (0 : ℝ) 1)
    (hnm : n ^ 2 + m' ^ 2 = 1) (hg : ∀ t ∈ Icc (-n) 1, g.toFun t = 0)
    {p : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)} (hp : IsRectangleMap 0 m' l m p) :
    SplicesPolygons (n := 0) (pinchComp (hf.pinch circleI circleNegI) hp.keepsSides)
      (rectanglePolygon h.1 h.2.1 h.2.2) 1 diskVertices
      (rectanglePolygon (by norm_num) hm.1 hm.2) := by
  intro Y _ T x y S w U z hs u v e hu hv
  rw [isWhitneyPolygon_rectangle_iff h] at hu
  rw [isWhitneyPolygon_disk_iff'] at hv
  rw [isWhitneyPolygon_rectangle_iff ⟨by norm_num, hm.1, hm.2⟩]
  rw [show T 0 = U 0 from hs.side_outer 0, show T 1 = U 1 from hs.side_outer 1,
    show T 2 = U 2 from hs.side_outer 2, show T 3 = U 3 from hs.side_outer 3,
    show x 0 = z 0 from hs.point_outer 0 (by decide),
    show x 2 = z 2 from hs.point_outer 2 (by decide)] at hu
  rw [show S 0 = U 1 from hs.side_inner 0, show S 1 = U 2 from hs.side_inner 1,
    show w 0 = z 1 from hs.point_inner 0] at hv
  have hF := hf.fits_rectangle_second (Ta := U 0) (Tb := U 1) (Tc := U 2) (Td := U 3) (x := z 0)
    (y := z 1) (y' := x 1) (z := z 2) (v := y) hn hm hnm hg
  exact Pinch.boundaryIn_splice (P := hf.pinch circleI circleNegI) (h := e) hv
    (hp.boundaryIn_comp hu) hF.lower hF.upper

omit [TopologicalSpace X] in
/-- The sides and the points of a rectangle that arises from a disk at its second vertex. -/
theorem isSplice_rectangle_second (Ta Tb Tc Td : Set X) (x y y' z : X) :
    IsSplice (n := 0) 1 ![Ta, Tb, Tc, Td] ![x, y', z] ![Tb, Tc] ![y] ![Ta, Tb, Tc, Td]
      ![x, y, z] where
  side_outer j := by fin_cases j <;> rfl
  side_inner j := by fin_cases j <;> rfl
  point_outer j hj := by
    fin_cases j
    exacts [rfl, absurd rfl hj, rfl]
  point_inner j := by fin_cases j; rfl

/-- A class of disks spliced with a class of rectangles at their second vertex is the official
splice of polygons. -/
theorem rectangleClassEquiv_spliceSecond (φ : WhitneyClass Tb Tc y y')
    (R : RectangleClass Ta Tb Tc Td x y' z v) :
    rectangleClassEquiv Ta Tb Tc Td x y z v (spliceRectangleSecond φ R) =
      pull _ _ _ _ _ (splice (isSplice_rectangle_second Ta Tb Tc Td x y y' z)
        (rectangleClassEquiv Ta Tb Tc Td x y' z v R) (diskClassEquiv Tb Tc y y' φ)) := by
  obtain ⟨⟨f₁, h₁⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨⟨f₂, h₂⟩, rfl⟩ := Quot.exists_rep R
  have h35 : -1 < (0 : ℝ) ∧ (0 : ℝ) < 3 / 5 ∧ (3 / 5 : ℝ) < 1 := by norm_num
  have hp := (exists_isRectangleMap h35 standardHeights).choose_spec
  have hN := splicesPolygons_rectangle_second (n := 4 / 5) isIncomingNeck_side standardHeights
    (by norm_num) h35.2 (by norm_num)
    (fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.2 (by linarith [ht.1])) hp
  have e₂ : (pinchComp (isIncomingNeck_side.pinch circleI circleNegI) hp.keepsSides).node₂ =
      ModelDisk.circlePt (-π - Real.arcsin (-1 / 2)) := by
    have e : (turnedNegI circleNegI : ℂ) = -1 := by
      change -Complex.I * -Complex.I = -1
      rw [neg_mul_neg, I_mul_I]
    have hn : ‖(turnedNegI circleNegI : ℂ)‖ = 1 := by rw [e, norm_neg, norm_one]
    have hr : (turnedNegI circleNegI : ℂ).re ≤ 0 := by simp [e]
    have hi : (turnedNegI circleNegI : ℂ).im = 0 := by simp [e]
    have h1 := hp.lower _ hn hr hi.le
    have h2 := (hp.middle _ hn hr hi.ge (hi.trans_le h35.2.1.le)).1
    have h3 := eq_exp_of_re_nonpos (hp.keepsSides _ hn).1 ((hp.keepsSides _ hn).2.2.1 hr)
    rw [le_antisymm h1 h2] at h3
    exact Subtype.ext h3
  have hF := isIncomingNeck_side.fits_rectangle_second (n := 4 / 5) (m := 3 / 5) (Ta := Ta)
    (Tb := Tb) (Tc := Tc) (Td := Td) (x := x) (y := y) (y' := y') (z := z) (v := v) (by norm_num)
    (by norm_num) (by norm_num)
    fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.2 (by linarith [ht.1])
  have b₁ := boundaryIn_discBoundary.2 h₁
  have b₂ := hp.boundaryIn_comp h₂
  have hb := Pinch.boundaryIn_splice (h := hF.eq_node b₁ b₂) b₁ b₂ hF.lower hF.upper
  exact (rectangleClassEquiv_classAt h35 hb).trans ((congrArg _ (mk_splice hN
    (Subtype.ext ((one_mul _).trans ModelDisk.coe_circlePt_pi_div_two.symm)) e₂
    (isSplice_rectangle_second Ta Tb Tc Td x y y' z)
    ((boundaryIn_rectangleBoundary_iff _ _ _ _).1 h₂) (isWhitneyPolygon_disk_iff.2 h₁)
    (hF.eq_node b₁ b₂) ((boundaryIn_rectangleBoundary_iff _ _ _ _).1 hb))).trans
      (pull_trans _ _ _ _ _ _ _))

end Published2.Links.PolygonSplice
