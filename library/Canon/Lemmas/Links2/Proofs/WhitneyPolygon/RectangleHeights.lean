/-
Whitney rectangles with left vertices at any heights, and rectangles that arise by splicing.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSplice
import Canon.Lemmas.Links2.Proofs.WhitneyPolygon.Rectangle
import Canon.Lemmas.Links2.Proofs.WhitneyPolygon.SplicePinch

/-!
# Splices that are rectangles

The proofs splice two triangles, or a disk and a rectangle, to a rectangle, along any pinch of the
disk that fits (`FloerAnalysis.Pinch.Fits.rectangleClass`).  When the pinch makes polygons out of
polygons, this is the official splice of Whitney polygons.

## Main results

* `rectangleClassEquiv_classAt`: the class of a rectangle with left vertices at any heights.
* `rectangleClass_disk_rectangle`, `rectangleClass_triangles`, `rectangleClass_rectangle_disk`: the
  class of a rectangle that is spliced along a pinch.
-/

open Complex Metric Set Published2 Published2.WhitneyPolygon HeegaardFloer FloerAnalysis

open scoped Real

noncomputable section

namespace Published2.Links.PolygonSplice

open Links.WhitneyPolygon

variable {X : Type*} [TopologicalSpace X]

/-!
### Moving the vertices twice
-/

/-- Maps of the disk that respect the sides of polygons compose. -/
theorem respectsSides_comp {k : ℕ} {P Q R : PolygonVertices k}
    {f f' : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)} {g g' : ℝ → ℝ}
    (hf : RespectsSides P Q f g) (hf' : RespectsSides Q R f' g') :
    RespectsSides P R (f'.comp f) (g' ∘ g) where
  continuous := hf'.continuous.comp hf.continuous
  map_exp t ht z hz := by
    obtain ⟨j, hj⟩ := exists_side P ⟨ht.1, ht.2.trans_eq (by rw [P.angle_last, sub_add_cancel])⟩
    exact hf'.map_exp _ (mem_turn Q j (hf.map_side j t hj)) _ (hf.map_exp t ht z hz)
  map_angle i := by rw [Function.comp_apply, hf.map_angle, hf'.map_angle]
  map_side j t ht := hf'.map_side j _ (hf.map_side j t ht)

/-- Moving the vertices of a polygon twice moves them once. -/
theorem pull_trans {k : ℕ} (P Q R : PolygonVertices k) (T : Fin (k + 1) → Set X) (x : Fin k → X)
    (y : X) (φ : PolygonClass R T x y) : pull P Q T x y (pull Q R T x y φ) = pull P R T x y φ := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  exact mk_comp_eq_pull (respectsSides_comp (respectsSides_moveMap P Q) (respectsSides_moveMap Q R))
    hu

/-!
### Rectangles at any heights
-/

variable {Ta Tb Tc Td : Set X} {x y z v : X} {l m l' m' : ℝ}

/-- The map of the disk that moves the vertices of rectangles keeps the sides, in the sense of the
proofs. -/
theorem isRectangleMap_moveMap (h : -1 < l ∧ l < m ∧ m < 1) (h' : -1 < l' ∧ l' < m' ∧ m' < 1) :
    IsRectangleMap l m l' m' (moveMap (rectanglePolygon h.1 h.2.1 h.2.2)
      (rectanglePolygon h'.1 h'.2.1 h'.2.2)) := by
  have h1 : BoundaryIn (rectangleBoundary l' m' {ζ : closedBall (0 : ℂ) 1 | 0 ≤ (ζ : ℂ).re}
      {ζ | (ζ : ℂ).re ≤ 0 ∧ (ζ : ℂ).im ≤ l'}
      {ζ | (ζ : ℂ).re ≤ 0 ∧ l' ≤ (ζ : ℂ).im ∧ (ζ : ℂ).im ≤ m'}
      {ζ | (ζ : ℂ).re ≤ 0 ∧ m' ≤ (ζ : ℂ).im} (turnedNegI 1)
      (ModelDisk.circlePt (-π - Real.arcsin l')) (ModelDisk.circlePt (-π - Real.arcsin m'))
      (turnedI 1)) (ContinuousMap.id _) := fun ζ hζ =>
    ⟨fun e => Subtype.ext (e.trans (one_mul _).symm),
      fun hr e => Subtype.ext (e ▸ eq_exp_of_re_nonpos hζ hr),
      fun hr e => Subtype.ext (e ▸ eq_exp_of_re_nonpos hζ hr),
      fun e => Subtype.ext (e.trans (one_mul _).symm), id, And.intro,
      fun h1 h2 h3 => ⟨h1, h2, h3⟩, And.intro⟩
  have h2 := (boundaryIn_rectangleBoundary_iff h.1 h.2.1 h.2.2 _).2
    (comp_moveMap ((boundaryIn_rectangleBoundary_iff h'.1 h'.2.1 h'.2.2 _).1 h1))
  refine ⟨fun ζ hζ => ?_, h.2.1.le, fun ζ hζ hr hi => ((h2 ζ hζ).2.2.2.2.2.1 hr hi).2,
    fun ζ hζ hr h3 h4 => ((h2 ζ hζ).2.2.2.2.2.2.1 hr h3 h4).2,
    fun ζ hζ hr hi => ((h2 ζ hζ).2.2.2.2.2.2.2 hr hi).2⟩
  obtain ⟨hx, -, -, hv, ha, hb, hc, hd⟩ := h2 ζ hζ
  refine ⟨(norm_turn _ _ _).trans hζ, ha, fun hr => ?_,
    fun e => (congrArg Subtype.val (hv e)).trans (one_mul _),
    fun e => (congrArg Subtype.val (hx e)).trans (one_mul _)⟩
  rcases le_total (ζ : ℂ).im l with h3 | h3
  · exact (hb hr h3).1
  · rcases le_total (ζ : ℂ).im m with h4 | h4
    · exact (hc hr h3 h4).1
    · exact (hd hr h4).1

/-- The class of a rectangle with left vertices at the heights `l` and `m`, in the sense of the
proofs, is that of the polygon with the left vertices moved to the standard heights. -/
theorem rectangleClassEquiv_classAt (h : -1 < l ∧ l < m ∧ m < 1) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v) u) :
    rectangleClassEquiv Ta Tb Tc Td x y z v (rectangleClassAt h u hu) =
      pull _ (rectanglePolygon h.1 h.2.1 h.2.2) _ _ _
        (Quot.mk _ ⟨u, (boundaryIn_rectangleBoundary_iff _ _ _ u).1 hu⟩) :=
  congrArg _ (rectangleClassAt_eq h hu (isRectangleMap_moveMap standardHeights h))

/-- Polygons with the vertices of a rectangle, as rectangles of the proofs. -/
theorem isWhitneyPolygon_rectangle_iff (h : -1 < l ∧ l < m ∧ m < 1) {T : Fin 4 → Set X}
    {p : Fin 3 → X} {u : C(closedBall (0 : ℂ) 1, X)} :
    IsWhitneyPolygon (rectanglePolygon h.1 h.2.1 h.2.2) T p v u ↔
      BoundaryIn (rectangleBoundary l m (T 0) (T 1) (T 2) (T 3) (p 0) (p 1) (p 2) v) u := by
  have eT : ![T 0, T 1, T 2, T 3] = T := by ext1 j; fin_cases j <;> rfl
  have ep : ![p 0, p 1, p 2] = p := by ext1 j; fin_cases j <;> rfl
  rw [boundaryIn_rectangleBoundary_iff h.1 h.2.1 h.2.2, eT, ep]

/-- Polygons with two vertices, as disks of the proofs. -/
theorem isWhitneyPolygon_disk_iff' {T : Fin 2 → Set X} {p : Fin 1 → X}
    {u : C(closedBall (0 : ℂ) 1, X)} :
    IsWhitneyPolygon diskVertices T p v u ↔ BoundaryIn (discBoundary (T 0) (T 1) (p 0) v) u := by
  have eT : ![T 0, T 1] = T := by ext1 j; fin_cases j <;> rfl
  have ep : ![p 0] = p := by ext1 j; fin_cases j; rfl
  rw [boundaryIn_discBoundary, ← isWhitneyPolygon_disk_iff, eT, ep]

/-!
### Rectangles spliced along any pinch
-/

section Pinch

variable {N : Pinch} {B₁ B₂ : closedBall (0 : ℂ) 1 → Set X} {nd : X}
  {Q₁ Q₂ : C(closedBall (0 : ℂ) 1, X) → Prop} {f₁ f₂ : C(closedBall (0 : ℂ) 1, X)}

/-- Let a pinch make rectangles with left vertices at the heights `l` and `m` out of disks and
rectangles.  The class that the proofs give to such a rectangle is the official splice. -/
theorem rectangleClass_disk_rectangle (h : -1 < l ∧ l < m ∧ m < 1) {P : PolygonVertices 3}
    {i : Fin 3} {Q : PolygonVertices 1}
    (hN : SplicesPolygons (n := 0) N P i Q (rectanglePolygon h.1 h.2.1 h.2.2))
    (e₁ : N.node₁ = ModelDisk.circlePt (Q.angle 0))
    (e₂ : N.node₂ = ModelDisk.circlePt (P.angle i.succ.castSucc)) {T : Fin 4 → Set X}
    {p : Fin 3 → X} {S : Fin 2 → Set X} {w : Fin 1 → X}
    (hs : IsSplice (n := 0) i T p S w ![Ta, Tb, Tc, Td] ![x, y, z])
    (hP : N.Fits B₁ B₂ (rectangleBoundary l m Ta Tb Tc Td x y z v) nd)
    (k₁ : ∀ f, Q₁ f ↔ BoundaryIn B₁ f) (k₂ : ∀ f, Q₂ f ↔ BoundaryIn B₂ f) (h₁ : Q₁ f₁)
    (h₂ : Q₂ f₂) (h₁' : IsWhitneyPolygon Q S w (p i) f₁) (h₂' : IsWhitneyPolygon P T p v f₂) :
    rectangleClassEquiv Ta Tb Tc Td x y z v
        (hP.rectangleClass h k₁ k₂ (Quot.mk _ ⟨f₁, h₁⟩) (Quot.mk _ ⟨f₂, h₂⟩)) =
      pull _ (spliceVertices P i Q) _ _ _
        (splice hs (Quot.mk _ ⟨f₂, h₂'⟩) (Quot.mk _ ⟨f₁, h₁'⟩)) :=
  (rectangleClassEquiv_classAt h (Pinch.boundaryIn_splice ((k₁ _).1 h₁) ((k₂ _).1 h₂) hP.lower
    hP.upper)).trans ((congrArg _ (mk_splice hN e₁ e₂ hs h₂' h₁' _ _)).trans
      (pull_trans _ _ _ _ _ _ _))

/-- Let a pinch make rectangles with left vertices at the heights `l` and `m` out of two triangles.
The class that the proofs give to such a rectangle is the official splice. -/
theorem rectangleClass_triangles (h : -1 < l ∧ l < m ∧ m < 1) {P : PolygonVertices 2}
    {i : Fin 2} {Q : PolygonVertices 2}
    (hN : SplicesPolygons (n := 1) N P i Q (rectanglePolygon h.1 h.2.1 h.2.2))
    (e₁ : N.node₁ = ModelDisk.circlePt (Q.angle 0))
    (e₂ : N.node₂ = ModelDisk.circlePt (P.angle i.succ.castSucc)) {T : Fin 3 → Set X}
    {p : Fin 2 → X} {S : Fin 3 → Set X} {w : Fin 2 → X}
    (hs : IsSplice (n := 1) i T p S w ![Ta, Tb, Tc, Td] ![x, y, z])
    (hP : N.Fits B₁ B₂ (rectangleBoundary l m Ta Tb Tc Td x y z v) nd)
    (k₁ : ∀ f, Q₁ f ↔ BoundaryIn B₁ f) (k₂ : ∀ f, Q₂ f ↔ BoundaryIn B₂ f) (h₁ : Q₁ f₁)
    (h₂ : Q₂ f₂) (h₁' : IsWhitneyPolygon Q S w (p i) f₁) (h₂' : IsWhitneyPolygon P T p v f₂) :
    rectangleClassEquiv Ta Tb Tc Td x y z v
        (hP.rectangleClass h k₁ k₂ (Quot.mk _ ⟨f₁, h₁⟩) (Quot.mk _ ⟨f₂, h₂⟩)) =
      pull _ (spliceVertices P i Q) _ _ _
        (splice hs (Quot.mk _ ⟨f₂, h₂'⟩) (Quot.mk _ ⟨f₁, h₁'⟩)) :=
  (rectangleClassEquiv_classAt h (Pinch.boundaryIn_splice ((k₁ _).1 h₁) ((k₂ _).1 h₂) hP.lower
    hP.upper)).trans ((congrArg _ (mk_splice hN e₁ e₂ hs h₂' h₁' _ _)).trans
      (pull_trans _ _ _ _ _ _ _))

/-- Let a pinch make rectangles with left vertices at the heights `l` and `m` out of rectangles and
disks.  The class that the proofs give to such a rectangle is the official splice. -/
theorem rectangleClass_rectangle_disk (h : -1 < l ∧ l < m ∧ m < 1) {P : PolygonVertices 1}
    {i : Fin 1} {Q : PolygonVertices 3}
    (hN : SplicesPolygons (n := 2) N P i Q (rectanglePolygon h.1 h.2.1 h.2.2))
    (e₁ : N.node₁ = ModelDisk.circlePt (Q.angle 0))
    (e₂ : N.node₂ = ModelDisk.circlePt (P.angle i.succ.castSucc)) {T : Fin 2 → Set X}
    {p : Fin 1 → X} {S : Fin 4 → Set X} {w : Fin 3 → X}
    (hs : IsSplice (n := 2) i T p S w ![Ta, Tb, Tc, Td] ![x, y, z])
    (hP : N.Fits B₁ B₂ (rectangleBoundary l m Ta Tb Tc Td x y z v) nd)
    (k₁ : ∀ f, Q₁ f ↔ BoundaryIn B₁ f) (k₂ : ∀ f, Q₂ f ↔ BoundaryIn B₂ f) (h₁ : Q₁ f₁)
    (h₂ : Q₂ f₂) (h₁' : IsWhitneyPolygon Q S w (p i) f₁) (h₂' : IsWhitneyPolygon P T p v f₂) :
    rectangleClassEquiv Ta Tb Tc Td x y z v
        (hP.rectangleClass h k₁ k₂ (Quot.mk _ ⟨f₁, h₁⟩) (Quot.mk _ ⟨f₂, h₂⟩)) =
      pull _ (spliceVertices P i Q) _ _ _
        (splice hs (Quot.mk _ ⟨f₂, h₂'⟩) (Quot.mk _ ⟨f₁, h₁'⟩)) :=
  (rectangleClassEquiv_classAt h (Pinch.boundaryIn_splice ((k₁ _).1 h₁) ((k₂ _).1 h₂) hP.lower
    hP.upper)).trans ((congrArg _ (mk_splice hN e₁ e₂ hs h₂' h₁' _ _)).trans
      (pull_trans _ _ _ _ _ _ _))

end Pinch

end Published2.Links.PolygonSplice
