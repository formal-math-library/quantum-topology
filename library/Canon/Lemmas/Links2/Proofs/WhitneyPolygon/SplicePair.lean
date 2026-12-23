/-
Two Whitney triangles spliced to a Whitney rectangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePairs
import Canon.Lemmas.Links2.Proofs.WhitneyPolygon.RectangleHeights
import Canon.Lemmas.Links2.Proofs.WhitneyPolygon.SpliceTriangle

/-!
# Two triangles spliced to a rectangle

A rectangle for four subsets arises from two triangles in two ways.  The proofs splice the classes
of such triangles with `FloerAnalysis.spliceFirstPair` and `FloerAnalysis.spliceSecondPair`.  Both
are the official splice of Whitney polygons, with the vertices moved to those of the rectangle.

## Main results

* `rectangleClassEquiv_spliceFirstPair`, `rectangleClassEquiv_spliceSecondPair`.
-/

open Complex Metric Set Published2 Published2.WhitneyPolygon HeegaardFloer FloerAnalysis

open scoped Real

noncomputable section

namespace Published2.Links.PolygonSplice

open Links.WhitneyPolygon

variable {X : Type*} [TopologicalSpace X] {Ta Tb Tc Td : Set X} {x y z u v w : X}

/-- Polygons with three vertices, as triangles of the proofs. -/
theorem isWhitneyPolygon_triangle_iff' {T : Fin 3 → Set X} {p : Fin 2 → X}
    {f : C(closedBall (0 : ℂ) 1, X)} :
    IsWhitneyPolygon triangleVertices T p v f ↔
      BoundaryIn (triangleBoundary (T 0) (T 1) (T 2) (p 0) (p 1) v) f := by
  have eT : ![T 0, T 1, T 2] = T := by ext1 j; fin_cases j <;> rfl
  have ep : ![p 0, p 1] = p := by ext1 j; fin_cases j <;> rfl
  rw [boundaryIn_triangleBoundary, ← isWhitneyPolygon_triangle_iff, eT, ep]

/-- A neck of the first pair splices a triangle to the first vertex of another one. -/
theorem splicesPolygons_firstPair {k α : ℝ} {f g : ShiftProfile} (h : IsFirstPairNeck k α f g) :
    SplicesPolygons (n := 1) h.neck.pinch triangleVertices 0 triangleVertices
      (rectanglePolygon (translationHeights_admissible h.mem).1.1
        (translationHeights_admissible h.mem).1.2.1
        (translationHeights_admissible h.mem).1.2.2) := by
  intro Y _ T x y S w U z hs u v e hu hv
  rw [isWhitneyPolygon_triangle_iff'] at hu hv
  rw [isWhitneyPolygon_rectangle_iff (translationHeights_admissible h.mem).1]
  rw [show T 0 = U 0 from hs.side_outer 0, show T 1 = U 2 from hs.side_outer 1,
    show T 2 = U 3 from hs.side_outer 2, show x 1 = z 2 from hs.point_outer 1 (by decide)] at hu
  rw [show S 0 = U 0 from hs.side_inner 0, show S 1 = U 1 from hs.side_inner 1,
    show S 2 = U 2 from hs.side_inner 2, show w 0 = z 0 from hs.point_inner 0,
    show w 1 = z 1 from hs.point_inner 1] at hv
  have hf := h.fits (Ta := U 0) (Tb := U 1) (Tc := U 2) (Td := U 3) (x := z 0) (y := z 1)
    (z := z 2) (v := y) (w := x 0)
  exact Pinch.boundaryIn_splice hv hu hf.lower hf.upper

/-- A neck of the second pair splices a triangle to the second vertex of another one. -/
theorem splicesPolygons_secondPair {k α : ℝ} {f g : ShiftProfile} (h : IsSecondPairNeck k α f g) :
    SplicesPolygons (n := 1) (h.neck.pinch circleI circleNegI) triangleVertices 1 triangleVertices
      (rectanglePolygon (translationHeights_admissible h.mem).2.1
        (translationHeights_admissible h.mem).2.2.1
        (translationHeights_admissible h.mem).2.2.2) := by
  intro Y _ T x y S w U z hs u v e hu hv
  rw [isWhitneyPolygon_triangle_iff'] at hu hv
  rw [isWhitneyPolygon_rectangle_iff (translationHeights_admissible h.mem).2]
  rw [show T 0 = U 0 from hs.side_outer 0, show T 1 = U 1 from hs.side_outer 1,
    show T 2 = U 3 from hs.side_outer 2, show x 0 = z 0 from hs.point_outer 0 (by decide)] at hu
  rw [show S 0 = U 1 from hs.side_inner 0, show S 1 = U 2 from hs.side_inner 1,
    show S 2 = U 3 from hs.side_inner 2, show w 0 = z 1 from hs.point_inner 0,
    show w 1 = z 2 from hs.point_inner 1] at hv
  have hf := h.fits (Ta := U 0) (Tb := U 1) (Tc := U 2) (Td := U 3) (x := z 0) (y := z 1)
    (z := z 2) (v := y) (u := x 1)
  exact Pinch.boundaryIn_splice hv hu hf.lower hf.upper

omit [TopologicalSpace X] in
/-- The sides and the points of a rectangle that arises from the first pair of triangles. -/
theorem isSplice_firstPair (Ta Tb Tc Td : Set X) (x y z w : X) :
    IsSplice (n := 1) 0 ![Ta, Tc, Td] ![w, z] ![Ta, Tb, Tc] ![x, y] ![Ta, Tb, Tc, Td]
      ![x, y, z] where
  side_outer j := by fin_cases j <;> rfl
  side_inner j := by fin_cases j <;> rfl
  point_outer j hj := by
    fin_cases j
    exacts [absurd rfl hj, rfl]
  point_inner j := by fin_cases j <;> rfl

omit [TopologicalSpace X] in
/-- The sides and the points of a rectangle that arises from the second pair of triangles. -/
theorem isSplice_secondPair (Ta Tb Tc Td : Set X) (x y z u : X) :
    IsSplice (n := 1) 1 ![Ta, Tb, Td] ![x, u] ![Tb, Tc, Td] ![y, z] ![Ta, Tb, Tc, Td]
      ![x, y, z] where
  side_outer j := by fin_cases j <;> rfl
  side_inner j := by fin_cases j <;> rfl
  point_outer j hj := by
    fin_cases j
    exacts [rfl, absurd rfl hj]
  point_inner j := by fin_cases j <;> rfl

/-- A class of triangles for `Ta, Tb, Tc`, spliced with a class of triangles for `Ta, Tc, Td` at
their first vertex, is the official splice of polygons. -/
theorem rectangleClassEquiv_spliceFirstPair (ψ : TriangleClass Ta Tb Tc x y w)
    (ψ' : TriangleClass Ta Tc Td w z v) :
    rectangleClassEquiv Ta Tb Tc Td x y z v (spliceFirstPair ψ ψ') =
      pull _ _ _ _ _ (splice (isSplice_firstPair Ta Tb Tc Td x y z w)
        (triangleClassEquiv Ta Tc Td w z v ψ') (triangleClassEquiv Ta Tb Tc x y w ψ)) := by
  obtain ⟨⟨f₁, h₁⟩, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨⟨f₂, h₂⟩, rfl⟩ := Quot.exists_rep ψ'
  exact rectangleClass_triangles _ (splicesPolygons_firstPair isFirstPairNeck_standard)
    (Subtype.ext ((one_mul _).trans ModelDisk.coe_circlePt_pi_div_two.symm))
    (Subtype.ext ((one_mul _).trans ModelDisk.coe_circlePt_neg_pi_div_two.symm)) _ _ _ _ h₁ h₂
    (isWhitneyPolygon_triangle_iff.2 h₁) (isWhitneyPolygon_triangle_iff.2 h₂)

/-- A class of triangles for `Tb, Tc, Td`, spliced with a class of triangles for `Ta, Tb, Td` at
their second vertex, is the official splice of polygons. -/
theorem rectangleClassEquiv_spliceSecondPair (ψ : TriangleClass Tb Tc Td y z u)
    (ψ' : TriangleClass Ta Tb Td x u v) :
    rectangleClassEquiv Ta Tb Tc Td x y z v (spliceSecondPair ψ ψ') =
      pull _ _ _ _ _ (splice (isSplice_secondPair Ta Tb Tc Td x y z u)
        (triangleClassEquiv Ta Tb Td x u v ψ') (triangleClassEquiv Tb Tc Td y z u ψ)) := by
  obtain ⟨⟨f₁, h₁⟩, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨⟨f₂, h₂⟩, rfl⟩ := Quot.exists_rep ψ'
  refine rectangleClass_triangles _ (splicesPolygons_secondPair isSecondPairNeck_standard)
    (Subtype.ext ((one_mul _).trans ModelDisk.coe_circlePt_pi_div_two.symm)) (Subtype.ext ?_) _ _ _
    _ h₁ h₂ (isWhitneyPolygon_triangle_iff.2 h₁) (isWhitneyPolygon_triangle_iff.2 h₂)
  change -Complex.I * -Complex.I = Complex.exp ((-π : ℝ) * Complex.I)
  rw [neg_mul_neg, I_mul_I, ofReal_neg, neg_mul, Complex.exp_neg, exp_pi_mul_I, inv_neg_one]

end Published2.Links.PolygonSplice
