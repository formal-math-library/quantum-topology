/-
Lemmas only: turned signs add up to zero over the classes of their ends.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.Proofs.SignedFibres
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.TurnedLenses
import Canon.Lemmas.FloerAnalysis.TRI.RectangleMultiplicity

/-!
# Turned signs over the classes

The turn by the jumps at the loops multiplies when classes are spliced.  So with turned discs,
triangles and rectangles the pairs of discs, the configurations of a triple and those of a
quadruple still add up to zero over each class where the signs do (Ozsváth and Szabó, *Holomorphic
disks and topological invariants for closed three-manifolds*, Section 9.1, with signs).

## Main definitions

* `FloerTheory.SignedRectangles.turnedTriangles`, `FloerTheory.SignedRectangles.turnedRectangles`: the
  turned signs.

## Main results

* `FloerTheory.SignedRectangles.finsum_turned_configurationSign_triangles_eq_zero`: triples.
* `FloerTheory.SignedRectangles.finsum_turned_configurationSign_eq_zero`: quadruples.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery
open FloerAnalysis.Degeneration (Gen Disc)
open FloerAnalysis.Weighted (Triangle Rectangle rectangleGlue)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.SignedRectangles

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} (F : TriangleFrame S t) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (u : Fin t → Fin 4 → ℤˣ)

/-- The signs of triangles with the turn. -/
def turnedTriangles {a b c : Fin 4}
    {K : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (s : ∀ x y v, Triangle (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)
      (F.auxFamilies hε hε' c) K x y v → ℤ)
    (x : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b))
    (y : Gen (F.auxFamilies hε hε' b) (F.auxFamilies hε hε' c))
    (v : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' c))
    (d : Triangle (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) (F.auxFamilies hε hε' c) K
      x y v) : ℤ :=
  loopTurn F ε u (fun q => IsTriangleMultiplicity q d.1.1) * s x y v d

/-- The signs of rectangles with the turn. -/
def turnedRectangles
    {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (r : ∀ x y z v, Rectangle (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
      (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3) Jr x y z v → ℤ)
    (x : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1))
    (y : Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2))
    (z : Gen (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3))
    (v : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3))
    (d : Rectangle (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
      (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3) Jr x y z v) : ℤ :=
  loopTurn F ε u (fun q => HasRectangleWinding q d.1.1) * r x y z v d

variable (hε8 : ε < 1 / 8) (hr : ε ≤ F.radius)
  {J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {sg : ∀ (a b : Fin 4) (x y : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)),
    Disc (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) (J a b) x y → ℤ}

omit [RiemannSurface S] [Nonempty S] in
/-- A point off the four families is off each circle. -/
theorem notMem_range_of_notMem {q : S} (hq : q ∉ ⋃ a, circleSet (F.auxFamilies hε hε' a))
    (a : Fin 4) (k : Fin (t + 1)) : q ∉ range (F.auxFamilies hε hε' a k) :=
  fun h => hq (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨k, h⟩⟩)

include hε8 hr

/-- **A triple with turned signs**: where the signs add up to zero over a class, so do the turned
ones. -/
theorem finsum_turned_configurationSign_triangles_eq_zero {a b c : Fin 4}
    {K : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    {s : ∀ x y v, Triangle (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)
      (F.auxFamilies hε hε' c) K x y v → ℤ}
    {κ : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) → ℤ}
    {x : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)}
    {y : Gen (F.auxFamilies hε hε' b) (F.auxFamilies hε hε' c)}
    {v : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' c)}
    (ψ : TriangleClass (torus (range ∘ F.auxFamilies hε hε' a))
      (torus (range ∘ F.auxFamilies hε hε' b)) (torus (range ∘ F.auxFamilies hε hε' c)) x.1 y.1 v.1)
    [Finite {d // MinusTriangle.glue (range ∘ F.auxFamilies hε hε' a)
      (range ∘ F.auxFamilies hε hε' b) (range ∘ F.auxFamilies hε hε' c) (J a b) (J b c) (J a c) K
      x y v d = ψ}]
    (h : ∑ᶠ d : {d // MinusTriangle.glue (range ∘ F.auxFamilies hε hε' a)
      (range ∘ F.auxFamilies hε hε' b) (range ∘ F.auxFamilies hε hε' c) (J a b) (J b c) (J a c) K
      x y v d = ψ}, FarFloer.Signs.configurationSign (sg a b) (sg b c) (sg a c) s κ x y v d.1 = 0) :
    ∑ᶠ d : {d // MinusTriangle.glue (range ∘ F.auxFamilies hε hε' a)
      (range ∘ F.auxFamilies hε hε' b) (range ∘ F.auxFamilies hε hε' c) (J a b) (J b c) (J a c) K
      x y v d = ψ}, FarFloer.Signs.configurationSign (turnedDiscs F hε hε' u (sg a b))
        (turnedDiscs F hε hε' u (sg b c)) (turnedDiscs F hε hε' u (sg a c))
        (turnedTriangles F hε hε' u s) κ x y v d.1 = 0 := by
  have hoff := fun q (hq : q ∉ ⋃ a, circleSet (F.auxFamilies hε hε' a)) =>
    notMem_range_of_notMem F hε hε' hq
  have hu : ∀ {x y v} (ψ : TriangleClass (torus (range ∘ F.auxFamilies hε hε' a))
      (torus (range ∘ F.auxFamilies hε hε' b)) (torus (range ∘ F.auxFamilies hε hε' c))
      (x : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)).1
      (y : Gen (F.auxFamilies hε hε' b) (F.auxFamilies hε hε' c)).1
      (v : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' c)).1),
      ∀ q ∉ ⋃ a, circleSet (F.auxFamilies hε hε' a), ∃! n, IsTriangleMultiplicity q ψ n :=
    fun ψ q hq => existsUnique_isTriangleMultiplicity (hoff q hq a) (hoff q hq b) (hoff q hq c) ψ
  have hd : ∀ {e f : Fin 4} {x x' : Gen (F.auxFamilies hε hε' e) (F.auxFamilies hε hε' f)}
      (φ : WhitneyClass (torus (range ∘ F.auxFamilies hε hε' e))
        (torus (range ∘ F.auxFamilies hε hε' f)) x.1 x'.1),
      ∀ q ∉ ⋃ a, circleSet (F.auxFamilies hε hε' a), ∃! n, IsClassMultiplicity
        (range ∘ F.auxFamilies hε hε' e) (range ∘ F.auxFamilies hε hε' f) q φ n :=
    fun φ q hq => CLS.existsUnique_hasClassMultiplicity (hoff q hq _) (hoff q hq _) φ
  refine finsum_fibre_weighted_eq_zero (W := fun ψ => loopTurn F ε u fun q =>
    IsTriangleMultiplicity q ψ) (fun d => ?_) ψ h
  rcases d with (⟨x', e, A⟩ | ⟨y', e, A⟩) | ⟨v', A, e⟩ <;>
    simp only [FarFloer.Signs.configurationSign, turnedDiscs, turnedTriangles, MinusTriangle.glue,
      Sum.elim_inl, Sum.elim_inr]
  · rw [← loopTurn_mul F hε hε' hε8 hr u (hd e.1.1) (hu A.1.1) (hu _) fun q hq _ _ hn hk =>
      isTriangleMultiplicity_spliceFirst (hoff q hq a) (hoff q hq b) (hoff q hq c) hn hk]
    ring
  · rw [← loopTurn_mul F hε hε' hε8 hr u (hd e.1.1) (hu A.1.1) (hu _) fun q hq _ _ hn hk =>
      isTriangleMultiplicity_spliceSecond (hoff q hq a) (hoff q hq b) (hoff q hq c) hn hk]
    ring
  · rw [← loopTurn_mul F hε hε' hε8 hr u (hu A.1.1) (hd e.1.1) (hu _) fun q hq _ _ hn hk =>
      isTriangleMultiplicity_spliceThird (hoff q hq a) (hoff q hq b) (hoff q hq c) hn hk]
    ring

/-- **A quadruple with turned signs**: where the signs add up to zero over a class, so do the
turned ones. -/
theorem finsum_turned_configurationSign_eq_zero
    {K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    {s₁ : ∀ x y v, Triangle (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
      (F.auxFamilies hε hε' 2) K₁ x y v → ℤ}
    {s₂ : ∀ x y v, Triangle (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2)
      (F.auxFamilies hε hε' 3) K₂ x y v → ℤ}
    {s₃ : ∀ x y v, Triangle (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2)
      (F.auxFamilies hε hε' 3) K₃ x y v → ℤ}
    {s₄ : ∀ x y v, Triangle (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
      (F.auxFamilies hε hε' 3) K₄ x y v → ℤ}
    {r : ∀ x y z v, Rectangle (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
      (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3) Jr x y z v → ℤ}
    {κ : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1) → ℤ}
    {κ' : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1) →
      Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2) → ℤ}
    {μ : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1) → ℤ}
    {x : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)}
    {y : Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2)}
    {z : Gen (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3)}
    {v : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3)}
    (k : Weighted.RectClass (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
      (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3) x y z v)
    [Finite {d // rectangleGlue (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
      (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3) (J 0 1) (J 1 2) (J 2 3) (J 0 3)
      K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z) (v := v) d = k}]
    (h : ∑ᶠ d : {d // rectangleGlue (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
      (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3) (J 0 1) (J 1 2) (J 2 3) (J 0 3)
      K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z) (v := v) d = k},
        configurationSign (sg 0 1) (sg 1 2) (sg 2 3) (sg 0 3) s₁ s₂ s₃ s₄ r κ κ' μ x y z v
          d.1 = 0) :
    ∑ᶠ d : {d // rectangleGlue (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
      (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3) (J 0 1) (J 1 2) (J 2 3) (J 0 3)
      K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z) (v := v) d = k},
        configurationSign (turnedDiscs F hε hε' u (sg 0 1)) (turnedDiscs F hε hε' u (sg 1 2))
          (turnedDiscs F hε hε' u (sg 2 3)) (turnedDiscs F hε hε' u (sg 0 3))
          (turnedTriangles F hε hε' u s₁) (turnedTriangles F hε hε' u s₂)
          (turnedTriangles F hε hε' u s₃) (turnedTriangles F hε hε' u s₄)
          (turnedRectangles F hε hε' u r) κ κ' μ x y z v d.1 = 0 := by
  have hoff := fun q (hq : q ∉ ⋃ a, circleSet (F.auxFamilies hε hε' a)) =>
    notMem_range_of_notMem F hε hε' hq
  have hu : ∀ {a b c : Fin 4} {x : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)}
      {y : Gen (F.auxFamilies hε hε' b) (F.auxFamilies hε hε' c)}
      {v : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' c)}
      (ψ : TriangleClass (torus (range ∘ F.auxFamilies hε hε' a))
      (torus (range ∘ F.auxFamilies hε hε' b)) (torus (range ∘ F.auxFamilies hε hε' c))
      x.1 y.1 v.1),
      ∀ q ∉ ⋃ a, circleSet (F.auxFamilies hε hε' a), ∃! n, IsTriangleMultiplicity q ψ n :=
    fun ψ q hq => existsUnique_isTriangleMultiplicity (hoff q hq _) (hoff q hq _) (hoff q hq _) ψ
  have hd : ∀ {e f : Fin 4} {x x' : Gen (F.auxFamilies hε hε' e) (F.auxFamilies hε hε' f)}
      (φ : WhitneyClass (torus (range ∘ F.auxFamilies hε hε' e))
        (torus (range ∘ F.auxFamilies hε hε' f)) x.1 x'.1),
      ∀ q ∉ ⋃ a, circleSet (F.auxFamilies hε hε' a), ∃! n, IsClassMultiplicity
        (range ∘ F.auxFamilies hε hε' e) (range ∘ F.auxFamilies hε hε' f) q φ n :=
    fun φ q hq => CLS.existsUnique_hasClassMultiplicity (hoff q hq _) (hoff q hq _) φ
  have hR : ∀ {x : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)}
      {y : Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2)}
      {z : Gen (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3)}
      {v : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3)}
      (k : Weighted.RectClass (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
      (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3) x y z v),
      ∀ q ∉ ⋃ a, circleSet (F.auxFamilies hε hε' a), ∃! n, HasRectangleWinding q k n :=
    fun k q hq => existsUnique_hasRectangleWinding (hoff q hq 0) (hoff q hq 1) (hoff q hq 2)
      (hoff q hq 3) k
  refine finsum_fibre_weighted_eq_zero (W := fun k => loopTurn F ε u fun q =>
    HasRectangleWinding q k) (fun d => ?_) k h
  rcases d with ((((⟨p, e, e'⟩ | ⟨p, e, e'⟩) | ⟨p, e, e'⟩) | ⟨p, e, e'⟩) | ⟨p, e, e'⟩) |
      ⟨p, e, e'⟩ <;>
    simp only [configurationSign, turnedDiscs, turnedTriangles, turnedRectangles, rectangleGlue]
  · rw [← loopTurn_mul F hε hε' hε8 hr u (hu e.1.1) (hu e'.1.1) (hR _) fun q hq _ _ hn hk =>
      hasRectangleWinding_spliceFirstPair (hoff q hq 0) (hoff q hq 1) (hoff q hq 2)
        (hoff q hq 3) hn hk]
    ring
  · rw [← loopTurn_mul F hε hε' hε8 hr u (hu e.1.1) (hu e'.1.1) (hR _) fun q hq _ _ hn hk =>
      hasRectangleWinding_spliceSecondPair (hoff q hq 0) (hoff q hq 1) (hoff q hq 2)
        (hoff q hq 3) hn hk]
    ring
  · rw [← loopTurn_mul F hε hε' hε8 hr u (hd e.1.1) (hR e'.1.1) (hR _) fun q hq _ _ hn hk =>
      hasRectangleWinding_spliceRectangleFirst (hoff q hq 0) (hoff q hq 1) (hoff q hq 2)
        (hoff q hq 3) hn hk]
    ring
  · rw [← loopTurn_mul F hε hε' hε8 hr u (hd e.1.1) (hR e'.1.1) (hR _) fun q hq _ _ hn hk =>
      hasRectangleWinding_spliceRectangleSecond (hoff q hq 0) (hoff q hq 1) (hoff q hq 2)
        (hoff q hq 3) hn hk]
    ring
  · rw [← loopTurn_mul F hε hε' hε8 hr u (hd e.1.1) (hR e'.1.1) (hR _) fun q hq _ _ hn hk =>
      hasRectangleWinding_spliceRectangleThird (hoff q hq 0) (hoff q hq 1) (hoff q hq 2)
        (hoff q hq 3) hn hk]
    ring
  · rw [← loopTurn_mul F hε hε' hε8 hr u (hR e.1.1) (hd e'.1.1) (hR _) fun q hq _ _ hn hk =>
      hasRectangleWinding_spliceRectangleLast (hoff q hq 0) (hoff q hq 1) (hoff q hq 2)
        (hoff q hq 3) hn hk]
    ring

end FloerTheory.SignedRectangles

end
