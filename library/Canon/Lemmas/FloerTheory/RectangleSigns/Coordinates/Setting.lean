/-
Orientations of the linearised equation along rectangles of all heights.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Setting
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandChange

/-!
# Orientations along a space of rectangles

A rectangle read in a chart family is a pair of a height and a section that solves the equation,
and the derivative there is an operator on heights and sections.  Its part in the sections with
the height column as one added unknown is bordered by no equation for an isolated rectangle and
by a combination of the height and a form at a point for a rectangle on a curve.  An orientation
of the fixed-height operators along the rectangles of a class signs these borders.

## Main definitions

* `FloerTheory.RectangleSigns.IsRectangleReading`: a rectangle read as a zero in a chart family.
* `FloerTheory.RectangleSigns.IsRectangleOrientation`: what an orientation of the operators
  satisfies.
* `FloerTheory.RectangleSigns.rectangleCoordinate`: the height and a form at a point.
* `FloerTheory.RectangleSigns.positiveRectangleCoordinates`: the coordinates of sign one.
* `FloerTheory.RectangleSigns.rigidRectangleSign`: the sign of an isolated rectangle.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

section Border

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The border of the part in `W` of `D` by the height column alone. -/
def heightBorder (D : ℝ × W →L[ℝ] E) : Border W E :=
  ⟨1, 0, fun _ => D (1, 0), fun _ => Fin.elim0, 0⟩

/-- The border of the part in `W` of `D` by the height column and the equation `a t + g w`. -/
def coordinateBorder (D : ℝ × W →L[ℝ] E) (a : ℝ) (g : W →L[ℝ] ℝ) : Border W E :=
  ⟨1, 1, fun _ => D (1, 0), fun w _ => g w, fun _ _ => a⟩

end Border

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The derivative of the equation of rectangles in the height and the section. -/
def heightLinearization (J : RectangleFields S d) {h : ℝ} (hh : 1 / 5 ≤ h)
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d) (δ : ℝ) (ξ : RectangleW d hh) :
    ℝ × RectangleW d hh →L[ℝ] RectangleE d h :=
  (fderiv ℝ (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, δ), ξ)).comp
    ((ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) ℝ).prodMap
      (ContinuousLinearMap.id ℝ (RectangleW d hh)))

/-- Its part in the sections: the linearisation at a fixed height. -/
def sliceLinearization (J : RectangleFields S d) {h : ℝ} (hh : 1 / 5 ≤ h)
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d) (δ : ℝ) (ξ : RectangleW d hh) :
    RectangleW d hh →L[ℝ] RectangleE d h :=
  (heightLinearization J hh Φ δ ξ).comp (ContinuousLinearMap.inr ℝ ℝ (RectangleW d hh))

/-- The value at a point of the sections on the strip of a rectangle, zero off the strip without
the punctures. -/
def rectangleEval {h : ℝ} (hh : 1 / 5 ≤ h) (p₀ : ℝ × ℝ) :
    RectangleW d hh →L[ℝ] (Fin d → ℂ) :=
  LinearMap.mkContinuous ((LinearMap.proj p₀).comp Punctured.rep)
    (Punctured.exists_norm_rep_le (d := d) (hC := isSpaced_pair hh) (p := 4) (by norm_num)
      (by norm_num)).choose fun ξ =>
    (Punctured.exists_norm_rep_le (d := d) (hC := isSpaced_pair hh) (p := 4) (by norm_num)
      (by norm_num)).choose_spec.2 ξ p₀

/-- The value is the one of the representative. -/
@[simp]
theorem rectangleEval_apply {h : ℝ} (hh : 1 / 5 ≤ h) (p₀ : ℝ × ℝ) (ξ : RectangleW d hh) :
    rectangleEval hh p₀ ξ = Punctured.rep ξ p₀ :=
  rfl

/-- The values of an orientation on the borders of the operators in all chart families. -/
abbrev RectangleSignFunction (S : Type*) [TopologicalSpace S] (d : ℕ) :=
  ∀ (h : ℝ) (hh : 1 / 5 ≤ h), ((ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d) → ℝ →
    RectangleW d hh → RectangleBorder d hh → ℤ

variable (a b c e : Fin d → Circle → S)

/-- The rectangle `q` is the zero `(δ, ξ)` of the equation in a chart family at the height `h`. -/
def IsRectangleReading (J : RectangleFields S d)
    (q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) {h : ℝ} (hh : 1 / 5 ≤ h)
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
    (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (δ : ℝ) (ξ : RectangleW d hh) : Prop :=
  ∃ (x y z v : SymmetricProductSpace S d) (V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ)))
    (W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)) (ρ R : ℝ),
    IsSmoothRectangle (torus fun k => range (a k)) (torus fun k => range (b k))
        (torus fun k => range (c k)) (torus fun k => range (e k)) J x y z v q.1 q.2 ∧
    IsRectangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
        (torus fun k => range (c k)) (torus fun k => range (e k)) h x y z v Φ Ψ V₀ W₀ ρ R ∧
    q.1 = h + δ ∧ |δ| < bandRadius h ∧ IsBandSection h Φ ρ δ (Punctured.rep ξ) q.2 ∧
    rectangleEquation h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, δ), ξ) = 0

/-- An orientation of the fixed-height operators along the set `M` of rectangles: signs of their
framings with the law of relative signs and transport along paths of rectangles in one chart
family, which give one sign to a border by the height alone in all chart families and give one
sign to two coordinates that are positive on one tangent vector of a curve of rectangles. -/
structure IsRectangleOrientation (J : RectangleFields S d)
    (M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)))
    (o : RectangleSignFunction S d) : Prop where
  eq_one_or : ∀ q ∈ M, ∀ (h : ℝ) (hh : 1 / 5 ≤ h) Φ Ψ (δ : ℝ) (ξ : RectangleW d hh) f,
    IsRectangleReading a b c e J q hh Φ Ψ δ ξ →
    IsRectangleFraming f (sliceLinearization J hh Φ δ ξ) →
    o h hh Φ δ ξ f = 1 ∨ o h hh Φ δ ξ f = -1
  mul_relSign : ∀ q ∈ M, ∀ (h : ℝ) (hh : 1 / 5 ≤ h) Φ Ψ (δ : ℝ) (ξ : RectangleW d hh) f g,
    IsRectangleReading a b c e J q hh Φ Ψ δ ξ →
    IsRectangleFraming f (sliceLinearization J hh Φ δ ξ) →
    IsRectangleFraming g (sliceLinearization J hh Φ δ ξ) →
    o h hh Φ δ ξ g = o h hh Φ δ ξ f * relSign (sliceLinearization J hh Φ δ ξ)
      ((⊤ : Submodule ℝ (RectangleW d hh)) : Set (RectangleW d hh))
      (⊤ : Submodule ℝ (RectangleE d h)) (boundedForms (RectangleW d hh)) f g
  transport : ∀ (h : ℝ) (hh : 1 / 5 ≤ h) Φ Ψ (δ : ℝ → ℝ) (ξ : ℝ → RectangleW d hh)
    (q : ℝ → ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
    (f g : RectangleBorder d hh) (σ : ℤ),
    (∀ τ ∈ Icc (0 : ℝ) 1, q τ ∈ M ∧ IsRectangleReading a b c e J (q τ) hh Φ Ψ (δ τ) (ξ τ)) →
    ContinuousOn δ (Icc 0 1) → ContinuousOn ξ (Icc 0 1) →
    ContinuousOn (fun τ => sliceLinearization J hh Φ (δ τ) (ξ τ)) (Icc 0 1) →
    IsRectangleFraming f (sliceLinearization J hh Φ (δ 0) (ξ 0)) →
    IsRectangleFraming g (sliceLinearization J hh Φ (δ 1) (ξ 1)) →
    TransportSign (fun τ => ⇑(sliceLinearization J hh Φ (δ τ) (ξ τ)))
      ((⊤ : Submodule ℝ (RectangleW d hh)) : Set (RectangleW d hh))
      (⊤ : Submodule ℝ (RectangleE d h)) (boundedForms (RectangleW d hh)) f g σ →
    o h hh Φ (δ 1) (ξ 1) g = σ * o h hh Φ (δ 0) (ξ 0) f
  height_eq : ∀ q ∈ M, ∀ (h h' : ℝ) (hh : 1 / 5 ≤ h) (hh' : 1 / 5 ≤ h') Φ Φ' Ψ Ψ' (δ δ' : ℝ)
    (ξ : RectangleW d hh) (ξ' : RectangleW d hh'),
    IsRectangleReading a b c e J q hh Φ Ψ δ ξ →
    IsRectangleReading a b c e J q hh' Φ' Ψ' δ' ξ' →
    IsRectangleFraming (heightBorder (heightLinearization J hh Φ δ ξ))
      (sliceLinearization J hh Φ δ ξ) →
    IsRectangleFraming (heightBorder (heightLinearization J hh' Φ' δ' ξ'))
      (sliceLinearization J hh' Φ' δ' ξ') →
    o h' hh' Φ' δ' ξ' (heightBorder (heightLinearization J hh' Φ' δ' ξ')) =
      o h hh Φ δ ξ (heightBorder (heightLinearization J hh Φ δ ξ))
  tangent_eq : ∀ q ∈ M, ∀ (h h' : ℝ) (hh : 1 / 5 ≤ h) (hh' : 1 / 5 ≤ h') Φ Φ' Ψ Ψ' (δ δ' : ℝ)
    (ξ : RectangleW d hh) (ξ' : RectangleW d hh') (γ : ℝ → ℝ × RectangleW d hh)
    (γ' : ℝ → ℝ × RectangleW d hh') (t : ℝ) (η : RectangleW d hh) (η' : RectangleW d hh')
    (α α' : ℝ) (g : RectangleW d hh →L[ℝ] ℝ) (g' : RectangleW d hh' →L[ℝ] ℝ),
    IsRectangleReading a b c e J q hh Φ Ψ δ ξ →
    IsRectangleReading a b c e J q hh' Φ' Ψ' δ' ξ' →
    γ 0 = (δ, ξ) → γ' 0 = (δ', ξ') → HasDerivAt γ (t, η) 0 → HasDerivAt γ' (t, η') 0 →
    (∀ᶠ s in 𝓝 0, ∃ w ∈ M, IsRectangleReading a b c e J w hh Φ Ψ (γ s).1 (γ s).2 ∧
      IsRectangleReading a b c e J w hh' Φ' Ψ' (γ' s).1 (γ' s).2) →
    IsRectangleFraming (coordinateBorder (heightLinearization J hh Φ δ ξ) α g)
      (sliceLinearization J hh Φ δ ξ) →
    IsRectangleFraming (coordinateBorder (heightLinearization J hh' Φ' δ' ξ') α' g')
      (sliceLinearization J hh' Φ' δ' ξ') →
    0 < α * t + g η → 0 < α' * t + g' η' →
    o h' hh' Φ' δ' ξ' (coordinateBorder (heightLinearization J hh' Φ' δ' ξ') α' g') =
      o h hh Φ δ ξ (coordinateBorder (heightLinearization J hh Φ δ ξ) α g)

/-- `α` times the height and the value of `ℓ` at the point `p₀`, read in the inverse `Ψ` of a chart
family at the height `h`. -/
def rectangleCoordinate (h : ℝ) (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (α : ℝ)
    (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ)
    (q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) : ℝ :=
  α * q.1 + ℓ (Ψ (p₀, stripForm q.2 (bandPoint h (q.1 - h) p₀)))

/-- Near the rectangle `u` of `M` the function `f` is a coordinate whose border has the sign
one. -/
def IsPositiveRectangleAt (J : RectangleFields S d)
    (M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)))
    (o : RectangleSignFunction S d) (f : M → ℝ) (u : M) : Prop :=
  ∃ (h : ℝ) (hh : 1 / 5 ≤ h) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
    (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (δ : ℝ) (ξ : RectangleW d hh)
    (α : ℝ) (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ),
    IsRectangleReading a b c e J u.1 hh Φ Ψ δ ξ ∧ p₀ ∈ interior strip ∧
      IsRectangleFraming (coordinateBorder (heightLinearization J hh Φ δ ξ) α
          (ℓ.comp (rectangleEval hh p₀))) (sliceLinearization J hh Φ δ ξ) ∧
      o h hh Φ δ ξ (coordinateBorder (heightLinearization J hh Φ δ ξ) α
          (ℓ.comp (rectangleEval hh p₀))) = 1 ∧
      f =ᶠ[𝓝 u] fun w => rectangleCoordinate h Ψ α p₀ ℓ w.1

/-- The coordinates of the rectangles that have the sign one at every rectangle of their
domain. -/
def positiveRectangleCoordinates (J : RectangleFields S d)
    (M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)))
    (o : RectangleSignFunction S d) : Set (Set M × (M → ℝ)) :=
  {f | IsOpen f.1 ∧ ContinuousOn f.2 f.1 ∧ InjOn f.2 f.1 ∧
    ∀ u ∈ f.1, IsPositiveRectangleAt a b c e J M o f.2 u}

/-- The isolated rectangle `q` has the sign `ε`: the sign of the height column alone at one of its
readings. -/
def HasRigidRectangleSign (J : RectangleFields S d) (o : RectangleSignFunction S d)
    (q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) (ε : ℤ) : Prop :=
  ∃ (h : ℝ) (hh : 1 / 5 ≤ h) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
    (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (δ : ℝ) (ξ : RectangleW d hh),
    IsRectangleReading a b c e J q hh Φ Ψ δ ξ ∧
      IsRectangleFraming (heightBorder (heightLinearization J hh Φ δ ξ))
        (sliceLinearization J hh Φ δ ξ) ∧
      o h hh Φ δ ξ (heightBorder (heightLinearization J hh Φ δ ξ)) = ε

open Classical in
/-- The sign of an isolated rectangle, zero where it has none. -/
def rigidRectangleSign (J : RectangleFields S d) (o : RectangleSignFunction S d)
    (q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) : ℤ :=
  if h : ∃ ε, HasRigidRectangleSign a b c e J o q ε then h.choose else 0

end FloerTheory.RectangleSigns

end
