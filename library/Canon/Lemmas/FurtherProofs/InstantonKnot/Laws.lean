/-
What the instanton homology of closed three-manifolds obeys when the bundle is odd on some surface.
-/
import Canon.InstantonFloer.Admissible.SuturedHomology
import Canon.Lemmas.InstantonFloer.Admissible.DegreePart
import Canon.Lemmas.InstantonFloer.Admissible.MapOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CrossGluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Circles
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Laws

/-!
# Laws of instanton homology

All that the theorems on sutured instanton homology need of the homology of closed three-manifolds
and of its operators for surfaces and for a point, in the words of the official data.  The laws hold
for all data: metrics, perturbations and orientations.

A surface is given by a map to the circle dual to it.

## Main definitions

* `InstantonKnot.IsOddSurface w θ g`: the fibre of `θ` is a surface of genus `g` on which the
  bundle is odd.
* `InstantonKnot.HasDirection w θ ε`: the directions in which a curve crosses a surface.
* `InstantonKnot.IsProduct S θ`: products of a surface with the circle.
* `InstantonKnot.Excision A P B`: two manifolds cut along surfaces and glued crosswise.
* `InstantonKnot.OperatorLaws`: the laws of the operators on one homology.
* `InstantonKnot.BasicLaws`: the laws that need no knowledge of the eigenvalues.
* `InstantonKnot.Excision.Multiplies E`: the homology of such a gluing is a tensor product.
* `InstantonKnot.Laws`: the laws.
-/

open scoped Manifold ContDiff TensorProduct
open Set Module InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Definitions

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The fibre over `1` of the map `θ` to the circle is regular, a connected surface of genus `g`,
and crosses the closed curve `w` transversely, an odd number of times. -/
structure IsOddSurface (w : Set Y) (θ : Y → ℂ) (g : ℕ) : Prop extends IsCircleMap θ where
  mfderiv_ne_zero : ∀ y, θ y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ y ≠ 0
  isOfType : Surface.IsOfType {y | θ y = 1} g 0 0
  isTransverseCurve : IsTransverseCurve (𝓡 3) θ w
  odd_ncard : Odd (w ∩ {y | θ y = 1}).ncard

/-- The closed curve `w` can be directed so that it crosses the fibre over `1` of the map `θ` at the
points `y` in the direction of the sign of `ε y`. -/
def HasDirection (w : Set Y) (θ : Y → ℂ) (ε : Y → ℝ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, Y⟯), IsCircles w c ∧ ∀ k (t : ℝ),
    θ (c k (Circle.exp t)) = 1 → 0 < ε (c k (Circle.exp t)) *
      Manifold.angularForm (𝓡 3) θ (c k (Circle.exp t))
        fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c k (Circle.exp s)) t (1 : ℝ)

variable (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The manifold is the product of `S` with the circle, and `θ` is the projection. -/
def IsProduct (θ : Y → ℂ) : Prop :=
  ∃ f : S × ℝ → Y, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f ∧
    (∀ p t, f (p, t + 1) = f (p, t)) ∧ BijOn f (univ ×ˢ Ico 0 1) univ ∧
    ∀ p t, θ (f (p, t)) = Complex.exp (2 * Real.pi * t * .I)

end Definitions

/-- The manifold `B` is made of `A` and `P`, cut along a surface each and glued crosswise.  The
curves cross the collars along the same straight lines, and can be directed in the same way. -/
structure Excision (A P B : Marked) where
  /-- The surface. -/
  S : Type
  /-- Its topology. -/
  [topologicalSpace : TopologicalSpace S]
  /-- Its charts. -/
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  /-- It is smooth. -/
  [isManifold : IsManifold (𝓡 2) ∞ S]
  /-- Its genus. -/
  genus : ℕ
  /-- Its collar in `A`. -/
  left : S × ℝ → A.Y
  /-- Its collar in `P`. -/
  right : S × ℝ → P.Y
  /-- The collar in `B` that begins in `A`. -/
  fst : S × ℝ → B.Y
  /-- The collar in `B` that begins in `P`. -/
  snd : S × ℝ → B.Y
  /-- The pieces of `B`. -/
  glue : A.Y ⊕ P.Y ≃ B.Y
  isCrossGluing :
    IsCrossGluing A.orientation P.orientation B.orientation left right fst snd glue
  /-- The map dual to the surface in `A`. -/
  dualLeft : A.Y → ℂ
  /-- The map dual to the surface in `P`. -/
  dualRight : P.Y → ℂ
  /-- The map dual to the surface in `B`. -/
  dual : B.Y → ℂ
  isDual_left : IsDual dualLeft left
  isDual_right : IsDual dualRight right
  isDual : IsDual dual fst
  isOddSurface_left : IsOddSurface A.curve dualLeft genus
  isOddSurface_right : IsOddSurface P.curve dualRight genus
  isOddSurface : IsOddSurface B.curve dual genus
  exists_preimage_eq_prod :
    ∃ F : Set S, left ⁻¹' A.curve = F ×ˢ univ ∧ right ⁻¹' P.curve = F ×ˢ univ
  exists_hasDirection : ∃ (ε : A.Y → ℝ) (ε' : P.Y → ℝ), HasDirection A.curve dualLeft ε ∧
    HasDirection P.curve dualRight ε' ∧ ∀ s, ε (left (s, 0)) = ε' (right (s, 0))
  curve_eq : B.curve = glue '' (Sum.inl '' A.curve ∪ Sum.inr '' P.curve)

namespace Excision

instance {A P B : Marked} (E : Excision A P B) : TopologicalSpace E.S := E.topologicalSpace

instance {A P B : Marked} (E : Excision A P B) :
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) E.S := E.chartedSpace

instance {A P B : Marked} (E : Excision A P B) : IsManifold (𝓡 2) ∞ E.S := E.isManifold

/-- Three maps to the circle agree off the cuts. -/
structure Fits {A P B : Marked} (E : Excision A P B) (θ₁ : A.Y → ℂ) (θ₂ : P.Y → ℂ) (θ : B.Y → ℂ) :
    Prop where
  left : ∀ y ∉ range fun p => E.left (p, 0), θ (E.glue (.inl y)) = θ₁ y
  right : ∀ y ∉ range fun p => E.right (p, 0), θ (E.glue (.inr y)) = θ₂ y

end Excision

/-- The laws of the operators on the instanton homology of one closed connected oriented
three-manifold that need no knowledge of the eigenvalues. -/
structure OperatorLaws : Prop where
  /-- Data exist. -/
  exists_data : ∀ A : Marked, ∃ a : FloerData A.orientation A.curve, Nonempty (OrientationData a)
  /-- The operators of surfaces commute. -/
  commute_mu : ∀ {A : Marked} {a : FloerData A.orientation A.curve} (d : OrientationData a)
    {θ θ' : A.Y → ℂ}, IsCircleMap θ → IsCircleMap θ' →
    Commute (d.muOfMap θ : End ℂ d.homology) (d.muOfMap θ')
  /-- They commute with that of a point. -/
  commute_muPoint : ∀ {A : Marked} {a : FloerData A.orientation A.curve} (d : OrientationData a)
    {θ : A.Y → ℂ}, IsCircleMap θ → Commute (d.muOfMap θ : End ℂ d.homology) d.muPoint
  /-- The operator of a surface depends additively on its class. -/
  isAdditive_mu : ∀ {A : Marked} {a : FloerData A.orientation A.curve} (d : OrientationData a),
    IsAdditive d.muOfMap
  /-- Gradings modulo two exist. -/
  exists_isParity : ∀ {A : Marked} {a : FloerData A.orientation A.curve} (d : OrientationData a),
    ∃ ε, d.IsParity ε
  /-- The homology is the sum of its even and its odd part. -/
  isCompl_parityPart : ∀ {A : Marked} {a : FloerData A.orientation A.curve} (d : OrientationData a)
    {ε : a.CriticalClass → ZMod 2}, d.IsParity ε → IsCompl (d.degreePart ε 0) (d.degreePart ε 1)
  /-- The operators of surfaces keep the parity. -/
  mu_mem_parityPart : ∀ {A : Marked} {a : FloerData A.orientation A.curve} (d : OrientationData a)
    {ε : a.CriticalClass → ZMod 2}, d.IsParity ε → ∀ {θ : A.Y → ℂ}, IsCircleMap θ → ∀ q,
    ∀ x ∈ d.degreePart ε q, d.muOfMap θ x ∈ d.degreePart ε q
  /-- The operator of a point keeps the parity. -/
  muPoint_mem_parityPart : ∀ {A : Marked} {a : FloerData A.orientation A.curve}
    (d : OrientationData a) {ε : a.CriticalClass → ZMod 2}, d.IsParity ε → ∀ q,
    ∀ x ∈ d.degreePart ε q, d.muPoint x ∈ d.degreePart ε q

/-- The laws of the instanton homology of closed connected oriented three-manifolds that need no
knowledge of the eigenvalues. -/
structure BasicLaws : Prop extends OperatorLaws where
  /-- The homology depends only on the manifold and the class of the curve modulo two. -/
  exists_equiv_of_diffeomorph : ∀ {A B : Marked} (f : A.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ B.Y),
    A.orientation.Preserves B.orientation f → BoundsModTwo (symmDiff (f '' A.curve) B.curve) →
    ∀ {a : FloerData A.orientation A.curve} (d : OrientationData a)
      {b : FloerData B.orientation B.curve} (d' : OrientationData b),
    ∃ e : d.homology ≃ₗ[ℂ] d'.homology,
      (∀ θ, IsCircleMap θ → ∀ x, e (d.muOfMap (θ ∘ f) x) = d'.muOfMap θ (e x)) ∧
      (∀ x, e (d.muPoint x) = d'.muPoint (e x)) ∧
      ∀ ε ε', d.IsParity ε → d'.IsParity ε' → ∃ s, ∀ q, ∀ x ∈ d.degreePart ε q,
        e x ∈ d'.degreePart ε' (q + s)

/-- **Excision.**  The top summand of `B` is the tensor product of those of `A` and `P`, and the
operators of the surfaces add. -/
def Excision.Multiplies {A P B : Marked} (E : Excision A P B) : Prop :=
  ∀ {a₁ : FloerData A.orientation A.curve} (d₁ : OrientationData a₁)
    {a₂ : FloerData P.orientation P.curve} (d₂ : OrientationData a₂)
    {a : FloerData B.orientation B.curve} (d : OrientationData a),
    ∃ e : d₁.homology →ₗ[ℂ] d₂.homology →ₗ[ℂ] d.homology,
      (∀ {θ₁ θ₂ θ}, IsCircleMap θ₁ → IsCircleMap θ₂ → IsCircleMap θ → E.Fits θ₁ θ₂ θ → ∀ x y,
        d.muOfMap θ (e x y) = e (d₁.muOfMap θ₁ x) y + e x (d₂.muOfMap θ₂ y)) ∧
      BijOn (TensorProduct.lift e) (Submodule.map₂ (TensorProduct.mk ℂ _ _)
          (topEigenspace (d₁.muOfMap E.dualLeft) d₁.muPoint E.genus)
          (topEigenspace (d₂.muOfMap E.dualRight) d₂.muPoint E.genus))
        (topEigenspace (d.muOfMap E.dual) d.muPoint E.genus) ∧
      ∀ ε₁ ε₂ ε, d₁.IsParity ε₁ → d₂.IsParity ε₂ → d.IsParity ε → ∃ s, ∀ p q,
        ∀ x ∈ d₁.degreePart ε₁ p, ∀ y ∈ d₂.degreePart ε₂ q, e x y ∈ d.degreePart ε (p + q + s)

/-- The laws of the instanton homology of closed connected oriented three-manifolds with a bundle
that is odd on some surface. -/
structure Laws : Prop extends BasicLaws where
  /-- The eigenvalues of a surface are bounded by its genus. -/
  exists_eq_two_mul : ∀ {A : Marked} {θ : A.Y → ℂ} {g : ℕ}, IsOddSurface A.curve θ g →
    ∀ {a : FloerData A.orientation A.curve} (d : OrientationData a) {z : ℂ},
    End.maxGenEigenspace (d.muOfMap θ) z ⊓ End.maxGenEigenspace d.muPoint 2 ≠ ⊥ →
    ∃ k : ℤ, |k| < g ∧ z = 2 * k
  /-- The eigenvalues of a point are `2` and `-2`, and for `-2` those of a surface are imaginary. -/
  exists_eq_two_mul_I : ∀ {A : Marked} {θ : A.Y → ℂ} {g : ℕ}, IsOddSurface A.curve θ g →
    ∀ {a : FloerData A.orientation A.curve} (d : OrientationData a) {z p : ℂ}, p ≠ 2 →
    End.maxGenEigenspace (d.muOfMap θ) z ⊓ End.maxGenEigenspace d.muPoint p ≠ ⊥ →
    p = -2 ∧ ∃ k : ℤ, |k| < g ∧ z = 2 * k * Complex.I
  /-- The top summand of the product of a surface with the circle is a line. -/
  finrank_topEigenspace : ∀ {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {A : Marked} {θ : A.Y → ℂ}
    {g : ℕ}, 0 < g → IsOddSurface A.curve θ g → IsProduct S θ →
    ∀ {a : FloerData A.orientation A.curve} (d : OrientationData a),
    finrank ℂ ↥(topEigenspace (d.muOfMap θ) d.muPoint g) = 1
  /-- Excision. -/
  excision : ∀ {A P B : Marked} (E : Excision A P B), E.Multiplies

end FurtherProofs.InstantonKnot
