/-
Lemmas only: the labelled counts at the tops of the auxiliary quadruple are symmetric up to a sign.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.AuxOperators

/-!
# Symmetric labels at the tops

For the auxiliary quadruple let signs of discs, triangles and rectangles add up to zero over the
classes of their ends, let every lens to a flip have a unit as signed count and the two lenses at
each flip of a top cancel, and let the signs respect parities of the generators.  If the triangles
at the tops count a unit at one label and that unit times `s` at the next, and the auxiliary map
has units there, then in every multiplicity up to the truncation of the rectangles the labelled
counts at the tops are symmetric up to
`s`, over any commutative ring (Ozsváth and Szabó, *Holomorphic disks and topological invariants
for closed three-manifolds*, Section 9.1, with signs).

## Main definitions

* `FloerTheory.SignedRectangles.IsSignedQuadruple`: what is used of the signs.
* `FloerTheory.SignedRectangles.HasParities`: what is used of the parities.

## Main results

* `FloerTheory.SignedRectangles.IsSignedQuadruple.reflect`: the symmetry of the labelled counts.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery
open FloerAnalysis.FlavourLevels (convolve)
open FloerAnalysis.Degeneration (Gen Disc Composable exponent)
open FloerAnalysis.Weighted (Triangle Rectangle triangleExponent rectangleGlue)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.SignedRectangles

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} (F : TriangleFrame S t) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hε8 : ε < 1 / 8)
  (hr : ε ≤ F.radius) (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hconn : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
  {Λ : Type*} [CommRing Λ] (U : Λ) {R : Type*} [CommRing R]
  {J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}

variable (sg : ∀ (a b : Fin 4) (x y : Gen ((TriangleFrame.auxFamilies F hε hε') a)
    ((TriangleFrame.auxFamilies F hε hε') b)), Disc ((TriangleFrame.auxFamilies F hε hε') a)
    ((TriangleFrame.auxFamilies F hε hε') b) (J a b) x y → R)
  (s₁ : ∀ (x : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
      1)) (y : Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε')
      2)) (v : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
      2)),
    Triangle ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1)
        ((TriangleFrame.auxFamilies F hε hε') 2) K₁ x y v → R)
  (s₂ : ∀ (x : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
      2)) (y : Gen ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε')
      3)) (v : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
      3)),
    Triangle ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 2)
        ((TriangleFrame.auxFamilies F hε hε') 3) K₂ x y v → R)
  (s₃ : ∀ (x : Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε')
      2)) (y : Gen ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε')
      3)) (v : Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε')
      3)),
    Triangle ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 2)
        ((TriangleFrame.auxFamilies F hε hε') 3) K₃ x y v → R)
  (s₄ : ∀ (x : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
      1)) (y : Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε')
      3)) (v : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
      3)),
    Triangle ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1)
        ((TriangleFrame.auxFamilies F hε hε') 3) K₄ x y v → R)
  (r : ∀ (x : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1))
      (y : Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 2))
      (z : Gen ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3))
      (v : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 3)),
    Rectangle ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1)
        ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3) Jr x y z v
        → R)
  (κ : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1) → R)
      (κ' : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1) →
      Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 2) → R)
  (μ : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1) → R)
      (κ₂ : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 2) →
      R) (κ₄ : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1)
      → R)
  (θη : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1))
      (θ : Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 2))
      (θ' : Gen ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε')
        3)) (N : ℕ)

/-- What is used of the signs of the auxiliary quadruple: multiplicities, units at the lenses with
cancelling tops, and sums over the classes of the ends that vanish, those of rectangles over the
classes that wind at most `N` times about the basepoint. -/
structure IsSignedQuadruple : Prop where
  /-- The discs have levels. -/
  levels : ∀ a b, a < b → DiscLevelled ((TriangleFrame.auxFamilies F hε hε') a)
      ((TriangleFrame.auxFamilies F hε hε') b) (TriangleFrame.auxPoints F ε) (auxBaseIndex t)
      (J a b)
  /-- The triangles of the first kind have levels. -/
  levels₁ : TriangleLevelled ((TriangleFrame.auxFamilies F hε hε') 0)
      ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 2)
      (TriangleFrame.auxPoints F ε) (auxBaseIndex t) K₁
  /-- The triangles of the second kind have levels. -/
  levels₂ : TriangleLevelled ((TriangleFrame.auxFamilies F hε hε') 0)
      ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3)
      (TriangleFrame.auxPoints F ε) (auxBaseIndex t) K₂
  /-- The triangles of the third kind have levels. -/
  levels₃ : TriangleLevelled ((TriangleFrame.auxFamilies F hε hε') 1)
      ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3)
      (TriangleFrame.auxPoints F ε) (auxBaseIndex t) K₃
  /-- The triangles of the fourth kind have levels. -/
  levels₄ : TriangleLevelled ((TriangleFrame.auxFamilies F hε hε') 0)
      ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 3)
      (TriangleFrame.auxPoints F ε) (auxBaseIndex t) K₄
  /-- The rectangles up to the truncation have levels. -/
  levels_rect : RectangleLevelled ((TriangleFrame.auxFamilies F hε hε') 0)
      ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 2)
      ((TriangleFrame.auxFamilies F hε hε') 3) (TriangleFrame.auxPoints F ε) (auxBaseIndex t) Jr N
  /-- Units at the lenses and tops that cancel. -/
  lens : ∀ a b (h : a < b), IsSignedLensPath F hε hε' hε8 hr hS hconn U a b h.ne (sg a b)
  /-- Pairs of discs of the three pairs with loops add up to zero over each class. -/
  square : ∀ a b, (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3) → ∀ x z e,
    Finite {d : Composable ((TriangleFrame.auxFamilies F hε hε') a)
        ((TriangleFrame.auxFamilies F hε hε') b) (J a b) x z //
      exponent ((TriangleFrame.auxFamilies F hε hε') a) ((TriangleFrame.auxFamilies F hε hε') b)
          (TriangleFrame.auxPoints F ε) (Degeneration.glue d) = e} →
    ∑ᶠ d : {d : Composable ((TriangleFrame.auxFamilies F hε hε') a)
        ((TriangleFrame.auxFamilies F hε hε') b) (J a b) x z //
      exponent ((TriangleFrame.auxFamilies F hε hε') a) ((TriangleFrame.auxFamilies F hε hε') b)
          (TriangleFrame.auxPoints F ε) (Degeneration.glue d) = e},
        sg a b x d.1.1 d.1.2.1 * sg a b d.1.1 z d.1.2.2 = 0
  /-- The Leibniz rule of the triangles of the second kind at the second top. -/
  leibniz₂ : ∀ p v ψ, Finite {d // MinusTriangle.glue (range ∘ (TriangleFrame.auxFamilies F hε hε')
      0) (range ∘ (TriangleFrame.auxFamilies F hε hε') 2) (range ∘ (TriangleFrame.auxFamilies F hε
      hε') 3)
      (J 0 2) (J 2 3) (J 0 3) K₂ p θ' v d = ψ} →
    ∑ᶠ d : {d // MinusTriangle.glue (range ∘ (TriangleFrame.auxFamilies F hε hε') 0)
        (range ∘ (TriangleFrame.auxFamilies F hε hε') 2)
        (range ∘ (TriangleFrame.auxFamilies F hε hε') 3)
      (J 0 2) (J 2 3) (J 0 3) K₂ p θ' v d = ψ},
        FarFloer.Signs.configurationSign (sg 0 2) (sg 2 3) (sg 0 3) s₂ κ₂ p θ' v d.1 = 0
  /-- The Leibniz rule of the triangles of the fourth kind at the auxiliary top. -/
  leibniz₄ : ∀ q v ψ, Finite {d // MinusTriangle.glue (range ∘ (TriangleFrame.auxFamilies F hε hε')
      0) (range ∘ (TriangleFrame.auxFamilies F hε hε') 1) (range ∘ (TriangleFrame.auxFamilies F hε
      hε') 3)
      (J 0 1) (J 1 3) (J 0 3) K₄ θη q v d = ψ} →
    ∑ᶠ d : {d // MinusTriangle.glue (range ∘ (TriangleFrame.auxFamilies F hε hε') 0)
        (range ∘ (TriangleFrame.auxFamilies F hε hε') 1)
        (range ∘ (TriangleFrame.auxFamilies F hε hε') 3)
      (J 0 1) (J 1 3) (J 0 3) K₄ θη q v d = ψ},
        FarFloer.Signs.configurationSign (sg 0 1) (sg 1 3) (sg 0 3) s₄ κ₄ θη q v d.1 = 0
  /-- Associativity at the three tops. -/
  assoc : ∀ v k, (∀ j, HasRectangleWinding
      ((TriangleFrame.auxPoints F ε) (auxBaseIndex t)) k j → j ≤ N) →
    Finite {d // rectangleGlue ((TriangleFrame.auxFamilies F hε hε') 0)
      ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 2)
      ((TriangleFrame.auxFamilies F hε hε') 3) (J 0 1) (J 1 2) (J 2 3) (J 0 3)
      K₁ K₂ K₃ K₄ Jr (x := θη) (y := θ) (z := θ') (v := v) d = k} →
    ∑ᶠ d : {d // rectangleGlue ((TriangleFrame.auxFamilies F hε hε') 0)
        ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 2)
        ((TriangleFrame.auxFamilies F hε hε') 3) (J 0 1) (J 1 2) (J 2 3) (J 0 3)
      K₁ K₂ K₃ K₄ Jr (x := θη) (y := θ) (z := θ') (v := v) d = k},
        configurationSign (sg 0 1) (sg 1 2) (sg 2 3) (sg 0 3) s₁ s₂ s₃ s₄ r κ κ' μ θη θ θ' v d.1 = 0
  /-- The sign of the first corner is a unit. -/
  isUnit_μ : IsUnit (μ θη)
  /-- The sign of a disc at the auxiliary top squares to one. -/
  sq_κ₄ : κ₄ θη * κ₄ θη = 1

/-- What is used of parities of the generators: discs exchange them, triangles at the tops keep
them and the tops of the three pairs are even. -/
structure HasParities (J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x)
    (K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x)
    (P : ∀ a b, Set (Gen ((TriangleFrame.auxFamilies F hε hε') a)
        ((TriangleFrame.auxFamilies F hε hε') b))) : Prop where
  /-- Discs exchange the parities. -/
  odd : ∀ a b, (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3) → ∀ x y,
    Nonempty (Disc ((TriangleFrame.auxFamilies F hε hε') a) ((TriangleFrame.auxFamilies F hε hε') b)
        (J a b) x y) → (x ∈ P a b ↔ y ∉ P a b)
  /-- The triangles of the first kind at the tops are even. -/
  even₁ : ∀ p, Nonempty (Triangle ((TriangleFrame.auxFamilies F hε hε') 0)
      ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 2) K₁ θη θ p) →
      p ∈ P 0 2
  /-- The triangles of the second kind at the top keep the parities. -/
  even₂ : ∀ p v, Nonempty (Triangle ((TriangleFrame.auxFamilies F hε hε') 0)
      ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3) K₂ p θ' v) →
      (p ∈ P 0 2 ↔ v ∈ P 0 3)
  /-- The triangles of the third kind at the tops are even. -/
  even₃ : ∀ q, Nonempty (Triangle ((TriangleFrame.auxFamilies F hε hε') 1)
      ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3) K₃ θ θ' q) →
      q ∈ P 1 3
  /-- The triangles of the fourth kind at the top keep the parities. -/
  even₄ : ∀ q v, Nonempty (Triangle ((TriangleFrame.auxFamilies F hε hε') 0)
      ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 3) K₄ θη q v) →
      (q ∈ P 1 3 ↔ v ∈ P 0 3)
  /-- The tuples of upper crossings are even. -/
  tops : ∀ a b, (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3) →
    ∀ p ∈ F.auxMeets hε hε' a b, ∀ x : Gen ((TriangleFrame.auxFamilies F hε hε') a)
        ((TriangleFrame.auxFamilies F hε hε') b),
      x.1 = F.auxTuple ε a b (fun _ => true) p → x ∈ P a b

variable {F hε hε' hε8 hr hS hconn U sg s₁ s₂ s₃ s₄ r κ κ' μ κ₂ κ₄ θη θ θ' N}

/-- A count that is not zero has something to count. -/
theorem nonempty_of_levelCount_ne_zero {T M : Type*} [CommRing M] {w : T → M}
    {P : T → ℤ → Prop} {n : ℤ} (h : levelCount w P n ≠ 0) : Nonempty T := by
  by_contra h'
  have : IsEmpty {t // P t n} := ⟨fun t => h' ⟨t.1⟩⟩
  exact h (finsum_of_isEmpty _)

/-- A labelled count lives on the labels of what it counts. -/
theorem exists_of_coeff_labelledLevels_ne_zero {T L : Type*} [AddCommMonoid L] {lab : T → L}
    {w : T → R} {P : T → ℤ → Prop} {n : ℤ} [Finite {t // P t n}] {e : L}
    (h : (levelCount (fun t => AddMonoidAlgebra.single (lab t) (w t)) P n).coeff e ≠ 0) :
    ∃ t, lab t = e := by
  rw [coeff_levelCount_single] at h
  by_contra! h'
  have : IsEmpty {t // P t n ∧ lab t = e} := ⟨fun t => h' t.1 t.2.2⟩
  exact h (finsum_of_isEmpty _)

namespace IsSignedQuadruple

variable (h : IsSignedQuadruple F hε hε' hε8 hr hS hconn U sg s₁ s₂ s₃ s₄ r κ κ' μ κ₂ κ₄ θη θ θ' N)
  (hε20 : ε < 1 / 20)
include h

/-- The discs have label zero. -/
theorem label_eq_zero {a b : Fin 4} (hab : a < b) (x y : Gen ((TriangleFrame.auxFamilies F hε hε')
    a) ((TriangleFrame.auxFamilies F hε hε') b))
    (d : Disc ((TriangleFrame.auxFamilies F hε hε') a) ((TriangleFrame.auxFamilies F hε hε') b)
        (J a b) x y) :
    ∑ k, exponent ((TriangleFrame.auxFamilies F hε hε') a) ((TriangleFrame.auxFamilies F hε hε') b)
        (TriangleFrame.auxPoints F ε) d.1.1 k • auxSteps t k = 0 :=
  (h.lens a b hab).isAuxLensPath.label_eq_zero hab x y d

include hε20

/-- The signed discs of the three pairs with loops are zero. -/
theorem levels_eq_zero {a b : Fin 4} (hab : (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3))
    [Finite (Gen ((TriangleFrame.auxFamilies F hε hε') a) ((TriangleFrame.auxFamilies F hε hε') b))]
        (x y : Gen ((TriangleFrame.auxFamilies F hε hε') a) ((TriangleFrame.auxFamilies F hε hε')
        b)) (n : ℤ) :
    levelCount (sg a b x y) (fun d m => IsClassMultiplicity
        (range ∘ (TriangleFrame.auxFamilies F hε hε') a)
        (range ∘ (TriangleFrame.auxFamilies F hε hε') b)
      ((TriangleFrame.auxPoints F ε) (auxBaseIndex t)) d.1.1 m) n = 0 := by
  classical
  have := Fintype.ofFinite (Gen ((TriangleFrame.auxFamilies F hε hε') a)
      ((TriangleFrame.auxFamilies F hε hε') b))
  have hlt : a < b := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨third, hc⟩ : ∃ third, auxLoopFamily third = a ∨ auxLoopFamily third = b := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨false, .inl rfl⟩, ⟨false, .inl rfl⟩, ⟨true, .inr rfl⟩]
  exact (h.lens a b hlt).levels_eq_zero hε20 hlt hc (h.levels a b hlt) (h.square a b hab) x y n

/-- **The labelled counts at the tops are symmetric up to the sign**, up to the truncation. -/
theorem reflect {P : ∀ a b, Set (Gen ((TriangleFrame.auxFamilies F hε hε') a)
    ((TriangleFrame.auxFamilies F hε hε') b))}
    (hP : HasParities F hε hε' θη θ θ' J K₁ K₂ K₃ K₄ P)
    (hθη : θη.1 = F.auxTopFirst ε) (hθ : θ.1 = F.topFirst ε) (hθ' : θ'.1 = F.topSecond ε)
    {θN : Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 3)}
        (hθN : θN.1 = F.topThird)
    {θW : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 3)}
        (hθW : θW.1 = F.auxTopThird ε) {k₀ l₀ : ℤ} {σ₀ : Rˣ} {s : R}
    (hs : s * s = 1)
    (product_base : ∀ q n, (labelledLevels ((TriangleFrame.auxFamilies F hε hε') 1)
        ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3)
        (TriangleFrame.auxPoints F ε) (auxBaseIndex t) s₃ (auxSteps t)
      θ θ' q n).coeff (k₀, 0) = open Classical in if q = θN ∧ n = 0 then (σ₀ : R) else 0)
    (product_next : ∀ q n, (labelledLevels ((TriangleFrame.auxFamilies F hε hε') 1)
        ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3)
        (TriangleFrame.auxPoints F ε) (auxBaseIndex t) s₃ (auxSteps t)
      θ θ' q n).coeff (k₀ + 1, 0) = s * (labelledLevels ((TriangleFrame.auxFamilies F hε hε') 1)
          ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3)
          (TriangleFrame.auxPoints F ε) (auxBaseIndex t) s₃
        (auxSteps t) θ θ' q n).coeff (k₀, 0))
    (map_base : ∀ j, j = l₀ ∨ j = l₀ + 1 → IsUnit
        ((labelledLevels ((TriangleFrame.auxFamilies F hε hε') 0)
        ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 3)
        (TriangleFrame.auxPoints F ε)
      (auxBaseIndex t) s₄ (auxSteps t) θη θN θW 0).coeff (0, j)))
    (k : ℤ) (q : Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε')
        3)) {n : ℤ} (hnN : n ≤ N) :
    (labelledLevels ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε')
        2) ((TriangleFrame.auxFamilies F hε hε') 3) (TriangleFrame.auxPoints F ε) (auxBaseIndex t)
        s₃ (auxSteps t) θ θ' q n).coeff
        (k₀ + (1 - k), 0) =
      s * (labelledLevels ((TriangleFrame.auxFamilies F hε hε') 1)
          ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3)
          (TriangleFrame.auxPoints F ε) (auxBaseIndex t) s₃ (auxSteps t) θ θ' q n).coeff
        (k₀ + k, 0) := by
  classical
  rcases lt_or_ge n 0 with hn | hn
  · have : IsEmpty {d : Triangle ((TriangleFrame.auxFamilies F hε hε') 1)
      ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3) K₃ θ θ' q //
        IsTriangleMultiplicity ((TriangleFrame.auxPoints F ε) (auxBaseIndex t)) d.1.1 n} :=
      ⟨fun d => absurd ((h.levels₃ θ θ' q).nonneg _ d.1 n d.2) (by omega)⟩
    simp [labelledLevels, levelCount, finsum_of_isEmpty]
  lift n to ℕ using hn
  have hε4 : ε < 1 / 4 := by linarith
  have hε2 : ε < 1 / 2 := by linarith
  have hoff : ∀ j c i, (TriangleFrame.auxPoints F ε) j ∉ range ((TriangleFrame.auxFamilies F hε hε')
      c i) := fun j c => auxPoints_notMem_range hε8 hr j c
  have hnot := F.auxPoints_notMem hε hε' hε8 hr
  have hm := F.sum_auxSteps ε
  have hc := F.isCurveFamily_auxFamilies hε hε' hε2 hr
  have hfin : ∀ {a b : Fin 4}, a < b → Finite (Gen ((TriangleFrame.auxFamilies F hε hε') a)
      ((TriangleFrame.auxFamilies F hε hε') b)) := fun {a b} hab =>
    ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hab.ne).finite_generator
  have := hfin (a := 0) (b := 1) (by decide)
  have := hfin (a := 1) (b := 2) (by decide)
  have := hfin (a := 2) (b := 3) (by decide)
  have := hfin (a := 0) (b := 2) (by decide)
  have := hfin (a := 1) (b := 3) (by decide)
  have := hfin (a := 0) (b := 3) (by decide)
  have := Fintype.ofFinite (Gen ((TriangleFrame.auxFamilies F hε hε') 0)
      ((TriangleFrame.auxFamilies F hε hε') 2))
  have := Fintype.ofFinite (Gen ((TriangleFrame.auxFamilies F hε hε') 1)
      ((TriangleFrame.auxFamilies F hε hε') 3))
  have := Fintype.ofFinite (Gen ((TriangleFrame.auxFamilies F hε hε') 0)
      ((TriangleFrame.auxFamilies F hε hε') 3))
  have hmeet : ∀ {a b : Fin 4}, a < b →
      F.squeezedTorus ε (auxMeetCoord a b) ∈ F.auxMeets hε hε' a b := fun hab =>
    (F.mem_auxMeets_iff hε hε' hε4 hr hab).2 (Or.inl rfl)
  have hlow : F.lowCrossing ε ∈ F.auxMeets hε hε' 0 2 :=
    (F.mem_auxMeets_iff hε hε' hε4 hr (by decide)).2 (Or.inr ⟨⟨rfl, rfl⟩, rfl⟩)
  let xe : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 2) :=
      ⟨_, F.auxTuple_mem hε hε' (fun _ => true) hlow⟩
  let xo : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 2) :=
    ⟨_, F.auxTuple_mem hε hε' (a := 0) (b := 2) (fun _ => true) (hmeet (by decide))⟩
  obtain ⟨T, hT⟩ := F.exists_isAuxTable hε hε' hε20 hr (show (0 : Fin 4) < 2 by decide)
  have hxe : F.lowCrossing ε ∈ SymmetricProductSpace.points xe.1 :=
    (hT.mem_auxTuple_meet_iff (fun _ => true) ⟨_, hlow⟩ ⟨_, hlow⟩).2 rfl
  have hxo : F.lowCrossing ε ∉ SymmetricProductSpace.points xo.1 := fun hx =>
    F.auxMeet_ne_lowCrossing hε hε' hr (congrArg Subtype.val
      ((hT.mem_auxTuple_meet_iff (fun _ => true) ⟨_, hmeet (by decide)⟩ ⟨_, hlow⟩).1 hx))
  obtain ⟨hX, hflipX⟩ := (h.lens 0 2 (by decide)).isFlipped hε20 (by decide)
    (third := false) (Or.inl rfl)
  obtain ⟨hN, hflipN⟩ := (h.lens 1 3 (by decide)).isFlipped hε20 (by decide)
    (third := true) (Or.inr rfl)
  obtain ⟨hW, hflipW⟩ := (h.lens 0 3 (by decide)).isFlipped hε20 (by decide)
    (third := false) (Or.inl rfl)
  obtain ⟨-, -, fe⟩ := hflipX _ hlow xe rfl
  obtain ⟨-, -, fo⟩ := hflipX _ (hmeet (by decide)) xo rfl
  obtain ⟨-, -, fN⟩ := hflipN _ (hmeet (by decide)) θN (hθN.trans (F.topThird_eq_auxTuple ε))
  obtain ⟨hW0, hWmin, fW⟩ := hflipW _ (hmeet (by decide)) θW hθW
  have z02 := h.levels_eq_zero hε20 (a := 0) (b := 2) (Or.inl ⟨rfl, rfl⟩)
  have z03 := h.levels_eq_zero hε20 (a := 0) (b := 3) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have z13 := h.levels_eq_zero hε20 (a := 1) (b := 3) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have z01 := (h.lens 0 1 (by decide)).levelCount_eq_zero (hmeet (by decide)) (top := θη) hθη
  have z12 := (h.lens 1 2 (by decide)).levelCount_eq_zero (hmeet (by decide)) (top := θ)
    (hθ.trans (F.topFirst_eq_auxTuple ε))
  have z23 := (h.lens 2 3 (by decide)).levelCount_eq_zero (hmeet (by decide)) (top := θ')
    (hθ'.trans (F.topSecond_eq_auxTuple ε))
  have anti : ∀ {a b : Fin 4} [Finite (Gen ((TriangleFrame.auxFamilies F hε hε') a)
      ((TriangleFrame.auxFamilies F hε hε') b))]
      (hab : (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3)) (hlt : a < b)
      (third : Bool) (i j : Fin t) x z (m : ℤ),
      convolve (loopLevels ((TriangleFrame.auxFamilies F hε hε') a)
          ((TriangleFrame.auxFamilies F hε hε') b) (TriangleFrame.auxPoints F ε) (auxBaseIndex t)
          (sg a b) (auxLoopValues third i))
          (loopLevels ((TriangleFrame.auxFamilies F hε hε') a) ((TriangleFrame.auxFamilies F hε hε')
              b) (TriangleFrame.auxPoints F ε) (auxBaseIndex t) (sg a b) (auxLoopValues third j)) x
              z m +
        convolve (loopLevels ((TriangleFrame.auxFamilies F hε hε') a)
            ((TriangleFrame.auxFamilies F hε hε') b) (TriangleFrame.auxPoints F ε) (auxBaseIndex t)
            (sg a b) (auxLoopValues third j))
          (loopLevels ((TriangleFrame.auxFamilies F hε hε') a) ((TriangleFrame.auxFamilies F hε hε')
              b) (TriangleFrame.auxPoints F ε) (auxBaseIndex t) (sg a b) (auxLoopValues third i)) x
              z m = 0 :=
    fun hab hlt third i j x z m => convolve_loopLevels_anticomm
      (fun k c => ⟨hoff k _ c, hoff k _ c⟩) (h.levels _ _ hlt) m (h.square _ _ hab x z)
      (h.levels_eq_zero hε20 hab) _ _
  have odd : ∀ {a b : Fin 4} (hab : (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3))
      {v : Fin (auxCount t) → R} x y (m : ℤ),
      loopLevels ((TriangleFrame.auxFamilies F hε hε') a) ((TriangleFrame.auxFamilies F hε hε') b)
          (TriangleFrame.auxPoints F ε) (auxBaseIndex t) (sg a b) v x y m ≠ 0 →
        (x ∈ P a b ↔ y ∉ P a b) :=
    fun hab _ x y m hne => hP.odd _ _ hab x y (nonempty_of_levelCount_ne_zero hne)
  have key : IsSymmetricInput
      (fun i => loopLevels ((TriangleFrame.auxFamilies F hε hε') 1)
          ((TriangleFrame.auxFamilies F hε hε') 3) (TriangleFrame.auxPoints F ε) (auxBaseIndex t)
          (sg 1 3) (auxLoopValues true i))
      (fun i => loopLevels ((TriangleFrame.auxFamilies F hε hε') 0)
          ((TriangleFrame.auxFamilies F hε hε') 3) (TriangleFrame.auxPoints F ε) (auxBaseIndex t)
          (sg 0 3) (auxLoopValues false i))
      (fun i => loopLevels ((TriangleFrame.auxFamilies F hε hε') 0)
          ((TriangleFrame.auxFamilies F hε hε') 2) (TriangleFrame.auxPoints F ε) (auxBaseIndex t)
          (sg 0 2) (auxLoopValues false i))
      (fun p => labelledLevels ((TriangleFrame.auxFamilies F hε hε') 0)
          ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 2)
          (TriangleFrame.auxPoints F ε) (auxBaseIndex t) s₁ (auxSteps t) θη θ p)
      (fun p v => labelledLevels ((TriangleFrame.auxFamilies F hε hε') 0)
          ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3)
          (TriangleFrame.auxPoints F ε) (auxBaseIndex t) s₂ (auxSteps t) p θ' v)
      (fun q => labelledLevels ((TriangleFrame.auxFamilies F hε hε') 1)
          ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3)
          (TriangleFrame.auxPoints F ε) (auxBaseIndex t) s₃ (auxSteps t) θ θ' q)
      (fun q v => labelledLevels ((TriangleFrame.auxFamilies F hε hε') 0)
          ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 3)
          (TriangleFrame.auxPoints F ε) (auxBaseIndex t) s₄ (auxSteps t) θη q v)
      (P 1 3) (P 0 3) (P 0 2) θN θW xe xo (fun _ => 0) (fun p => F.sectorLabel ε p.1)
      hN hW hX k₀ l₀ h.isUnit_μ.unit σ₀ s N :=
    { assoc := fun v m hm => by
        rw [IsUnit.unit_spec]
        exact labelledLevels_assoc (fun i c => ⟨hoff i 0 c, hoff i 1 c, hoff i 2 c, hoff i 3 c⟩)
          (h.levels 0 1 (by decide)) (h.levels 1 2 (by decide)) (h.levels 2 3 (by decide))
          (h.levels 0 3 (by decide)) h.levels₁ h.levels₂ h.levels₃ h.levels₄ h.levels_rect hm
          (h.assoc v) (auxSteps t) (fun x => h.label_eq_zero (by decide) θη x)
          (fun y => h.label_eq_zero (by decide) θ y) (fun z => h.label_eq_zero (by decide) θ' z)
          (fun x => h.label_eq_zero (by decide) x v) z01 z12 z23 (fun x => z03 x v)
      anticomm_N := anti (Or.inr (Or.inr ⟨rfl, rfl⟩)) (by decide) true
      anticomm_W := anti (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by decide) false
      anticomm_X := anti (Or.inl ⟨rfl, rfl⟩) (by decide) false
      odd_N := fun i => odd (Or.inr (Or.inr ⟨rfl, rfl⟩))
      odd_W := fun i => odd (Or.inr (Or.inl ⟨rfl, rfl⟩))
      odd_X := fun i => odd (Or.inl ⟨rfl, rfl⟩)
      even₁ := fun p m hne => hP.even₁ p (nonempty_of_levelCount_ne_zero hne)
      even₂ := fun p v m hne => hP.even₂ p v (nonempty_of_levelCount_ne_zero hne)
      even₃ := fun q m hne => hP.even₃ q (nonempty_of_levelCount_ne_zero hne)
      even₄ := fun q v m hne => hP.even₄ q v (nonempty_of_levelCount_ne_zero hne)
      mem_tops := ⟨hP.tops 1 3 (by simp) _ (hmeet (by decide)) θN
          (hθN.trans (F.topThird_eq_auxTuple ε)),
        hP.tops 0 3 (by simp) _ (hmeet (by decide)) θW hθW,
        hP.tops 0 2 (by simp) _ hlow xe rfl, hP.tops 0 2 (by simp) _ (hmeet (by decide)) xo rfl⟩
      comm₂ := ⟨1, one_mul 1, fun i p v e m => by
        have key := convolve_loopLevels_labelledLevels
          (fun j c => ⟨hoff j 0 c, hoff j 2 c, hoff j 3 c⟩) (h.levels 0 2 (by decide))
          (h.levels 2 3 (by decide)) (h.levels 0 3 (by decide)) h.levels₂ m (h.leibniz₂ p v)
          (auxSteps t) (auxLoopValues false i) (fun x => h.label_eq_zero (by decide) p x)
          (fun y => h.label_eq_zero (by decide) θ' y) (fun x => h.label_eq_zero (by decide) x v)
          (fun x => z02 p x) z23 (fun x => z03 x v) e
        have hz : ∀ y j, loopLevels ((TriangleFrame.auxFamilies F hε hε') 2)
            ((TriangleFrame.auxFamilies F hε hε') 3) (TriangleFrame.auxPoints F ε) (auxBaseIndex t)
            (sg 2 3)
            (auxLoopValues false i : Fin (auxCount t) → R) θ' y j = 0 :=
          loopLevels_auxLoop_eq_zero hε8 hr (by decide) (by decide) (h.levels 2 3 (by decide)) i θ'
        rw [one_mul, ← key]
        simp [convolve, hz]⟩
      comm₄ := ⟨-κ₄ θη, by rw [neg_mul_neg, h.sq_κ₄], fun i q v e m => by
        have key := convolve_loopLevels_labelledLevels
          (fun j c => ⟨hoff j 0 c, hoff j 1 c, hoff j 3 c⟩) (h.levels 0 1 (by decide))
          (h.levels 1 3 (by decide)) (h.levels 0 3 (by decide)) h.levels₄ m (h.leibniz₄ q v)
          (auxSteps t) (auxLoopValues true i) (fun x => h.label_eq_zero (by decide) θη x)
          (fun y => h.label_eq_zero (by decide) q y) (fun x => h.label_eq_zero (by decide) x v)
          z01 (fun y => z13 q y) (fun x => z03 x v) e
        have hz : ∀ x j, loopLevels ((TriangleFrame.auxFamilies F hε hε') 0)
            ((TriangleFrame.auxFamilies F hε hε') 1) (TriangleFrame.auxPoints F ε) (auxBaseIndex t)
            (sg 0 1)
            (auxLoopValues true i : Fin (auxCount t) → R) θη x j = 0 :=
          loopLevels_auxLoop_eq_zero hε8 hr (by decide) (by decide) (h.levels 0 1 (by decide)) i θη
        have hop : loopLevels ((TriangleFrame.auxFamilies F hε hε') 0)
            ((TriangleFrame.auxFamilies F hε hε') 3) (TriangleFrame.auxPoints F ε) (auxBaseIndex t)
            (sg 0 3)
              (auxLoopValues true i : Fin (auxCount t) → R) =
            -loopLevels ((TriangleFrame.auxFamilies F hε hε') 0)
                ((TriangleFrame.auxFamilies F hε hε') 3) (TriangleFrame.auxPoints F ε)
                (auxBaseIndex t) (sg 0 3) (auxLoopValues false i) :=
          funext fun x => funext fun y => funext fun j =>
            loopLevels_auxLoop_true hε8 hr (h.levels 0 3 (by decide)) i x y j
        simp only [convolve, hz, zero_mul, Finset.sum_const_zero, finsum_zero, zero_add, hop,
          Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, finsum_neg_distrib] at key
        simp only [convolve]
        linear_combination κ₄ θη * key - h.sq_κ₄ * (∑ᶠ y, ∑ p ∈ _, _)⟩
      lines_X := fun i p p' m hne => ⟨rfl, by
        obtain ⟨d⟩ := nonempty_of_levelCount_ne_zero hne
        exact if_congr (F.lowCrossing_mem_iff_of_class hε hε' hε4 hr d.1.1).symm rfl rfl⟩
      flipped_N := by simpa using fN
      flipped_W := by simpa using fW
      height_W := fun v => ⟨hWmin (by decide) v, fun e => e ▸ hW0⟩
      flipped_even := by
        convert fe using 1
        ext x
        exact (F.even_sectorLabel_iff ε x.1).trans ⟨fun hx _ _ => iff_of_true hx hxe,
          fun hx => (hx rfl rfl).2 hxe⟩
      flipped_odd := by
        convert fo using 1
        ext x
        exact (F.even_sectorLabel_iff ε x.1).not.trans ⟨fun hx _ _ => iff_of_false hx hxo,
          fun hx hx' => hxo ((hx rfl rfl).1 hx')⟩
      line₁ := fun p m e he => by
        have := (h.levels₁ θη θ p).finite m
        obtain ⟨d, rfl⟩ := exists_of_coeff_labelledLevels_ne_zero he
        exact F.sum_triangleExponent_longitude hm hε hε' hε2 hr hnot d.1.1
          fun j r hj => (h.levels₁ θη θ p).nonneg j d r hj
      line₂ := fun p v m e he => by
        have := (h.levels₂ p θ' v).finite m
        obtain ⟨d, rfl⟩ := exists_of_coeff_labelledLevels_ne_zero he
        exact F.sum_triangleExponent_meridian hm hε hε' hε4 hr hnot d.1.1
          fun j r hj => (h.levels₂ p θ' v).nonneg j d r hj
      line₃ := fun q m e he => by
        have := (h.levels₃ θ θ' q).finite m
        obtain ⟨d, rfl⟩ := exists_of_coeff_labelledLevels_ne_zero he
        exact F.sum_triangleExponent_upper hm hε hε' hε2 hr hnot d.1.1
          fun j r hj => (h.levels₃ θ θ' q).nonneg j d r hj
      line₄ := fun q v m e he => by
        have := (h.levels₄ θη q v).finite m
        obtain ⟨d, rfl⟩ := exists_of_coeff_labelledLevels_ne_zero he
        exact F.sum_triangleExponent_middle hm hε hε' hε2 hr hnot d.1.1
          fun j r hj => (h.levels₄ θη q v).nonneg j d r hj
      sign_sq := hs
      product_base := fun q m => by convert product_base q m
      product_next := product_next
      map_base := map_base
      card_eq := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        exact F.natCard_gen_eq hε hε' hε20 hr }
  exact key.reflect k q (by omega)

end IsSignedQuadruple

end FloerTheory.SignedRectangles
