/-
Lemmas only: the lenses of all six pairs cancel when those of three pairs do.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.AuxModTwo
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.UnitLensPaths

/-!
# The six pairs from three

Let the lenses of the six pairs of the auxiliary quadruple count units and those at the tops of
the three pairs of consecutive families cancel.  The tops of `(1, 3)` and `(0, 3)` are products of
cycles with a unit, so cycles.  Modulo two all lenses cancel, so the identity of the two cuts at
the labels next to the base shows that the map to `(0, 3)` is odd at each of the two tops of
`(0, 2)`, and the loops show that it is the identity modulo two from their flips to those of the
top of `(0, 3)`.  As the discs pass through it, those tops are cycles too, and the quadruple is
signed (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Section 9.1, with signs).

## Main definitions

* `FloerTheory.SignedRectangles.IsUnitQuadruple`: what is used.

## Main results

* `FloerTheory.SignedRectangles.IsUnitQuadruple.isSignedQuadruple`: the quadruple is signed.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Isotopy FloerAnalysis.Isotopy.LensTable
open FloerAnalysis.FlavourLevels (convolve)
open FloerAnalysis.Degeneration (Gen Disc Composable exponent)
open FloerAnalysis.Weighted (Triangle Rectangle triangleExponent rectangleGlue)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.SignedRectangles

/-- A count under a homomorphism of rings. -/
theorem map_levelCount {R R' T : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (w : T → R)
    (P : T → ℤ → Prop) (n : ℤ) [Finite {t // P t n}] :
    φ (levelCount w P n) = levelCount (fun t => φ (w t)) P n :=
  φ.toAddMonoidHom.map_finsum (Set.toFinite _)

/-- A sum over a class that is zero stays zero under a homomorphism of rings. -/
theorem map_fibre_eq_zero {R R' T : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') [Finite T]
    {w : T → R} {w' : T → R'} (hw : ∀ t, φ (w t) = w' t) (h : ∑ᶠ t, w t = 0) :
    ∑ᶠ t, w' t = 0 := by
  rw [← finsum_congr hw]
  exact (φ.toAddMonoidHom.map_finsum (Set.toFinite _)).symm.trans
    ((congrArg φ h).trans φ.map_zero)

/-- A coefficient of the labelled counts under a homomorphism of rings. -/
theorem coeff_labelledLevels_map {R R' M : Type*} [CommRing R] [CommRing R'] [AddCommMonoid M]
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d l : ℕ}
    {α β γ : Fin d → Circle → S} {w : Fin l → S} {i₀ : Fin l}
    {K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (φ : R →+* R') (hK : TriangleLevelled α β γ w i₀ K)
    (s : ∀ x y v, Triangle α β γ K x y v → R) (m : Fin l → M) (x : Gen α β) (y : Gen β γ)
    (v : Gen α γ) (n : ℤ) (e : M) :
    (labelledLevels α β γ w i₀ (fun x y v t => φ (s x y v t)) m x y v n).coeff e =
      φ ((labelledLevels α β γ w i₀ s m x y v n).coeff e) := by
  have := (hK x y v).finite n
  rw [labelledLevels, labelledLevels, coeff_levelCount_single, coeff_levelCount_single]
  have : Finite {t : Triangle α β γ K x y v // IsTriangleMultiplicity (w i₀) t.1.1 n ∧
      ∑ k, triangleExponent α β γ w t.1.1 k • m k = e} :=
    Finite.of_injective (fun t => (⟨t.1, t.2.1⟩ : {t : Triangle α β γ K x y v //
      IsTriangleMultiplicity (w i₀) t.1.1 n})) fun t t' h => Subtype.ext (congrArg Subtype.val h :)
  exact (map_levelCount φ _ _ _).symm

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} (F : TriangleFrame S t) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hε8 : ε < 1 / 8)
  (hr : ε ≤ F.radius) (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hconn : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
  {Λ : Type*} [CommRing Λ] (U : Λ)
  {J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}

variable (sg : ∀ (a b : Fin 4) (x y : Gen ((TriangleFrame.auxFamilies F hε hε') a)
    ((TriangleFrame.auxFamilies F hε hε') b)), Disc ((TriangleFrame.auxFamilies F hε hε') a)
    ((TriangleFrame.auxFamilies F hε hε') b) (J a b) x y → ℤ)
  (s₁ : ∀ (x : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
      1)) (y : Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε')
      2)) (v : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
      2)),
    Triangle ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1)
        ((TriangleFrame.auxFamilies F hε hε') 2) K₁ x y v → ℤ)
  (s₂ : ∀ (x : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
      2)) (y : Gen ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε')
      3)) (v : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
      3)),
    Triangle ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 2)
        ((TriangleFrame.auxFamilies F hε hε') 3) K₂ x y v → ℤ)
  (s₃ : ∀ (x : Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε')
      2)) (y : Gen ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε')
      3)) (v : Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε')
      3)),
    Triangle ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 2)
        ((TriangleFrame.auxFamilies F hε hε') 3) K₃ x y v → ℤ)
  (s₄ : ∀ (x : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
      1)) (y : Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε')
      3)) (v : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
      3)),
    Triangle ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1)
        ((TriangleFrame.auxFamilies F hε hε') 3) K₄ x y v → ℤ)
  (r : ∀ (x : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1))
      (y : Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 2))
      (z : Gen ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3))
      (v : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 3)),
    Rectangle ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1)
        ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3) Jr x y z v
        → ℤ)
  (κ : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1) → ℤ)
      (κ' : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1) →
      Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 2) → ℤ)
  (μ : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1) → ℤ)
      (κ₂ : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 2) →
      ℤ) (κ₃ : Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 2)
      → ℤ)
  (κ₄ : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1) → ℤ)
  (θη : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 1))
      (θ : Gen ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 2))
      (θ' : Gen ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε')
        3)) (N : ℕ)

/-- Integral signs of the auxiliary quadruple that add up to zero over the classes of the ends,
those of rectangles that wind at most `N` times about the basepoint, with units at all lenses and
cancelling tops on the three pairs of consecutive families. -/
structure IsUnitQuadruple : Prop where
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
  /-- Units at the lenses. -/
  lens : ∀ a b (h : a < b), IsUnitLensPath F hε hε' hε8 hr hS hconn U a b h.ne (sg a b)
  /-- Tops that cancel on the pairs of consecutive families. -/
  tree : ∀ a b (h : a < b), a.1 + 1 = b.1 →
    IsSignedLensPath F hε hε' hε8 hr hS hconn U a b h.ne (sg a b)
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
  /-- The Leibniz rule of the triangles of the third kind at the two tops. -/
  leibniz₃ : ∀ v ψ, Finite {d // MinusTriangle.glue (range ∘ (TriangleFrame.auxFamilies F hε hε') 1)
      (range ∘ (TriangleFrame.auxFamilies F hε hε') 2) (range ∘ (TriangleFrame.auxFamilies F hε hε')
      3)
      (J 1 2) (J 2 3) (J 1 3) K₃ θ θ' v d = ψ} →
    ∑ᶠ d : {d // MinusTriangle.glue (range ∘ (TriangleFrame.auxFamilies F hε hε') 1)
        (range ∘ (TriangleFrame.auxFamilies F hε hε') 2)
        (range ∘ (TriangleFrame.auxFamilies F hε hε') 3)
      (J 1 2) (J 2 3) (J 1 3) K₃ θ θ' v d = ψ},
        FarFloer.Signs.configurationSign (sg 1 2) (sg 2 3) (sg 1 3) s₃ κ₃ θ θ' v d.1 = 0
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

variable {F hε hε' hε8 hr hS hconn U sg s₁ s₂ s₃ s₄ r κ κ' μ κ₂ κ₃ κ₄ θη θ θ' N}

namespace IsUnitQuadruple

variable
  (h : IsUnitQuadruple F hε hε' hε8 hr hS hconn U sg s₁ s₂ s₃ s₄ r κ κ' μ κ₂ κ₃ κ₄ θη θ θ' N)
include h

/-- In another ring the signs make a signed quadruple when all lenses cancel there. -/
theorem map {R : Type*} [CommRing R] (φ : ℤ →+* R)
    (hlens : ∀ a b (h : a < b),
      IsSignedLensPath F hε hε' hε8 hr hS hconn U a b h.ne fun y x d => φ (sg a b y x d)) :
    IsSignedQuadruple F hε hε' hε8 hr hS hconn U (fun a b x y d => φ (sg a b x y d))
      (fun x y v d => φ (s₁ x y v d)) (fun x y v d => φ (s₂ x y v d))
      (fun x y v d => φ (s₃ x y v d)) (fun x y v d => φ (s₄ x y v d))
      (fun x y z v d => φ (r x y z v d)) (fun x => φ (κ x)) (fun x y => φ (κ' x y))
      (fun x => φ (μ x)) (fun x => φ (κ₂ x)) (fun x => φ (κ₄ x)) θη θ θ' N where
  levels := h.levels
  levels₁ := h.levels₁
  levels₂ := h.levels₂
  levels₃ := h.levels₃
  levels₄ := h.levels₄
  levels_rect := h.levels_rect
  lens := hlens
  square a b hab x z e hfin :=
    map_fibre_eq_zero φ (fun _ => map_mul φ _ _) (h.square a b hab x z e hfin)
  leibniz₂ p v ψ hfin := map_fibre_eq_zero φ (fun d => by
    rcases d with ⟨(t | t) | t, -⟩ <;> simp [FarFloer.Signs.configurationSign])
    (h.leibniz₂ p v ψ hfin)
  leibniz₄ q v ψ hfin := map_fibre_eq_zero φ (fun d => by
    rcases d with ⟨(t | t) | t, -⟩ <;> simp [FarFloer.Signs.configurationSign])
    (h.leibniz₄ q v ψ hfin)
  assoc v k hk hfin := map_fibre_eq_zero φ (fun d => by
    rcases d with ⟨((((t | t) | t) | t) | t) | t, -⟩ <;> simp [configurationSign])
    (h.assoc v k hk hfin)
  isUnit_μ := h.isUnit_μ.map φ
  sq_κ₄ := by rw [← map_mul, h.sq_κ₄, map_one]

/-- Modulo two the quadruple is signed. -/
theorem mod_two :
    IsSignedQuadruple F hε hε' hε8 hr hS hconn U
      (fun a b x y d => Int.castRingHom (ZMod 2) (sg a b x y d))
      (fun x y v d => Int.castRingHom (ZMod 2) (s₁ x y v d))
      (fun x y v d => Int.castRingHom (ZMod 2) (s₂ x y v d))
      (fun x y v d => Int.castRingHom (ZMod 2) (s₃ x y v d))
      (fun x y v d => Int.castRingHom (ZMod 2) (s₄ x y v d))
      (fun x y z v d => Int.castRingHom (ZMod 2) (r x y z v d))
      (fun x => Int.castRingHom (ZMod 2) (κ x)) (fun x y => Int.castRingHom (ZMod 2) (κ' x y))
      (fun x => Int.castRingHom (ZMod 2) (μ x)) (fun x => Int.castRingHom (ZMod 2) (κ₂ x))
      (fun x => Int.castRingHom (ZMod 2) (κ₄ x)) θη θ θ' N :=
  h.map _ fun a b hab => (h.lens a b hab).isSignedLensPath_mod_two _

variable (hε20 : ε < 1 / 20) (hθη : θη.1 = F.auxTopFirst ε) (hθ : θ.1 = F.topFirst ε)
  (hθ' : θ'.1 = F.topSecond ε) {θN : Gen ((TriangleFrame.auxFamilies F hε hε') 1)
      ((TriangleFrame.auxFamilies F hε hε') 3)} (hθN : θN.1 = F.topThird)
  {θW : Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε') 3)}
      (hθW : θW.1 = F.auxTopThird ε) {k₀ l₀ : ℤ} {σ₀ : ℤˣ}
  (product_base : ∀ q, (labelledLevels ((TriangleFrame.auxFamilies F hε hε') 1)
      ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3)
      (TriangleFrame.auxPoints F ε) (auxBaseIndex t) s₃ (auxSteps t) θ θ'
    q 0).coeff (k₀, 0) = open Classical in if q = θN then (σ₀ : ℤ) else 0)
  (map_base : ∀ j, j = l₀ ∨ j = l₀ + 1 → IsUnit
      ((labelledLevels ((TriangleFrame.auxFamilies F hε hε') 0)
      ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 3)
      (TriangleFrame.auxPoints F ε)
    (auxBaseIndex t) s₄ (auxSteps t) θη θN θW 0).coeff (0, j)))
include hε20 hθη hθ hθ' hθN hθW product_base map_base

omit hθN in
/-- **The two tops of `(0, 2)` are cycles** without the basepoint where that of `(0, 3)` is. -/
private theorem row_eq_zero_low_high
    (h03 : ∀ v, levelCount (sg 0 3 θW v) (fun d m => IsClassMultiplicity
        (range ∘ (TriangleFrame.auxFamilies F hε hε') 0)
      (range ∘ (TriangleFrame.auxFamilies F hε hε') 3) ((TriangleFrame.auxPoints F ε)
          (auxBaseIndex t)) d.1.1 m) 0 = 0)
    {p : S} (hp : p ∈ F.auxMeets hε hε' 0 2) {X : Gen ((TriangleFrame.auxFamilies F hε hε') 0)
        ((TriangleFrame.auxFamilies F hε hε') 2)}
    (hX : X.1 = F.auxTuple ε 0 2 (fun _ => true) p) (y : Gen ((TriangleFrame.auxFamilies F hε hε')
        0) ((TriangleFrame.auxFamilies F hε hε') 2)) :
    levelCount (sg 0 2 X y) (fun d m => IsClassMultiplicity
        (range ∘ (TriangleFrame.auxFamilies F hε hε') 0)
        (range ∘ (TriangleFrame.auxFamilies F hε hε') 2)
      ((TriangleFrame.auxPoints F ε) (auxBaseIndex t)) d.1.1 m) 0 = 0 := by
  classical
  let φ := Int.castRingHom (ZMod 2)
  have h2 := h.mod_two
  have hε4 : ε < 1 / 4 := by linarith
  have hoff : ∀ j c i, (TriangleFrame.auxPoints F ε) j ∉ range ((TriangleFrame.auxFamilies F hε hε')
      c i) := fun j c => auxPoints_notMem_range hε8 hr j c
  have hd := F.isCurveFamily_auxFamilies hε hε' (by linarith) hr 0
  have : Finite (Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
      2)) :=
    ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair 0 2 (by decide)).finite_generator
  have : Finite (Gen ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε')
      3)) :=
    ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair 2 3 (by decide)).finite_generator
  have : Finite (Gen ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
      3)) :=
    ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair 0 3 (by decide)).finite_generator
  have hmeet : ∀ {a b : Fin 4}, a < b →
      F.squeezedTorus ε (auxMeetCoord a b) ∈ F.auxMeets hε hε' a b := fun hab =>
    (F.mem_auxMeets_iff hε hε' hε4 hr hab).2 (Or.inl rfl)
  have z23 := (h.tree 2 3 (by decide) rfl).levelCount_eq_zero (hmeet (by decide)) (top := θ')
    (hθ'.trans (F.topSecond_eq_auxTuple ε))
  obtain ⟨T, hT, hl, -⟩ := h.lens 0 2 (by decide)
  obtain ⟨T', hT', hl', -⟩ := h.lens 0 3 (by decide)
  have hX0 : lowerCount T Sum.inl X.1 = 0 := hX ▸ lowerCount_auxTuple_upper hT ⟨p, hp⟩
  have hθW0 : lowerCount T' Sum.inl θW.1 = 0 :=
    hθW ▸ lowerCount_auxTuple_upper hT' ⟨_, hmeet (by decide)⟩
  have hbase : ∀ q, (labelledLevels ((TriangleFrame.auxFamilies F hε hε') 1)
      ((TriangleFrame.auxFamilies F hε hε') 2) ((TriangleFrame.auxFamilies F hε hε') 3)
      (TriangleFrame.auxPoints F ε) (auxBaseIndex t)
      (fun x y v d => φ (s₃ x y v d)) (auxSteps t) θ θ' q 0).coeff (k₀, 0) =
        if q = θN then 1 else 0 := fun q => by
    rw [coeff_labelledLevels_map φ h.levels₃, product_base]
    split_ifs
    · rcases Int.units_eq_one_or σ₀ with rfl | rfl <;> decide
    · rfl
  have hmap : ∀ j, j = l₀ ∨ j = l₀ + 1 → (labelledLevels ((TriangleFrame.auxFamilies F hε hε') 0)
      ((TriangleFrame.auxFamilies F hε hε') 1) ((TriangleFrame.auxFamilies F hε hε') 3)
      (TriangleFrame.auxPoints F ε) (auxBaseIndex t)
      (fun x y v d => φ (s₄ x y v d)) (auxSteps t) θη θN θW 0).coeff (0, j) = 1 := fun j hj => by
    rw [coeff_labelledLevels_map φ h.levels₄]
    rcases Int.isUnit_iff.1 (map_base j hj) with e | e <;> rw [e] <;> decide
  obtain ⟨e, he⟩ := h2.exists_coeff_top_eq_one hε20 hT hT' hθ' hθW hθη hθ hbase hmap hX0
  -- the flips of the top and of that of `(0, 3)`
  choose yX hyX using exists_flip_of_upper hT hd hX0
  choose yW hyW using exists_flip_of_upper hT' hd hθW0
  let M : Matrix (Fin t) (Fin t) ℤ := Matrix.of fun i j =>
    (labelledLevels ((TriangleFrame.auxFamilies F hε hε') 0) ((TriangleFrame.auxFamilies F hε hε')
        2) ((TriangleFrame.auxFamilies F hε hε') 3) (TriangleFrame.auxPoints F ε) (auxBaseIndex t)
        s₂ (auxSteps t) (yX i) θ' (yW j)
      0).coeff e
  have hM : M.map φ = 1 := by
    ext i j
    rw [Matrix.map_apply, Matrix.one_apply]
    simp only [M, Matrix.of_apply]
    rw [← coeff_labelledLevels_map φ h.levels₂,
      h2.coeff_flips_eq hε20 hT hT' hθ' hθW (hyX i) (hyW j), he]
  let c : Fin t → ℤ := fun i => levelCount (sg 0 2 X (yX i)) (fun d m => IsClassMultiplicity
    (range ∘ (TriangleFrame.auxFamilies F hε hε') 0) (range ∘ (TriangleFrame.auxFamilies F hε hε')
        2) ((TriangleFrame.auxPoints F ε) (auxBaseIndex t)) d.1.1 m) 0
  have hflipX : ∀ q, levelCount (sg 0 2 X q) (fun d m => IsClassMultiplicity
      (range ∘ (TriangleFrame.auxFamilies F hε hε') 0) (range ∘ (TriangleFrame.auxFamilies F hε hε')
          2) ((TriangleFrame.auxPoints F ε) (auxBaseIndex t)) d.1.1 m) 0 ≠ 0 → ∃ i, yX i = q :=
    fun q hne => by
      obtain ⟨i, hi⟩ := exists_flip_of_levelCount_ne_zero hl hne
      exact ⟨i, Subtype.ext (eq_of_points_eq ((hyX i).points_eq hi (hT.choice hd (yX i).2).1
        (hT.choice hd q.2).1))⟩
  have hinj : Injective yX := fun i j hij => IsFlip.band_unique
    (D := (F.auxQuadruple hε hε' hε8 hr hS hconn).pair 0 2 (by decide)) Sum.inl_injective
      (hyX i) (by rw [hij]; exact hyX j)
  have hc : Matrix.vecMul c M = 0 := by
    ext j
    have key := convolve_discs_labelledLevels (α := (TriangleFrame.auxFamilies F hε hε') 0)
        (β := (TriangleFrame.auxFamilies F hε hε') 2) (γ := (TriangleFrame.auxFamilies F hε hε') 3)
      (fun i k => ⟨hoff i 0 k, hoff i 2 k, hoff i 3 k⟩) (h.levels 0 2 (by decide))
      (h.levels 2 3 (by decide)) (h.levels 0 3 (by decide)) h.levels₂ 0 (h.leibniz₂ X (yW j))
      (auxSteps t) (fun x => h2.label_eq_zero (by decide) X x)
      (fun y => h2.label_eq_zero (by decide) θ' y)
      (fun x => h2.label_eq_zero (by decide) x (yW j)) e
    simp only [convolve_zero, z23, zero_mul, finsum_zero, mul_zero, add_zero] at key
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image yX) fun q hq => ?_,
      Finset.sum_image fun i _ k _ hik => hinj hik,
      finsum_eq_zero_of_forall_eq_zero fun v' => ?_] at key
    · exact key
    · by_contra hne
      obtain ⟨i, hi⟩ := exists_flip_of_levelCount_ne_zero hl' (right_ne_zero_of_mul hne)
      obtain rfl := eq_auxTop_of_flip hr hε20 hT' hθW hi (hyW j)
      exact right_ne_zero_of_mul hne (h03 (yW j))
    · obtain ⟨i, rfl⟩ := hflipX q (left_ne_zero_of_mul hq)
      simp
  by_contra hne
  obtain ⟨i, rfl⟩ := hflipX y hne
  exact hne (congrFun (eq_zero_of_vecMul_of_mod_two c M hM hc) i)

/-- **All six pairs cancel**, so in every ring the quadruple is signed. -/
theorem isSignedQuadruple {R : Type*} [CommRing R] (φ : ℤ →+* R) :
    IsSignedQuadruple F hε hε' hε8 hr hS hconn U (fun a b x y d => φ (sg a b x y d))
      (fun x y v d => φ (s₁ x y v d)) (fun x y v d => φ (s₂ x y v d))
      (fun x y v d => φ (s₃ x y v d)) (fun x y v d => φ (s₄ x y v d))
      (fun x y z v d => φ (r x y z v d)) (fun x => φ (κ x)) (fun x y => φ (κ' x y))
      (fun x => φ (μ x)) (fun x => φ (κ₂ x)) (fun x => φ (κ₄ x)) θη θ θ' N := by
  classical
  have hε4 : ε < 1 / 4 := by linarith
  have hmeet : ∀ {a b : Fin 4}, a < b →
      F.squeezedTorus ε (auxMeetCoord a b) ∈ F.auxMeets hε hε' a b := fun hab =>
    (F.mem_auxMeets_iff hε hε' hε4 hr hab).2 (Or.inl rfl)
  have z01 := (h.tree 0 1 (by decide) rfl).levelCount_eq_zero (hmeet (by decide)) (top := θη) hθη
  have z12 := (h.tree 1 2 (by decide) rfl).levelCount_eq_zero (hmeet (by decide)) (top := θ)
    (hθ.trans (F.topFirst_eq_auxTuple ε))
  have z23 := (h.tree 2 3 (by decide) rfl).levelCount_eq_zero (hmeet (by decide)) (top := θ')
    (hθ'.trans (F.topSecond_eq_auxTuple ε))
  have z13 := (h.lens 1 2 (by decide)).row_eq_zero_of_triangle (h.lens 2 3 (by decide))
    (h.lens 1 3 (by decide)) (by decide) (by decide) (by decide) (h.levels 1 2 (by decide))
    (h.levels 2 3 (by decide)) (h.levels 1 3 (by decide)) h.levels₃ (fun x => z12 x 0)
    (fun y => z23 y 0) h.leibniz₃ (hmeet (by decide)) (top := θN)
    (hθN.trans (F.topThird_eq_auxTuple ε)) (e := (k₀, 0))
    (by rw [product_base, if_pos rfl]; exact σ₀.isUnit)
  have h13 : IsSignedLensPath F hε hε' hε8 hr hS hconn U 1 3 (by decide) (sg 1 3) := by
    refine (h.lens 1 3 (by decide)).isSignedLensPath_of_rows fun q hq top htop y => ?_
    obtain rfl : top = θN := Subtype.ext (htop.trans (by
      rw [((F.mem_auxMeets_iff hε hε' hε4 hr (by decide)).1 hq).resolve_right fun e =>
        absurd e.1.1 (by decide)]
      exact (hθN.trans (F.topThird_eq_auxTuple ε)).symm))
    exact z13 y
  have z03 := (h.lens 0 1 (by decide)).row_eq_zero_of_triangle (h.lens 1 3 (by decide))
    (h.lens 0 3 (by decide)) (by decide) (by decide) (by decide) (h.levels 0 1 (by decide))
    (h.levels 1 3 (by decide)) (h.levels 0 3 (by decide)) h.levels₄ (fun x => z01 x 0)
    z13 (h.leibniz₄ θN) (hmeet (by decide)) (top := θW) hθW (e := (0, l₀))
    (map_base l₀ (Or.inl rfl))
  have h03 : IsSignedLensPath F hε hε' hε8 hr hS hconn U 0 3 (by decide) (sg 0 3) := by
    refine (h.lens 0 3 (by decide)).isSignedLensPath_of_rows fun q hq top htop y => ?_
    obtain rfl : top = θW := Subtype.ext (htop.trans (by
      rw [((F.mem_auxMeets_iff hε hε' hε4 hr (by decide)).1 hq).resolve_right fun e =>
        absurd e.1.2 (by decide)]
      exact hθW.symm))
    exact z03 y
  have h02 : IsSignedLensPath F hε hε' hε8 hr hS hconn U 0 2 (by decide) (sg 0 2) :=
    (h.lens 0 2 (by decide)).isSignedLensPath_of_rows fun q hq top htop y =>
      h.row_eq_zero_low_high hε20 hθη hθ hθ' hθW product_base map_base z03 hq htop y
  refine h.map φ fun a b hab => ?_
  by_cases hnext : a.1 + 1 = b.1
  · exact (h.tree a b hab hnext).map φ
  · have : (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3) := by
      revert a b
      decide
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h02.map φ, h03.map φ, h13.map φ]

end IsUnitQuadruple

end FloerTheory.SignedRectangles

end
