/-
Lemmas only: counts without the basepoint that decide whether the lenses of a band cancel.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.AuxOperators
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# When the lenses of a band cancel

Without the basepoint an arrow joins a tuple to a flip, so it raises the number of lower
crossings by one and is the sum of the two lenses of one band.  So the lenses to a flip cancel
when the arrow is zero.  Modulo two they always cancel, as each is a unit, and an integer vector
whose products with a matrix that is the identity modulo two vanish is zero.

## Main results

* `FloerTheory.SignedRectangles.lensSign_add_eq_zero`: the lenses cancel when the arrow is zero.
* `FloerTheory.SignedRectangles.loopLevels_zero_mod_two`: a loop modulo two.
* `FloerTheory.SignedRectangles.eq_zero_of_vecMul_of_mod_two`: the vector.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Isotopy
open FloerAnalysis.Degeneration (Disc)
open FloerAnalysis.Isotopy.LensTable (IsFlip IsLensPair lensValue lowerCount)
open FloerAnalysis.FlavourLevels (convolve)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.SignedRectangles

/-- In multiplicity zero a convolution is one sum. -/
theorem convolve_zero {R G G' G'' : Type*} [CommRing R] (c : G → G' → ℤ → R)
    (d : G' → G'' → ℤ → R) (x : G) (z : G'') :
    convolve c d x z 0 = ∑ᶠ y, c x y 0 * d y z 0 := by
  simp [convolve]

/-- **An integer vector whose products with a matrix that is the identity modulo two vanish is
zero.** -/
theorem eq_zero_of_vecMul_of_mod_two {I : Type*} [Fintype I] [DecidableEq I] (c : I → ℤ)
    (M : Matrix I I ℤ) (hM : M.map (Int.castRingHom (ZMod 2)) = 1)
    (h : Matrix.vecMul c M = 0) : c = 0 :=
  Matrix.eq_zero_of_vecMul_eq_zero (fun hdet => by
    have := RingHom.map_det (Int.castRingHom (ZMod 2)) M
    rw [hdet, map_zero, RingHom.mapMatrix_apply, hM, Matrix.det_one] at this
    exact zero_ne_one this) h

section Lens

variable {R : Type*} [CommRing R] {D : PointedDiagram} {W : Set D.Surface} {ι C : Type*}
  [Fintype ι] {l : ℕ} {J : ℝ → ∀ q : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}
  {T : RegionTable (range ∘ D.lower) (range ∘ D.upper) W (ι × Bool) C} {e : ι × Bool → C}
  {Λ : Type*} [CommRing Λ] {u : Fin l → Λ} {w : Fin l → D.Surface} {i₀ : Fin l}
  {sg : ∀ y x, Disc D.lower D.upper J y x → R}

open scoped Classical in
omit [Fintype ι] in
/-- Two tuples are a flip in at most one band. -/
theorem IsFlip.band_unique (hinj : Injective e) {y x : D.Generator} {i j : ι}
    (hi : IsFlip T e y.1 x.1 i) (hj : IsFlip T e y.1 x.1 j) : i = j := by
  by_contra hne
  have h1 := hi (e (i, false))
  have h2 := hj (e (i, false))
  simp only [hinj.eq_iff, Prod.mk.injEq, Bool.false_eq_true, and_false, if_false, and_true,
    if_true, hne] at h1 h2
  omega

omit [Fintype ι] in
/-- A lens to a flip has finitely many discs. -/
theorem finite_lens_discs (h : IsLensPair T e u w i₀ J) {y x : D.Generator} {i : ι} {s : Bool}
    (hflip : IsFlip T e y.1 x.1 i) :
    open Classical in Finite {t : Disc D.lower D.upper J y x //
      IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1 (T.spread (Pi.single (i, s) 1))} :=
  Nat.finite_of_card_ne_zero (h.odd y x i s hflip).pos.ne'

open scoped Classical in
omit [Fintype ι] in
/-- The signed count of a lens under a homomorphism of rings. -/
theorem map_lensSign (h : IsLensPair T e u w i₀ J) {R' : Type*} [CommRing R'] (φ : R →+* R')
    {y x : D.Generator} {i : ι} (s : Bool) (hflip : IsFlip T e y.1 x.1 i) :
    φ (lensSign T sg y x (i, s)) = lensSign T (fun a b t => φ (sg a b t)) y x (i, s) := by
  have := finite_lens_discs h (s := s) hflip
  exact φ.toAddMonoidHom.map_finsum (Set.toFinite _)

open scoped Classical in
/-- **The two lenses to a flip cancel** when the arrow without the basepoint is zero. -/
theorem lensSign_add_eq_zero (h : IsLensPair T e u w i₀ J) {y x : D.Generator} {i : ι}
    (hflip : IsFlip T e y.1 x.1 i)
    (hrow : levelCount (sg y x) (fun t m =>
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i₀) t.1.1 m) 0 = 0) :
    lensSign T sg y x (i, true) + lensSign T sg y x (i, false) = 0 := by
  have key := levelCount_zero_eq (sg := sg) h (fun _ => 1) y x
  simp only [one_mul] at key
  rw [hrow, Finset.sum_eq_single i
    (fun j _ hj => if_neg fun hf => hj (IsFlip.band_unique h.injective hf hflip))
    fun hne => absurd (Finset.mem_univ i) hne, if_pos hflip, Fintype.sum_bool] at key
  exact key.symm

open scoped Classical in
/-- Without the basepoint an arrow goes to a flip. -/
theorem exists_flip_of_levelCount_ne_zero (h : IsLensPair T e u w i₀ J) {y x : D.Generator}
    (hne : levelCount (sg y x) (fun t m =>
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i₀) t.1.1 m) 0 ≠ 0) :
    ∃ i, IsFlip T e y.1 x.1 i := by
  by_contra! hno
  refine hne ?_
  have key := levelCount_zero_eq (sg := sg) h (fun _ => 1) y x
  simp only [one_mul] at key
  exact key.trans (Finset.sum_eq_zero fun i _ => if_neg (hno i))

variable {sg₂ : ∀ y x, Disc D.lower D.upper J y x → ZMod 2}

open scoped Classical in
/-- Modulo two a loop that sees one lens flips that band. -/
theorem loopLevels_zero_mod_two (h : IsLensPair T e u w i₀ J) {a : ι → Fin l → ZMod 2}
    {c : ι → (ZMod 2)ˣ} {side : ι → Bool}
    (hunit : ∀ (y x : D.Generator) i s, IsFlip T e y.1 x.1 i →
      IsUnit (lensSign T sg₂ y x (i, s)))
    (ha : ∀ i j s, lensValue T w (a i) (j, s) =
      if (j, s) = (i, side i) then (c i : ZMod 2) else 0) (i : ι) (y x : D.Generator) :
    loopLevels D.lower D.upper w i₀ sg₂ (a i) y x 0 = if IsFlip T e y.1 x.1 i then 1 else 0 := by
  rw [loopLevels_zero h ha]
  refine ite_congr rfl (fun hf => ?_) fun _ => rfl
  have hone : ∀ z : ZMod 2, IsUnit z → z = 1 := fun z hz => by
    have := hz.ne_zero
    revert z
    decide
  exact hone _ ((c i).isUnit.mul (hunit y x i (side i) hf))

end Lens

end FloerTheory.SignedRectangles

end
