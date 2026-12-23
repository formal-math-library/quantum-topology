import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.SystemMap
import Mathlib.Algebra.Ring.Int.Parity

/-!
# Systems with anticommuting monodromies, on a double cover

Let `ξ` and `η` be integral cocycles of degree one and `c` a cochain modulo two whose coboundary is
their cup product. Then `(-1) ^ c * y ^ η * x ^ ξ` is a local system in which `x` and `y`
anticommute. On a double cover on which `η` is even, this gives a system of rank one over any
commutative ring with two units `t` and `u`, in which `x` acts by `t` or `-t`, according to the
sheet, and the square of `y` by `u`.

## Main definitions

* `HandleCalculus.Gompf.IsAnticommuting`: the cocycles and the cochain.
* `HandleCalculus.Gompf.IsSheetLabel`: a label of the sheets.
* `HandleCalculus.Gompf.coverTwist`: the system on the double cover.
* `HandleCalculus.Gompf.coverDeckMap`: its deck transformation, over a homomorphism with `t ↦ -t`.
* `HandleCalculus.Gompf.unsignedTwist`: the same without signs.

## Main results

* `HandleCalculus.Gompf.coverTwist_eq_unsignedTwist`: in characteristic two there are no signs.
-/

open Canon Canon.EdgeTwist Published2.Links.LocalCoefficients

noncomputable section

namespace HandleCalculus.Gompf

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

/-! ### Signs -/

/-- The sign with an exponent modulo two. -/
def signUnit (R : Type) [CommRing R] (a : ZMod 2) : Rˣ := (-1) ^ a.val

@[simp]
theorem signUnit_one : signUnit R 1 = -1 := pow_one _

@[simp]
theorem signUnit_zero : signUnit R 0 = 1 := pow_zero _

/-- A sum of exponents gives the product of the signs. -/
theorem signUnit_add (a b : ZMod 2) : signUnit R (a + b) = signUnit R a * signUnit R b := by
  rw [signUnit, signUnit, signUnit, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ (neg_one_sq (R := Rˣ))).symm

/-- The sign of an integer. -/
theorem signUnit_intCast (m : ℤ) : signUnit R m = (-1) ^ m := by
  obtain ⟨k, rfl | rfl⟩ := m.even_or_odd'
  · rw [zpow_mul, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul, signUnit_zero]
    simp
  · rw [zpow_add, zpow_mul, Int.cast_add, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 from rfl,
      zero_mul, zero_add, Int.cast_one, signUnit_one]
    simp

/-! ### The system on the cover -/

/-- The cochains of a local system `(-1) ^ c * y ^ η * x ^ ξ` with `x * y = -(y * x)`. -/
structure IsAnticommuting (ξ η : SingularSimplex X 1 → ℤ) (c : SingularSimplex X 1 → ZMod 2) :
    Prop where
  left_face : ∀ σ : SingularSimplex X 2, ξ (σ.face 1) = ξ (σ.face 2) + ξ (σ.face 0)
  right_face : ∀ σ : SingularSimplex X 2, η (σ.face 1) = η (σ.face 2) + η (σ.face 0)
  sign_face : ∀ σ : SingularSimplex X 2,
    c (σ.face 1) = c (σ.face 2) + c (σ.face 0) + ξ (σ.face 2) * η (σ.face 0)

/-- The difference of a label of the points along an edge. -/
def labelStep (κ : X → ℤ) (e : SingularSimplex X 1) : ℤ :=
  κ (e (simplexVertex 1)) - κ (e (simplexVertex 0))

/-- The vertices of a face. -/
theorem face_simplexVertex {n : ℕ} (σ : SingularSimplex X (n + 1)) (i : Fin (n + 2))
    (j : Fin (n + 1)) : σ.face i (simplexVertex j) = σ (simplexVertex (i.succAbove j)) :=
  congrArg σ (stdSimplex.map_vertex _ _)

/-- A label of the points whose coboundary is the cocycle `η` modulo two. -/
def IsSheetLabel (η : SingularSimplex X 1 → ℤ) (κ : X → ℤ) : Prop :=
  ∀ e : SingularSimplex X 1, Even (η e - labelStep κ e)

variable {ξ η : SingularSimplex X 1 → ℤ} {c : SingularSimplex X 1 → ZMod 2} {κ : X → ℤ}

/-- Half of the part of `η` that is even on the double cover. -/
def halfCocycle (η : SingularSimplex X 1 → ℤ) (κ : X → ℤ) (e : SingularSimplex X 1) : ℤ :=
  (η e - labelStep κ e) / 2

/-- The even part of `η`. -/
theorem IsSheetLabel.two_mul_halfCocycle (hκ : IsSheetLabel η κ) (e : SingularSimplex X 1) :
    2 * halfCocycle η κ e = η e - labelStep κ e :=
  Int.two_mul_ediv_two_of_even (hκ e)

/-- The label of the end of an edge, modulo two. -/
theorem IsSheetLabel.intCast_eq (hκ : IsSheetLabel η κ) (e : SingularSimplex X 1) :
    (η e : ZMod 2) = κ (e (simplexVertex 1)) + κ (e (simplexVertex 0)) := by
  have h := congrArg (Int.cast : ℤ → ZMod 2) (hκ.two_mul_halfCocycle e)
  rw [labelStep, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul, Int.cast_sub,
    Int.cast_sub, eq_comm, sub_eq_zero] at h
  rw [h, CharTwo.sub_eq_add]

/-- The half of `η` is a cocycle. -/
theorem halfCocycle_face
    (hη : ∀ σ : SingularSimplex X 2, η (σ.face 1) = η (σ.face 2) + η (σ.face 0))
    (hκ : IsSheetLabel η κ) (σ : SingularSimplex X 2) :
    halfCocycle η κ (σ.face 1) = halfCocycle η κ (σ.face 2) + halfCocycle η κ (σ.face 0) := by
  have e1 := hκ.two_mul_halfCocycle (σ.face 1)
  have e2 := hκ.two_mul_halfCocycle (σ.face 2)
  have e0 := hκ.two_mul_halfCocycle (σ.face 0)
  have h0 : σ.face 1 (simplexVertex 0) = σ.face 2 (simplexVertex 0) := by
    rw [face_simplexVertex, face_simplexVertex]; rfl
  have h1 : σ.face 1 (simplexVertex 1) = σ.face 0 (simplexVertex 1) := by
    rw [face_simplexVertex, face_simplexVertex]; rfl
  have h2 : σ.face 2 (simplexVertex 1) = σ.face 0 (simplexVertex 0) := by
    rw [face_simplexVertex, face_simplexVertex]; rfl
  rw [hη] at e1
  simp only [labelStep, h0, h1, h2] at e0 e1 e2
  linarith

/-- The system of rank one on the double cover. -/
def coverTwist (h : IsAnticommuting ξ η c) (hκ : IsSheetLabel η κ) (t u : Rˣ) : EdgeTwist X R where
  val e := signUnit R (c e + ξ e * κ (e (simplexVertex 1))) * t ^ ξ e * u ^ halfCocycle η κ e
  val_face_one σ := by
    have h1 : σ.face 1 (simplexVertex 1) = σ.face 0 (simplexVertex 1) := by
      rw [face_simplexVertex, face_simplexVertex]; rfl
    have h2 : σ.face 2 (simplexVertex 1) = σ.face 0 (simplexVertex 0) := by
      rw [face_simplexVertex, face_simplexVertex]; rfl
    have hc : c (σ.face 1) + ξ (σ.face 1) * κ (σ.face 1 (simplexVertex 1)) =
        (c (σ.face 2) + ξ (σ.face 2) * κ (σ.face 2 (simplexVertex 1))) +
          (c (σ.face 0) + ξ (σ.face 0) * κ (σ.face 0 (simplexVertex 1))) := by
      rw [h.sign_face, hκ.intCast_eq, h.left_face, h1, h2, Int.cast_add]
      linear_combination (ξ (σ.face 2) : ZMod 2) * κ (σ.face 0 (simplexVertex 1)) *
        CharTwo.two_eq_zero (R := ZMod 2)
    rw [hc, halfCocycle_face h.right_face hκ, h.left_face, signUnit_add, zpow_add, zpow_add,
      mul_mul_mul_comm (signUnit R _), mul_mul_mul_comm]

/-- The system on a closed curve on which both cocycles vanish. -/
theorem coverTwist_val_of_eq_zero (h : IsAnticommuting ξ η c) (hκ : IsSheetLabel η κ) (t u : Rˣ)
    {e : SingularSimplex X 1} (he : e (simplexVertex 1) = e (simplexVertex 0)) (hξ : ξ e = 0)
    (hη : η e = 0) : (coverTwist h hκ t u).val e = signUnit R (c e) := by
  have h2 : halfCocycle η κ e = 0 := by
    have h3 := hκ.two_mul_halfCocycle e
    rw [labelStep, he, hη, sub_self, sub_zero] at h3
    linarith
  simp [coverTwist, hξ, h2]

/-- Signs under a ring homomorphism. -/
theorem map_signUnit {R' : Type} [CommRing R'] (ψ : R →+* R') (a : ZMod 2) :
    Units.map (ψ : R →* R') (signUnit R a) = signUnit R' a := by
  rw [signUnit, signUnit, map_pow]
  exact congrArg (· ^ a.val) (Units.ext (by simp))

/-- The inverse of a sign. -/
theorem signUnit_inv (a : ZMod 2) : (signUnit R a)⁻¹ = signUnit R a := by
  rw [inv_eq_iff_mul_eq_one, ← signUnit_add, CharTwo.add_self_eq_zero, signUnit_zero]

/-- A ring homomorphism changes the units of the system. -/
theorem coverTwist_mapRing {R' : Type} [CommRing R'] (h : IsAnticommuting ξ η c)
    (hκ : IsSheetLabel η κ) (t u : Rˣ) (ψ : R →+* R') : (coverTwist h hκ t u).mapRing ψ =
      coverTwist h hκ (Units.map (ψ : R →* R') t) (Units.map (ψ : R →* R') u) :=
  edgeTwist_ext fun e => by
    change Units.map (ψ : R →* R') (_ * _ * _) = signUnit R' _ * _ ^ _ * _ ^ _
    rw [map_mul, map_mul, map_zpow, map_zpow, map_signUnit]

/-- The inverse system has the inverse units. -/
theorem coverTwist_inv (h : IsAnticommuting ξ η c) (hκ : IsSheetLabel η κ) (t u : Rˣ) :
    (coverTwist h hκ t u).inv = coverTwist h hκ t⁻¹ u⁻¹ :=
  edgeTwist_ext fun e => by
    change (_ * _ * _)⁻¹ = _
    rw [mul_inv, mul_inv, signUnit_inv, ← inv_zpow, ← inv_zpow]
    rfl

/-- **The deck transformation.** An involution of the space that exchanges the two sheets gives a
map of the system over a ring homomorphism with `t ↦ -t` and `u ↦ u`. -/
@[simps]
def coverDeckMap (h : IsAnticommuting ξ η c) (hκ : IsSheetLabel η κ) {t u : Rˣ} {σ : R →+* R}
    (ht : σ t = -t) (hu : σ u = u) {d : C(X, X)}
    (hξd : ∀ e : SingularSimplex X 1, ξ (d.comp e) = ξ e)
    (hηd : ∀ e : SingularSimplex X 1, η (d.comp e) = η e)
    (hcd : ∀ e : SingularSimplex X 1, c (d.comp e) = c e) (hκd : ∀ x, κ (d x) = 1 - κ x) :
    SystemMap (coverTwist h hκ t u) (coverTwist h hκ t u) σ where
  map := d
  unit x := u ^ κ x
  unit_mul e := by
    have ht' : Units.map (σ : R →* R) t = -t := Units.ext ht
    have hu' : Units.map (σ : R →* R) u = u := Units.ext hu
    have h2 : halfCocycle η κ (d.comp e) + κ (e (simplexVertex 0)) =
        halfCocycle η κ e + κ (e (simplexVertex 1)) := by
      have h3 := hκ.two_mul_halfCocycle e
      have h4 := hκ.two_mul_halfCocycle (d.comp e)
      rw [hηd] at h4
      simp only [labelStep, ContinuousMap.comp_apply, hκd] at h3 h4
      linarith
    have h5 : signUnit R (c e + ξ e * κ (e (simplexVertex 1))) * (-t) ^ ξ e =
        signUnit R (c e + ξ e * (1 - κ (e (simplexVertex 1)) : ℤ)) * t ^ ξ e := by
      rw [← neg_one_mul t, mul_zpow, ← signUnit_intCast, ← mul_assoc, ← signUnit_add]
      refine congrArg (signUnit R · * _) ?_
      rw [Int.cast_sub, Int.cast_one, CharTwo.sub_eq_add]
      ring
    rw [coverTwist_mapRing, ht', hu']
    change _ * _ * _ * _ = _ * (signUnit R (c (d.comp e) + _ * κ (d (e _))) * _ * _)
    rw [h5, hcd, hξd, hκd, mul_assoc, ← zpow_add, mul_left_comm, ← zpow_add, ← h2,
      add_comm (halfCocycle _ _ _)]

/-! ### Characteristic two -/

/-- The system on a double cover without signs. It needs no cochain `c`. -/
def unsignedTwist (hξ : ∀ σ : SingularSimplex X 2, ξ (σ.face 1) = ξ (σ.face 2) + ξ (σ.face 0))
    (hη : ∀ σ : SingularSimplex X 2, η (σ.face 1) = η (σ.face 2) + η (σ.face 0))
    (hκ : IsSheetLabel η κ) (t u : Rˣ) : EdgeTwist X R where
  val e := t ^ ξ e * u ^ halfCocycle η κ e
  val_face_one σ := by
    rw [hξ, halfCocycle_face hη hκ, zpow_add, zpow_add, mul_mul_mul_comm]

/-- In characteristic two the signs do not matter, so the system extends over the set about which
it has the sign `-1`. -/
theorem coverTwist_eq_unsignedTwist [CharP R 2] (h : IsAnticommuting ξ η c) (hκ : IsSheetLabel η κ)
    (t u : Rˣ) : coverTwist h hκ t u = unsignedTwist h.left_face h.right_face hκ t u :=
  edgeTwist_ext fun e => by
    have h1 : ∀ a, signUnit R a = 1 := fun a => Units.ext (by simp [signUnit, CharTwo.neg_eq])
    change _ * _ * _ = _ * _
    rw [h1, one_mul]

end HandleCalculus.Gompf
