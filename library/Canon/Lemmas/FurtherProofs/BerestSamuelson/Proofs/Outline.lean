/-
Outlines of the sheet between the caps of a plat.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.SpaceClass

/-!
# Outlines of the sheet between the caps of a plat

The plat of a plane diffeomorphism has two caps above the plane, the straightened unit half circles
in the planes `y = -1` and `y = 1`. Between them runs a sheet, the straightened half cylinder about
the `y`-axis. An *outline* is the boundary of a rectangle of the sheet, as wide as the sheet but for
a narrow margin: it starts below the plane at the feet `x = -1` and ends there too or, over the
caps, at the feet `x = 1`. Its top edge lies at the height `sin (1 / 32)` over the plane, where it
is moved by a second plane diffeomorphism, while the part below the plane is moved by the first one.
The second outline at the end of a twist word is a parallel of the plat, the first one is a trivial
circle.

## Main definitions

* `Canon.PlatModel.outline`, `Canon.PlatModel.cuff`: the outlines, and the circles round a cap.
* `Canon.PlatModel.upperRegion`, `Canon.PlatModel.lowerRegion`: the points off the caps above and
  below the top edges.
* `Canon.PlatModel.IsFootFixing`: plane diffeomorphisms that fix the discs about the feet.
* `Canon.PlatModel.wordSet`: cuffs and loops round two feet, which span the skein module above the
  plane.
* `Canon.PlatModel.cuffedClass`: the combination of an outline with and without a cuff that sees the
  caps only modulo the meridian.
-/

open scoped Manifold ContDiff
open Set Function Real

noncomputable section

namespace Canon.PlatModel

open Canon.Skein

/-! ### The regions off the caps -/

/-- The square of the distance of a point from the nearer cap, in the coordinates in which the caps
are half circles. -/
def capDistSq (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (√(straighten.symm q 0 ^ 2 + straighten.symm q 2 ^ 2) - 1) ^ 2 + (|straighten.symm q 1| - 1) ^ 2

/-- The points above the top edges and off tubes round the caps. -/
def upperRegion : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | sin (1 / 32) < q 2 ∧ 1 / 6400 < capDistSq q}

/-- The points between the plane and the top edges and off tubes round the caps. -/
def lowerRegion : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | 0 < q 2 ∧ q 2 < sin (1 / 32) ∧ 1 / 6400 < capDistSq q}

theorem continuous_capDistSq : Continuous capDistSq := by
  have h : Continuous (straighten.symm : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
    straighten.symm.continuous
  unfold capDistSq
  fun_prop

theorem isOpen_upperRegion : IsOpen upperRegion :=
  (isOpen_lt continuous_const (g := fun q : EuclideanSpace ℝ (Fin 3) => q 2) (by fun_prop)).and
    (isOpen_lt continuous_const continuous_capDistSq)

theorem isOpen_lowerRegion : IsOpen lowerRegion :=
  (isOpen_lt continuous_const (g := fun q : EuclideanSpace ℝ (Fin 3) => q 2) (by fun_prop)).and
    ((isOpen_lt (f := fun q : EuclideanSpace ℝ (Fin 3) => q 2) (by fun_prop) continuous_const).and
      (isOpen_lt continuous_const continuous_capDistSq))

theorem disjoint_lowerRegion_upperRegion : Disjoint lowerRegion upperRegion :=
  disjoint_left.2 fun _ h h' => (h.2.1.trans h'.1).false

theorem sin_inv_pos : 0 < sin (1 / 32) :=
  sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])

theorem lowerRegion_union_upperRegion_subset : lowerRegion ∪ upperRegion ⊆ upperHandlebody := by
  have key : ∀ q : EuclideanSpace ℝ (Fin 3), 1 / 6400 < capDistSq q → q ∉ straighten '' cups := by
    rintro _ h ⟨p, ⟨h1, h2⟩, rfl⟩
    have h3 : |p 1| = 1 := by
      rw [← sqrt_sq_eq_abs, h2, sqrt_one]
    rw [capDistSq, Diffeomorph.symm_apply_apply, h1, sqrt_one, h3] at h
    norm_num at h
  rintro q (h | h)
  · exact ⟨h.1, key q h.2.2⟩
  · exact ⟨sin_inv_pos.trans h.1, key q h.2⟩

/-- The regions are off the plat. -/
theorem disjoint_platSet {f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} (hf : f '' endPoints = endPoints) :
    Disjoint (platSet f) (lowerRegion ∪ upperRegion) :=
  disjoint_left.2 fun q hq h => by
    have h' := lowerRegion_union_upperRegion_subset h
    exact h'.2 ((mem_platSet_iff_of_nonneg hf h'.1.le).1 hq)

/-! ### Outlines and cuffs -/

/-- A rounded sign: `-1` up to `-4 / 5` and `1` from `4 / 5` on. -/
def roundedSign (x : ℝ) : ℝ := 2 * smoothTransition ((5 / 4 * x + 1) / 2) - 1

/-- A rounded sign that vanishes between `-3 / 5` and `3 / 5`. -/
def outerSign (x : ℝ) : ℝ := smoothTransition (5 * x - 3) - smoothTransition (-(5 * x) - 3)

/-- The point at the angle `φ` about the `y`-axis, the distance `r` from it and the coordinate `y`
along it. -/
def axialPoint (φ r y : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[r * cos φ, y, r * sin φ]

/-- A point of the rounded rectangle between the angles `a` and `π + 1 / 5` of the half cylinder
through the caps, framed by the outward normal in the cylinder. -/
def rectanglePoint (a t : ℝ) : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  let φ := (a + (π + 1 / 5)) / 2 + ((π + 1 / 5) - a) / 2 * roundedSign (cos (2 * π * t))
  spaceFramedPoint (axialPoint φ 1 (199 / 200 * roundedSign (sin (2 * π * t))))
    (outerSign (cos (2 * π * t)) • !₂[-sin φ, 0, cos φ] +
      outerSign (sin (2 * π * t)) • !₂[0, 1, 0])

/-- The plane diffeomorphism `f` at the negative heights and `g` at the heights from `0` to
`1 / 16`. -/
def liftBelow (f g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  if q 2 < 0 then planeLift f q else if q 2 < 1 / 16 then planeLift g q else q

/-- The angle of the top edge of an outline, at the feet `x = -1` or at the feet `x = 1`. -/
def topAngle : Bool → ℝ
  | true => π - 1 / 32
  | false => 1 / 32

/-- The outline with the top edge at the angle `a`, moved by `f` below the plane and by `g` at the
heights up to `1 / 16`. -/
def outline (f g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) (a : ℝ) :
    Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  range fun t => tangentMap (𝓡 3) (𝓡 3) (fun q => liftBelow f g (straighten q))
    (rectanglePoint a t)

/-- The circle of radius `ρ` round the cap in the plane `y = y₀` at the angle `φ`, framed by the
outward normal in the plane of that angle. -/
def cuff (y₀ φ ρ : ℝ) : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  range fun t => tangentMap (𝓡 3) (𝓡 3) straighten (spaceFramedPoint
    (axialPoint φ (1 + ρ * cos (2 * π * t)) (y₀ + ρ * sin (2 * π * t)))
    (axialPoint φ (cos (2 * π * t)) (sin (2 * π * t))))

/-- The cuff just below the foot `(-1, -1)`; it also goes round the side of an outline. -/
def baseCuff : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  cuff (-1) (π + 1 / 16) (1 / 100)

/-- The horizontal circle of radius `8 / 5` about `(1, 0)` at the height `z`, round the feet
`x = 1`, with vertical framing. -/
def feetLoop (z : ℝ) : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  range fun t => spaceFramedPoint !₂[1 + 8 / 5 * cos (2 * π * t), 8 / 5 * sin (2 * π * t), z]
    Canon.Skein.vertical

/-- A word in the upper region: `m` cuffs round the cap in `y = -1`, `n` cuffs round the cap in
`y = 1` and `k` loops round the feet `x = 1`. -/
def wordSet (m n k : ℕ) : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  (⋃ i ∈ Finset.range m, cuff (-1) (1 / 2 + 1 / (i + 2)) (1 / 50)) ∪
    (⋃ i ∈ Finset.range n, cuff 1 (1 / 2 + 1 / (i + 2)) (1 / 50)) ∪
    ⋃ i ∈ Finset.range k, feetLoop (1 / 8 + 1 / (16 * (i + 1)))

/-- A plane diffeomorphism that preserves the orientation and fixes the discs of radius `1 / 10`
about the four feet. -/
structure IsFootFixing (g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) : Prop where
  eq_self : ∀ p, ∀ e ∈ endPoints, (p.1 - e.1) ^ 2 + (p.2 - e.2) ^ 2 ≤ 1 / 100 → g p = p
  det_pos : ∀ p, 0 < (fderiv ℝ g p).det

/-- The class of the set `S` beside an outline, corrected by the base cuff: the outline without it,
times `A³ + A⁻³`, less the outline with it. -/
def cuffedClass {R : Type*} [CommRing R] (K : Canon.Knot) (A : Rˣ)
    (f g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) (c : Bool)
    (S : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) :
    SkeinModule K.complementOrientation R A :=
  ((A : R) ^ 3 + (↑A⁻¹ : R) ^ 3) • spaceClass K R A (outline f g (topAngle c) ∪ S) -
    spaceClass K R A (outline f g (topAngle c) ∪ baseCuff ∪ S)

theorem IsFootFixing.image_endPoints {g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} (h : IsFootFixing g) :
    g '' endPoints = endPoints := by
  have e : ∀ p ∈ endPoints, g p = p := fun p hp => h.eq_self p p hp (by norm_num)
  exact (image_congr e).trans (image_id _)

theorem isFootFixing_refl : IsFootFixing (Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ∞) where
  eq_self _ _ _ _ := rfl
  det_pos p := by
    rw [show (Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ∞ : ℝ × ℝ → ℝ × ℝ) = id from rfl, fderiv_id]
    simp [ContinuousLinearMap.det]

theorem IsFootFixing.trans {f g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} (hf : IsFootFixing f)
    (hg : IsFootFixing g) : IsFootFixing (f.trans g) where
  eq_self p e he h := by
    rw [Diffeomorph.coe_trans, comp_apply, hf.eq_self p e he h, hg.eq_self p e he h]
  det_pos p := by
    rw [Diffeomorph.coe_trans, fderiv_comp _ (g.contDiff.differentiable (by simp) _)
      (f.contDiff.differentiable (by simp) _)]
    have : ((fderiv ℝ g (f p)).comp (fderiv ℝ f p)).det =
        (fderiv ℝ g (f p)).det * (fderiv ℝ f p).det := by
      simp [ContinuousLinearMap.det]
    rw [this]
    exact mul_pos (hg.det_pos _) (hf.det_pos _)

end Canon.PlatModel

end
