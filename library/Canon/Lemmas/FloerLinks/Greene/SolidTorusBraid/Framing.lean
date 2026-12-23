/-
The core loop and the surface framing of a one bridge braid.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.HandleCircleMap
import Canon.Lemmas.FloerLinks.Greene.Recognition.LinkingSides
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Crossings
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.SideOneCircles

/-!
# The core loop and the surface framing of a one bridge braid

The knot of a braid with `w` turns, whole longitude turns `m` and `c` outer crossings links the
great circle `z = 2 w` `w` times and the circle through the tunnel `c` times.  In the classes read
by the two phases of `sideOne` this gives the core loop and the push-off `-(m w + c)`.

## Main results

* `core_of_windings`, `hasLinking_pushOff_of_windings`: for any knot of the surface.
* `core_braidKnot`, `framing_braidKnot`: two of the facts of `IsSurfaceKnot`.
-/

open Set Manifold3 Manifold3.TunnelOne
open scoped Manifold

noncomputable section

namespace FloerLinks.Greene.SolidTorusBraid

open Knot.SphereTunnel (S3)

variable {w : ℕ} {a : ℤ} {n : ℕ}

/-- The great circle `z = 2 w` lies inside the first side. -/
theorem lineCircle_two_mem (t : ℝ) : lineCircle 2 0 t ∈ interior sideOne := by
  refine mem_interior_sideOne_of_tube ?_
  obtain ⟨c, hc, hw, hz⟩ := coords_linePoint 2 (t, 0)
  have h2 := congrArg Complex.re hw
  have h3 := congrArg Complex.im hw
  have hz0 := congrArg Complex.re hz
  have hz1 := congrArg Complex.im hz
  simp [lineCoord, Knot.SphereTube.zCoord, Knot.SphereTube.wCoord, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] at h2 h3 hz0 hz1
  have hsum := EuclideanSpace.real_norm_sq_eq (linePoint 2 (t, 0))
  rw [norm_eq_of_mem_sphere ⟨_, linePoint_mem 2 (t, 0)⟩, Fin.sum_univ_four] at hsum
  show linePoint 2 (t, 0) 2 ^ 2 + linePoint 2 (t, 0) 3 ^ 2 < 1 / 2
  rw [sub_eq_zero.1 hz0, sub_eq_zero.1 hz1] at hsum
  linarith

/-- The circle through the tunnel lies inside the first side. -/
theorem roundCircle_mem (t : ℝ) : roundCircle 0 t ∈ interior sideOne :=
  tunnelLoop_mem (t := t) (by rw [roundCircle_apply]; simp) (by rw [roundCircle_apply]; simp)
    (by rw [roundCircle_apply]; simp)

/-- A knot inside the first side misses the second side. -/
theorem notMem_carrier_of_interior {j : Knot.Link (𝓡 3) S3 1} (hj : ∀ t, j 0 t ∈ interior sideOne)
    {y : S3} (hy : y ∈ sideTwo) : y ∉ j.carrier := fun h => by
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
  rw [Subsingleton.elim i 0] at hy
  exact notMem_sideTwo_of_interior (hj t) hy

/-- The two circles. -/
def innerCircle : Fin 2 → Knot.Link (𝓡 3) S3 1 := ![lineCircle 2, roundCircle]

/-- The two inner circles lie inside the first side. -/
theorem innerCircle_mem (i : Fin 2) (t : ℝ) : innerCircle i 0 t ∈ interior sideOne := by
  fin_cases i
  · exact lineCircle_two_mem t
  · exact roundCircle_mem t

/-- The exponents of the two phases in the maps dual to the two circles. -/
def dualExponent : Fin 2 → ℤ × ℤ := ![(-1, 0), (1, -1)]

/-- The maps dual to the two circles. -/
def dualPhase (i : Fin 2) : C(↥sideOne, Circle) :=
  ⟨fun y => sidePhase 0 y ^ (dualExponent i).1 * sidePhase 1 y ^ (dualExponent i).2, by fun_prop⟩

/-- The windings of the phases on the two circles. -/
theorem hasWinding_sidePhase_innerCircle (i l : Fin 2) :
    HasWinding (fun t => sidePhase i ⟨innerCircle l 0 t, interior_subset (innerCircle_mem l t)⟩)
      (if i = 0 ∧ l = 1 then 0 else -1) := by
  let c : C(ℝ, ↥sideOne) := ⟨fun t => ⟨innerCircle l 0 t, interior_subset (innerCircle_mem l t)⟩,
    ((innerCircle l).contMDiff 0).continuous.subtype_mk _⟩
  obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
  · simpa [c] using windings_lineCircle_two c (fun t => rfl) i
  · have h := windings_tunnelLoop c
      (Subtype.ext (by simpa [c] using (innerCircle 1).periodic 0 0))
      (fun t => by show (roundCircle 0 t).1 0 = _; rw [roundCircle_apply]; simp)
      (fun t => by show (roundCircle 0 t).1 1 = _; rw [roundCircle_apply]; simp) i
    simpa [c] using h

/-- A point of the second side is off the great circle `z = 2 w`. -/
theorem notMem_lineCircle_two {y : S3} (hy : y ∈ sideTwo) : y ∉ (lineCircle 2).carrier :=
  notMem_carrier_of_interior lineCircle_two_mem hy

/-- A point of the second side is off the circle through the tunnel. -/
theorem notMem_roundCircle {y : S3} (hy : y ∈ sideTwo) : y ∉ roundCircle.carrier :=
  notMem_carrier_of_interior roundCircle_mem hy

section Knot

variable {k : Knot.Link (𝓡 3) S3 1} (hk : ∀ t, k 0 t ∈ sideOne ∧ k 0 t ∈ sideTwo) {N₀ N₁ L R : ℤ}

include hk

/-- **The core loop** of a knot of the surface on which the windings of the two phases differ
by one. -/
theorem core_of_windings
    (h₀ : HasWinding (fun t => sidePhase 0 ⟨k 0 t, (hk t).1⟩) N₀)
    (h₁ : HasWinding (fun t => sidePhase 1 ⟨k 0 t, (hk t).1⟩) N₁)
    (hN : N₁ - N₀ = 1 ∨ N₁ - N₀ = -1)
    (hL : HasWinding (fun t => lineAngle 2 ⟨k 0 t, notMem_lineCircle_two (hk t).2⟩) L) :
    ∃ δ : C(ℝ, S3), δ (2 * Real.pi) = δ 0 ∧ (∀ t, δ t ∈ sideOne ∧ δ t ∉ k.carrier) ∧
      (∃ (φ₁ φ₂ : C(↥sideOne, Circle)) (p b c d : ℤ), (p * d - b * c = 1 ∨ p * d - b * c = -1) ∧
        (∀ κ : ℝ → ↥sideOne, (∀ t, (κ t : S3) = k 0 t) →
          HasWinding (fun t => φ₁ (κ t)) p ∧ HasWinding (fun t => φ₂ (κ t)) c) ∧
        ∀ δ' : ℝ → ↥sideOne, (∀ t, (δ' t : S3) = δ t) →
          HasWinding (fun t => φ₁ (δ' t)) b ∧ HasWinding (fun t => φ₂ (δ' t)) d) ∧
      HasLinking k δ L := by
  refine ⟨⟨lineCircle 2 0, ((lineCircle 2).contMDiff 0).continuous⟩,
    by simpa using (lineCircle 2).periodic 0 0,
    fun t => ⟨interior_subset (lineCircle_two_mem t), fun h => ?_⟩,
    ⟨sidePhase 1, sidePhase 0, N₁, -1, N₀, -1, ?_, fun κ hκ => ?_, fun δ' hδ => ?_⟩, ?_⟩
  · obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
    rw [Subsingleton.elim i 0] at hs
    exact notMem_sideTwo_of_interior (lineCircle_two_mem t)
      (Eq.subst (motive := (· ∈ sideTwo)) hs (hk s).2)
  · rcases hN with h | h
    · right; linarith
    · left; linarith
  · rw [show κ = fun t => ⟨k 0 t, (hk t).1⟩ from funext fun t => Subtype.ext (hκ t)]
    exact ⟨h₁, h₀⟩
  · rw [show δ' = fun t => ⟨innerCircle 0 0 t, interior_subset (innerCircle_mem 0 t)⟩ from
      funext fun t => Subtype.ext (hδ t)]
    exact ⟨by simpa using hasWinding_sidePhase_innerCircle 1 0,
      by simpa using hasWinding_sidePhase_innerCircle 0 0⟩
  · exact hasLinking_lineCircle (by norm_num) (fun t => ne_spherePole_of_mem_sides (hk t).1)
      (fun t => notMem_lineCircle_two (hk t).2) hL

/-- **The surface framing** of a knot of the surface from its four windings. -/
theorem hasLinking_pushOff_of_windings
    (h₀ : HasWinding (fun t => sidePhase 0 ⟨k 0 t, (hk t).1⟩) N₀)
    (h₁ : HasWinding (fun t => sidePhase 1 ⟨k 0 t, (hk t).1⟩) N₁)
    (hL : HasWinding (fun t => lineAngle 2 ⟨k 0 t, notMem_lineCircle_two (hk t).2⟩) L)
    (hR : HasWinding (fun t => roundAngle ⟨k 0 t, notMem_roundCircle (hk t).2⟩) R)
    {U : Knot.Tube k} (hU : U.PreservesOrientation (Manifold.sphereOrientation 3))
    (hUs : IsSurfaceTube sideOne sideTwo U) :
    HasLinking k (fun t => U 0 (t, -Complex.I)) (-N₀ * L + (N₀ - N₁) * R) := by
  have hpole : ∀ t, k 0 t ≠ Knot.spherePole := fun t => ne_spherePole_of_mem_sides (hk t).1
  refine hasLinking_pushOff isSmoothHeegaardSplitting_sides hpole hU hUs dualPhase innerCircle
    (fun i t => interior_subset (innerCircle_mem i t))
    (fun i t => notMem_sideTwo_of_interior (innerCircle_mem i t))
    (fun i t => ne_spherePole_of_mem_sides (interior_subset (innerCircle_mem i t)))
    (fun i l => ?_) (n := ![-N₀, N₀ - N₁]) (fun t => (hk t).1) (fun i => ?_)
    (b := ![L, R]) (fun i => ?_)
  · have h := (hasWinding_sidePhase_innerCircle 0 l).zpow_mul_zpow
      (hasWinding_sidePhase_innerCircle 1 l) (dualExponent i).1 (dualExponent i).2
    fin_cases i <;> fin_cases l <;> simpa [dualPhase, dualExponent] using h
  · have h := h₀.zpow_mul_zpow h₁ (dualExponent i).1 (dualExponent i).2
    fin_cases i <;> simpa [dualPhase, dualExponent, sub_eq_add_neg] using h
  · fin_cases i
    · simpa [innerCircle] using hasLinking_lineCircle (by norm_num) hpole
        (fun t => notMem_lineCircle_two (hk t).2) hL
    · simpa [innerCircle] using hasLinking_roundCircle hpole
        (fun t => notMem_roundCircle (hk t).2) hR

end Knot

/-- The windings of the phases along the knot of a braid. -/
theorem hasWinding_sidePhase_braidKnot (hw : 0 < w) (hn : 0 < n) (i : Fin 2) :
    HasWinding (fun t => sidePhase i ⟨braidKnot hw hn a 0 t, (braidKnot_mem hw hn t).1⟩)
      (if i = 0 then longitudeTurns w a n else longitudeTurns w a n + 1) :=
  hasWinding_sidePhase_seam (isSeamPath_braid hw hn)
    (κ := ⟨fun t => ⟨braidKnot hw hn a 0 t, (braidKnot_mem hw hn t).1⟩,
      ((braidKnot hw hn a).contMDiff 0).continuous.subtype_mk _⟩)
    (fun _ ht => braidKnot_eq_seam hw hn ht) i

/-- **The core loop of a braid.** -/
theorem core_braidKnot (hw : 0 < w) (hn : 0 < n) :
    ∃ δ : C(ℝ, S3), δ (2 * Real.pi) = δ 0 ∧
      (∀ t, δ t ∈ sideOne ∧ δ t ∉ (braidKnot hw hn a).carrier) ∧
      (∃ (φ₁ φ₂ : C(↥sideOne, Circle)) (p b c d : ℤ), (p * d - b * c = 1 ∨ p * d - b * c = -1) ∧
        (∀ κ : ℝ → ↥sideOne, (∀ t, (κ t : S3) = braidKnot hw hn a 0 t) →
          HasWinding (fun t => φ₁ (κ t)) p ∧ HasWinding (fun t => φ₂ (κ t)) c) ∧
        ∀ δ' : ℝ → ↥sideOne, (∀ t, (δ' t : S3) = δ t) →
          HasWinding (fun t => φ₁ (δ' t)) b ∧ HasWinding (fun t => φ₂ (δ' t)) d) ∧
      HasLinking (braidKnot hw hn a) δ w :=
  core_of_windings (N₀ := longitudeTurns w a n) (N₁ := longitudeTurns w a n + 1)
    (braidKnot_mem hw hn) (by simpa using hasWinding_sidePhase_braidKnot (a := a) hw hn 0)
    (by simpa using hasWinding_sidePhase_braidKnot (a := a) hw hn 1) (Or.inl (by ring))
    (hasWinding_lineAngle_braidKnot hw hn _)

/-- **The surface framing of a braid.** -/
theorem framing_braidKnot (hw : 0 < w) (hn : 0 < n) (U : Knot.Tube (braidKnot hw hn a))
    (hU : U.PreservesOrientation (Manifold.sphereOrientation 3))
    (hUs : IsSurfaceTube sideOne sideTwo U) :
    ∃ m : ℤ, m.natAbs = (surfaceSlope w a n).natAbs ∧
      HasLinking (braidKnot hw hn a) (fun t => U 0 (t, -Complex.I)) m := by
  have h := hasLinking_pushOff_of_windings (N₀ := longitudeTurns w a n)
    (N₁ := longitudeTurns w a n + 1) (braidKnot_mem hw hn)
    (by simpa using hasWinding_sidePhase_braidKnot (a := a) hw hn 0)
    (by simpa using hasWinding_sidePhase_braidKnot (a := a) hw hn 1)
    (hasWinding_lineAngle_braidKnot hw hn _) (hasWinding_roundAngle_braidKnot hw hn _) hU hUs
  refine ⟨_, ?_, h⟩
  rw [show -longitudeTurns w a n * (w : ℤ) +
    (longitudeTurns w a n - (longitudeTurns w a n + 1)) * (outerCrossings w a n : ℤ) =
    -surfaceSlope w a n by rw [surfaceSlope]; ring, Int.natAbs_neg]

end FloerLinks.Greene.SolidTorusBraid

end
