import Canon.Lemmas.Kontsevich.Plat.RoundBraid
import Canon.Lemmas.Kontsevich.Plat.Straighten
import Canon.Lemmas.Kontsevich.Plat.Track

/-!
# The closed braid of a word on the track of a plat

The closed braid of a word is isotopic to the round closed braid with horizontal axis
(`Kontsevich.Plat.exists_isotopicB_round_sin`); its heights are straightened
(`Kontsevich.Plat.exists_isotopicB_straighten`) and its round turns are deformed to the track of
a plat (`Kontsevich.Plat.exists_isotopicB_track`). This file joins the three steps and turns the
result by a right angle about the vertical, so that the slots lie along the first coordinate
axis.

## Main results

* `Kontsevich.Plat.exists_isotopicB_platTrack_sin`, `Kontsevich.Plat.exists_isotopicB_platTrack`:
  the closed braid of a word is isotopic to the link whose strands run along the track of a plat
  with tips at the heights `±2`, with the slots along the second or along the first coordinate
  axis.
-/

open scoped ContDiff Manifold

open Braid

noncomputable section

namespace Kontsevich

namespace Plat

variable {n : ℕ}

/-- **The closed braid of a word is isotopic to a link on the track of a plat**, with the slots
along the second coordinate axis. Let `L` be the closed braid of the word `w` with the base slots
`f`. Then `L` is isotopic to the link whose component `i` is, at the angle `θ`, at the point
`(2 capTrack θ + y, x, -2 cos θ)`, where `x + y i` is the point of the strand
`roundStrand w 2 (f i)` at the angle `θ`, and `θ` runs through as many turns as the cycle of
`f i` has slots. -/
theorem exists_isotopicB_platTrack_sin {m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {f : Fin m → Fin n} {L : Link3 m} (hL : IsClosedBraidFrom w f L) :
    ∃ Λ : Link3 m, L.IsotopicB Λ ∧ ∀ (i : Fin m) (t : ℝ),
      Λ i t = !₂[2 * capTrack (Function.minimalPeriod (strandPerm w) (f i) * t) +
          (roundStrand w 2 (f i) (Function.minimalPeriod (strandPerm w) (f i) * t)).im,
        (roundStrand w 2 (f i) (Function.minimalPeriod (strandPerm w) (f i) * t)).re,
        -(2 * Real.cos (Function.minimalPeriod (strandPerm w) (f i) * t))] := by
  have h2 : (2 : ℝ) ≤ 2 := le_rfl
  have hidle : ∀ (k : Fin n) (θ : ℝ), (Real.sin θ ≤ 0 ∨ 1 / 2 ≤ |Real.cos θ|) →
      (roundStrand w 2 k θ).im = 0 := fun k θ h => roundStrand_im_eq_zero w h2 k h
  -- the round closed braid
  obtain ⟨L₁, iso1, hL₁⟩ := exists_isotopicB_round_sin hL h2
  -- its heights are straightened
  obtain ⟨L₂, iso2, hL₂⟩ := exists_isotopicB_straighten (strandPerm w) (roundStrand w 2)
    (contDiff_roundStrand w h2) (roundStrand_add_two_pi w 2) (roundStrand_injective w 2)
    (roundStrand_abs_im_le w 2) (fun k θ h => hidle k θ (Or.inl h.le)) (R := 2) (by norm_num)
    f hL.1 L₁ hL₁
  -- its turns are deformed to the track of a plat
  obtain ⟨L₃, iso3, hL₃⟩ := exists_isotopicB_track (strandPerm w) (roundStrand w 2)
    (contDiff_roundStrand w h2) (roundStrand_add_two_pi w 2) (roundStrand_injective w 2)
    (roundStrand_abs_im_le w 2) hidle (ρ := 2) (by norm_num) f hL.1 L₂ hL₂
  exact ⟨L₃, (iso1.trans iso2).trans iso3, hL₃⟩

/-- **The closed braid of a word is isotopic to a link on the track of a plat**, with the slots
along the first coordinate axis. Let `L` be the closed braid of the word `w` with the base slots
`f`. Then `L` is isotopic to the link whose component `i` is, at the angle `θ`, at the point
`(x, -(2 capTrack θ + y), -2 cos θ)`, where `x + y i` is the point of the strand
`roundStrand w 2 (f i)` at the angle `θ`, and `θ` runs through as many turns as the cycle of
`f i` has slots: the height is `-2 cos θ` on every strand, the strands are vertical away from
the tips, ascending at the second coordinate `-2 - y` and descending at `2`, and the tips have
the shape of the caps of a plat. -/
theorem exists_isotopicB_platTrack {m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
    {L : Link3 m} (hL : IsClosedBraidFrom w f L) :
    ∃ Λ : Link3 m, L.IsotopicB Λ ∧ ∀ (i : Fin m) (t : ℝ),
      Λ i t = !₂[(roundStrand w 2 (f i) (Function.minimalPeriod (strandPerm w) (f i) * t)).re,
        -(2 * capTrack (Function.minimalPeriod (strandPerm w) (f i) * t) +
          (roundStrand w 2 (f i) (Function.minimalPeriod (strandPerm w) (f i) * t)).im),
        -(2 * Real.cos (Function.minimalPeriod (strandPerm w) (f i) * t))] := by
  obtain ⟨L₃, iso, hL₃⟩ := exists_isotopicB_platTrack_sin hL
  -- a quarter turn about the vertical
  have n0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have n1 : ‖(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have i01 : inner ℝ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.single 1 (1 : ℝ)) = 0 := by simp [EuclideanSpace.inner_single_left]
  refine ⟨L₃.mapAffine _ (InnerProductGeometry.planeRotationEquiv _ _ n0 n1 i01
      (-(Real.pi / 2))).injective 0, iso.trans
    (Knot.Link.isotopic_of_planeRotation_add n0 n1 i01 (-(Real.pi / 2)) 0 fun i t => rfl),
    fun i t => ?_⟩
  have e : (L₃.mapAffine _ (InnerProductGeometry.planeRotationEquiv _ _ n0 n1 i01
      (-(Real.pi / 2))).injective 0) i t = InnerProductGeometry.planeRotation
        (EuclideanSpace.single 0 (1 : ℝ)) (EuclideanSpace.single 1 (1 : ℝ)) (-(Real.pi / 2))
        (L₃ i t) := by
    show InnerProductGeometry.planeRotation (EuclideanSpace.single 0 (1 : ℝ))
      (EuclideanSpace.single 1 (1 : ℝ)) (-(Real.pi / 2)) (L₃ i t) + 0 = _
    rw [add_zero]
  rw [e, hL₃, Knot.planeRotation_single_zero_one]
  ext q
  fin_cases q <;> simp

end Plat

end Kontsevich

end
