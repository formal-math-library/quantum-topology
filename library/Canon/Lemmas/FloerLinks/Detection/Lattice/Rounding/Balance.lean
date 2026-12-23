/-
Lemmas only: the sign share measured against the face share.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.SignField

/-!
# The balance of the signs of a sector

The face share is positive where the sector is weighted strictly between zero and one, and bounds
the sign share.  The two are equal, or opposite, just where all weighted faces have one sign.

## Main results

* `FloerLinks.Lattice.faceShare_pos`, `FloerLinks.Lattice.abs_signShare_le_faceShare`
* `FloerLinks.Lattice.signShare_eq_faceShare_iff`,
  `FloerLinks.Lattice.signShare_eq_neg_faceShare_iff`
-/

open Grid.Cubical Finset

noncomputable section

namespace FloerLinks.Lattice

variable {sheets : Set Square} {neg : Square → Bool} {v : Vertex} {o o' a : Octant} {r : Plane}
  {κ : ℝ} {p : ℝ × ℝ × ℝ}

/-- Weights of faces are not negative. -/
theorem faceWeight_nonneg : 0 ≤ faceWeight v a r p :=
  mul_nonneg (octantWeight_nonneg _ _ _) (sideWeight_nonneg _ _)

/-- Octants of one sector have one face share. -/
theorem faceShare_congr (h : SameSector sheets v o o') :
    faceShare sheets v o' p = faceShare sheets v o p := by
  rw [faceShare, faceShare, sectorFaces, sectorFaces, sector_eq_of_sameSector h]

/-- Where a sector weighs strictly between zero and one some face of it is weighted. -/
theorem faceShare_pos (h₀ : 0 < sectorFun sheets v o p) (h₁ : sectorFun sheets v o p < 1) :
    0 < faceShare sheets v o p := by
  obtain ⟨b, q, hs, he, hw, hw'⟩ := exists_weighted_exit h₀ h₁
  exact sum_pos' (fun f _ => faceWeight_nonneg) ⟨(b, q), mem_sectorFaces.2 ⟨hs, he⟩,
    faceWeight_nonneg.lt_of_ne' (faceWeight_ne_zero_iff.2 ⟨hw, hw'⟩)⟩

/-- **The sign share is at most the face share** in size. -/
theorem abs_signShare_le_faceShare :
    |signShare sheets neg v o p| ≤ faceShare sheets v o p := by
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun f _ => ?_)
  rw [abs_mul, abs_of_nonneg faceWeight_nonneg, faceUnit]
  split_ifs <;> simp

/-- The sign share is the face share just where no weighted face is negative. -/
theorem signShare_eq_faceShare_iff :
    signShare sheets neg v o p = faceShare sheets v o p ↔
      ∀ f ∈ sectorFaces sheets v o, faceWeight v f.1 f.2 p ≠ 0 →
        ¬IsNegFace sheets neg v f.1 f.2 := by
  rw [signShare, faceShare, sum_eq_sum_iff_of_le fun f _ => ?_]
  · refine forall₂_congr fun f _ => ?_
    rw [faceUnit]
    split_ifs with h <;> simp [h]
    constructor <;> intro h' <;> linarith
  · rw [faceUnit]
    split_ifs <;> linarith [faceWeight_nonneg (v := v) (a := f.1) (r := f.2) (p := p)]

/-- The sign share is opposite to the face share just where all weighted faces are negative. -/
theorem signShare_eq_neg_faceShare_iff :
    signShare sheets neg v o p = -faceShare sheets v o p ↔
      ∀ f ∈ sectorFaces sheets v o, faceWeight v f.1 f.2 p ≠ 0 →
        IsNegFace sheets neg v f.1 f.2 := by
  rw [signShare, faceShare, ← sum_neg_distrib, eq_comm, sum_eq_sum_iff_of_le fun f _ => ?_]
  · refine forall₂_congr fun f _ => ?_
    rw [faceUnit]
    split_ifs with h <;> simp [h]
    constructor <;> intro h' <;> linarith
  · rw [faceUnit]
    split_ifs <;> linarith [faceWeight_nonneg (v := v) (a := f.1) (r := f.2) (p := p)]

/-- Near a vertex a shrunk point has the face share of the magnified one. -/
theorem faceShare_shrinkPoint (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (h : IsNear v p) :
    faceShare sheets v o (shrinkPoint κ p) = faceShare sheets v o (magnifyAt κ v p) := by
  refine sum_congr rfl fun f _ => ?_
  rw [faceWeight, faceWeight, octantWeight_shrinkPoint hκ hκ₁ h, shrinkPoint, magnifyAt,
    pointCoord_ofCoord, pointCoord_ofCoord, add_sub_cancel_left]
  simp only [sideWeight, (shrinkCoord_spec hκ hκ₁ (h f.2)).2]

end FloerLinks.Lattice

end
