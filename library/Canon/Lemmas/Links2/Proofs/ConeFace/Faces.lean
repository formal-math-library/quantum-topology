/-
Faces of a polyhedral cone, those seen from a point and the horizon.
-/
import Canon.Lemmas.Links2.ConeFace
import Canon.Other.Proofs.Lemmas.Manifold.Stellar.Shelling

/-!
# Faces of a polyhedral cone seen from a point

For finitely many linear forms `g i` the proofs record a proper face of the cone `0 ≤ g i x` by the
set of forms that vanish at one of its general points.  The official version takes the faces of the
cone in Mathlib's sense, other than the cone and its lineality space.  They are determined by the
forms that vanish on them, and these sets are the faces of the proofs when some point makes all
forms positive, the only case in which the proofs use them.  Without such a point the proofs may
count the whole cone as one more face.

## Main results

* `Published2.Links.ConeFace.mem_nontrivialFaces_iff`: the faces for any forms.
* `Published2.Links.ConeFace.mem_faces_iff`, `Published2.Links.ConeFace.mem_visible_iff`,
  `Published2.Links.ConeFace.mem_horizon_iff`: the faces, the visible ones and the horizon agree.
-/

namespace Published2.Links.ConeFace

open Published2.ConeFace

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] {g : ι → Module.Dual ℝ E} [Fintype ι]
  {Z : Finset ι}

/-- **Faces of a polyhedral cone.**  For any finite family of linear forms the official nontrivial
faces are the faces of the proofs on which some form vanishes that does not vanish on the cone. -/
theorem mem_nontrivialFaces_iff : (Z : Set ι) ∈ tight g '' nontrivialFaces g ↔
    Z ∈ Canon.Stellar.faces g ∧ ∃ i ∈ Z, ∃ y, (∀ j, 0 ≤ g j y) ∧ g i y ≠ 0 := by
  rw [mem_tight_image_nontrivialFaces]
  simp only [mem_polyhedralCone]
  constructor
  · rintro ⟨hu, ⟨x, hx, hZ⟩, i, hi, hy⟩
    exact ⟨⟨⟨i, hi⟩, fun h => hu (by simp [h]), x, hx, fun j => Set.ext_iff.1 hZ j⟩, i, hi, hy⟩
  · rintro ⟨⟨-, hu, x, hx, hZ⟩, h⟩
    exact ⟨fun h => hu (by simpa using h), ⟨x, hx, Set.ext hZ⟩, h⟩

/-- For linear forms that are all positive at some point, the proper faces of the proofs are the
official nontrivial faces of the cone. -/
theorem mem_faces_iff (hg : ∃ p, ∀ i, 0 < g i p) :
    Z ∈ Canon.Stellar.faces g ↔ (Z : Set ι) ∈ tight g '' nontrivialFaces g := by
  rw [mem_nontrivialFaces_iff, iff_self_and]
  obtain ⟨p, hp⟩ := hg
  exact fun h => h.1.imp fun i hi => ⟨hi, p, fun j => (hp j).le, (hp i).ne'⟩

/-- For linear forms that are all positive at some point, the faces visible from a point are the
same for the proofs and officially. -/
theorem mem_visible_iff (hg : ∃ p, ∀ i, 0 < g i p) (z : E) :
    Z ∈ Canon.Stellar.visible g z ↔ (Z : Set ι) ∈ tight g '' visibleFaces g z := by
  refine (and_congr_left' (mem_faces_iff hg)).trans ⟨?_, ?_⟩
  · rintro ⟨⟨F, hF, hZ⟩, i, hi, hz⟩
    exact ⟨F, ⟨hF, i, hZ.ge hi, hz⟩, hZ⟩
  · rintro ⟨F, ⟨hF, i, hi, hz⟩, hZ⟩
    exact ⟨⟨F, hF, hZ⟩, i, hZ.le hi, hz⟩

/-- For linear forms that are all positive at some point, the horizon seen from a point is the same
for the proofs and officially. -/
theorem mem_horizon_iff (hg : ∃ p, ∀ i, 0 < g i p) (z : E) :
    Z ∈ Canon.Stellar.horizon g z ↔ (Z : Set ι) ∈ tight g '' horizonFaces g z := by
  refine (and_congr_left' (mem_faces_iff hg)).trans ⟨?_, ?_⟩
  · rintro ⟨⟨F, hF, hZ⟩, ⟨i, hi, hz⟩, j, hj, hz'⟩
    exact ⟨F, ⟨⟨hF, i, hZ.ge hi, hz⟩, j, hZ.ge hj, hz'⟩, hZ⟩
  · rintro ⟨F, ⟨⟨hF, i, hi, hz⟩, j, hj, hz'⟩, hZ⟩
    exact ⟨⟨F, hF, hZ⟩, ⟨i, hZ.le hi, hz⟩, j, hZ.le hj, hz'⟩

end Published2.Links.ConeFace
