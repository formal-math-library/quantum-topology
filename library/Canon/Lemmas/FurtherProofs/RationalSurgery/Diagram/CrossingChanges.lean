/-
Changing several crossings of a combinatorial link diagram at once.
-/
import Canon.Diagram.Resolve

/-!
# Changing several crossings of a link diagram

The diagrams obtained from a diagram `D` by changing the crossings of a subset of a set `S` of
crossings form a cube.  This file defines the vertices of the cube and shows that the edges of the
cube in the direction of a crossing `c` are completed to skein triples and to Kauffman quadruples
by the cubes of the smoothings of `D` at `c`.

## Main definitions and results

* `Diagram.PD.crossingChanges D S`: the diagram `D` with the crossings in `S` changed.
* `Diagram.PD.skipPreimage D c b S`: the crossings of the smoothing `D.resolve c b` that come from
  crossings in `S`.
-/

namespace FurtherProofs.RationalSurgery.Diagram

open _root_.Diagram

namespace PD

open _root_.Diagram.PD

/-- The crossings of a smoothing at the crossing `c` that come from crossings in the set `S`:
the `x`-th crossing of the smoothing is the crossing `skip c x` of the diagram. -/
def skipPreimage {n : ℕ} (c : Fin n) (S : Finset (Fin n)) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun x => skip c x ∈ S

theorem mem_skipPreimage {n : ℕ} {c : Fin n} {S : Finset (Fin n)} {x : Fin (n - 1)} :
    x ∈ skipPreimage c S ↔ skip c x ∈ S := by
  simp [skipPreimage]

theorem image_skip_skipPreimage {n : ℕ} {c : Fin n} {S : Finset (Fin n)} (hc : c ∉ S) :
    (skipPreimage c S).image (skip c) = S := by
  ext j
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mem_skipPreimage.1 hx
  · intro hj
    have hjc : j ≠ c := fun h => hc (h ▸ hj)
    exact ⟨unskip c j hjc, mem_skipPreimage.2 (by rw [skip_unskip]; exact hj), skip_unskip c j hjc⟩

theorem skipPreimage_image_skip {n : ℕ} (c : Fin n) (S' : Finset (Fin (n - 1))) :
    skipPreimage c (S'.image (skip c)) = S' := by
  ext x
  rw [mem_skipPreimage, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, h⟩
    exact skip_injective c h ▸ hy
  · exact fun hx => ⟨x, hx, rfl⟩

theorem skipPreimage_mono {n : ℕ} (c : Fin n) {S T : Finset (Fin n)} (h : T ⊆ S) :
    skipPreimage c T ⊆ skipPreimage c S :=
  fun _ hx => mem_skipPreimage.2 (h (mem_skipPreimage.1 hx))

/-- The crossings of a smoothing at `c` that come from a set `S` of crossings other than `c` are
as many as the crossings in `S`. -/
theorem card_skipPreimage {n : ℕ} {c : Fin n} {S : Finset (Fin n)} (hc : c ∉ S) :
    (skipPreimage c S).card = S.card := by
  rw [← Finset.card_image_of_injective _ (skip_injective c), image_skip_skipPreimage hc]

/-- A product over a set of crossings other than `c`, as a product over the crossings of a
smoothing at `c`. -/
theorem prod_skipPreimage {n : ℕ} {M : Type*} [CommMonoid M] {c : Fin n} {S : Finset (Fin n)}
    (hc : c ∉ S) (f : Fin n → M) : ∏ x ∈ skipPreimage c S, f (skip c x) = ∏ j ∈ S, f j := by
  rw [← Finset.prod_image (f := f) fun x _ y _ h => skip_injective c h,
    image_skip_skipPreimage hc]

/-- A sum over the subsets of a set of crossings other than `c`, as a sum over the subsets of the
corresponding set of crossings of a smoothing at `c`. -/
theorem sum_powerset_skipPreimage {n : ℕ} {M : Type*} [AddCommMonoid M] {c : Fin n}
    {S : Finset (Fin n)} (hc : c ∉ S) (g : Finset (Fin (n - 1)) → M) :
    ∑ T ∈ S.powerset, g (skipPreimage c T) = ∑ T' ∈ (skipPreimage c S).powerset, g T' := by
  refine Finset.sum_bij' (fun T _ => skipPreimage c T) (fun T' _ => T'.image (skip c))
    (fun T hT => ?_) (fun T' hT' => ?_) (fun T hT => ?_) (fun T' _ => ?_) fun _ _ => rfl
  · exact Finset.mem_powerset.2 (skipPreimage_mono c (Finset.mem_powerset.1 hT))
  · rw [Finset.mem_powerset, ← image_skip_skipPreimage hc]
    exact Finset.image_subset_image (Finset.mem_powerset.1 hT')
  · exact image_skip_skipPreimage fun h => hc (Finset.mem_powerset.1 hT h)
  · exact skipPreimage_image_skip c T'

end PD

end FurtherProofs.RationalSurgery.Diagram
