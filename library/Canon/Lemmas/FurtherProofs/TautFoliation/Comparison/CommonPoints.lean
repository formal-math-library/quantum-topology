/-
The number of common points of two generators.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.FloerAnalysis.HS.TranslateGenerators

/-!
# Common points of generators

Two generators of a diagram have at most as many points in common as there are circles in a family,
and as many only if they are equal.  So the number of common points with one generator less that
with another one, disjoint from the first, is largest at the first and least at the second.

## Main definitions

* `FurtherProofs.TautFoliation.common`: the number of common points.
* `FurtherProofs.TautFoliation.height`: the difference for two generators.

## Main results

* `FurtherProofs.TautFoliation.height_le`, `FurtherProofs.TautFoliation.neg_le_height`: the
  extreme values.
-/

open Set Function HeegaardFloer FloerAnalysis SymmetricProductSpace

noncomputable section

namespace FurtherProofs.TautFoliation

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

open Classical in
/-- The number of common points of two unordered tuples. -/
def common (x y : SymmetricProductSpace S d) : ℕ :=
  ((points x).map fun p => (points y).count p).sum

open Classical in
/-- For tuples on disjoint sets it is the number of the sets with equal points. -/
theorem common_mk {A : Fin d → Set S} (hA : Pairwise (Disjoint on A)) {X Y : Fin d → S}
    (hX : ∀ k, X k ∈ A k) (hY : ∀ k, Y k ∈ A k) :
    common (SymmetricProductSpace.mk X) (SymmetricProductSpace.mk Y) =
      (Finset.univ.filter fun k => X k = Y k).card := by
  rw [common, points_mk X, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn,
    Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [comp_apply, DomainBoundary.count_points_mk]
  have h : (Finset.univ.filter fun l => Y l = X k) = if X k = Y k then {k} else ∅ := by
    ext l
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ l)]
    by_cases hl : l = k
    · subst hl
      split_ifs with h <;> simp [h, eq_comm]
    · have hne : Y l ≠ X k := fun h => disjoint_left.1 (hA hl) (hY l) (h ▸ hX k)
      split_ifs <;> simp [hne, hl]
  rw [h]
  split_ifs <;> simp

variable {A B : Fin d → Set S} (hA : Pairwise (Disjoint on A))
include hA

/-- Common points do not depend on the order. -/
theorem common_comm {x y : SymmetricProductSpace S d} (hx : x ∈ torus A) (hy : y ∈ torus A) :
    common x y = common y x := by
  classical
  obtain ⟨X, hX, rfl⟩ := hx
  obtain ⟨Y, hY, rfl⟩ := hy
  rw [common_mk hA hX hY, common_mk hA hY hX]
  simp only [eq_comm]

/-- There are at most as many common points as sets, and as many only for equal tuples. -/
theorem common_le {x y : SymmetricProductSpace S d} (hx : x ∈ torus A) (hy : y ∈ torus A) :
    common x y ≤ d ∧ (common x y = d ↔ y = x) := by
  classical
  obtain ⟨X, hX, rfl⟩ := hx
  obtain ⟨Y, hY, rfl⟩ := hy
  rw [common_mk hA hX hY]
  refine ⟨(Finset.card_le_univ _).trans_eq (Fintype.card_fin d), fun h => ?_, fun h => ?_⟩
  · have h1 := Finset.eq_univ_of_card _ (h.trans (Fintype.card_fin d).symm)
    refine congrArg _ (funext fun k => ?_)
    have := Finset.mem_univ k
    rw [← h1, Finset.mem_filter] at this
    exact this.2.symm
  · rw [HS.eq_of_mk_eq_of_subordinate hA hY hX h]
    simp

omit hA in
/-- The number of the points of a tuple on `x` less that of those on `u`. -/
def height (x u y : SymmetricProductSpace S d) : ℤ :=
  common x y - common u y

variable {x u y : SymmetricProductSpace S d} (hx : x ∈ torus A) (hu : u ∈ torus A)
  (hxu : common x u = 0)
include hx hu hxu

/-- The heights of `x` and `u`. -/
theorem height_self : height x u x = d ∧ height x u u = -d := by
  rw [height, height, (common_le hA hx hx).2.2 rfl, (common_le hA hu hu).2.2 rfl, hxu,
    common_comm hA hu hx, hxu]
  simp

omit hu hxu in
/-- Only `x` has the greatest height. -/
theorem height_le (hy : y ∈ torus A) : height x u y ≤ d ∧ (height x u y = d → y = x) := by
  have h := common_le hA hx hy
  refine ⟨by rw [height]; omega, fun he => h.2.1 ?_⟩
  rw [height] at he
  omega

omit hx hxu in
/-- Only `u` has the least height. -/
theorem neg_le_height (hy : y ∈ torus A) : -d ≤ height x u y ∧ (height x u y = -d → y = u) := by
  have h := common_le hA hu hy
  refine ⟨by rw [height]; omega, fun he => h.2.1 ?_⟩
  rw [height] at he
  omega

end FurtherProofs.TautFoliation

end
