/-
Distances in the cone of the lattice of subspaces.
-/
import Canon.Lemmas.Geometry.OrthoschemeCone.LinearApartment

/-!
# Distances in the cone of subspaces

For two points the pairing is the sum over their weights of the dimensions of the intersections.
In an apartment it is the inner product of the coordinates. As any two chambers share an
apartment, the distance is that of the coordinates in a common apartment.

## Main definitions

* `Geometry.OrthoschemeCone.pairing p q`: the pairing.

## Main results

* `Geometry.OrthoschemeCone.sq_dist_eq_pairing`: the law of cosines.
* `Geometry.OrthoschemeCone.dist_point_point`: apartments are isometrically embedded.
-/

open Set Function Module

namespace Geometry.OrthoschemeCone

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype (Submodule K V)] {N : ℕ}

/-- The pairing of two points of the cone of subspaces. -/
noncomputable def pairing (p q : OrthoschemeCone N subspaceRank (⊥ : Submodule K V) ⊤) : ℝ :=
  ∑ z, p.weight z * height (fun W => (subspaceRank (z ⊓ W) : ℝ)) q

section Apartment

variable {β : Finset (Fin N) → Submodule K V} (hβ : IsApartment subspaceRank ⊥ ⊤ β)
  (hinter : ∀ A B, β (A ∩ B) = β A ⊓ β B)
include hβ hinter

/-- In an apartment the pairing is the inner product of the coordinates. -/
theorem IsApartment.pairing_point (x y : EuclideanSpace ℝ (Fin N)) :
    pairing (hβ.point x) (hβ.point y) = inner ℝ x y := by
  classical
  set g : Fin N → Submodule K V → ℝ := fun m W => subspaceRank (β {m} ⊓ W)
  have hg : ∀ m B, g m (β B) = (({m} : Finset (Fin N)) ∩ B).card := fun m B => by
    simp only [g, ← hinter, hβ.rank]
  have hsupp : ∀ z, (hβ.point x).weight z ≠ 0 → z ∈ range β := fun z hz => by
    obtain ⟨k, hk⟩ := hβ.support_point_subset (antitone_decreasingOrder x) hz
    exact ⟨_, hk⟩
  have key : ∀ z, (hβ.point x).weight z * height (fun W => (subspaceRank (z ⊓ W) : ℝ))
      (hβ.point y) = ∑ m, y m * ((hβ.point x).weight z * g m z) := fun z => by
    by_cases hz : (hβ.point x).weight z = 0
    · simp [hz]
    obtain ⟨A, rfl⟩ := hsupp z hz
    rw [hβ.height_point (A := A) (fun B => by simp only [← hinter, hβ.rank]), Finset.mul_sum,
      ← Finset.sum_subset (Finset.subset_univ A) (fun m _ hm => by simp [hg, hm])]
    exact Finset.sum_congr rfl fun m hm => by simp [hg, hm, mul_comm]
  simp only [pairing, key]
  rw [Finset.sum_comm, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_sum]
  have := hβ.height_point (c := g m) (hg m) x
  simp only [height] at this
  simp [this]

omit hinter in
/-- The apartment map keeps norms. -/
theorem IsApartment.norm_vec_point (x : EuclideanSpace ℝ (Fin N)) :
    ‖vec (hβ.point x)‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    ← Equiv.sum_comp (decreasingOrder x) (fun i => ‖x i‖ ^ 2)]
  simp [hβ.vec_point_apply]

end Apartment

variable [FiniteDimensional K V] (hV : finrank K V = N)
include hV

omit [Fintype (Submodule K V)] in
theorem subspaceRank_le (W : Submodule K V) : subspaceRank W ≤ N :=
  hV ▸ Submodule.finrank_le W

/-- Two joined pairs of points have coordinates in a common apartment. -/
theorem exists_apartment_of_joined {p p' q q' : OrthoschemeCone N subspaceRank (⊥ : Submodule K V) ⊤}
    (hp : Joined p p') (hq : Joined q q') :
    ∃ (β : Finset (Fin N) → Submodule K V) (hβ : IsApartment subspaceRank ⊥ ⊤ β),
      (∀ A B, β (A ∩ B) = β A ⊓ β B) ∧ (∀ A B, β (A ∪ B) = β A ⊔ β B) ∧ ∃ X X' Y Y', hβ.point X = p ∧ hβ.point X' = p' ∧
        ‖X - X'‖ = dist p p' ∧ hβ.point Y = q ∧ hβ.point Y' = q' ∧ ‖Y - Y'‖ = dist q q' := by
  obtain ⟨β, hβ, hC, hinter, hunion⟩ := exists_subspace_apartment hV hp hq
  have hN := subspaceRank_le (K := K) hV
  obtain ⟨X, X', h1, h2, h3⟩ :=
    hβ.exists_point_eq strictMono_subspaceRank hN hp (subset_union_left.trans hC)
  obtain ⟨Y, Y', h4, h5, h6⟩ :=
    hβ.exists_point_eq strictMono_subspaceRank hN hq (subset_union_right.trans hC)
  exact ⟨β, hβ, hinter, hunion, X, X', Y, Y', h1, h2, h3, h4, h5, h6⟩

/-- **The law of cosines** in the cone of subspaces. -/
theorem sq_dist_eq_pairing (p q : OrthoschemeCone N subspaceRank (⊥ : Submodule K V) ⊤) :
    dist p q ^ 2 = ‖vec p‖ ^ 2 + ‖vec q‖ ^ 2 - 2 * pairing p q := by
  obtain ⟨β, hβ, hinter, -, X, -, Y, -, hX, -, -, hY, -, -⟩ :=
    exists_apartment_of_joined hV (joined_self p) (joined_self q)
  set f := fun o => √(‖vec p‖ ^ 2 + ‖vec o‖ ^ 2 - 2 * pairing p o)
  have hf : ∀ o o', Joined o o' → |f o - f o'| ≤ 1 * ‖vec o - vec o'‖ := fun o o' h => by
    obtain ⟨β', hβ', hinter', -, X', -, Y₁, Y₂, hX', -, -, hY₁, hY₂, hd⟩ :=
      exists_apartment_of_joined hV (joined_self p) h
    have key : ∀ Z, f (hβ'.point Z) = ‖X' - Z‖ := fun Z => by
      simp only [f, ← hX', hβ'.pairing_point hinter', hβ'.norm_vec_point]
      rw [show ‖X'‖ ^ 2 + ‖Z‖ ^ 2 - 2 * inner ℝ X' Z = ‖X' - Z‖ ^ 2 by
        rw [norm_sub_sq_real]; ring, Real.sqrt_sq (norm_nonneg _)]
    rw [← hY₁, key, ← hY₂, key, one_mul, hY₁, hY₂, ← dist_eq_of_joined h, ← hd]
    refine (abs_norm_sub_norm_le _ _).trans_eq ?_
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
  have hle : |f p - f q| ≤ 1 * dist p q := abs_sub_le_of_forall_joined zero_le_one f hf p q
  have hfq : f q = ‖X - Y‖ := by
    simp only [f, ← hX, ← hY, hβ.pairing_point hinter, hβ.norm_vec_point]
    rw [show ‖X‖ ^ 2 + ‖Y‖ ^ 2 - 2 * inner ℝ X Y = ‖X - Y‖ ^ 2 by
      rw [norm_sub_sq_real]; ring, Real.sqrt_sq (norm_nonneg _)]
  have hfp : f p = 0 := by
    simp only [f, ← hX, hβ.pairing_point hinter, real_inner_self_eq_norm_sq, hβ.norm_vec_point]
    rw [Real.sqrt_eq_zero'.2 (by linarith)]
  rw [hfp, hfq, zero_sub, abs_neg, abs_norm, one_mul] at hle
  have hd : dist p q = ‖X - Y‖ :=
    le_antisymm (by rw [← hX, ← hY]; exact hβ.dist_point_point_le X Y) hle
  rw [hd, ← hX, ← hY, hβ.pairing_point hinter, hβ.norm_vec_point, hβ.norm_vec_point,
    norm_sub_sq_real]
  ring

/-- **Apartments are isometrically embedded.** -/
theorem dist_point_point {β : Finset (Fin N) → Submodule K V}
    (hβ : IsApartment subspaceRank ⊥ ⊤ β) (hinter : ∀ A B, β (A ∩ B) = β A ⊓ β B)
    (x y : EuclideanSpace ℝ (Fin N)) : dist (hβ.point x) (hβ.point y) = ‖x - y‖ := by
  refine (sq_eq_sq₀ dist_nonneg (norm_nonneg _)).1 ?_
  rw [sq_dist_eq_pairing hV, hβ.pairing_point hinter, hβ.norm_vec_point, hβ.norm_vec_point,
    norm_sub_sq_real]
  ring

end Geometry.OrthoschemeCone
