/-
The images of the generators of the quantum group as sums of ordered products.
-/
import Canon.Lemmas.FurtherTheorems.SchraderShapiro.PathMutation

/-!
# The images of the generators as ordered products

Schrader and Shapiro write the images of the generators of the quantum group with the products of
the vertices of a path, taken in the order of the path, and a power of `q` in front.  The library
has the Weyl ordered monomials in their place.  The two forms agree.

## Main results

* `FurtherTheorems.SchraderShapiro.imageE_eq_orderedSum`,
  `FurtherTheorems.SchraderShapiro.imageF_rev_eq_orderedSum`: the images of `E i` and `F (θ i)`.
* `FurtherTheorems.SchraderShapiro.imageK_eq_pathProduct`,
  `FurtherTheorems.SchraderShapiro.imageK'_rev_eq_pathProduct`: the images of `K i` and `K' (θ i)`.
-/

namespace FurtherTheorems.SchraderShapiro

open QuantumGroup.ClusterRealisation

variable {n : ℕ} {k : Type*} [Field k] (v : kˣ) (i : Fin n)

/-- The product of the first `j` vertices of a path, in the order of the path. -/
noncomputable def pathProduct (s : Bool) (j : ℕ) : DiscTorus k v n :=
  (((List.finRange (2 * (i : ℕ) + 3)).take j).map
    fun l => DiscTorus.monomial v (Pi.single (pathVertex s i l) 1)).prod

private theorem smul_pathProduct (s : Bool) {j : ℕ} (hj : j < 2 * (i : ℕ) + 3) :
    ((v ^ 2 : kˣ) : k) ^ j • pathProduct v i s (j + 1) =
      DiscTorus.monomial v (pathExponent s i (j + 1)) := by
  let u : ℕ → DiscVertex n := fun l =>
    if h : l < 2 * (i : ℕ) + 3 then pathVertex s i ⟨l, h⟩ else pathVertex s i ⟨0, by omega⟩
  have hu : ∀ l : Fin (2 * (i : ℕ) + 3), u l = pathVertex s i l := fun l => dif_pos l.isLt
  have hl : List.range (j + 1) =
      ((List.finRange (2 * (i : ℕ) + 3)).take (j + 1)).map Fin.val := by
    rw [List.map_take, List.map_coe_finRange_eq_range, List.take_range, min_eq_left hj]
  rw [← smul_prod_monomial s i v u hu j hj, pathProduct, hl, List.map_map]
  simp only [Function.comp_def, hu]

private theorem pathImage_eq (s : Bool) :
    pathImage v s i = ∑ j ∈ Finset.range (2 * (i : ℕ) + 2),
      ((v ^ 2 : kˣ) : k) ^ j • pathProduct v i s (j + 1) := by
  rw [pathImage, Finset.range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc, ← Nat.zero_add 1,
    ← Finset.sum_Ico_add']
  refine Finset.sum_congr rfl fun j hj => (smul_pathProduct v i s ?_).symm
  have := (Finset.mem_Ico.1 hj).2
  omega

/-- The image of `E i` is `√(-1)` times the sum of the `q ^ j` times the product of the first
`j + 1` vertices of the `V`-path, without the whole path. -/
theorem imageE_eq_orderedSum (I : {I : k // I * I = -1}) :
    imageE v I i = (I : k) • ∑ j ∈ Finset.range (2 * (i : ℕ) + 2),
      ((v ^ 2 : kˣ) : k) ^ j • pathProduct v i false (j + 1) :=
  congrArg _ (pathImage_eq v i false)

/-- The image of `F (θ i)` is `√(-1)` times the sum of the `q ^ j` times the product of the first
`j + 1` vertices of the `Λ`-path, without the whole path. -/
theorem imageF_rev_eq_orderedSum (I : {I : k // I * I = -1}) :
    imageF v I i.rev = (I : k) • ∑ j ∈ Finset.range (2 * (i : ℕ) + 2),
      ((v ^ 2 : kˣ) : k) ^ j • pathProduct v i true (j + 1) := by
  rw [imageF, Fin.rev_rev, pathImage_eq]

/-- The image of `K i` is `q ^ (2 i + 2)` times the product of all vertices of the `V`-path. -/
theorem imageK_eq_pathProduct :
    imageK v i = ((v ^ 2 : kˣ) : k) ^ (2 * (i : ℕ) + 2) • pathProduct v i false (2 * (i : ℕ) + 3) :=
  (smul_pathProduct v i false (Nat.lt_succ_self _)).symm

/-- The image of `K' (θ i)` is `q ^ (2 i + 2)` times the product of all vertices of the `Λ`-path. -/
theorem imageK'_rev_eq_pathProduct :
    imageK' v i.rev =
      ((v ^ 2 : kˣ) : k) ^ (2 * (i : ℕ) + 2) • pathProduct v i true (2 * (i : ℕ) + 3) := by
  rw [smul_pathProduct v i true (Nat.lt_succ_self _), imageK', exponentK', Fin.rev_rev]
  rfl

end FurtherTheorems.SchraderShapiro
