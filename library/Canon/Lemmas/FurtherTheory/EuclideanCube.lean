/-
The value of the canonical generators of the cohomology of Euclidean spaces on the cube.
-/
import Canon.Lemmas.Manifold.TorusFundamentalCycle
import Canon.Lemmas.RelativeCohomology.EuclideanGenerator
import Mathlib.GroupTheory.Perm.Option

/-!
# The canonical generators on the cube

The cube `[-1, 1]^n` is cut into the `n!` simplices whose vertices are reached from
`(-1, …, -1)` by raising the coordinates to `1` one after the other, in the order of a
permutation; with the signs of the permutations these simplices add up to a chain of `ℝ^n` whose
boundary misses the origin.  The canonical generator `e_n` of `H^n(ℝ^n, ℝ^n ∖ 0)` takes the value
`(-1)^(n(n+1)/2)` on it.

## Main definitions and results

* `FurtherTheory.cubeCorner`, `FurtherTheory.cubeChain`: the vertices and the cube, read through
  a continuous map.
* `FurtherTheory.singularChainBoundary_cubeChain_mem`: the boundary of the cube.
* `FurtherTheory.evalChain_euclideanGenerator_cubeChain`: the value of `e_n` on the cube.
-/

universe w

open CategoryTheory Simplicial Opposite AlgebraicTopology AlgebraicTopology.relativeCohomology

namespace FurtherTheory

variable {X : Type} [TopologicalSpace X]

/-! ### The cube -/

/-- The vertex `k` of the simplex of the cube `[-1, 1]^n` that belongs to the permutation `π`: the
coordinates `π 0, …, π (k - 1)` are `1` and the others are `-1`. -/
def cubeCorner {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) : Fin n → ℝ :=
  fun j => if (π.symm j : ℕ) < k then 1 else -1

/-- The cube `[-1, 1]^n` with its usual orientation, read through a continuous map `g` from `ℝ^n`
to `X`, as a singular `n`-chain of `X`: the sum over the permutations `π` of the affine simplices
with the vertices `cubeCorner π`, with the signs of the permutations. -/
noncomputable def cubeChain {n : ℕ} (g : C(Fin n → ℝ, X)) : singularChain X n :=
  ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
    Finsupp.single (SingularSimplex.affineSimplex g (cubeCorner π)) 1

/-- The value of a cochain on the cube. -/
theorem linearCombination_cubeChain {A : Type*} [AddCommGroup A] {n : ℕ}
    (g : C(Fin n → ℝ, X)) (φ : singularCochain X A n) :
    Finsupp.linearCombination ℤ φ (cubeChain g) =
      ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
        φ (SingularSimplex.affineSimplex g (cubeCorner π)) := by
  simp only [cubeChain, map_sum, map_zsmul, Finsupp.linearCombination_single, one_smul]

/-- A transposition of two consecutive indices does not change whether an index is below a bound
other than the larger of the two. -/
theorem swap_castSucc_succ_lt_iff {m : ℕ} (i : Fin m) (y : Fin (m + 1)) {l : ℕ}
    (hl : l ≠ (i : ℕ) + 1) :
    ((Equiv.swap i.castSucc i.succ y : Fin (m + 1)) : ℕ) < l ↔ (y : ℕ) < l := by
  by_cases h1 : y = i.castSucc
  · subst h1
    rw [Equiv.swap_apply_left]
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  · by_cases h2 : y = i.succ
    · subst h2
      rw [Equiv.swap_apply_right]
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The face of the simplex of `π` opposite to an inner vertex is also a face of the simplex of
`π` composed with the transposition of the two neighbouring indices. -/
theorem cubeCorner_mul_swap_comp_succAbove {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    cubeCorner (π * Equiv.swap i.castSucc i.succ) ∘ (i.castSucc.succ : Fin (m + 2)).succAbove =
      cubeCorner π ∘ (i.castSucc.succ : Fin (m + 2)).succAbove := by
  funext k j
  have hl : (((i.castSucc.succ : Fin (m + 2)).succAbove k : Fin (m + 2)) : ℕ) ≠ (i : ℕ) + 1 := by
    intro h
    exact Fin.succAbove_ne (i.castSucc.succ : Fin (m + 2)) k (Fin.ext (by simpa using h))
  have h := swap_castSucc_succ_lt_iff i (π.symm j) hl
  have hs : (π * Equiv.swap i.castSucc i.succ).symm j =
      Equiv.swap i.castSucc i.succ (π.symm j) := by
    change (π * Equiv.swap i.castSucc i.succ)⁻¹ j = _
    rw [mul_inv_rev, Equiv.swap_inv]
    rfl
  simp only [Function.comp_apply, cubeCorner, hs, h]

/-- The chains of the faces opposite to an inner vertex cancel in pairs. -/
theorem sum_sign_smul_affineChain_cubeCorner_inner {m : ℕ} (g : C(Fin (m + 1) → ℝ, X))
    (i : Fin m) :
    ∑ π : Equiv.Perm (Fin (m + 1)), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
      affineChain g (cubeCorner π ∘ (i.castSucc.succ : Fin (m + 2)).succAbove) = 0 := by
  have hne : (i.castSucc : Fin (m + 1)) ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  have h1 := Equiv.sum_comp (Equiv.mulRight (Equiv.swap i.castSucc i.succ))
    (fun π : Equiv.Perm (Fin (m + 1)) => ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
      affineChain g (cubeCorner π ∘ (i.castSucc.succ : Fin (m + 2)).succAbove))
  have h2 : ∀ π : Equiv.Perm (Fin (m + 1)),
      ((Equiv.Perm.sign (Equiv.mulRight (Equiv.swap i.castSucc i.succ) π) : ℤˣ) : ℤ) •
        affineChain g (cubeCorner (Equiv.mulRight (Equiv.swap i.castSucc i.succ) π) ∘
          (i.castSucc.succ : Fin (m + 2)).succAbove) =
      -(((Equiv.Perm.sign π : ℤˣ) : ℤ) •
        affineChain g (cubeCorner π ∘ (i.castSucc.succ : Fin (m + 2)).succAbove)) := by
    intro π
    rw [Equiv.coe_mulRight, cubeCorner_mul_swap_comp_succAbove, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap hne]
    simp
  rw [Finset.sum_congr rfl fun π _ => h2 π, Finset.sum_neg_distrib] at h1
  exact self_eq_neg.1 h1.symm

/-- A chain of an affine simplex is carried by the set `S` if a coordinate has the same value
`c` at all its vertices and the points with this value of the coordinate go to `S`. -/
theorem affineChain_mem_singularChainsIn_of_coord {n k : ℕ} (g : C(Fin n → ℝ, X)) {S : Set X}
    (p : Fin (k + 1) → Fin n → ℝ) (j : Fin n) (c : ℝ) (hp : ∀ i, p i j = c)
    (hS : ∀ x : Fin n → ℝ, x j = c → g x ∈ S) :
    affineChain g p ∈ singularChainsIn X S k := by
  refine single_mem_singularChainsIn_of_forall_mem _ (fun s => ?_) 1
  rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
  refine hS _ ?_
  rw [SingularSimplex.affine_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, hp, smul_eq_mul]
  rw [← Finset.sum_mul]
  exact (congrArg (· * c) (stdSimplex.sum_eq_one s)).trans (one_mul c)

/-- **The boundary of the cube** lies in a submodule of the chains that contains, for every
coordinate `j`, the chains carried by the image of the points where this coordinate is not
zero. -/
theorem singularChainBoundary_cubeChain_mem {m : ℕ} (g : C(Fin (m + 1) → ℝ, X))
    (M : Submodule ℤ (singularChain X m))
    (hM : ∀ j : Fin (m + 1), ∃ S : Set X, (∀ x : Fin (m + 1) → ℝ, x j ≠ 0 → g x ∈ S) ∧
      singularChainsIn X S m ≤ M) :
    singularChainBoundary X (m + 1) (cubeChain g) ∈ M := by
  have hb : singularChainBoundary X (m + 1) (cubeChain g) =
      ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) • ∑ π : Equiv.Perm (Fin (m + 1)),
        ((Equiv.Perm.sign π : ℤˣ) : ℤ) • affineChain g (cubeCorner π ∘ j.succAbove) := by
    have hc : cubeChain g = ∑ π : Equiv.Perm (Fin (m + 1)), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
      affineChain g (cubeCorner π) := rfl
    rw [hc, map_sum]
    simp only [map_zsmul, singularChainBoundary_affineChain, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun π _ => smul_comm _ _ _
  have hinner : ∑ i : Fin m, (-1 : ℤ) ^ ((i.castSucc.succ : Fin (m + 2)) : ℕ) •
      ∑ π : Equiv.Perm (Fin (m + 1)), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
        affineChain g (cubeCorner π ∘ (i.castSucc.succ : Fin (m + 2)).succAbove) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [sum_sign_smul_affineChain_cubeCorner_inner, smul_zero]
  have hface : ∀ (π : Equiv.Perm (Fin (m + 1))) (p : Fin (m + 1) → Fin (m + 1) → ℝ)
      (j : Fin (m + 1)) (c : ℝ), c ≠ 0 → (∀ i, p i j = c) → affineChain g p ∈ M := by
    intro π p j c hc hp
    obtain ⟨S, hS, hSM⟩ := hM j
    exact hSM (affineChain_mem_singularChainsIn_of_coord g p j c hp fun x hx =>
      hS x (hx ▸ hc))
  rw [hb, Fin.sum_univ_succ, Fin.sum_univ_castSucc, hinner, zero_add]
  refine M.add_mem (M.smul_mem _ (M.sum_mem fun π _ => M.smul_mem _ ?_))
    (M.smul_mem _ (M.sum_mem fun π _ => M.smul_mem _ ?_))
  · refine hface π _ (π 0) 1 one_ne_zero fun i => ?_
    simp [cubeCorner]
  · refine hface π _ (π (Fin.last m)) (-1) (by norm_num) fun i => ?_
    simp only [Function.comp_apply, cubeCorner, Equiv.symm_apply_apply, Fin.succ_last,
      Fin.succAbove_last, Fin.val_castSucc, Fin.val_last]
    exact if_neg (by have := i.2; omega)

/-! ### Affine simplices read through linear maps -/

section Affine

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {F : Type} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [ContinuousAdd F] [ContinuousSMul ℝ F]

/-- The affine simplex with the vertices `p`, read through `f ∘ g`, is the image under `f` of the
affine simplex read through `g`. -/
theorem map_affineSimplex_eq_comp {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) (g : C(E, X))
    {n : ℕ} (p : Fin (n + 1) → E) :
    (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) (SingularSimplex.affineSimplex g p) =
      SingularSimplex.affineSimplex (f.comp g) p := by
  refine SingularSimplex.ext_toMap fun s => ?_
  change f (SingularSimplex.toMap (SingularSimplex.affineSimplex g p) s) = _
  rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap,
    SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
  rfl

/-- An affine simplex read through a linear map `L` is the affine simplex with the images of the
vertices. -/
theorem affineSimplex_eq_of_linear (L : E →L[ℝ] F) (g : C(E, F)) (hg : ∀ x, g x = L x) {n : ℕ}
    (p : Fin (n + 1) → E) :
    SingularSimplex.affineSimplex g p =
      SingularSimplex.affineSimplex (ContinuousMap.id F) (fun k => L (p k)) := by
  refine SingularSimplex.ext_toMap fun s => ?_
  rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap,
    SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
  change g (SingularSimplex.affine p s) = SingularSimplex.affine (fun k => L (p k)) s
  rw [hg, SingularSimplex.affine_apply, SingularSimplex.affine_apply, map_sum]
  simp only [map_smul]

/-- The face of an affine simplex that belongs to a map of simplices is the affine simplex on the
corresponding vertices. -/
theorem map_op_affineSimplex (g : C(E, X)) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (p : Fin (n + 1) → E) :
    (TopCat.toSSet.obj (TopCat.of X)).map f.op (SingularSimplex.affineSimplex g p) =
      SingularSimplex.affineSimplex g (p ∘ f.toOrderHom) := by
  refine SingularSimplex.ext_toMap fun s => ?_
  have h : SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).map f.op
      (SingularSimplex.affineSimplex g p)) s =
      SingularSimplex.toMap (SingularSimplex.affineSimplex g p)
        (stdSimplex.map f.toOrderHom s) := by
    conv_lhs => rw [← SingularSimplex.ofMap_toMap (SingularSimplex.affineSimplex g p)]
    rfl
  rw [h, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap,
    SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
  exact congrArg g (SingularSimplex.affine_map p f.toOrderHom s)

/-- The value of the coboundary of a step cochain on an affine segment. -/
theorem singularCoboundary_stepCochain_affineSimplex (R : Type w) [CommRing R] (f : X → ℝ)
    (g : C(E, X)) (p : Fin 2 → E) :
    singularCoboundary R X R 0 (stepCochain R f) (SingularSimplex.affineSimplex g p) =
      (if 0 < f (g (p 1)) then 1 else 0) - if 0 < f (g (p 0)) then 1 else 0 := by
  have hp : ∀ q : Fin 1 → E, SingularSimplex.affineSimplex g q =
      SingularSimplex.vertexAt (g (q 0)) := by
    intro q
    refine SingularSimplex.ext_toMap fun z => ?_
    rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap, SingularSimplex.vertexAt,
      SingularSimplex.toMap_ofMap]
    change g (SingularSimplex.affine q z) = g (q 0)
    simp [SingularSimplex.affine_apply]
  rw [singularCoboundary_zero_apply, SingularSimplex.δ_affineSimplex,
    SingularSimplex.δ_affineSimplex, hp, hp, stepCochain_vertexAt, stepCochain_vertexAt]
  rfl

end Affine

/-! ### The permutations that fix the last index -/

/-- The permutation of `n + 1` indices that permutes the first `n` by `π` and fixes the last. -/
def extendPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  finSuccEquivLast.symm.permCongr (Equiv.optionCongr π)

/-- The extended permutation fixes the last index. -/
theorem extendPerm_last {n : ℕ} (π : Equiv.Perm (Fin n)) :
    extendPerm π (Fin.last n) = Fin.last n := by
  simp [extendPerm, Equiv.permCongr_apply]

/-- The inverse of the extended permutation, at one of the first indices. -/
theorem extendPerm_symm_castSucc {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (extendPerm π).symm i.castSucc = (π.symm i).castSucc := by
  rw [Equiv.symm_apply_eq]
  simp [extendPerm, Equiv.permCongr_apply]

/-- The extended permutation has the same sign. -/
theorem sign_extendPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (extendPerm π) = Equiv.Perm.sign π := by
  rw [extendPerm, Equiv.Perm.sign_permCongr, Equiv.optionCongr_sign]

/-- Every permutation that fixes the last index is an extended permutation. -/
theorem exists_extendPerm_eq {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (h : π (Fin.last n) = Fin.last n) : ∃ π' : Equiv.Perm (Fin n), extendPerm π' = π := by
  have h0 : (finSuccEquivLast.permCongr π) none = none := by
    rw [Equiv.permCongr_apply, finSuccEquivLast_symm_none, h, finSuccEquivLast_last]
  refine ⟨Equiv.removeNone (finSuccEquivLast.permCongr π), ?_⟩
  rw [extendPerm, map_equiv_removeNone, h0, Equiv.swap_self]
  ext i
  simp [Equiv.permCongr_apply]

/-- A sum over the permutations of `n + 1` indices whose terms vanish unless the last index is
fixed is a sum over the permutations of `n` indices. -/
theorem sum_perm_eq_sum_extendPerm {M : Type*} [AddCommMonoid M] {n : ℕ}
    (F : Equiv.Perm (Fin (n + 1)) → M) (hF : ∀ π, π (Fin.last n) ≠ Fin.last n → F π = 0) :
    ∑ π, F π = ∑ π : Equiv.Perm (Fin n), F (extendPerm π) := by
  refine (Finset.sum_of_injOn extendPerm (fun π _ π' _ h => ?_) (fun _ _ => Finset.mem_univ _)
    (fun π _ hπ => hF π fun h => hπ ?_) fun _ _ => rfl).symm
  · refine Equiv.symm_bijective.injective (Equiv.ext fun i => Fin.castSucc_injective n ?_)
    rw [← extendPerm_symm_castSucc, ← extendPerm_symm_castSucc, h]
  · obtain ⟨π', rfl⟩ := exists_extendPerm_eq h
    exact ⟨π', Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩

/-! ### The value of the canonical generators -/

/-- The boundary of the cube `[-1, 1]^n` is carried by the complement of the origin. -/
theorem singularChainBoundary_cubeChain_id_mem (n : ℕ) :
    singularChainBoundary (Fin n → ℝ) n (cubeChain (ContinuousMap.id (Fin n → ℝ))) ∈
      singularChainsIn (Fin n → ℝ) ({0}ᶜ : Set (Fin n → ℝ)) (n - 1) := by
  cases n with
  | zero => exact Submodule.zero_mem _
  | succ m =>
    exact singularChainBoundary_cubeChain_mem _ _ fun j =>
      ⟨{0}ᶜ, fun x hx h0 => hx (congrFun (show x = 0 from h0) j), le_rfl⟩

/-- The boundary of the cube, read in `ℝ^n × ℝ` by splitting off the last coordinate, is the sum
of a chain on which the first component is not zero and a chain on which the second is not
zero. -/
theorem singularChainBoundary_cubeChain_euclideanSplitLast_mem (n : ℕ) :
    singularChainBoundary ((Fin n → ℝ) × ℝ) (n + 1) (cubeChain (euclideanSplitLast n)) ∈
      singularChainsIn ((Fin n → ℝ) × ℝ) (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin n → ℝ))) (n + 1 - 1) ⊔
        singularChainsIn ((Fin n → ℝ) × ℝ) (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) (n + 1 - 1) := by
  refine singularChainBoundary_cubeChain_mem _ _ fun j => ?_
  refine Fin.lastCases ?_ (fun i => ?_) j
  · exact ⟨Prod.snd ⁻¹' ({0}ᶜ : Set ℝ), fun x hx => hx, le_sup_right⟩
  · exact ⟨Prod.fst ⁻¹' ({0}ᶜ : Set (Fin n → ℝ)), fun x hx h0 => hx (congrFun h0 i), le_sup_left⟩

/-- The linear map `ℝ^(n+1) → ℝ^n` that forgets the last coordinate. -/
def initMap (n : ℕ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc

variable (R : Type w) [CommRing R]

/-- The product of a cochain of `ℝ^n` and the coboundary of the step cochain of the line takes on
the cube of `ℝ^n × ℝ` the value of the cochain on the cube of `ℝ^n`. -/
theorem linearCombination_cochainCup_stepCochain_cubeChain {n : ℕ}
    (χ : singularCochain (Fin n → ℝ) R n) :
    Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul R R) n 1
          (singularCochainMap R R n
            (⟨Prod.fst, continuous_fst⟩ : C((Fin n → ℝ) × ℝ, Fin n → ℝ)) χ)
          (singularCoboundary R ((Fin n → ℝ) × ℝ) R 0 (stepCochain R (id ∘ Prod.snd))))
        (cubeChain (euclideanSplitLast n)) =
      Finsupp.linearCombination ℤ χ (cubeChain (ContinuousMap.id (Fin n → ℝ))) := by
  have hval : ∀ π : Equiv.Perm (Fin (n + 1)),
      cochainCup (LinearMap.mul R R) n 1
          (singularCochainMap R R n
            (⟨Prod.fst, continuous_fst⟩ : C((Fin n → ℝ) × ℝ, Fin n → ℝ)) χ)
          (singularCoboundary R ((Fin n → ℝ) × ℝ) R 0 (stepCochain R (id ∘ Prod.snd)))
          (SingularSimplex.affineSimplex (euclideanSplitLast n) (cubeCorner π)) =
        χ (SingularSimplex.affineSimplex (ContinuousMap.id (Fin n → ℝ))
            fun k => initMap n (cubeCorner π k.castSucc)) *
          if π (Fin.last n) = Fin.last n then 1 else 0 := by
    intro π
    have hfront : (TopCat.toSSet.obj (TopCat.of ((Fin n → ℝ) × ℝ))).map (frontFace n (n + 1)).op
        (SingularSimplex.affineSimplex (euclideanSplitLast n) (cubeCorner π)) =
        SingularSimplex.affineSimplex (euclideanSplitLast n) fun k => cubeCorner π k.castSucc := by
      rw [map_op_affineSimplex]
      refine congrArg (SingularSimplex.affineSimplex (euclideanSplitLast n)) (funext fun k => ?_)
      have hk : (k : ℕ) < n + 1 := k.2
      exact congrArg (cubeCorner π) (Fin.ext (min_eq_left (by omega)))
    have hback : (TopCat.toSSet.obj (TopCat.of ((Fin n → ℝ) × ℝ))).map (backFace 1 (n + 1)).op
        (SingularSimplex.affineSimplex (euclideanSplitLast n) (cubeCorner π)) =
        SingularSimplex.affineSimplex (euclideanSplitLast n)
          ![cubeCorner π (Fin.last n).castSucc, cubeCorner π (Fin.last (n + 1))] := by
      rw [map_op_affineSimplex]
      refine congrArg (SingularSimplex.affineSimplex (euclideanSplitLast n)) (funext fun k => ?_)
      fin_cases k
      · exact congrArg (cubeCorner π) (Fin.ext rfl)
      · exact congrArg (cubeCorner π) (Fin.ext rfl)
    have hlin := affineSimplex_eq_of_linear (initMap n)
      ((⟨Prod.fst, continuous_fst⟩ : C((Fin n → ℝ) × ℝ, Fin n → ℝ)).comp (euclideanSplitLast n))
      (fun _ => rfl) (fun k : Fin (n + 1) => cubeCorner π k.castSucc)
    have hlast : ((π.symm (Fin.last n) : Fin (n + 1)) : ℕ) < n ↔ π (Fin.last n) ≠ Fin.last n := by
      rw [← not_iff_not, not_not, ← Equiv.eq_symm_apply, eq_comm, Fin.ext_iff, Fin.val_last]
      have := (π.symm (Fin.last n)).2
      omega
    change singularCochainMap R R n
        (⟨Prod.fst, continuous_fst⟩ : C((Fin n → ℝ) × ℝ, Fin n → ℝ)) χ _ *
      singularCoboundary R ((Fin n → ℝ) × ℝ) R 0 (stepCochain R (id ∘ Prod.snd)) _ = _
    rw [hfront, hback, singularCochainMap_apply, map_affineSimplex_eq_comp, hlin,
      singularCoboundary_stepCochain_affineSimplex]
    congr 1
    have h1 : ((id ∘ Prod.snd : (Fin n → ℝ) × ℝ → ℝ) (euclideanSplitLast n
        (cubeCorner π (Fin.last (n + 1))))) = 1 :=
      if_pos (π.symm (Fin.last n)).2
    have h0 : ((id ∘ Prod.snd : (Fin n → ℝ) × ℝ → ℝ) (euclideanSplitLast n
        (cubeCorner π (Fin.last n).castSucc))) = if π (Fin.last n) = Fin.last n then -1 else 1 := by
      refine (if_congr hlast rfl rfl).trans ?_
      split_ifs <;> first | rfl | contradiction
    change (if 0 < (id ∘ Prod.snd : (Fin n → ℝ) × ℝ → ℝ) (euclideanSplitLast n
        (cubeCorner π (Fin.last (n + 1)))) then (1 : R) else 0) -
      (if 0 < (id ∘ Prod.snd : (Fin n → ℝ) × ℝ → ℝ) (euclideanSplitLast n
        (cubeCorner π (Fin.last n).castSucc)) then 1 else 0) = _
    rw [h1, h0]
    split_ifs <;> norm_num at *
  rw [linearCombination_cubeChain, linearCombination_cubeChain, sum_perm_eq_sum_extendPerm]
  · refine Finset.sum_congr rfl fun π _ => ?_
    rw [hval, if_pos (extendPerm_last π), mul_one, sign_extendPerm]
    have hc : (fun k : Fin (n + 1) => initMap n (cubeCorner (extendPerm π) k.castSucc)) =
        cubeCorner π := by
      funext k i
      change (if ((extendPerm π).symm i.castSucc : ℕ) < (k.castSucc : ℕ) then (1 : ℝ) else -1) =
        if (π.symm i : ℕ) < (k : ℕ) then 1 else -1
      rw [extendPerm_symm_castSucc]
      rfl
    rw [hc]
  · intro π hπ
    rw [hval, if_neg hπ, mul_zero, smul_zero]

/-- **The value of the canonical generator on the cube.**  The generator `e_n` of
`H^n(ℝ^n, ℝ^n ∖ 0; R)` takes the value `(-1)^(n(n+1)/2)` on the cube `[-1, 1]^n` with its usual
orientation. -/
theorem evalChain_euclideanGenerator_cubeChain (n : ℕ) :
    evalChain R R (cubeChain (ContinuousMap.id (Fin n → ℝ)))
      (singularChainBoundary_cubeChain_id_mem n) (euclideanGenerator R n) =
        (-1) ^ (n * (n + 1) / 2) := by
  induction n with
  | zero =>
    rw [euclideanGenerator_zero, unitClass, evalChain_mk, linearCombination_cubeChain,
      Fintype.sum_unique, zero_mul, Nat.zero_div, pow_zero]
    exact (congrArg (fun a : ℤˣ => (a : ℤ) • (1 : R)) Equiv.Perm.sign_one).trans (one_smul ℤ 1)
  | succ n ih =>
    obtain ⟨χ, hχ⟩ := Submodule.Quotient.mk_surjective _ (euclideanGenerator R n)
    rw [← hχ, evalChain_mk] at ih
    have hz : ∀ p ∈ (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) : Set ((Fin n → ℝ) × ℝ)),
        ((id : ℝ → ℝ) ∘ Prod.snd) p ≠ 0 := fun _ hp => hp
    have he : (n + 1) * (n + 1 + 1) / 2 = n + (n * (n + 1) / 2 + 1) := by
      rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 by ring,
        Nat.add_mul_div_right _ _ two_pos]
      omega
    rw [euclideanGenerator_succ, map_smul, lineGenerator_eq_neg_stepClass, map_neg, map_neg,
      map_neg, ← hχ, crossProduct_apply, map_mk,
      map_stepClass R ⟨Prod.snd, continuous_snd⟩ (Set.mapsTo_preimage Prod.snd ({0}ᶜ : Set ℝ))
        continuous_id id_ne_zero_of_mem_compl_zero continuous_snd hz, stepClass, he, pow_add,
      pow_succ, mul_neg_one, ← ih, smul_eq_mul]
    refine congrArg ((-1) ^ n * -·) ((evalChain_map_triadCupProduct_mk (LinearMap.mul R R) _ _
      (euclideanSplitLast n) _ _ _ _ _ (cubeChain (euclideanSplitLast n))
      (singularChainBoundary_cubeChain_euclideanSplitLast_mem n) fun ξ => ?_).trans
        (linearCombination_cochainCup_stepCochain_cubeChain R χ.1))
    rw [linearCombination_cubeChain, linearCombination_cubeChain]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [singularCochainMap_apply, map_affineSimplex_eq_comp]
    rfl

end FurtherTheory
