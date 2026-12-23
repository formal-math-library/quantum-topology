/-
Chevalley generators from a hyperbolic frame and an end of its chain.
-/
import Canon.Lemmas.LieSuper.Kac.OspFrame
import Canon.Lemmas.LieSuper.Kac.SubmoduleDatum

/-!
# Chevalley generators from a hyperbolic frame

The chain of a hyperbolic frame of rank `r` gives the Chevalley generators of the simple roots
`x_l - x_(l+1)`, `l + 1 < r`.  A system of simple roots of an orthosymplectic Lie superalgebra
consists of such a chain and one more root, the *end* of the chain: `x_(r-1)`, `2 x_(r-1)` or
`x_(r-2) + x_(r-1)`.  This file assembles the Chevalley generators of a chain with an end, for a
graded subspace of matrices that they generate.
-/

open Matrix

namespace LieSuper

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ZMod 2}
  {G : Matrix ι ι K} {r : ℕ}

namespace HypFrame

/-- An **end** of the chain of a hyperbolic frame: a pair of homogeneous operators `e`, `f` that
are eigenvectors of the torus for opposite weights `a`, `-a`, whose supercommutator is the element
of the torus with coordinates `τ`, and whose supercommutators with the lowering and the raising
operators of the chain vanish. -/
structure End (Fr : HypFrame ε G r) where
  /-- The raising operator. -/
  e : Matrix ι ι K
  /-- The lowering operator. -/
  f : Matrix ι ι K
  /-- The degree of the two operators. -/
  p : ZMod 2
  /-- The coordinates of `[e, f]` in the torus. -/
  τ : ℕ → K
  /-- The weight of `e`. -/
  a : (ℕ → K) →ₗ[K] K
  e_mem : e ∈ parityPart ε p
  f_mem : f ∈ parityPart ε p
  superCommutator_e_f : superCommutator (parityPart (R := K) ε) e f = Fr.T τ
  superCommutator_T_e : ∀ t, superCommutator (parityPart (R := K) ε) (Fr.T t) e = a t • e
  superCommutator_T_f : ∀ t, superCommutator (parityPart (R := K) ε) (Fr.T t) f = -a t • f
  superCommutator_e_F : ∀ l, l + 1 < r →
    superCommutator (parityPart (R := K) ε) e (Fr.F l) = 0
  superCommutator_E_f : ∀ l, l + 1 < r →
    superCommutator (parityPart (R := K) ε) (Fr.E l) f = 0

namespace End

variable {Fr : HypFrame ε G r} (En : Fr.End)

/-- The raising operators of the chain and of its end, at the place `r - 1`. -/
def genE (l : ℕ) : Matrix ι ι K := if l + 1 < r then Fr.E l else En.e

/-- The lowering operators of the chain and of its end. -/
def genF (l : ℕ) : Matrix ι ι K := if l + 1 < r then Fr.F l else En.f

/-- The degrees of the generators. -/
def genP (l : ℕ) : ZMod 2 := if l + 1 < r then Fr.par l + Fr.par (l + 1) else En.p

/-- The coordinates in the torus of the supercommutators of the generators. -/
def genT (l : ℕ) : ℕ → K := if l + 1 < r then Fr.tE l else En.τ

/-- The weights of the raising operators. -/
def genA (l : ℕ) : (ℕ → K) →ₗ[K] K :=
  if l + 1 < r then (LinearMap.proj l : (ℕ → K) →ₗ[K] K) - LinearMap.proj (l + 1) else En.a

/-- The matrix of the eigenvalues of the generators of the torus on the raising operators. -/
def cartan : Matrix (Fin r) (Fin r) K := fun i j => En.genA j (En.genT i)

/-- The raising operators of a chain with an end are homogeneous, of the degrees `genP`. -/
theorem genE_mem (hG : IsSuperForm ε G) (l : ℕ) : En.genE l ∈ parityPart ε (En.genP l) := by
  unfold genE genP
  split_ifs
  · exact hG.wedge_mem_parityPart (Fr.P_mem l) (Fr.Q_mem (l + 1))
  · exact En.e_mem

/-- The lowering operators of a chain with an end are homogeneous, of the degrees `genP`. -/
theorem genF_mem (hG : IsSuperForm ε G) (l : ℕ) : En.genF l ∈ parityPart ε (En.genP l) := by
  unfold genF genP
  split_ifs
  · rw [add_comm]
    exact hG.wedge_mem_parityPart (Fr.P_mem (l + 1)) (Fr.Q_mem l)
  · exact En.f_mem

/-- The supercommutator of the raising and the lowering operator of a place is the element of the
torus with coordinates `genT l`. -/
theorem superCommutator_genE_genF (hG : IsSuperForm ε G) (l : ℕ) :
    superCommutator (parityPart (R := K) ε) (En.genE l) (En.genF l) = Fr.T (En.genT l) := by
  unfold genE genF genT
  split_ifs with h
  · exact Fr.superCommutator_E_F hG h
  · exact En.superCommutator_e_f

/-- The raising and the lowering operators of two different places of a chain with an end
supercommute. -/
theorem superCommutator_genE_genF_of_ne (hG : IsSuperForm ε G) {i j : ℕ} (hi : i < r)
    (hj : j < r) (hij : i ≠ j) :
    superCommutator (parityPart (R := K) ε) (En.genE i) (En.genF j) = 0 := by
  unfold genE genF
  split_ifs with h1 h2 h2
  · exact Fr.superCommutator_E_F_of_ne hG hij
  · exact En.superCommutator_E_f i h1
  · exact En.superCommutator_e_F j h2
  · omega

/-- The raising operators of a chain with an end are eigenvectors of the torus, of the weights
`genA`. -/
theorem superCommutator_T_genE (hG : IsSuperForm ε G) (t : ℕ → K) (l : ℕ) :
    superCommutator (parityPart (R := K) ε) (Fr.T t) (En.genE l) =
      En.genA l t • En.genE l := by
  unfold genE genA
  split_ifs with h
  · rw [Fr.superCommutator_T_E hG t h]
    rfl
  · exact En.superCommutator_T_e t

/-- The lowering operators of a chain with an end are eigenvectors of the torus, of the opposite
weights. -/
theorem superCommutator_T_genF (hG : IsSuperForm ε G) (t : ℕ → K) (l : ℕ) :
    superCommutator (parityPart (R := K) ε) (Fr.T t) (En.genF l) =
      -En.genA l t • En.genF l := by
  unfold genF genA
  split_ifs with h
  · rw [Fr.superCommutator_T_F hG t h]
    rfl
  · exact En.superCommutator_T_f t

/-- **Chevalley generators of a chain with an end.**  The raising and lowering operators of the
chain of a hyperbolic frame and of an end of the chain are Chevalley generators of a graded
subspace `S` of matrices, closed under the supercommutator, that they generate, when the
coordinates of their supercommutators are linearly independent and no vector of the torus is
killed by all the weights. -/
theorem exists_cartanDatum (hG : IsSuperForm ε G) (S : Submodule K (Matrix ι ι K))
    (hcl : ∀ x ∈ S, ∀ y ∈ S, superCommutator (parityPart (R := K) ε) x y ∈ S)
    (hgr : S ≤ (S ⊓ parityPart ε 0) ⊔ (S ⊓ parityPart ε 1))
    (hS : ∀ l, l < r → En.genE l ∈ S ∧ En.genF l ∈ S)
    (hτ : ∀ v : Fin r → K, (∀ l, l < r → ∑ i, v i * En.genT i l = 0) → v = 0)
    (ha : ∀ t : ℕ → K, (∀ j, j < r → En.genA j t = 0) → ∀ l, l < r → t l = 0)
    (hgen : ∀ N : Submodule K (Matrix ι ι K), (∀ l, l < r → En.genE l ∈ N) →
      (∀ l, l < r → En.genF l ∈ N) →
      (∀ l, l < r → ∀ X ∈ N, superCommutator (parityPart (R := K) ε) (En.genE l) X ∈ N) →
      (∀ l, l < r → ∀ X ∈ N, superCommutator (parityPart (R := K) ε) (En.genF l) X ∈ N) →
      S ≤ N) :
    ∃ d : (LieSuperalgebraB.ofSubmodule (parityPart (R := K) ε) S hcl hgr).CartanDatum (Fin r),
      d.A = En.cartan ∧ d.p = fun i : Fin r => En.genP i := by
  have hT : ∀ i : Fin r, superCommutator (parityPart (R := K) ε) (En.genE i) (En.genF i) =
      Fr.T (En.genT i) := fun i => En.superCommutator_genE_genF hG i
  have hzero : ∀ v : Fin r → K, Fr.T (∑ i, v i • En.genT i) = 0 → v = 0 := by
    intro v hv
    refine hτ v fun l hl => ?_
    have h := Fr.eq_zero_of_T_eq_zero hv hl
    simpa [Finset.sum_apply] using h
  refine LieSuperalgebraB.exists_cartanDatum_ofSubmodule (parityPart (R := K) ε) S hcl hgr
    En.cartan (fun i : Fin r => En.genP i) (fun i : Fin r => En.genE i)
    (fun i : Fin r => En.genF i)
    (fun i => (hS i i.2).1) (fun i => (hS i i.2).2) (fun i => En.genE_mem hG i)
    (fun i => En.genF_mem hG i)
    (fun i j hij => En.superCommutator_genE_genF_of_ne hG i.2 j.2 fun h => hij (Fin.ext h))
    (fun i j => by rw [hT i, hT j, Fr.superCommutator_T_T hG])
    (fun i j => by rw [hT i, En.superCommutator_T_genE hG]; rfl)
    (fun i j => by rw [hT i, En.superCommutator_T_genF hG]; rfl) ?_ ?_ ?_
  · refine Fintype.linearIndependent_iff.2 fun v hv => ?_
    simp only [hT, ← T_smul, ← T_sum] at hv
    exact fun i => congrFun (hzero v hv) i
  · intro hdet
    obtain ⟨v, hv, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
    refine hv (hzero v ?_)
    have h0 : ∀ l, l < r → (∑ i, v i • En.genT i : ℕ → K) l = 0 := by
      refine ha _ fun j hj => ?_
      have h := congrFun hvM ⟨j, hj⟩
      simpa [Matrix.vecMul, dotProduct, cartan] using h
    have h1 : ∀ l ∈ Finset.range r, (∑ i, v i • En.genT i : ℕ → K) l • Fr.D l = 0 :=
      fun l hl => by rw [h0 l (Finset.mem_range.1 hl), zero_smul]
    exact Finset.sum_eq_zero h1
  · exact fun N h1 h2 h3 h4 => hgen N (fun l hl => h1 ⟨l, hl⟩) (fun l hl => h2 ⟨l, hl⟩)
      (fun l hl => h3 ⟨l, hl⟩) (fun l hl => h4 ⟨l, hl⟩)

end End

end HypFrame

end LieSuper
