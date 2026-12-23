/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.FlatTorus
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.Manifold.TorusCubeCup
import Canon.Lemmas.TopologicalFour.InfiniteRank.Assembly.SmallCochains
import Canon.TopManifold.RhoInvariant

/-!
# The 3-torus bounds nothing over its own fundamental group

Let the 3-torus be the boundary of a 4-manifold with a cocycle in `ℤ³`.  The cup product of the
three coordinates is a 3-cocycle on the 4-manifold, so it vanishes on the fundamental class of the
torus.  If the cocycle induces the identity of `ℤ³`, its value on the unit cube is `-1`.  So the
identity has no rho invariant by a 4-manifold over `ℤ³`.

## Main results

* `FurtherTheory.RhoInvariant.not_isRhoInvariant_windingEquiv`: there is no value.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour.InfiniteRank
open Manifold (FlatTorus)
open Manifold.FlatTorus
open Multiplicative (ofAdd toAdd)
open scoped Manifold

noncomputable section

namespace FurtherTheory.RhoInvariant

variable {V : Type} [TopologicalSpace V] {a : singularCochain V (Fin 3 → Multiplicative ℤ) 1}

/-- The coordinates of a cocycle with values in `ℤ³`. -/
def coordCochain (a : singularCochain V (Fin 3 → Multiplicative ℤ) 1) (k : Fin 3) :
    singularCochain V ℝ 1 :=
  fun σ => (toAdd (a σ k) : ℤ)

/-- They are cocycles. -/
theorem coordCochain_mem (ha : IsGroupCocycle a) (k : Fin 3) :
    coordCochain a k ∈ singularCocyclesB ℝ V ℝ 1 := by
  rw [mem_singularCocycles]
  funext σ
  have h : toAdd (a ((TopCat.toSSet.obj (TopCat.of V)).δ 2 σ) k) +
      toAdd (a ((TopCat.toSSet.obj (TopCat.of V)).δ 0 σ) k) =
        toAdd (a ((TopCat.toSSet.obj (TopCat.of V)).δ 1 σ) k) :=
    congrArg toAdd (congrFun (isCocycle_of_isGroupCocycle ha σ) k)
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_three]
  simp [coordCochain, ← h]

/-- The product of the three coordinates. -/
def volumeCochain (a : singularCochain V (Fin 3 → Multiplicative ℤ) 1) : singularCochain V ℝ 3 :=
  cochainCup (LinearMap.mul ℝ ℝ) 1 2 (coordCochain a 0)
    (cochainCup (LinearMap.mul ℝ ℝ) 1 1 (coordCochain a 1) (coordCochain a 2))

/-- The product is a cocycle. -/
theorem volumeCochain_mem (ha : IsGroupCocycle a) :
    volumeCochain a ∈ singularCocyclesB ℝ V ℝ 3 := by
  have h := cochainCup_mem_singularCocycles (p := 1) (q := 1) (LinearMap.mul ℝ ℝ)
    (coordCochain_mem ha 1) (coordCochain_mem ha 2)
  exact cochainCup_mem_singularCocycles (p := 1) (q := 2) (LinearMap.mul ℝ ℝ)
    (coordCochain_mem ha 0) h

/-- The value of the product on an affine simplex. -/
theorem volumeCochain_affineSimplex {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (g : C(E, V)) (p : Fin 4 → E) :
    volumeCochain a (affineSimplex g p) =
      coordCochain a 0 (affineSimplex g ![p 0, p 1]) *
        (coordCochain a 1 (affineSimplex g ![p 1, p 2]) *
          coordCochain a 2 (affineSimplex g ![p 2, p 3])) := by
  have h1 : p ∘ (frontFace 1 (1 + 2)).toOrderHom = ![p 0, p 1] := by
    funext i
    fin_cases i <;> rfl
  have h2 : (p ∘ (backFace 2 (1 + 2)).toOrderHom) ∘ (frontFace 1 (1 + 1)).toOrderHom =
      ![p 1, p 2] := by
    funext i
    fin_cases i <;> rfl
  have h3 : (p ∘ (backFace 2 (1 + 2)).toOrderHom) ∘ (backFace 1 (1 + 1)).toOrderHom =
      ![p 2, p 3] := by
    funext i
    fin_cases i <;> rfl
  rw [volumeCochain, cochainCup_apply, map_affineSimplex, map_affineSimplex, h1, cochainCup_apply,
    map_affineSimplex, map_affineSimplex, h2, h3, LinearMap.mul_apply', LinearMap.mul_apply']

/-- An edge of the cube is a coordinate loop of the torus. -/
theorem affineSimplex_edge (i : C(FlatTorus 3, V)) (π : Equiv.Perm (Fin 3)) (k : Fin 3) :
    affineSimplex (i.comp (projMap 3)) ![cubeVertex π k.castSucc, cubeVertex π k.succ] =
      (TopCat.toSSet.map (TopCat.ofHom i)).app (op ⦋1⦌) (pathSimplex (coordLoop (π k))) := by
  refine ext_toMap fun s => ?_
  show i (proj _) = i (proj _)
  refine congrArg i (funext fun j => ?_)
  have h1 : s 0 + s 1 = 1 := by
    have h := s.2.2
    rwa [Fin.sum_univ_two] at h
  show ((affine ![cubeVertex π k.castSucc, cubeVertex π k.succ] s j : ℝ) : AddCircle (1 : ℝ)) =
    (((s 1 : ℝ) • EuclideanSpace.single (π k) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) j : ℝ)
  rw [affine_apply_coord, Fin.sum_univ_two]
  show ((s 0 * cubeVertex π k.castSucc j + s 1 * cubeVertex π k.succ j : ℝ) : AddCircle (1 : ℝ)) = _
  rw [cubeVertex_apply, cubeVertex_apply, Fin.val_castSucc, Fin.val_succ]
  rcases lt_trichotomy (π.symm j) k with h | h | h
  · have hj : j ≠ π k := fun e => h.ne (by rw [e, Equiv.symm_apply_apply])
    rw [if_pos (Fin.lt_def.1 h), if_pos (Nat.lt_succ_of_lt (Fin.lt_def.1 h)), mul_one, mul_one, h1]
    simp [hj]
  · have hj : j = π k := by rw [← h, Equiv.apply_symm_apply]
    simp [hj]
  · have hj : j ≠ π k := fun e => h.ne' (by rw [e, Equiv.symm_apply_apply])
    rw [if_neg (not_lt.2 (Fin.lt_def.1 h).le), if_neg (not_lt.2 (Fin.lt_def.1 h))]
    simp [hj]

/-- The value of a coordinate on an edge of the cube. -/
theorem coordCochain_edge (i : C(FlatTorus 3, V))
    (hφ : InducesHom (fun σ => a ((TopCat.toSSet.map (TopCat.ofHom i)).app (op ⦋1⦌) σ)) 0
      (windingEquiv 3).toMonoidHom) (π : Equiv.Perm (Fin 3)) (j k : Fin 3) :
    coordCochain a j (affineSimplex (i.comp (projMap 3))
      ![cubeVertex π k.castSucc, cubeVertex π k.succ]) = if j = π k then -1 else 0 := by
  have h : a ((TopCat.toSSet.map (TopCat.ofHom i)).app (op ⦋1⦌) (pathSimplex (coordLoop (π k)))) =
      (Pi.mulSingle (π k) (ofAdd 1))⁻¹ :=
    (hφ (coordLoop (π k))).trans (congrArg _ (windingEquiv_coordLoop (π k)))
  rw [affineSimplex_edge, coordCochain, h, Pi.inv_apply, toAdd_inv]
  split_ifs with hj
  · simp [hj]
  · simp [Pi.mulSingle_eq_of_ne hj]

/-- The value of the product on the cube. -/
theorem volumeCochain_cube (i : C(FlatTorus 3, V))
    (hφ : InducesHom (fun σ => a ((TopCat.toSSet.map (TopCat.ofHom i)).app (op ⦋1⦌) σ)) 0
      (windingEquiv 3).toMonoidHom) :
    Finsupp.linearCombination ℤ (volumeCochain a) (singularChainPush 3 i (cubeCycle 3)) = -1 := by
  have hπ : ∀ π : Equiv.Perm (Fin 3), Finsupp.linearCombination ℤ (volumeCochain a)
      (singularChainPush 3 i (affineChain (projMap 3) (cubeVertex π))) =
        if π = 1 then -1 else 0 := by
    intro π
    have e : singularChainPush 3 i (affineChain (projMap 3) (cubeVertex π)) =
        Finsupp.single (affineSimplex (i.comp (projMap 3)) (cubeVertex π)) 1 :=
      singularChainPush_single 3 i _ 1
    have h := coordCochain_edge i hφ π
    have h0 := h 0 0
    have h1 := h 1 1
    have h2 := h 2 2
    rw [e, Finsupp.linearCombination_single, one_smul, volumeCochain_affineSimplex]
    refine (congrArg₂ (· * ·) h0 (congrArg₂ (· * ·) h1 h2)).trans ?_
    have hid : π = 1 ↔ (0 : Fin 3) = π 0 ∧ (1 : Fin 3) = π 1 ∧ (2 : Fin 3) = π 2 := by
      clear h0 h1 h2 h e
      revert π
      decide
    by_cases h' : π = 1
    · subst h'
      norm_num
    · rw [if_neg h']
      split_ifs with e0 e1 e2
      · exact absurd (hid.2 ⟨e0, e1, e2⟩) h'
      all_goals simp
  rw [cubeCycle, map_sum, map_sum, Finset.sum_eq_single 1]
  · rw [map_zsmul, map_zsmul, hπ]
    simp
  · intro π _ h
    rw [map_zsmul, map_zsmul, hπ, if_neg h, smul_zero]
  · exact fun h => absurd (Finset.mem_univ 1) h

/-- **The identity of `ℤ³` has no rho invariant on the 3-torus** by a 4-manifold over `ℤ³`: it
extends over no 4-manifold with this boundary. -/
theorem not_isRhoInvariant_windingEquiv (o : Manifold.Orientation (𝓡 3) (FlatTorus 3)) (r : ℝ) :
    ¬ IsRhoInvariant o (windingEquiv 3).toMonoidHom r := by
  rintro ⟨-, V, _, i, zM, z, b, a, -, -, -, -, hzM, -, -, hd, ha, hφ, -⟩
  have := pathConnectedSpace 3
  let ev : singularChain V 3 →ₗ[ℤ] ℝ := Finsupp.linearCombination ℤ (volumeCochain a)
  have hc : ∀ w, ev (singularChainBoundary V 4 w) = 0 := fun w => by
    refine (Manifold.IntersectionForm.linearCombination_singularChainBoundary_real 3 _ w).trans ?_
    rw [mem_singularCocycles.1 (volumeCochain_mem ha), Finsupp.linearCombination_zero]
    rfl
  have h0 : ev (singularChainPush 3 i zM) = 0 := by
    have h := congrArg ev hd
    rw [hc, map_add, hc, add_zero] at h
    exact h.symm
  obtain ⟨m, w, hw⟩ := hzM.exists_boundary_eq_sub_zsmul (singularChainBoundary_cubeCycle 2)
  have h1 : ev (singularChainPush 3 i (cubeCycle 3)) = 0 := by
    have e : singularChainPush 3 i (singularChainBoundary (FlatTorus 3) 4 w) =
        singularChainBoundary V 4 (singularChainPush 4 i w) :=
      (singularChainBoundary_singularChainPush 4 i w).symm
    rw [show cubeCycle 3 = singularChainBoundary (FlatTorus 3) 4 w + m • zM by rw [hw]; abel,
      map_add, map_zsmul, e, map_add, map_zsmul, hc, h0, smul_zero, add_zero]
  exact absurd ((volumeCochain_cube i hφ).symm.trans h1) (by norm_num)

end FurtherTheory.RhoInvariant

end
