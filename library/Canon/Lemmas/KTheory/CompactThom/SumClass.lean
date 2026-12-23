/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.ExteriorClass
import Canon.Lemmas.KTheory.CompactThom.SumCompare

/-!
# The class of a sum of symbols is a product

Pulled back to functions of two variables, the class of the sum of two symbols is the exterior
product of their classes.

## Main results

* `KTheory.IsProperSymbol.map_symbolClass_sum`: the product formula.
-/

open Filter Matrix Topology
open scoped OnePoint Kronecker

namespace KTheory

variable {G X Y ι κ ι' κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ'] [TopologicalSpace X]
  [TopologicalSpace Y] [Group G] [MulAction G X] [MulAction G Y]
  {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ} {c : X → Matrix κ ι ℂ} {q : X → ℝ}
  {ρ' : G →* Matrix ι' ι' ℂ} {π' : G →* Matrix κ' κ' ℂ} {d : Y → Matrix κ' ι' ℂ} {r : Y → ℝ}

/-- The trace of the graph projection at a finite point. -/
theorem IsProperSymbol.trace_graphValue (hc : IsProperSymbol ρ π c q) (x : X) :
    (graphValue c q x).trace = Fintype.card ι := by
  have h₀ : ((1 + q x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [hc.nonneg x])
  have h₁ : (q x : ℂ) * Fintype.card ι = (q x : ℂ) * Fintype.card κ := by
    have h := Matrix.trace_mul_comm (c x)ᴴ (c x)
    rwa [hc.conjTranspose_mul, hc.mul_conjTranspose, trace_smul, trace_smul, trace_one, trace_one,
      smul_eq_mul, smul_eq_mul] at h
  have h₂ : Matrix.trace (fromBlocks 1 (c x)ᴴ (c x) ((q x : ℂ) • (1 : Matrix κ κ ℂ))) =
      (Fintype.card ι : ℂ) + (q x : ℂ) * Fintype.card κ := by
    simp [Matrix.trace, Fintype.sum_sum_type, mul_comm]
  rw [graphValue, Matrix.trace_smul, h₂, ← h₁, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ h₀]
  push_cast
  ring

namespace CompactThom

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The values of a product of matrices of functions of one variable each. -/
theorem map_tensorMatrix_evalHom (M : Matrix ι ι C(OnePoint X, ℂ)) (N : Matrix κ κ C(OnePoint Y, ℂ))
    (a : OnePoint X) (b : OnePoint Y) :
    (tensorMatrix (scalarFun C(OnePoint Y, ℂ) X) (constAlgHom (X := X)) M N).map
        ((evalHom b).comp (evalHom a)) = M.map (evalHom a) ⊗ₖ N.map (evalHom b) := by
  ext i j
  simp

variable [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]
  (hc : IsProperSymbol ρ π c q) (hd : IsProperSymbol ρ' π' d r)

/-- The images that the comparison relates have the same dimension. -/
theorem trace_sourceValue (a : OnePoint X) (b : OnePoint Y) :
    (sourceValue hc hd a b).trace = (targetValue hc hd a b).trace := by
  simp only [sourceValue, targetValue, trace_fromBlocks_diagonal, trace_kronecker]
  induction a using OnePoint.rec <;> induction b using OnePoint.rec <;>
    simp only [onePointCollapse_coe, onePointCollapse_infty_left, onePointCollapse_infty_right,
      IsProperSymbol.map_evalHom_infty, IsProperSymbol.map_evalHom_coe, hc.trace_graphValue,
      hd.trace_graphValue, (hc.sum hd).trace_graphValue, trace_fromBlocks_diagonal, trace_one,
      trace_zero, Fintype.card_sum, Fintype.card_prod] <;>
    push_cast <;> ring

variable [ContinuousConstSMul G X] [ContinuousConstSMul G Y]

set_option synthInstance.maxSize 400 in
/-- The product of the graphs of two symbols, with trivial summands, is equivalent to the graph of
their sum with the products of each graph with the target of the other symbol. -/
theorem idemEquiv_sum :
    IdemEquiv (onePointAction X (onePointAction Y (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
        (continuous_onePointAction Y (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id))
      (blockRep (tensorRep (blockRep ρ π) (blockRep ρ' π'))
        (blockRep (tensorRep π π') (blockRep (tensorRep π ρ') (tensorRep ρ π'))))
      (fromBlocks (tensorMatrix (scalarFun C(OnePoint Y, ℂ) X) (constAlgHom (X := X))
          hc.graphProjection hd.graphProjection) 0 0
        (fromBlocks (tensorMatrix (scalarFun C(OnePoint Y, ℂ) X) (constAlgHom (X := X))
          (1 : Matrix κ κ C(OnePoint X, ℂ)) (1 : Matrix κ' κ' C(OnePoint Y, ℂ))) 0 0 1))
      (blockRep (blockRep (blockRep (tensorRep ρ ρ') (tensorRep π π'))
          (blockRep (tensorRep π ρ') (tensorRep ρ π')))
        (blockRep (tensorRep (blockRep ρ π) π') (tensorRep π (blockRep ρ' π'))))
      (fromBlocks ((hc.sum hd).graphProjection.map (collapseCurry X Y)) 0 0
        (fromBlocks (tensorMatrix (scalarFun C(OnePoint Y, ℂ) X) (constAlgHom (X := X))
          hc.graphProjection (1 : Matrix κ' κ' C(OnePoint Y, ℂ))) 0 0
          (tensorMatrix (scalarFun C(OnePoint Y, ℂ) X) (constAlgHom (X := X))
            (1 : Matrix κ κ C(OnePoint X, ℂ)) hd.graphProjection))) := by
  set s := onePointAction Y (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id
  set hs : ∀ g, Continuous (s g) :=
    continuous_onePointAction Y (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id
  have h := isCommutingPair_scalarFun X s hs
  have hi := collapseCurry_onePointAction X Y (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id
  have b₁ := hc.isIdempotentElem_graphProjection
  have b₂ := hc.intertwines_graphProjection
  have m₁ := hd.isIdempotentElem_graphProjection
  have m₂ := hd.intertwines_graphProjection
  let φ : OnePoint X × OnePoint Y → C(OnePoint X, C(OnePoint Y, ℂ)) →ₐ[ℂ] ℂ :=
    fun p => (evalHom p.2).comp (evalHom p.1)
  refine idemEquiv_of_compression φ
    (fun r r' hr => ContinuousMap.ext fun a => ContinuousMap.ext fun b => hr (a, b))
    (fun r hr => isUnit_of_forall_ne_zero _ _ fun a b => hr (a, b))
    (isIdempotentElem_fromBlocks (isIdempotentElem_tensorMatrix h b₁ m₁)
      (isIdempotentElem_fromBlocks (isIdempotentElem_tensorMatrix h IsIdempotentElem.one
        IsIdempotentElem.one) IsIdempotentElem.one))
    (isIdempotentElem_fromBlocks (isIdempotentElem_map_algHom
        (hc.sum hd).isIdempotentElem_graphProjection _)
      (isIdempotentElem_fromBlocks (isIdempotentElem_tensorMatrix h b₁ IsIdempotentElem.one)
        (isIdempotentElem_tensorMatrix h IsIdempotentElem.one m₁)))
    ((b₂.tensor h m₂).fromBlocks intertwines_zero intertwines_zero
      ((intertwines_one.tensor h intertwines_one).fromBlocks intertwines_zero intertwines_zero
        intertwines_one))
    (((hc.sum hd).intertwines_graphProjection.map_algHom _ hi).fromBlocks intertwines_zero
      intertwines_zero ((b₂.tensor h intertwines_one).fromBlocks intertwines_zero intertwines_zero
        (intertwines_one.tensor h m₂)))
    compareMatrix (fun g => targetBlock_mul_compareMatrix (ρ g) (π g) (ρ' g) (π' g))
    (fun g => sourceBlock_mul_compareMatrix_conjTranspose (ρ g) (π g) (ρ' g) (π' g))
    (fun p => ?_) (fun p => ?_) (fun p => ?_) (fun p x => ?_)
  all_goals
    have hS : (fromBlocks (tensorMatrix (scalarFun C(OnePoint Y, ℂ) X) (constAlgHom (X := X))
          hc.graphProjection hd.graphProjection) 0 0
        (fromBlocks (tensorMatrix (scalarFun C(OnePoint Y, ℂ) X) (constAlgHom (X := X))
          (1 : Matrix κ κ C(OnePoint X, ℂ)) (1 : Matrix κ' κ' C(OnePoint Y, ℂ))) 0 0
          (1 : Matrix ((κ × ι') ⊕ (ι × κ')) ((κ × ι') ⊕ (ι × κ')) _))).map (φ p) =
          sourceValue hc hd p.1 p.2 := by
      simp only [φ, fromBlocks_map, map_tensorMatrix_evalHom, Matrix.map_zero _ (map_zero _),
        Matrix.map_one _ (map_zero _) (map_one _), one_kronecker_one, fromBlocks_one, sourceValue]
    have hT : (fromBlocks ((hc.sum hd).graphProjection.map (collapseCurry X Y)) 0 0
        (fromBlocks (tensorMatrix (scalarFun C(OnePoint Y, ℂ) X) (constAlgHom (X := X))
          hc.graphProjection (1 : Matrix κ' κ' C(OnePoint Y, ℂ))) 0 0
          (tensorMatrix (scalarFun C(OnePoint Y, ℂ) X) (constAlgHom (X := X))
            (1 : Matrix κ κ C(OnePoint X, ℂ)) hd.graphProjection))).map (φ p) =
          targetValue hc hd p.1 p.2 := by
      simp only [φ, fromBlocks_map, map_tensorMatrix_evalHom, Matrix.map_zero _ (map_zero _),
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_map, targetValue]
      rfl
  · rw [hS, sourceValue, fromBlocks_conjTranspose, conjTranspose_kronecker,
      hc.conjTranspose_graphProjection, hd.conjTranspose_graphProjection]
    simp
  · rw [hT, targetValue, fromBlocks_conjTranspose, fromBlocks_conjTranspose,
      conjTranspose_kronecker, conjTranspose_kronecker, hc.conjTranspose_graphProjection,
      hd.conjTranspose_graphProjection, (hc.sum hd).conjTranspose_graphProjection]
    simp
  · rw [hS, hT, trace_sourceValue]
  · rw [hS, hT]
    exact eq_zero_of_compare hc hd p.1 p.2 x

end CompactThom

open CompactThom

variable [TopologicalSpace G] [T2Space X] [LocallyCompactSpace X] [T2Space Y]
  [LocallyCompactSpace Y] [ContinuousConstSMul G X] [ContinuousConstSMul G Y]

set_option synthInstance.maxSize 400 in
/-- **The class of the sum of two symbols is the exterior product of their classes.** -/
theorem IsProperSymbol.map_symbolClass_sum (hc : IsProperSymbol ρ π c q)
    (hd : IsProperSymbol ρ' π' d r) (hρ : Continuous ρ) (hπ : Continuous π) (hρ' : Continuous ρ')
    (hπ' : Continuous π') :
    equivariantK0.map (collapseCurry X Y)
        (collapseCurry_onePointAction X Y (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
        ((hc.sum hd).symbolClass
          (continuous_blockRep (continuous_tensorRep hρ hρ') (continuous_tensorRep hπ hπ'))
          (continuous_blockRep (continuous_tensorRep hπ hρ') (continuous_tensorRep hρ hπ'))) =
      exteriorMul X (onePointAction Y (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
        (continuous_onePointAction Y (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
        (hc.symbolClass hρ hπ) (hd.symbolClass hρ' hπ') := by
  set s := onePointAction Y (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id
  set hs : ∀ g, Continuous (s g) :=
    continuous_onePointAction Y (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id
  have h := isCommutingPair_scalarFun X s hs
  have hi := collapseCurry_onePointAction X Y (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id
  have b₁ := hc.isIdempotentElem_graphProjection
  have b₂ := hc.intertwines_graphProjection
  have m₁ := hd.isIdempotentElem_graphProjection
  have m₂ := hd.intertwines_graphProjection
  have hb := continuous_blockRep hρ hπ
  have hm := continuous_blockRep hρ' hπ'
  have he := continuous_blockRep (continuous_tensorRep hρ hρ') (continuous_tensorRep hπ hπ')
  have ho := continuous_blockRep (continuous_tensorRep hπ hρ') (continuous_tensorRep hρ hπ')
  have key := idemClass_congr
    (continuous_blockRep (continuous_tensorRep hb hm)
      (continuous_blockRep (continuous_tensorRep hπ hπ') ho))
    (continuous_blockRep (continuous_blockRep he ho)
      (continuous_blockRep (continuous_tensorRep hb hπ') (continuous_tensorRep hπ hm)))
    (isIdempotentElem_fromBlocks (isIdempotentElem_tensorMatrix h b₁ m₁)
      (isIdempotentElem_fromBlocks (isIdempotentElem_tensorMatrix h IsIdempotentElem.one
        IsIdempotentElem.one) IsIdempotentElem.one))
    (isIdempotentElem_fromBlocks (isIdempotentElem_map_algHom
        (hc.sum hd).isIdempotentElem_graphProjection _)
      (isIdempotentElem_fromBlocks (isIdempotentElem_tensorMatrix h b₁ IsIdempotentElem.one)
        (isIdempotentElem_tensorMatrix h IsIdempotentElem.one m₁)))
    ((b₂.tensor h m₂).fromBlocks intertwines_zero intertwines_zero
      ((intertwines_one.tensor h intertwines_one).fromBlocks intertwines_zero intertwines_zero
        intertwines_one))
    (((hc.sum hd).intertwines_graphProjection.map_algHom _ hi).fromBlocks intertwines_zero
      intertwines_zero ((b₂.tensor h intertwines_one).fromBlocks intertwines_zero intertwines_zero
        (intertwines_one.tensor h m₂)))
    (idemEquiv_sum hc hd)
  rw [idemClass_fromBlocks (continuous_tensorRep hb hm)
      (continuous_blockRep (continuous_tensorRep hπ hπ') ho) (isIdempotentElem_tensorMatrix h b₁ m₁)
      (isIdempotentElem_fromBlocks (isIdempotentElem_tensorMatrix h IsIdempotentElem.one
        IsIdempotentElem.one) IsIdempotentElem.one) (b₂.tensor h m₂)
      ((intertwines_one.tensor h intertwines_one).fromBlocks intertwines_zero intertwines_zero
        intertwines_one),
    idemClass_fromBlocks (continuous_tensorRep hπ hπ') ho
      (isIdempotentElem_tensorMatrix h IsIdempotentElem.one IsIdempotentElem.one)
      IsIdempotentElem.one (intertwines_one.tensor h intertwines_one) intertwines_one,
    idemClass_fromBlocks (continuous_blockRep he ho)
      (continuous_blockRep (continuous_tensorRep hb hπ') (continuous_tensorRep hπ hm))
      (isIdempotentElem_map_algHom (hc.sum hd).isIdempotentElem_graphProjection _)
      (isIdempotentElem_fromBlocks (isIdempotentElem_tensorMatrix h b₁ IsIdempotentElem.one)
        (isIdempotentElem_tensorMatrix h IsIdempotentElem.one m₁))
      ((hc.sum hd).intertwines_graphProjection.map_algHom _ hi)
      ((b₂.tensor h intertwines_one).fromBlocks intertwines_zero intertwines_zero
        (intertwines_one.tensor h m₂)),
    idemClass_fromBlocks (continuous_tensorRep hb hπ') (continuous_tensorRep hπ hm)
      (isIdempotentElem_tensorMatrix h b₁ IsIdempotentElem.one)
      (isIdempotentElem_tensorMatrix h IsIdempotentElem.one m₁) (b₂.tensor h intertwines_one)
      (intertwines_one.tensor h m₂)] at key
  simp only [symbolClass, exteriorMul, map_sub, AddMonoidHom.sub_apply]
  rw [map_idemClass (continuous_blockRep he ho) (hc.sum hd).isIdempotentElem_graphProjection
      (hc.sum hd).intertwines_graphProjection (collapseCurry X Y) hi,
    map_idemClass ho IsIdempotentElem.one intertwines_one (collapseCurry X Y) hi,
    idemClass_of_eq ho _ IsIdempotentElem.one _ intertwines_one
      (Matrix.map_one _ (map_zero _) (map_one _)),
    k0Product_idemClass h hb b₁ b₂ hm m₁ m₂,
    k0Product_idemClass h hb b₁ b₂ hπ' IsIdempotentElem.one intertwines_one,
    k0Product_idemClass h hπ IsIdempotentElem.one intertwines_one hm m₁ m₂,
    k0Product_idemClass h hπ IsIdempotentElem.one intertwines_one hπ' IsIdempotentElem.one
      intertwines_one]
  rw [← sub_eq_zero] at key ⊢
  rw [← neg_eq_zero, ← key]
  abel

end KTheory
