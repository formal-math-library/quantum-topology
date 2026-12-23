/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass
import Canon.Lemmas.KTheory.Banach.SymbolClass
import Canon.Lemmas.KTheory.PointRank
import Canon.Lemmas.KTheory.ProjectiveSections

/-!
# The Thom class as the class of a symbol

Clifford multiplication from the even to the odd spinors is a proper symbol.  The values of the
sections of no twisting map the algebra of sections with a unit adjoined to the functions on the
one-point compactification, and they take the Thom class to the class of that symbol.

## Main results

* `KTheory.SpinorModule.evenRep`, `KTheory.SpinorModule.oddRep`: the two half spinor
  representations.
* `KTheory.SpinorModule.isProperSymbol`: the symbol.
* `KTheory.scalarValues`: the functions of the sections of no twisting.
* `KTheory.SpinorModule.map_thomClass`: the comparison of the classes.
-/

noncomputable section

open Filter Matrix Topology
open scoped OnePoint

namespace KTheory

namespace SpinorModule

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] {q : V → ℝ} (S : SpinorModule G V q)

/-- The indices of the even spinors. -/
abbrev EvenIndex : Type :=
  {i // S.even i = true}

/-- The indices of the odd spinors. -/
abbrev OddIndex : Type :=
  {i // ¬S.even i = true}

/-- The numbering of the spinors by their parts. -/
abbrev partEquiv : S.EvenIndex ⊕ S.OddIndex ≃ Fin (2 ^ S.m) :=
  Equiv.sumCompl fun i => S.even i = true

/-- The Clifford multiplication from the even to the odd spinors. -/
def halfClifford (v : V) : Matrix S.OddIndex S.EvenIndex ℂ :=
  (S.clifford v).submatrix Subtype.val Subtype.val

/-- The representation is block diagonal. -/
theorem rep_submatrix (g : G) :
    (S.rep g).submatrix S.partEquiv S.partEquiv =
      fromBlocks ((S.rep g).submatrix Subtype.val Subtype.val) 0 0
        ((S.rep g).submatrix Subtype.val Subtype.val) := by
  ext (a | a) (b | b)
  · rfl
  · exact S.rep_even g a.1 b.1 (by simp [a.2, b.2])
  · exact S.rep_even g a.1 b.1 (by simp [a.2, b.2])
  · rfl

/-- Clifford multiplication exchanges the parts. -/
theorem clifford_submatrix (v : V) :
    (S.clifford v).submatrix S.partEquiv S.partEquiv =
      fromBlocks 0 (S.halfClifford v)ᴴ (S.halfClifford v) 0 := by
  ext (a | a) (b | b)
  · exact S.clifford_odd v a.1 b.1 (by simp [a.2, b.2])
  · exact (congrFun (congrFun (S.clifford_conjTranspose v) a.1) b.1).symm
  · rfl
  · exact S.clifford_odd v a.1 b.1 (by simp [a.2, b.2])

/-- The blocks of a product of two values of the representation. -/
theorem rep_submatrix_mul (g h : G) :
    fromBlocks ((S.rep (g * h)).submatrix (Subtype.val : S.EvenIndex → _) Subtype.val) 0 0
        ((S.rep (g * h)).submatrix (Subtype.val : S.OddIndex → _) Subtype.val) =
      fromBlocks ((S.rep g).submatrix (Subtype.val : S.EvenIndex → _) (Subtype.val : S.EvenIndex → _) *
          (S.rep h).submatrix (Subtype.val : S.EvenIndex → _) (Subtype.val : S.EvenIndex → _)) 0 0
        ((S.rep g).submatrix (Subtype.val : S.OddIndex → _) (Subtype.val : S.OddIndex → _) *
          (S.rep h).submatrix (Subtype.val : S.OddIndex → _) (Subtype.val : S.OddIndex → _)) := by
  have h' := congrArg (fun M => M.submatrix S.partEquiv S.partEquiv) (map_mul S.rep g h)
  rw [← submatrix_mul_equiv _ _ _ S.partEquiv, rep_submatrix, rep_submatrix, rep_submatrix,
    fromBlocks_multiply] at h'
  simpa using h'

/-- The representation on the even spinors. -/
def evenRep : G →* Matrix S.EvenIndex S.EvenIndex ℂ where
  toFun g := (S.rep g).submatrix Subtype.val Subtype.val
  map_one' := by rw [map_one, submatrix_one _ Subtype.val_injective]
  map_mul' g h := (fromBlocks_inj.1 (S.rep_submatrix_mul g h)).1

/-- The representation on the odd spinors. -/
def oddRep : G →* Matrix S.OddIndex S.OddIndex ℂ where
  toFun g := (S.rep g).submatrix Subtype.val Subtype.val
  map_one' := by rw [map_one, submatrix_one _ Subtype.val_injective]
  map_mul' g h := (fromBlocks_inj.1 (S.rep_submatrix_mul g h)).2.2.2

/-- The representation on the spinors in the blocks of the parts. -/
theorem rep_submatrix_eq (g : G) :
    (S.rep g).submatrix S.partEquiv S.partEquiv = blockRep S.evenRep S.oddRep g :=
  S.rep_submatrix g

/-- The representation on the even spinors is continuous. -/
theorem continuous_evenRep : Continuous S.evenRep :=
  S.continuous_rep.matrix_submatrix (Subtype.val : S.EvenIndex → _) Subtype.val

/-- The representation on the odd spinors is continuous. -/
theorem continuous_oddRep : Continuous S.oddRep :=
  S.continuous_rep.matrix_submatrix (Subtype.val : S.OddIndex → _) Subtype.val

/-- Clifford multiplication from the even to the odd spinors is a proper symbol. -/
theorem isProperSymbol [T2Space V] : IsProperSymbol S.evenRep S.oddRep S.halfClifford q := by
  have hsq : ∀ v, (fromBlocks 0 (S.halfClifford v)ᴴ (S.halfClifford v) 0 :
      Matrix (S.EvenIndex ⊕ S.OddIndex) (S.EvenIndex ⊕ S.OddIndex) ℂ) *
        fromBlocks 0 (S.halfClifford v)ᴴ (S.halfClifford v) 0 = (q v : ℂ) • 1 := fun v => by
    rw [← clifford_submatrix, submatrix_mul_equiv, S.clifford_mul_self, submatrix_smul,
      Pi.smul_apply, Pi.smul_apply, submatrix_one_equiv]
  have heq : ∀ g v, blockRep S.evenRep S.oddRep g *
      fromBlocks 0 (S.halfClifford v)ᴴ (S.halfClifford v) 0 =
        fromBlocks 0 (S.halfClifford (g • v))ᴴ (S.halfClifford (g • v)) 0 *
          blockRep S.evenRep S.oddRep g := fun g v => by
    rw [← rep_submatrix_eq, ← clifford_submatrix, ← clifford_submatrix, submatrix_mul_equiv,
      submatrix_mul_equiv, S.rep_clifford]
  refine ⟨S.continuous_clifford.matrix_submatrix _ _, S.continuous_form, S.form_nonneg, ?_,
    fun v => ?_, fun v => ?_, fun g v => ?_, S.form_smul⟩
  · rw [coclosedCompact_eq_cocompact]
    exact S.tendsto_form
  · have h := hsq v
    rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, fromBlocks_inj] at h
    simpa using h.1
  · have h := hsq v
    rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, fromBlocks_inj] at h
    simpa using h.2.2.2
  · have h := heq g v
    rw [blockRep_apply, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h
    simpa using h.2.2.1

end SpinorModule

section Values

variable {G V : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace V] [T2Space V]
  [MulAction G V] [ContinuousSMul G V]

variable (G) in
/-- The frame of no twisting over a point given by the identity. -/
def unitFrame (v : V) : (trivialProjectiveRep G ℂ).Frames V :=
  (v, Frame.one)

omit [TopologicalSpace G] [T2Space V] [MulAction G V] [ContinuousSMul G V] in
/-- The frames given by the identity depend continuously on the point. -/
theorem continuous_unitFrame : Continuous (unitFrame G (V := V)) :=
  continuous_id.prodMk continuous_const

/-- A section of no twisting tends to zero at infinity. -/
theorem tendsto_scalarOf_section (s : (trivialTwisting G V ℂ).sectionAlgebra) :
    Tendsto (fun v => CompactOperatorBundle.scalarOf (s.1 (unitFrame G v)))
      (coclosedCompact V) (𝓝 0) := by
  rw [coclosedCompact_eq_cocompact, tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK, hout⟩ := s.2.2.2.2 ε hε
  refine mem_cocompact.2 ⟨K, hK, fun v hv => ?_⟩
  rw [Set.mem_ofPred_eq, dist_zero_right, norm_norm]
  refine lt_of_le_of_lt ?_ (hout (unitFrame G v) hv)
  exact ((s.1 (unitFrame G v)).le_opNorm (1 : ℂ)).trans (by rw [norm_one, mul_one])

/-- The function of a section of no twisting with a unit adjoined. -/
def scalarValuesFun (a : Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra) :
    C(OnePoint V, ℂ) :=
  OnePoint.continuousMapMk
    ⟨fun v => (trivialTwisting G V ℂ).valueAt (unitFrame G v) a, by
      simp only [CompactOperatorBundle.valueAt_apply]
      exact continuous_const.add ((continuous_id.clm_apply continuous_const).comp
        (a.snd.2.1.comp continuous_unitFrame))⟩
    a.fst (by
      simp only [CompactOperatorBundle.valueAt_apply]
      have h := (tendsto_scalarOf_section a.snd).const_add a.fst
      rwa [add_zero] at h)

variable (G V) in
/-- The functions on the one-point compactification of the sections of no twisting with a unit
adjoined. -/
def scalarValues :
    Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra →ₐ[ℂ] C(OnePoint V, ℂ) where
  toFun := scalarValuesFun
  map_one' := ContinuousMap.ext fun z => by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe v => exact map_one ((trivialTwisting G V ℂ).valueAt (unitFrame G v))
  map_mul' a b := ContinuousMap.ext fun z => by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe v => exact map_mul ((trivialTwisting G V ℂ).valueAt (unitFrame G v)) a b
  map_zero' := ContinuousMap.ext fun z => by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe v => exact map_zero ((trivialTwisting G V ℂ).valueAt (unitFrame G v))
  map_add' a b := ContinuousMap.ext fun z => by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe v => exact map_add ((trivialTwisting G V ℂ).valueAt (unitFrame G v)) a b
  commutes' c := ContinuousMap.ext fun z => by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe v => exact AlgHom.commutes ((trivialTwisting G V ℂ).valueAt (unitFrame G v)) c

/-- The function at a finite point. -/
theorem scalarValues_coe (a : Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra) (v : V) :
    scalarValues G V a (v : OnePoint V) =
      CompactOperatorBundle.scalarOf (SpinorModule.evalAt (unitFrame G v) a) := by
  change (trivialTwisting G V ℂ).valueAt (unitFrame G v) a = _
  simp [CompactOperatorBundle.valueAt, SpinorModule.evalAt, Unitization.lift_apply]
  rfl

/-- The function at infinity is the scalar part. -/
theorem scalarValues_infty (a : Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra) :
    scalarValues G V a (∞ : OnePoint V) = a.fst := rfl

/-- The functions of the sections commute with the actions. -/
theorem scalarValues_action (g : G)
    (a : Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra) :
    scalarValues G V ((trivialTwisting G V ℂ).action g a) =
      onePointAction V (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) g (scalarValues G V a) := by
  refine ContinuousMap.ext fun z => ?_
  induction z using OnePoint.rec with
  | infty =>
    change _ = scalarValues G V a ∞
    simp [scalarValues_infty, CompactOperatorBundle.action]
  | coe v =>
    change _ = scalarValues G V a ((g⁻¹ • v : V) : OnePoint V)
    have h : g⁻¹ • unitFrame G v = unitFrame G (g⁻¹ • v) := smul_trivialTwisting g⁻¹ _
    simp [scalarValues_coe, SpinorModule.evalAt, Unitization.lift_apply,
      CompactOperatorBundle.action, CompactOperatorBundle.translate, h]

end Values

namespace SpinorModule

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [T2Space V] [MulAction G V] [ContinuousSMul G V] {q : V → ℝ}
  (S : SpinorModule G V q)

omit [T2Space V] [ContinuousSMul G V] in
/-- The odd projection in the blocks of the parts. -/
theorem oddProj_submatrix :
    S.oddProj.submatrix S.partEquiv S.partEquiv = fromBlocks 0 0 0 1 := by
  rw [oddProj, submatrix_diagonal_equiv, ← diagonal_zero, ← diagonal_one, fromBlocks_diagonal]
  congr 1
  funext a
  rcases a with a | a <;> simp [a.2]

omit [T2Space V] [ContinuousSMul G V] in
/-- The graph projection in the blocks of the parts. -/
theorem graphProj_submatrix (v : V) :
    (S.graphProj v).submatrix S.partEquiv S.partEquiv = IsProperSymbol.graphValue S.halfClifford q v := by
  have he : S.evenProj.submatrix S.partEquiv S.partEquiv = fromBlocks 1 0 0 0 := by
    rw [evenProj, submatrix_diagonal_equiv, ← diagonal_zero, ← diagonal_one, fromBlocks_diagonal]
    congr 1
    funext a
    rcases a with a | a <;> simp [a.2]
  simp only [graphProj, IsProperSymbol.graphValue, submatrix_smul, submatrix_add, Pi.smul_apply, Pi.add_apply,
    he, oddProj_submatrix, clifford_submatrix, fromBlocks_smul, fromBlocks_add]
  simp

/-- The functions of the sections take the matrix of the graph projection to the graph projection
of the symbol. -/
theorem graphMatrix_submatrix :
    (S.graphMatrix.map (scalarValues G V)).submatrix S.partEquiv S.partEquiv =
      S.isProperSymbol.graphProjection := by
  refine Matrix.ext fun a b => ContinuousMap.ext fun z => ?_
  induction z using OnePoint.rec with
  | infty =>
    change scalarValues G V (S.graphMatrix (S.partEquiv a) (S.partEquiv b)) ∞ = _
    rw [scalarValues_infty, IsProperSymbol.graphProjection_infty, ← oddProj_submatrix,
      ← graphMatrix_map_fst]
    rfl
  | coe v =>
    change scalarValues G V (S.graphMatrix (S.partEquiv a) (S.partEquiv b)) (v : OnePoint V) = _
    rw [scalarValues_coe, IsProperSymbol.graphProjection_coe, ← graphProj_submatrix]
    exact (congrArg CompactOperatorBundle.scalarOf
      (congrFun (congrFun (S.graphMatrix_map_evalAt (unitFrame G v)) (S.partEquiv a))
        (S.partEquiv b))).trans (AlgHom.commutes _ _)

/-- The functions of the sections take the matrix of the odd projection to a block projection. -/
theorem oddMatrix_submatrix :
    (S.oddIdempotent.matrix.map (scalarValues G V)).submatrix S.partEquiv S.partEquiv =
      fromBlocks 0 0 0 1 := by
  have h : S.oddIdempotent.matrix.map (scalarValues G V) =
      S.oddProj.map (algebraMap ℂ C(OnePoint V, ℂ)) :=
    Matrix.ext fun i j => (scalarValues G V).commutes (S.oddProj i j)
  refine (congrArg (fun M => Matrix.submatrix M S.partEquiv S.partEquiv) h).trans ?_
  rw [submatrix_map, oddProj_submatrix, fromBlocks_map]
  simp [Matrix.map_zero, Matrix.map_one]

/-- The functions of the sections take the Thom class to the class of the symbol. -/
theorem map_thomClass :
    equivariantK0.map (scalarValues G V) scalarValues_action S.thomClass =
      S.isProperSymbol.symbolClass S.continuous_evenRep S.continuous_oddRep := by
  have hrep : (fun g => (S.rep g).submatrix S.partEquiv S.partEquiv) =
      fun g => blockRep S.evenRep S.oddRep g := funext fun g => S.rep_submatrix_eq g
  rw [thomClass, map_sub, ← idemClass_matrix S.graphIdempotent,
    ← idemClass_matrix S.oddIdempotent, IsProperSymbol.symbolClass]
  refine congrArg₂ (· - ·) ((map_idemClass _ _ _ _ _).trans ?_) ((map_idemClass _ _ _ _ _).trans ?_)
  · refine idemClass_congr _ _ _ _ _ _ ?_
    have h := idemEquiv_submatrix S.partEquiv
      (isIdempotentElem_map_algHom S.graphIdempotent.isIdempotentElem (scalarValues G V))
      (Intertwines.map_algHom S.graphIdempotent.equivariant (scalarValues G V) scalarValues_action)
    erw [S.graphMatrix_submatrix, hrep] at h
    exact h
  · refine idemClass_congr _ _ _ _ _ _ ?_
    have he : IsIdempotentElem (S.oddIdempotent.matrix.map (scalarValues G V)) :=
      isIdempotentElem_map_algHom S.oddIdempotent.isIdempotentElem (scalarValues G V)
    have h := idemEquiv_submatrix S.partEquiv he
      (Intertwines.map_algHom S.oddIdempotent.equivariant (scalarValues G V) scalarValues_action)
    have hswap := (idemEquiv_swap (ρ := S.evenRep) (π := S.oddRep)
      (σ := onePointAction V (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
      (e := (0 : Matrix S.EvenIndex S.EvenIndex C(OnePoint V, ℂ))) IsIdempotentElem.zero
      intertwines_zero
      (IsIdempotentElem.one : IsIdempotentElem (1 : Matrix S.OddIndex S.OddIndex C(OnePoint V, ℂ)))
      intertwines_one)
    erw [S.oddMatrix_submatrix, hrep] at h
    exact h.trans he IsIdempotentElem.one (hswap.trans
      (isIdempotentElem_fromBlocks IsIdempotentElem.zero IsIdempotentElem.one)
      IsIdempotentElem.one (idemEquiv_fromBlocks_zero IsIdempotentElem.one intertwines_one))

end SpinorModule

end KTheory

end
