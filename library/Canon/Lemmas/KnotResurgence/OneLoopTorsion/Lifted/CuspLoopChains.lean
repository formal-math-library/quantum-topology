/-
The chains and classes in the spine of the universal covering of normal loops on the cusps.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.SpineBlocks
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.TetLifts
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.LoopTranslation
import Mathlib.Topology.Subpath

/-!
# Normal loops in the spine

A normal loop crosses sides, so it gives a product of loops through sides and a chain of lifted
edges of the spine. Tensored with the nilpotent vector of its vertex the chain is the chain of the
flux of the loop, and the product is the class of any path that realises the loop.

* `TuraevViro.GluedTetrahedra.loopElement`, `crossingChain`: the product and the chain.
* `TuraevViro.GluedTetrahedra.spineMatrix_mulVec_crossingChain`: its boundary.
* `TuraevViro.GluedTetrahedra.Decoration.blockVec_crossingChain`: the chain of the flux.
* `TuraevViro.GluedTetrahedra.exists_loopElement_eq`: the class of a realisation.
-/

noncomputable section

open Finset Matrix Equiv Torsion Hyperbolic Hyperbolic.Spinor Fin.NatCast
open scoped Classical unitInterval MatrixGroups

attribute [-simp] CategoryTheory.End.mul_def CategoryTheory.End.one_def

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {x₀ : M}
  (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) (L : T.CuspLoop)

/-- The product of the loops through the sides left by the first steps of a loop. -/
def loopElement : ℕ → FundamentalGroup M x₀
  | 0 => 1
  | i + 1 => T.sideLoop γ (L.step (i : Fin (L.n + 1))).1 ((L.step (i : Fin (L.n + 1))).2 3) *
      loopElement i

/-- The lifted edge of the spine crossed by a step of a loop. -/
def crossingStep (i : ℕ) : T.SpineCell 1 → LoopRing x₀ :=
  let side := T.side.symm ((L.step (i : Fin (L.n + 1))).1, (L.step (i : Fin (L.n + 1))).2 3)
  if side.2 then spineEdge side.1 (loopElement γ L (i + 1)) (-1)
  else spineEdge side.1 (loopElement γ L i) 1

/-- The lifted edges of the spine crossed by a loop. -/
def crossingChain : T.SpineCell 1 → LoopRing x₀ :=
  ∑ i ∈ range (L.n + 1), crossingStep γ L i

/-- The boundary of a crossing. -/
theorem spineMatrix_mulVec_crossingStep (h : T.IsOrientedIdeal) (i : ℕ) :
    spineMatrix γ h 0 *ᵥ crossingStep γ L i =
      spinePoint (L.step ((i + 1 : ℕ) : Fin (L.n + 1))).1 (loopElement γ L (i + 1)) -
        spinePoint (L.step (i : Fin (L.n + 1))).1 (loopElement γ L i) := by
  set s := L.step (i : Fin (L.n + 1)) with hs
  have hn : (L.step ((i + 1 : ℕ) : Fin (L.n + 1))).1 = (T.neighbourSide s.1 (s.2 3)).1 := by
    rw [Nat.cast_succ]
    exact congrArg Prod.fst (L.tet_step_succ _)
  obtain ⟨f, b, hf⟩ := T.exists_side_eq (s.1, s.2 3)
  have h1 : (T.side (f, b)).1 = s.1 := by rw [hf]
  have h2 : (T.side (f, b)).2 = s.2 3 := by rw [hf]
  have hsymm : T.side.symm (s.1, s.2 3) = (f, b) := by rw [← hf, Equiv.symm_apply_apply]
  have hl : loopElement γ L (i + 1) = T.sideLoop γ s.1 (s.2 3) * loopElement γ L i := rfl
  rw [← h1, ← h2] at hl hn
  cases b <;>
    simp only [crossingStep, ← hs, hsymm, Bool.false_eq_true, if_false, if_true] <;>
    rw [spineMatrix_mulVec_spineEdge, hn, ← h1]
  · rw [T.neighbourSide_side_false, one_smul, hl, T.sideLoop_side_false]
  · rw [T.neighbourSide_side_true, hl, T.sideLoop_side_true, mul_inv_cancel_left, neg_one_smul,
      neg_sub]

/-- **The boundary of the chain of a loop.** -/
theorem spineMatrix_mulVec_crossingChain (h : T.IsOrientedIdeal) :
    spineMatrix γ h 0 *ᵥ crossingChain γ L =
      Pi.single (L.step 0).1 (MonoidAlgebra.single (loopElement γ L (L.n + 1)) 1 - 1) := by
  rw [crossingChain, mulVec_sum, sum_congr rfl fun i _ => spineMatrix_mulVec_crossingStep γ L h i,
    sum_range_sub (fun i => spinePoint (L.step (i : Fin (L.n + 1))).1 (loopElement γ L i))]
  rw [Fin.natCast_self, Nat.cast_zero, spinePoint, spinePoint,
    show loopElement γ L 0 = 1 from rfl, ← MonoidAlgebra.one_def]
  exact (Pi.single_sub _ _ _).symm

namespace Decoration

variable (D : T.Decoration) {R : FundamentalGroup M x₀ →* Matrix (Fin 3) (Fin 3) ℂ}
  (hA : ∀ t b, D.adTrans t b = R (T.sideLoop γ t b))
include hA

/-- The product acts by the product of the transitions. -/
theorem map_loopElement (i : ℕ) :
    R (loopElement γ L i) = adjointMatrixHom (D.loopTrans L i) := by
  induction i with
  | zero => rw [loopElement, loopTrans, map_one, map_one]
  | succ i ih =>
    rw [loopElement, loopTrans, map_mul, map_mul, ← ih, ← hA]
    rfl

/-- The vectors of the vertices along a loop. -/
theorem map_loopElement_mulVec (i : ℕ) :
    R (loopElement γ L i) *ᵥ sqVec (D.v (L.step 0).1 ((L.step 0).2 0)) =
      sqVec (D.v (L.step (i : Fin (L.n + 1))).1 ((L.step (i : Fin (L.n + 1))).2 0)) := by
  obtain ⟨s, hs, e⟩ := D.exists_sign_loopTrans L i
  rw [D.map_loopElement γ L hA, adjoint_sqVec, e]
  rcases hs with rfl | rfl
  · rw [one_smul]
  · funext j
    fin_cases j <;> simp [sqVec]

/-- **The chain of a loop is that of its flux.** -/
theorem blockVec_crossingChain :
    blockVec (representationBlocks R) (crossingChain γ L)
        (sqVec (D.v (L.step 0).1 ((L.step 0).2 0))) =
      fun q => D.faceVec (T.complexFlux (loopFlux L)) q.1 q.2 := by
  funext ⟨f, l⟩
  set st : Fin (L.n + 1) → T.Tet × Perm (Fin 4) := L.step
  let W : Fin (L.n + 1) → ℂ := fun i => sqVec (D.v (st i).1 ((st i).2 0)) l
  let out : Bool → Fin (L.n + 1) → ℂ := fun b i =>
    if (T.side.symm ((st i).1, (st i).2 3)) = (f, b) then 1 else 0
  have hin : ∀ i,
      (if (T.side (f, false)) = ((st (i + 1)).1, (st (i + 1)).2 2) then (1 : ℂ) else 0) =
      out true i := by
    intro i
    refine if_congr ?_ rfl rfl
    rw [show ((st (i + 1)).1, (st (i + 1)).2 2) = _ from L.tet_step_succ i, neighbourSide,
      T.side.apply_eq_iff_eq]
    simp only [st]
    obtain ⟨g, b⟩ := T.side.symm ((L.step i).1, (L.step i).2 3)
    cases b <;> simp [eq_comm]
  have hstep : ∀ i : Fin (L.n + 1), blockVec (representationBlocks R) (crossingStep γ L i)
      (sqVec (D.v (L.step 0).1 ((L.step 0).2 0))) (f, l) =
      out false i * W i - out true i * W (i + 1) := by
    intro i
    have e0 := D.map_loopElement_mulVec γ L hA i
    have e1 := D.map_loopElement_mulVec γ L hA ((i : ℕ) + 1)
    rw [Nat.cast_succ, Fin.cast_val_eq_self] at e1
    rw [Fin.cast_val_eq_self] at e0
    simp only [crossingStep, Fin.cast_val_eq_self, out, W, st]
    obtain ⟨g, b⟩ := T.side.symm ((L.step i).1, (L.step i).2 3)
    cases b <;>
      simp only [Bool.false_eq_true, if_false, if_true, spineEdge, blockVec_single,
        representationBlocks_single_mulVec, e0, e1, Int.cast_one, one_smul, Int.cast_neg,
        Prod.mk.injEq, and_true, and_false, eq_comm (a := f)] <;>
      split_ifs <;> simp_all
  rw [crossingChain, blockVec_sum, Finset.sum_apply, sum_range, sum_congr rfl fun i _ => hstep i,
    sum_sub_distrib]
  have hflux : D.faceVec (T.complexFlux (loopFlux L)) f l =
      ∑ i, ((if (T.side (f, false)) = ((st i).1, (st i).2 3) then (1 : ℂ) else 0) * W i -
        (if (T.side (f, false)) = ((st i).1, (st i).2 2) then (1 : ℂ) else 0) * W i) := by
    simp only [faceVec, complexFlux, loopFlux, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Int.cast_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    by_cases ht : (st i).1 = (T.side (f, false)).1
    · rw [Finset.sum_eq_single ((st i).2 0)
        (fun a _ ha => by rw [if_neg fun c => ha c.2.symm]; simp)
        (fun hn => absurd (mem_univ _) hn), if_pos ⟨ht, rfl⟩]
      simp only [W, ← ht, Prod.ext_iff, true_and, eq_comm (b := (T.side (f, false)).2)]
      push_cast
      ring
    · rw [if_neg fun c => ht (congrArg Prod.fst c).symm,
        if_neg fun c => ht (congrArg Prod.fst c).symm]
      simp [st, ht]
  rw [hflux, sum_sub_distrib, ← Equiv.sum_comp (Equiv.addRight (1 : Fin (L.n + 1)))
    (fun i => (if (T.side (f, false)) = ((st i).1, (st i).2 2) then (1 : ℂ) else 0) * W i)]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    simp only [out, Equiv.symm_apply_eq, eq_comm (a := T.side (f, false))]
  · refine sum_congr rfl fun i _ => ?_
    rw [Equiv.coe_addRight, hin]

end Decoration

/-- The chart of the class of a chart, at a point given by its image. -/
theorem chartLabel_chartClass_cast (t : T.Tet) (g : FundamentalGroup M x₀)
    (p : truncatedTetrahedron (T.ideal t)) {y : M} (h : T.tetMap t p = y) :
    T.chartLabel γ ((T.chartClass γ t g p).cast rfl h.symm) t p h = g := by
  subst h
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  exact T.chartLabel_chartClass γ t g p

/-- Along a path in one tetrahedron the element of a chart stays. -/
theorem chartLabel_trans_mk {t : T.Tet} {a b : truncatedTetrahedron (T.ideal t)} (P : Path a b)
    {y y' : M} (r : Path y y') (hr : ∀ s, r s = T.tetMap t (P s)) (ha : T.tetMap t a = y)
    (hb : T.tetMap t b = y') (c : Path.Homotopic.Quotient x₀ y) :
    T.chartLabel γ (c.trans (.mk r)) t b hb = T.chartLabel γ c t a ha := by
  subst ha hb
  obtain rfl : r = P.map (T.tetMap t).continuous := Path.ext (funext hr)
  have key : (Path.Homotopic.Quotient.mk (P.map (T.tetMap t).continuous)).trans
      (T.centreClass t b) = T.centreClass t a :=
    (congrArg Path.Homotopic.Quotient.mk (Path.map_trans P _ (T.tetMap t).continuous)).symm.trans
      (Path.Homotopic.Quotient.eq.2 (T.homotopic_map_tetMap t _ _))
  simp only [chartLabel, Path.Homotopic.Quotient.cast_rfl_rfl,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk _), key]

/-- The point at a parameter of the segment of a step, in its tetrahedron. -/
def stepPoint (x : T.Tet × Perm (Fin 4)) (s : I) : truncatedTetrahedron (T.ideal x.1) :=
  ⟨CuspLoop.segmentPoint x.2 s, CuspLoop.segmentPoint_mem _ s _⟩

/-- The segment of a step. -/
def stepPath (x : T.Tet × Perm (Fin 4)) : Path (stepPoint x 0) (stepPoint x 1) where
  toFun := stepPoint x
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun a => by
    simp only [CuspLoop.segmentPoint, Function.comp_apply]
    generalize x.2.symm a = b
    fin_cases b <;> simp <;> fun_prop) _
  source' := rfl
  target' := rfl

/-- A segment of a step runs at height `2 / 3` of its vertex. -/
theorem stepPoint_apply (x : T.Tet × Perm (Fin 4)) (s : I) :
    (stepPoint x s : Fin 4 → ℝ) (x.2 0) = 2 / 3 := by
  simp [stepPoint, CuspLoop.segmentPoint]

/-- **From step to step the element of a chart is multiplied by the loop through the side.** -/
theorem chartLabel_stepPoint_succ {x x' : T.Tet × Perm (Fin 4)}
    (h1 : (x'.1, x'.2 2) = T.neighbourSide x.1 (x.2 3))
    (h0 : x'.2 0 = T.gluingPerm x.1 (x.2 3) (x.2 0)) {y : M}
    (c : Path.Homotopic.Quotient x₀ y) (h : T.tetMap x.1 (stepPoint x 1) = y)
    (h' : T.tetMap x'.1 (stepPoint x' 0) = y) :
    T.chartLabel γ c x'.1 (stepPoint x' 0) h' =
      T.sideLoop γ x.1 (x.2 3) * T.chartLabel γ c x.1 (stepPoint x 1) h := by
  obtain ⟨t, π⟩ := x
  obtain ⟨t', π'⟩ := x'
  obtain ⟨rfl, e2⟩ := Prod.ext_iff.1 h1
  simp only at e2 h0
  refine T.chartLabel_neighbourSide γ c t (π 3) _ _
    (by simp [stepPoint, CuspLoop.segmentPoint]) ?_ h h'
  have hg2 : π' 2 = T.gluingPerm t (π 3) (π 3) := by rw [gluingPerm_apply_self]; exact e2
  have key : ∀ τ : Perm (Fin 4), τ 0 = 0 → τ 2 = 3 → ∀ a,
      (a = 0 ↔ τ a = 0) ∧ (a = 2 ↔ τ a = 3) := by decide +kernel
  funext c'
  obtain ⟨a, rfl⟩ := π'.surjective c'
  simp only [stepPoint, CuspLoop.segmentPoint, Function.comp_apply, Equiv.symm_apply_apply]
  have hτ := key ((T.gluingPerm t (π 3) * π)⁻¹ * π')
    (by simp [Perm.mul_apply, h0, Perm.inv_def])
    (by simp [Perm.mul_apply, hg2, Perm.inv_def]) a
  rw [show π.symm ((T.gluingPerm t (π 3)).symm (π' a)) =
    ((T.gluingPerm t (π 3) * π)⁻¹ * π') a from rfl]
  revert hτ
  generalize ((T.gluingPerm t (π 3) * π)⁻¹ * π') a = b
  intro hτ
  fin_cases a <;> fin_cases b <;> simp_all

/-- **The product of a loop is the class of a realisation.** -/
theorem exists_loopElement_eq {x : M} {q : Path x x} (hq : L.IsRealization q) :
    ∃ (p₀ : truncatedTetrahedron (T.ideal (L.step 0).1))
      (hp₀ : T.tetMap (L.step 0).1 p₀ = x),
      (p₀ : Fin 4 → ℝ) ((L.step 0).2 0) = 2 / 3 ∧
      loopElement γ L (L.n + 1) = FundamentalGroup.fromPath
        (((T.chartClass γ (L.step 0).1 1 p₀).cast rfl hp₀.symm).trans
          ((Path.Homotopic.Quotient.mk q).trans
            ((T.chartClass γ (L.step 0).1 1 p₀).cast rfl hp₀.symm).symm)) := by
  let τ : ℕ → I := fun i => Set.projIcc 0 1 zero_le_one ((i : ℝ) / (L.n + 1))
  have hseg : ∀ i ≤ L.n, ∀ s : I, q (Set.Icc.convexComb (τ i) (τ (i + 1)) s) =
      T.tetMap _ (stepPoint (L.step (i : Fin (L.n + 1))) s) := fun i hi s => by
    refine Eq.trans ?_ (hq (i : Fin (L.n + 1)) s)
    rw [Fin.val_cast_of_lt (Nat.lt_succ_of_le hi)]
    have hn : (i : ℝ) + 1 ≤ L.n + 1 := by exact_mod_cast Nat.succ_le_succ hi
    have hτ : ∀ j : ℕ, (j : ℝ) ≤ L.n + 1 → (τ j : ℝ) = j / (L.n + 1) := fun j hj => by
      simp only [τ]
      rw [Set.projIcc_of_mem zero_le_one ⟨by positivity,
        (div_le_one (by positivity)).2 hj⟩]
    rw [← Path.extend_extends']
    congr 1
    simp only [Set.Icc.convexComb]
    rw [hτ i (by linarith), hτ (i + 1) (by push_cast; linarith)]
    push_cast
    ring
  have hτ0 : q (τ 0) = x := by
    rw [show τ 0 = 0 by simp [τ]]
    exact q.source
  have hp₀ : T.tetMap (L.step 0).1 (stepPoint (L.step 0) 0) = x := by
    have e := hseg 0 (Nat.zero_le _) 0
    rw [Set.Icc.convexComb_zero, hτ0, Nat.cast_zero] at e
    exact e.symm
  set c := (T.chartClass γ (L.step 0).1 1 (stepPoint (L.step 0) 0)).cast rfl hp₀.symm
  refine ⟨stepPoint (L.step 0) 0, hp₀, stepPoint_apply _ _, ?_⟩
  let d : ∀ i, Path.Homotopic.Quotient x₀ (q (τ i)) := fun i =>
    (c.cast rfl hτ0).trans (.mk (q.subpath (τ 0) (τ i)))
  have hmain : ∀ i, i ≤ L.n → ∀ h : T.tetMap _ (stepPoint (L.step (i : Fin (L.n + 1))) 0) =
      q (τ i), T.chartLabel γ (d i) _ _ h = loopElement γ L i ∧
      ∀ h' : T.tetMap _ (stepPoint (L.step ((i + 1 : ℕ) : Fin (L.n + 1))) 0) = q (τ (i + 1)),
        T.chartLabel γ (d (i + 1)) _ _ h' = loopElement γ L (i + 1) := by
    intro i
    have hnext : ∀ i ≤ L.n, ∀ h : T.tetMap _ (stepPoint (L.step (i : Fin (L.n + 1))) 0) = q (τ i),
        T.chartLabel γ (d i) _ _ h = loopElement γ L i →
        ∀ h' : T.tetMap _ (stepPoint (L.step ((i + 1 : ℕ) : Fin (L.n + 1))) 0) = q (τ (i + 1)),
          T.chartLabel γ (d (i + 1)) _ _ h' = loopElement γ L (i + 1) := by
      intro i hi h hl h'
      have h1 : T.tetMap _ (stepPoint (L.step (i : Fin (L.n + 1))) 1) = q (τ (i + 1)) := by
        rw [← hseg i hi 1, Set.Icc.convexComb_one]
      have hd : d (i + 1) = (d i).trans (.mk (q.subpath (τ i) (τ (i + 1)))) := by
        simp only [d, Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans]
        rw [Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.subpathTransSubpath q _ _ _⟩]
      rw [chartLabel_stepPoint_succ γ (x := L.step (i : Fin (L.n + 1)))
        (by rw [Nat.cast_succ]; exact L.tet_step_succ _)
        (by rw [Nat.cast_succ]; exact L.vertex_step_succ _) (d (i + 1)) h1 h', hd,
        chartLabel_trans_mk γ (stepPath (L.step (i : Fin (L.n + 1)))) _ (fun s => hseg i hi s) h h1,
        hl]
      rfl
    induction i with
    | zero =>
      intro hi h
      have h0 : T.chartLabel γ (d 0) _ _ h = loopElement γ L 0 := by
        simp only [d, c, Path.subpath_self, Path.Homotopic.Quotient.mk_refl,
          Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.cast_cast]
        exact chartLabel_chartClass_cast γ _ _ _ h
      exact ⟨h0, hnext 0 hi h h0⟩
    | succ i ih =>
      intro hi h
      have hh : T.tetMap _ (stepPoint (L.step (i : Fin (L.n + 1))) 0) = q (τ i) := by
        rw [← hseg i (by omega) 0, Set.Icc.convexComb_zero]
      exact ⟨(ih (by omega) hh).2 h, hnext (i + 1) hi h ((ih (by omega) hh).2 h)⟩
  have hτ1 : τ (L.n + 1) = 1 := Set.projIcc_of_right_le zero_le_one (by
    push_cast
    rw [div_self (by positivity)])
  have hlast := (hmain L.n le_rfl (by rw [← hseg L.n le_rfl 0, Set.Icc.convexComb_zero])).2
  rw [Fin.natCast_self] at hlast
  have h' : T.tetMap _ (stepPoint (L.step 0) 0) = q (τ (L.n + 1)) := by
    rw [hp₀, hτ1]
    exact q.target.symm
  rw [← hlast h']
  simp only [d]
  have h0' : τ 0 = 0 := by simp [τ]
  clear hlast hmain d hseg
  revert hτ0 h'
  generalize τ 0 = u at h0' ⊢
  generalize τ (L.n + 1) = v at hτ1 ⊢
  subst h0' hτ1
  intro hτ0 h'
  rw [Path.subpath_zero_one]
  have hG : ∀ {a b : M} (ha : a = x) (hb : b = x) (h : T.tetMap (L.step 0).1
      (stepPoint (L.step 0) 0) = b),
      T.chartLabel γ ((c.cast rfl ha).trans ((Path.Homotopic.Quotient.mk q).cast ha hb))
        _ _ h = FundamentalGroup.fromPath
          (c.trans ((Path.Homotopic.Quotient.mk q).trans c.symm)) := by
    intro a b ha hb h
    subst ha hb
    rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl]
    have e := T.chartLabel_trans γ (FundamentalGroup.fromPath
      (c.trans ((Path.Homotopic.Quotient.mk q).trans c.symm))) c _ _ h
    rw [chartLabel_chartClass_cast, one_mul] at e
    rw [← e]
    simp [FundamentalGroup.toPath, FundamentalGroup.fromPath,
      Path.Homotopic.Quotient.trans_assoc]
  exact hG q.source q.target h'

/-- All points of a realisation are on the torus of the loop. -/
theorem mem_cuspTorus_of_isRealization {x : M} {q : Path x x} (hq : L.IsRealization q) (s : I) :
    q s ∈ T.cuspTorus (T.cuspAt (L.step 0).1 ((L.step 0).2 0)) := by
  have h0 : (0 : ℝ) < L.n + 1 := by positivity
  set r : ℝ := (s : ℝ) * (L.n + 1) with hr
  set i : ℕ := min L.n ⌊r⌋₊ with hi
  have hr0 : 0 ≤ r := mul_nonneg s.2.1 h0.le
  have hr1 : r ≤ L.n + 1 := mul_le_of_le_one_left h0.le s.2.2
  have hu : r - i ∈ Set.Icc (0 : ℝ) 1 := by
    rcases le_total L.n ⌊r⌋₊ with hle | hle
    · rw [hi, min_eq_left hle]
      have := (Nat.le_floor_iff hr0).1 hle
      exact ⟨by linarith, by linarith⟩
    · rw [hi, min_eq_right hle]
      exact ⟨by linarith [Nat.floor_le hr0], by linarith [Nat.lt_floor_add_one r]⟩
  have e := hq ⟨i, Nat.lt_succ_of_le (min_le_left _ _)⟩ ⟨r - i, hu⟩
  simp only [add_sub_cancel] at e
  rw [← Path.extend_extends' q s, show (s : ℝ) = r / (L.n + 1) by rw [hr]; field_simp, e,
    ← cuspAt_step L ⟨i, Nat.lt_succ_of_le (min_le_left _ _)⟩]
  exact ⟨_, _, _, L.ideal_step _, rfl, stepPoint_apply (L.step _) _, rfl⟩

end TuraevViro.GluedTetrahedra

end
