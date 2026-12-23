/-
A Lie algebra of finite rank with Chevalley generators forces a Cartan datum of finite type.
-/
import Canon.Lemmas.Lie.BasisRootBase
import Canon.Lemmas.Lie.Split.Weight
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Chevalley generators in finite rank force finite type

Let `b` be Chevalley generators (a `LieAlgebra.Basis` of Mathlib) of a Lie algebra with the Cartan
matrix of a Cartan datum `C`.

* `LieAlgebra.Basis.isFiniteType_of_field`: over a field of characteristic zero, if the Lie
  algebra has finite dimension, `C` is of finite type.  The form `tr (ad x * ad y)` is
  positive definite on the rational span of the `h j`, and is there a symmetrization of the
  Cartan matrix.
* `LieAlgebra.Basis.tmul_h_ne_zero`: over a commutative ring `k` and for a field `F` over `k` of
  characteristic zero, no `h i` of a finite free Lie algebra vanishes in `F ⊗ g`.
* `LieAlgebra.Basis.baseChangeField`: so the generators give Chevalley generators of `F ⊗ g`.
* `LieAlgebra.Basis.isFiniteType`: over a nonzero commutative `ℚ`-algebra, if the Lie algebra is
  finite free, `C` is of finite type.
-/

open QuantumGroup
open scoped TensorProduct

namespace LieAlgebra.Basis

section Field

variable {ι K L : Type*} [Fintype ι] [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} (b : Basis ι H)

/-- The trace form on the `h j` is the sum over the weights of the products of their values. -/
theorem traceForm_h_h (i j : ι) :
    LieModule.traceForm K L L (b.h i) (b.h j) =
      ∑ β ∈ b.finite_setOf_weightSpace_ne_bot.toFinset,
        (Module.finrank K (b.weightSpace β) : K) *
          ((∑ l, β l * b.A l i : ℤ) * (∑ l, β l * b.A l j : ℤ)) := by
  classical
  have hint : DirectSum.IsInternal b.weightSpace :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top b.iSupIndep_weightSpace
      b.iSup_weightSpace
  have hmap : ∀ β, Set.MapsTo (LieAlgebra.ad K L (b.h i) ∘ₗ LieAlgebra.ad K L (b.h j))
      (b.weightSpace β) (b.weightSpace β) := fun β x hx => by
    have h : ∀ l, ∀ y ∈ b.weightSpace β, ⁅b.h l, y⁆ ∈ b.weightSpace β := fun l y hy => by
      rw [b.mem_weightSpace_iff.1 hy l]
      exact zsmul_mem hy _
    exact h i _ (h j _ hx)
  rw [LieModule.traceForm_apply_apply]
  change LinearMap.trace K L (LieAlgebra.ad K L (b.h i) ∘ₗ LieAlgebra.ad K L (b.h j)) = _
  rw [LinearMap.trace_eq_sum_trace_restrict' hint b.finite_setOf_weightSpace_ne_bot hmap]
  refine Finset.sum_congr rfl fun β _ => ?_
  have h1 : (LieAlgebra.ad K L (b.h i) ∘ₗ LieAlgebra.ad K L (b.h j)).restrict (hmap β) =
      (((∑ l, β l * b.A l i : ℤ) : K) * ((∑ l, β l * b.A l j : ℤ) : K)) •
        (1 : Module.End K (b.weightSpace β)) := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    change ⁅b.h i, ⁅b.h j, (x : L)⁆⁆ = _
    rw [b.mem_weightSpace_iff.1 x.2 j, lie_zsmul, b.mem_weightSpace_iff.1 x.2 i, smul_smul,
      ← Int.cast_smul_eq_zsmul K, Int.cast_mul, mul_comm]
    rfl
  rw [h1, map_smul, LinearMap.trace_one, smul_eq_mul, mul_comm]

/-- Chevalley generators of a Lie algebra of finite dimension over a field of characteristic zero
have a Cartan matrix of finite type: a Cartan datum with that matrix is of finite type. -/
theorem isFiniteType_of_field (C : CartanDatum ι) (hb : ∀ i j, b.A i j = C.cartan j i) :
    C.IsFiniteType := by
  classical
  set S := b.finite_setOf_weightSpace_ne_bot.toFinset
  let s : (ι → ℤ) → ι → ℤ := fun β j => ∑ l, β l * b.A l j
  let m : (ι → ℤ) → ℕ := fun β => Module.finrank K (b.weightSpace β)
  let G : ι → ι → ℤ := fun i j => ∑ β ∈ S, (m β : ℤ) * (s β i * s β j)
  have hG : ∀ i j, LieModule.traceForm K L L (b.h i) (b.h j) = (G i j : K) := fun i j => by
    rw [traceForm_h_h]
    simp [G, m, s, S]
  -- the form is a symmetrization of the Cartan matrix
  have hdiag : ∀ i, b.A i i = 2 := fun i => by rw [hb, C.cartan_diag]
  have hAG : ∀ i j, 2 * G i j = b.A i j * G i i := fun i j => by
    have h : ∀ l, LieModule.traceForm K L L (b.h i) (b.h l) =
        (b.A i l : K) * LieModule.traceForm K L L (b.f i) (b.e i) := fun l => by
      have h1 := b.apply_h_of_lieInvariant (B := LieModule.traceForm K L L)
        (LieModule.traceForm_lieInvariant K L L) i (b.h' l)
      rwa [b.baseSupp_apply_h'] at h1
    have h2 : (2 : K) * (G i j : K) = (b.A i j : K) * (G i i : K) := by
      rw [← hG, ← hG, h j, h i, hdiag i]
      push_cast
      ring
    exact_mod_cast h2
  have hpos : ∀ y : ι → ℝ, y ≠ 0 →
      0 < ∑ β ∈ S, (m β : ℝ) * (∑ j, y j * (s β j : ℝ)) ^ 2 := fun y hy => by
    have hsingle : ∀ i j, s (Pi.single i 1) j = b.A i j := fun i j => by
      simp [s, Pi.single_apply]
    obtain ⟨i, hi⟩ : ∃ i, ∑ j, y j * (b.A i j : ℝ) ≠ 0 := by
      by_contra h
      push Not at h
      refine hy (Matrix.eq_zero_of_mulVec_eq_zero (M := b.A.map (Int.castRingHom ℝ)) ?_ ?_)
      · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
        simpa using b.nondegen.det_ne_zero
      · ext i
        simpa [Matrix.mulVec, dotProduct, mul_comm] using h i
    have hne : b.weightSpace (Pi.single i 1) ≠ ⊥ := fun h =>
      (b.sl2 i).e_ne_zero ((Submodule.eq_bot_iff _).1 h _ (b.e_mem_weightSpace i))
    refine Finset.sum_pos' (fun β _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      ⟨Pi.single i 1, by simpa [S] using hne, mul_pos ?_ ?_⟩
    · exact_mod_cast Nat.pos_of_ne_zero fun h => hne (Submodule.finrank_eq_zero.1 h)
    · have hi' : ∑ j, y j * (s (Pi.single i 1) j : ℝ) ≠ 0 := by simpa only [hsingle] using hi
      positivity
  have hquad : ∀ y : ι → ℝ, ∑ β ∈ S, (m β : ℝ) * (∑ j, y j * (s β j : ℝ)) ^ 2 =
      ∑ i, ∑ j, y i * y j * (G i j : ℝ) := fun y => by
    simp only [sq, Finset.sum_mul, Finset.mul_sum, G, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => by ring
  have hGpos : ∀ i, 0 < G i i := fun i => by
    have h := hpos (Pi.single i 1) (by simp)
    rw [hquad] at h
    simpa [Pi.single_apply] using h
  have hGsymm : ∀ i j, G i j = G j i := fun i j =>
    Finset.sum_congr rfl fun β _ => by ring
  -- rescale the coordinates
  intro v hv
  let w : ι → ℝ := fun i => Real.sqrt ((G i i : ℝ) * C.d i)
  have hwpos : ∀ i, 0 < w i := fun i => Real.sqrt_pos.2
    (mul_pos (Int.cast_pos.2 (hGpos i)) (Nat.cast_pos.2 (C.d_pos i)))
  let y : ι → ℝ := fun i => (C.d i : ℝ) * (v i : ℝ) / w i
  have hy : y ≠ 0 := fun h => hv <| funext fun i => by
    have := congrFun h i
    simpa [y, (hwpos i).ne', (C.d_pos i).ne'] using this
  have hterm : ∀ i j, 2 * (y i * y j * (G i j : ℝ)) =
      ((v i * (C.d i * (C.cartan i j * v j)) : ℤ) : ℝ) := fun i j => by
    have e1 : 2 * G i j = C.cartan j i * G i i := by rw [hAG, hb]
    have e2 : 2 * G i j = C.cartan i j * G j j := by rw [hGsymm, hAG, hb]
    rcases eq_or_ne (C.cartan i j) 0 with hz | hz
    · have hG0 : G i j = 0 := by
        rw [hz, zero_mul] at e2
        omega
      simp [hG0, hz]
    · have key : G i i * C.d i = G j j * C.d j := by
        apply mul_left_cancel₀ hz
        linear_combination G i i * C.symm i j + (-(C.d j : ℤ)) * e1 + (C.d j : ℤ) * e2
      have hw : w i = w j := by
        show Real.sqrt _ = Real.sqrt _
        congr 1
        exact_mod_cast key
      have hsq : w i * w j = (G j j : ℝ) * C.d j := by
        rw [hw]
        exact Real.mul_self_sqrt
          (mul_nonneg (Int.cast_pos.2 (hGpos j)).le (Nat.cast_nonneg _))
      have e2' : (2 : ℝ) * G i j = C.cartan i j * G j j := by exact_mod_cast e2
      have hd : (C.d j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos j).ne'
      have hg : (G j j : ℝ) ≠ 0 := Int.cast_ne_zero.2 (hGpos j).ne'
      simp only [y, div_mul_div_comm, hsq]
      push_cast
      field_simp
      linear_combination (C.d i : ℝ) * v i * v j * e2'
  have h := hpos y hy
  rw [hquad] at h
  have hnorm : (C.rootNorm v : ℝ) = 2 * ∑ i, ∑ j, y i * y j * (G i j : ℝ) := by
    simp only [Finset.mul_sum, hterm]
    simp [CartanDatum.rootNorm, CartanDatum.form, CartanDatum.toWeight, CartanDatum.simpleRoot,
      Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  exact_mod_cast show (0 : ℝ) < (C.rootNorm v : ℝ) by rw [hnorm]; positivity

end Field

section CommRing

variable {ι k g : Type*} [Fintype ι] [CommRing k] [LieRing g] [LieAlgebra k g]
  [Module.Finite k g] [Module.Free k g] {H : LieSubalgebra k g} (b : Basis ι H)
  (F : Type*) [Field F] [CharZero F] [Algebra k F]

/-- No `h i` of a finite free Lie algebra with Chevalley generators vanishes after a change of
rings to a field `F` of characteristic zero: otherwise `det (2 - ad (h i))` would be a scalar
with nonzero image in `F` that kills `e i`, hence `h i`. -/
theorem tmul_h_ne_zero (i : ι) : (1 : F) ⊗ₜ[k] b.h i ≠ 0 := by
  classical
  intro hzero
  have : Nontrivial k := (algebraMap k F).domain_nontrivial
  let c := Module.Free.chooseBasis k g
  have hker : ∀ l, algebraMap k F (c.repr (b.h i) l) = 0 := fun l => by
    simpa [Module.Basis.baseChange_repr_tmul, Algebra.smul_def] using
      congrArg (fun x => (c.baseChange F).repr x l) hzero
  let M := LinearMap.toMatrix c c (LieAlgebra.ad k g (b.h i))
  have hM : (algebraMap k F).mapMatrix M = 0 := by
    ext l l'
    have h1 : ⁅b.h i, c l'⁆ = ∑ a, c.repr (b.h i) a • ⁅c a, c l'⁆ := by
      conv_lhs => rw [← c.sum_repr (b.h i)]
      simp only [sum_lie, smul_lie]
    simp [M, LinearMap.toMatrix_apply, h1, hker]
  let N : Matrix _ _ k := (2 : k) • 1 - M
  have hN : N.mulVec (c.repr (b.e i)) = 0 := by
    have h1 : M.mulVec (c.repr (b.e i)) = c.repr ⁅b.h i, b.e i⁆ :=
      LinearMap.toMatrix_mulVec_repr c c (LieAlgebra.ad k g (b.h i)) (b.e i)
    rw [Matrix.sub_mulVec, h1, Matrix.smul_mulVec, Matrix.one_mulVec, (b.sl2 i).lie_h_e_nsmul,
      map_nsmul]
    ext l
    simp [two_nsmul, two_mul]
  have hdet : N.det • c.repr (b.e i) = 0 := by
    ext l
    have h1 := congrArg (fun v => N.adjugate.mulVec v l) hN
    simpa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec] using h1
  have he : N.det • b.e i = 0 := c.repr.injective (by rw [map_smul, map_zero, hdet])
  have hh : N.det • b.h i = 0 := by
    rw [← (b.sl2 i).lie_e_f, ← smul_lie, he, zero_lie]
  have hd : N.det = 0 := by
    simpa using Fintype.linearIndependent_iff.1 b.linInd (Pi.single i N.det)
      (by simp [Pi.single_apply, hh]) i
  have hN2 : (algebraMap k F).mapMatrix N = (2 : F) • 1 := by
    rw [map_sub, hM, sub_zero]
    ext l l'
    rcases eq_or_ne l l' with rfl | h
    · simp [map_ofNat]
    · simp [h]
  have h2 := congrArg (algebraMap k F) hd
  simp [RingHom.map_det, hN2] at h2

/-- Chevalley generators of a finite free Lie algebra give Chevalley generators of its change
of rings to a field `F` of characteristic zero, with the same matrix. -/
noncomputable def baseChangeField :
    Basis ι (LieSubalgebra.lieSpan F (F ⊗[k] g) (Set.range fun i => (1 : F) ⊗ₜ[k] b.h i)) where
  A := b.A
  h i := 1 ⊗ₜ b.h i
  e i := 1 ⊗ₜ b.e i
  f i := 1 ⊗ₜ b.f i
  cartan_eq_lieSpan := rfl
  span_ef := by
    set S := LieSubalgebra.lieSpan F (F ⊗[k] g)
      ((Set.range fun i => (1 : F) ⊗ₜ[k] b.e i) ∪ Set.range fun i => (1 : F) ⊗ₜ[k] b.f i)
    have hone : ∀ x : g, (1 : F) ⊗ₜ[k] x ∈ S := fun x => by
      have hx : x ∈ LieSubalgebra.lieSpan k g (Set.range b.e ∪ Set.range b.f) := by
        rw [b.span_ef]
        trivial
      induction hx using LieSubalgebra.lieSpan_induction with
      | mem y hy =>
        rcases hy with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩)
        · exact LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)
      | zero => simp
      | add y z _ _ hy hz => simpa [TensorProduct.tmul_add] using add_mem hy hz
      | smul t y _ hy =>
        rw [TensorProduct.tmul_smul, ← algebraMap_smul F t]
        exact LieSubalgebra.smul_mem _ _ hy
      | lie y z _ _ hy hz =>
        simpa [LieAlgebra.ExtendScalars.bracket_tmul] using S.lie_mem hy hz
    refine eq_top_iff.2 fun x _ => ?_
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul a x => simpa [TensorProduct.smul_tmul'] using S.smul_mem a (hone x)
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  linInd := by
    classical
    rw [Fintype.linearIndependent_iff]
    intro t ht
    have hA : (b.A.map (Int.castRingHom F)).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      simpa using b.nondegen.det_ne_zero
    have h0 : t = 0 := Matrix.eq_zero_of_mulVec_eq_zero hA <| funext fun i => by
      have hei : (1 : F) ⊗ₜ[k] b.e i ≠ 0 := fun h => b.tmul_h_ne_zero F i <| by
        rw [← (b.sl2 i).lie_e_f, ← one_mul (1 : F), ← LieAlgebra.ExtendScalars.bracket_tmul, h,
          zero_lie]
      have h := congrArg (⁅·, (1 : F) ⊗ₜ[k] b.e i⁆) ht
      simp only [sum_lie, smul_lie, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, b.lie_h_e,
        TensorProduct.tmul_smul, zero_lie, ← Int.cast_smul_eq_zsmul F, smul_smul,
        ← Finset.sum_smul] at h
      simpa [Matrix.mulVec, dotProduct, mul_comm] using (smul_eq_zero.1 h).resolve_right hei
    exact congrFun h0
  nondegen := b.nondegen
  sl2 i :=
    { h_ne_zero := b.tmul_h_ne_zero F i
      lie_e_f := by rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, (b.sl2 i).lie_e_f]
      lie_h_e_nsmul := by
        rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, (b.sl2 i).lie_h_e_nsmul,
          TensorProduct.tmul_smul]
      lie_h_f_nsmul := by
        rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, (b.sl2 i).lie_h_f_nsmul,
          TensorProduct.tmul_neg, TensorProduct.tmul_smul] }
  lie_h_h i j := by
    rw [LieAlgebra.ExtendScalars.bracket_tmul, b.lie_h_h, TensorProduct.tmul_zero]
  lie_h_e i j := by
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, b.lie_h_e, TensorProduct.tmul_smul]
  lie_h_f i j := by
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, b.lie_h_f, TensorProduct.tmul_smul]
  lie_e_f_ne i j hij := by
    rw [LieAlgebra.ExtendScalars.bracket_tmul, b.lie_e_f_ne i j hij, TensorProduct.tmul_zero]

omit F in
/-- A finite free Lie algebra over a nonzero commutative `ℚ`-algebra with Chevalley generators
of the type of a Cartan datum forces the datum to be of finite type. -/
theorem isFiniteType [Algebra ℚ k] [Nontrivial k] (C : CartanDatum ι)
    (hb : ∀ i j, b.A i j = C.cartan j i) : C.IsFiniteType := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal k
  let _ := Ideal.Quotient.field m
  have : CharZero (k ⧸ m) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (k ⧸ m)).injective
  exact (b.baseChangeField (k ⧸ m)).isFiniteType_of_field C hb

end CommRing

end LieAlgebra.Basis
