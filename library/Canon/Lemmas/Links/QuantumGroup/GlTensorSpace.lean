/-
The quantum group of gl_N on one and on two factors of tensor space.
-/
import Canon.Lemmas.Hopf.TensorPowerRep
import Canon.Lemmas.QuantumGroup.GlVectorRep

/-!
# The quantum group `U_q(gl_N)` on one and on two tensor factors

Every endomorphism of the vector representation `V = k^N` of `U_q(gl_N)` is the operator of an
element of the quantum group.  On `V ⊗ V`, for `N = 2`, the quantum group preserves the line of the
quantum determinant.

## Main results

* `Published.QuantumGroup.range_glVectorRep`: the vector representation is surjective.
* `Published.QuantumGroup.tensorPowerRep_one_tprod`: the action on one tensor factor.
* `Published.QuantumGroup.exists_tensorPowerRep_two_eq_smul`: the invariant line in `V ⊗ V`.
-/

namespace Published.QuantumGroup

open TensorProduct _root_.QuantumGroup Matrix

variable {k : Type*} [Field k] (q : kˣ) {N : ℕ} (hq : q ^ 2 ≠ 1)

/-- The matrix units lie in the image of the vector representation. -/
theorem single_mem_range_glVectorRep (a b : Fin N) :
    toLinAlgEquiv' (single a b (1 : k)) ∈ (glVectorRep q N hq).range := by
  suffices H : ∀ (d : ℕ) (a b : Fin N), b.val = a.val + d →
      toLinAlgEquiv' (single a b (1 : k)) ∈ (glVectorRep q N hq).range ∧
        toLinAlgEquiv' (single b a (1 : k)) ∈ (glVectorRep q N hq).range by
    rcases le_total a b with h | h
    · exact (H (b - a) a b (by omega)).1
    · exact (H (a - b) b a (by omega)).2
  intro d
  induction d with
  | zero =>
    intro a b h
    obtain rfl : b = a := Fin.ext h
    have hq1 : (q : k) - 1 ≠ 0 := fun h =>
      hq (by rw [show q = 1 from Units.ext (sub_eq_zero.1 h), one_pow])
    have h1 : toLinAlgEquiv' (single b b (1 : k)) = ((q : k) - 1)⁻¹ •
        (glVectorRep q N hq (Uq.K k q (glLattice N) (Pi.single b 1)) - 1) := by
      rw [eq_inv_smul_iff₀ hq1]
      refine LinearMap.ext fun w => funext fun c => ?_
      rw [LinearMap.smul_apply, LinearMap.sub_apply, Pi.smul_apply, Pi.sub_apply,
        GlVectorRep.vector_K, toLinAlgEquiv'_apply, single_mulVec]
      rcases eq_or_ne b c with rfl | h
      · simp [sub_mul]
      · simp [h, h.symm]
    rw [and_self, h1]
    exact Subalgebra.smul_mem _ (sub_mem (AlgHom.mem_range_self _ _) (one_mem _)) _
  | succ d ih =>
    rintro a ⟨_, hb⟩ rfl
    have hc := ih a ⟨a + d, by omega⟩ rfl
    have hE : toLinAlgEquiv' (single ⟨a + d, by omega⟩ ⟨a + (d + 1), hb⟩ (1 : k)) ∈
        (glVectorRep q N hq).range :=
      ⟨Uq.E k q (glLattice N) ⟨a + d, by omega⟩, LinearMap.ext fun w => by
        refine (GlVectorRep.vector_E hq _ w).trans ?_
        rw [toLinAlgEquiv'_apply, single_mulVec, one_mul]
        rfl⟩
    have hF : toLinAlgEquiv' (single ⟨a + (d + 1), hb⟩ ⟨a + d, by omega⟩ (1 : k)) ∈
        (glVectorRep q N hq).range :=
      ⟨Uq.F k q (glLattice N) ⟨a + d, by omega⟩, LinearMap.ext fun w => by
        refine (GlVectorRep.vector_F hq _ w).trans ?_
        rw [toLinAlgEquiv'_apply, single_mulVec, one_mul]
        rfl⟩
    have h1 := mul_mem hc.1 hE
    have h2 := mul_mem hF hc.2
    rw [← map_mul, single_mul_single_same, mul_one] at h1 h2
    exact ⟨h1, h2⟩

/-- The vector representation of `U_q(gl_N)` is surjective. -/
theorem range_glVectorRep : (glVectorRep q N hq).range = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨M, rfl⟩ := toLinAlgEquiv'.surjective f
  rw [matrix_eq_sum_single M, map_sum]
  refine sum_mem fun a _ => ?_
  rw [map_sum]
  refine sum_mem fun b _ => ?_
  rw [← mul_one (M a b), ← smul_eq_mul, ← smul_single, map_smul]
  exact Subalgebra.smul_mem _ (single_mem_range_glVectorRep q hq a b) _

/-- On one tensor factor `x` acts by its operator on `V`. -/
theorem tensorPowerRep_one_tprod (x : Uq k q (glLattice N)) (f : Fin 1 → Fin N → k) :
    Hopf.tensorPowerRep (glVectorRep q N hq) 1 x (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k fun i => glVectorRep q N hq x (f i) := by
  let e : (⨂[k]^1 (Fin N → k)) ≃ₗ[k] (Fin N → k) := PiTensorProduct.subsingletonEquiv (0 : Fin 1)
  suffices h : Hopf.tensorPowerRep (glVectorRep q N hq) 1 =
      (LinearEquiv.conjAlgEquiv k e.symm).toAlgHom.comp (glVectorRep q N hq) by
    rw [h]
    refine e.injective ?_
    simp [e, LinearEquiv.conjAlgEquiv_apply]
  refine Uq.hom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_
  · rw [Hopf.tensorPowerRep_eq_sum_right _ (Uq.counit_E i) (Uq.comul_E i)]
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => e.injective ?_)
    simp [e, LinearEquiv.conjAlgEquiv_apply]
  · rw [Hopf.tensorPowerRep_eq_sum_left _ (Uq.counit_F i) (Uq.comul_F i) (Uq.counit_K _)
      (Uq.comul_K _)]
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => e.injective ?_)
    simp [e, LinearEquiv.conjAlgEquiv_apply]
  · rw [Hopf.tensorPowerRep_eq_map _ (Uq.counit_K μ) (Uq.comul_K μ)]
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => e.injective ?_)
    simp [e, LinearEquiv.conjAlgEquiv_apply]

/-- The torus scales the standard basis of the vector representation. -/
theorem glVectorRep_K_single (μ : Fin N → ℤ) (b : Fin N) :
    glVectorRep q N hq (Uq.K k q (glLattice N) μ) (Pi.single b 1) =
      ((q ^ μ b : kˣ) : k) • Pi.single b 1 := by
  ext a
  simp [glVectorRep, Uq.lift_K, mulVec_single, Pi.single_apply]

/-- For `N = 2` the vector `v_1 ⊗ v_0 - q v_0 ⊗ v_1` of `V ⊗ V` spans a line that `U_q(gl_2)`
preserves. -/
theorem exists_tensorPowerRep_two_eq_smul (x : Uq k q (glLattice 2)) :
    ∃ c : k, Hopf.tensorPowerRep (glVectorRep q 2 hq) 2 x
        (PiTensorProduct.tprod k ![Pi.single 1 1, Pi.single 0 1] -
          (q : k) • PiTensorProduct.tprod k ![Pi.single 0 1, Pi.single 1 1]) =
      c • (PiTensorProduct.tprod k ![Pi.single 1 1, Pi.single 0 1] -
        (q : k) • PiTensorProduct.tprod k ![Pi.single 0 1, Pi.single 1 1]) := by
  have h0 (b : Fin 2 → k) : PiTensorProduct.tprod k ![0, b] = 0 :=
    MultilinearMap.map_coord_zero _ 0 rfl
  have h0' (a : Fin 2 → k) : PiTensorProduct.tprod k ![a, 0] = 0 :=
    MultilinearMap.map_coord_zero _ 1 rfl
  have h1 (a b : Fin 2 → k) (c : k) :
      PiTensorProduct.tprod k ![c • a, b] = c • PiTensorProduct.tprod k ![a, b] :=
    MultilinearMap.cons_smul (M := fun _ : Fin 2 => Fin 2 → k) (PiTensorProduct.tprod k) ![b] c a
  have h2 (a b : Fin 2 → k) (c : k) :
      PiTensorProduct.tprod k ![a, c • b] = c • PiTensorProduct.tprod k ![a, b] := by
    have hs (b : Fin 2 → k) : ![a, b] = Fin.snoc (α := fun _ => Fin 2 → k) ![a] b := by
      funext i
      fin_cases i <;> rfl
    rw [hs, hs, MultilinearMap.snoc_smul]
  have hr : (glLattice 2).root (0 : Fin 1) = ![1, -1] := by decide
  induction x using Uq.induction_on with
  | algebraMap r => exact ⟨r, by simp [Module.algebraMap_end_apply]⟩
  | E i =>
    obtain rfl : i = (0 : Fin 1) := Fin.ext (by omega)
    have hE (a b : Fin 2 → k) : Hopf.tensorPowerRep (glVectorRep q 2 hq) 2
        (Uq.E k q (glLattice 2) (0 : Fin 1)) (PiTensorProduct.tprod k ![a, b]) =
        PiTensorProduct.tprod k ![glVectorRep q 2 hq (Uq.E k q (glLattice 2) (0 : Fin 1)) a,
          glVectorRep q 2 hq (Uq.K k q (glLattice 2) ((glLattice 2).root (0 : Fin 1))) b] +
        PiTensorProduct.tprod k
          ![a, glVectorRep q 2 hq (Uq.E k q (glLattice 2) (0 : Fin 1)) b] := by
      rw [Hopf.tensorPowerRep_right_tprod _ (Uq.counit_E _) (Uq.comul_E _), Fin.sum_univ_two]
      congr 2 <;> funext j <;> fin_cases j <;> simp
    have e0 : glVectorRep q 2 hq (Uq.E k q (glLattice 2) (0 : Fin 1)) (Pi.single 0 1) = 0 :=
      (GlVectorRep.vector_E hq _ _).trans (Pi.single_zero _)
    have e1 : glVectorRep q 2 hq (Uq.E k q (glLattice 2) (0 : Fin 1)) (Pi.single 1 1) =
        Pi.single 0 1 :=
      GlVectorRep.vector_E hq _ _
    refine ⟨0, ?_⟩
    rw [map_sub, map_smul, hE, hE, glVectorRep_K_single, e0, e1, h0, h0', hr, h2]
    simp
  | F i =>
    obtain rfl : i = (0 : Fin 1) := Fin.ext (by omega)
    have hF (a b : Fin 2 → k) : Hopf.tensorPowerRep (glVectorRep q 2 hq) 2
        (Uq.F k q (glLattice 2) (0 : Fin 1)) (PiTensorProduct.tprod k ![a, b]) =
        PiTensorProduct.tprod k ![glVectorRep q 2 hq (Uq.F k q (glLattice 2) (0 : Fin 1)) a, b] +
        PiTensorProduct.tprod k
          ![glVectorRep q 2 hq (Uq.K k q (glLattice 2) (-(glLattice 2).root (0 : Fin 1))) a,
            glVectorRep q 2 hq (Uq.F k q (glLattice 2) (0 : Fin 1)) b] := by
      rw [Hopf.tensorPowerRep_left_tprod _ (Uq.counit_F _) (Uq.comul_F _) (Uq.counit_K _)
        (Uq.comul_K _), Fin.sum_univ_two]
      congr 2 <;> funext j <;> fin_cases j <;> simp
    have f0 : glVectorRep q 2 hq (Uq.F k q (glLattice 2) (0 : Fin 1)) (Pi.single 0 1) =
        Pi.single 1 1 :=
      GlVectorRep.vector_F hq _ _
    have f1 : glVectorRep q 2 hq (Uq.F k q (glLattice 2) (0 : Fin 1)) (Pi.single 1 1) = 0 :=
      (GlVectorRep.vector_F hq _ _).trans (Pi.single_zero _)
    refine ⟨0, ?_⟩
    rw [map_sub, map_smul, hF, hF, glVectorRep_K_single, f0, f1, h0, h0', hr, h1]
    simp
  | K μ =>
    have hK (a b : Fin 2 → k) : Hopf.tensorPowerRep (glVectorRep q 2 hq) 2
        (Uq.K k q (glLattice 2) μ) (PiTensorProduct.tprod k ![a, b]) =
        PiTensorProduct.tprod k ![glVectorRep q 2 hq (Uq.K k q (glLattice 2) μ) a,
          glVectorRep q 2 hq (Uq.K k q (glLattice 2) μ) b] := by
      rw [Hopf.tensorPowerRep_eq_map _ (Uq.counit_K μ) (Uq.comul_K μ), PiTensorProduct.map_tprod]
      congr 1
      funext j
      fin_cases j <;> rfl
    refine ⟨((q ^ μ 0 : kˣ) : k) * ((q ^ μ 1 : kˣ) : k), ?_⟩
    rw [map_sub, map_smul, hK, hK, glVectorRep_K_single, glVectorRep_K_single, h1, h2, h1, h2]
    simp only [smul_sub, smul_smul]
    ring_nf
  | add x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, by rw [map_add, LinearMap.add_apply, hc, hd, add_smul]⟩
  | mul x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨d * c, by rw [map_mul, Module.End.mul_apply, hd, map_smul, hc, smul_smul]⟩

end Published.QuantumGroup
