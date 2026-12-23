import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.TwistedModule

/-!
# Semilinear automorphisms of a module

Two semilinear automorphisms of finite order of a module with scalar endomorphisms differ by a sign.

* `KLRAlgebra.TwistedModule.finrank_seqPart_eq`: the automorphism permutes the components.
* `KLRAlgebra.TwistedModule.exists_partTrace_eq_mul`: the traces on isomorphic modules.
-/

open CategoryTheory

namespace KLRAlgebra.TwistedModule

variable {I : Type} {c : I → I → ℤ} {Q : I → I → MvPolynomial (Fin 2) ℝ}
  [Fact (IsHomogeneous c Q)] {N : Multiset I} {σ : KLRAlgebra Q N ≃ₐ[ℝ] KLRAlgebra Q N}
  (M M' : TwistedModule c σ)

/-- The automorphism is linear over the real numbers. -/
theorem map_real_smul (z : ℝ) (m : M.module) : M.map (z • m) = z • M.map m := by
  change M.map (algebraMap ℝ (KLRAlgebra Q N) z • m) = algebraMap ℝ (KLRAlgebra Q N) z • M.map m
  rw [M.map_smul, AlgEquiv.commutes]

/-- The inverse of the automorphism preserves the degree. -/
theorem map_symm_mem {n : ℤ} {m : M.module} (hm : m ∈ M.module.deg n) :
    M.map.symm m ∈ M.module.deg n := by
  obtain ⟨k, hk, h⟩ := M.exists_iterate
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have h1 : M.map.symm m = M.map^[k] m := by
    rw [AddEquiv.symm_apply_eq, ← Function.iterate_succ_apply' M.map]
    exact (congrFun h m).symm
  rw [h1]
  clear h h1 hk
  induction k with
  | zero => exact hm
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact M.map_mem ih

/-- The automorphism permutes the components. -/
theorem finrank_seqPart_eq {s t : Seq N} (h : σ (idem Q s) = idem Q t) (n : ℤ) :
    Module.finrank ℝ (seqPart M.module t n) = Module.finrank ℝ (seqPart M.module s n) :=
  (LinearEquiv.finrank_eq
    { toFun := fun m => ⟨M.map m.1, M.map_mem m.2.1, by rw [← h, ← M.map_smul, m.2.2]⟩
      invFun := fun m => ⟨M.map.symm m.1, M.map_symm_mem m.2.1, by
        rw [AddEquiv.eq_symm_apply, M.map_smul, h, AddEquiv.apply_symm_apply, m.2.2]⟩
      map_add' := fun m m' => Subtype.ext (map_add M.map m.1 m'.1)
      map_smul' := fun z m => Subtype.ext (M.map_real_smul z m.1)
      left_inv := fun m => Subtype.ext (M.map.symm_apply_apply m.1)
      right_inv := fun m => Subtype.ext (M.map.apply_symm_apply m.1) }).symm

variable {M M'}

/-- **Two semilinear automorphisms of finite order differ by a sign**, if the module has scalar
endomorphisms of degree `0`. -/
theorem exists_map_eq_smul (e : M.module ≅ M'.module)
    (hs : ∀ f : M'.module ⟶ M'.module, ∃ z : ℝ, f = z • 𝟙 M'.module) (h0 : ∃ m : M'.module, m ≠ 0) :
    ∃ z : ℝ, (z = 1 ∨ z = -1) ∧ ∀ m, e.hom.1 (M.map m) = z • M'.map (e.hom.1 m) := by
  have he : ∀ m, e.hom.1 (e.inv.1 m) = m := fun m =>
    LinearMap.congr_fun (congrArg Subtype.val e.inv_hom_id) m
  have he' : ∀ m, e.inv.1 (e.hom.1 m) = m := fun m =>
    LinearMap.congr_fun (congrArg Subtype.val e.hom_inv_id) m
  obtain ⟨z, hz⟩ := hs ⟨
    { toFun := fun m => M'.map.symm (e.hom.1 (M.map (e.inv.1 m)))
      map_add' := fun m m' => by simp only [map_add]
      map_smul' := fun a m => by
        rw [_root_.map_smul, M.map_smul, _root_.map_smul, AddEquiv.symm_apply_eq, M'.map_smul,
          AddEquiv.apply_symm_apply]
        rfl }, fun n m hm => M'.map_symm_mem (e.hom.2 n _ (M.map_mem (e.inv.2 n m hm)))⟩
  have h1 : ∀ m, e.hom.1 (M.map m) = z • M'.map (e.hom.1 m) := fun m => by
    have h2 : M'.map.symm (e.hom.1 (M.map (e.inv.1 (e.hom.1 m)))) = z • e.hom.1 m :=
      LinearMap.congr_fun (congrArg Subtype.val hz) (e.hom.1 m)
    rw [he', AddEquiv.symm_apply_eq, map_real_smul] at h2
    exact h2
  refine ⟨z, ?_, h1⟩
  obtain ⟨k, hk, h⟩ := M.exists_iterate
  obtain ⟨k', hk', h'⟩ := M'.exists_iterate
  have h2 : ∀ n m, e.hom.1 (M.map^[n] m) = z ^ n • M'.map^[n] (e.hom.1 m) := by
    intro n m
    induction n with
    | zero => exact (one_smul _ _).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1, ih, map_real_smul,
        smul_smul, pow_succ']
  obtain ⟨m, hm⟩ := h0
  have h3 := h2 (k * k') (e.inv.1 m)
  rw [he, Function.iterate_mul, h, Function.iterate_id, mul_comm, Function.iterate_mul, h',
    Function.iterate_id, id, id, he] at h3
  have h4 : z ^ (k' * k) = 1 := by
    by_contra hne
    refine hm ((smul_eq_zero.1 (?_ : (z ^ (k' * k) - 1) • m = 0)).resolve_left (sub_ne_zero.2 hne))
    rw [sub_smul, one_smul, ← h3, sub_self]
  exact (pow_eq_one_iff_of_ne_zero (Nat.mul_pos hk' hk).ne').1 h4 |>.imp id And.left

/-- **The traces on isomorphic modules agree up to a sign**, if the module has scalar endomorphisms
of degree `0`. -/
theorem exists_partTrace_eq_mul (e : M.module ≅ M'.module)
    (hs : ∀ f : M'.module ⟶ M'.module, ∃ z : ℝ, f = z • 𝟙 M'.module) (h0 : ∃ m : M'.module, m ≠ 0) :
    ∃ z : ℝ, (z = 1 ∨ z = -1) ∧ ∀ {s : Seq N} {u : KLRAlgebra Q N} (hu : u ∈ grading c Q N 0)
      (hu' : idem Q s * u = u) (n : ℤ), M.partTrace hu hu' n = z * M'.partTrace hu hu' n := by
  obtain ⟨z, hz, h⟩ := exists_map_eq_smul e hs h0
  refine ⟨z, hz, fun {s u} hu hu' n => ?_⟩
  have h1 : (seqPartEquiv e s n).conj (M.partMap hu hu' n) = z • M'.partMap hu hu' n := by
    refine LinearMap.ext fun m => Subtype.ext ?_
    obtain ⟨m, rfl⟩ := (seqPartEquiv e s n).surjective m
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    change e.hom.1 (u • M.map m) = algebraMap ℝ (KLRAlgebra Q N) z • u • M'.map (e.hom.1 m)
    rw [_root_.map_smul, h, smul_smul, Algebra.commutes, ← smul_smul]
    rfl
  rw [partTrace, ← LinearMap.trace_conj' _ (seqPartEquiv e s n), h1, _root_.map_smul]
  rfl

end KLRAlgebra.TwistedModule
