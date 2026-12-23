/-
Trace forms and simple modules of a split semisimple algebra, and the integrality of the
structure constants of the block traces of a split semisimple bialgebra.
-/
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Trace forms on a split semisimple algebra

Let `e : A ≃ ∏ i, M_{d i}(k)`. The traces of the blocks form a basis of the trace forms on `A`,
the coefficient of the `i`th being the value at the matrix unit `E i` of that block. A central
element is the tuple of its scalars in the blocks, every simple module has dimension some
`d i`, and the coefficients of a trace of a representation are integers.

## Main results

* `SplitAlgebra.eq_sum_smul_blockTrace`: a trace form is `∑ p (E i) • t i`.
* `SplitAlgebra.blockHom_eq_scalar`: central elements act by scalars in each block.
* `SplitAlgebra.exists_finrank_eq`: the dimensions of the simple modules.
* `SplitAlgebra.exists_intCast_convMul`: `(t i * t j)(E l)` is an integer.
-/

open TensorProduct

namespace SplitAlgebra

variable {k A ι : Type*} [Field k] [Ring A] [Algebra k A] {d : ι → ℕ}

/-- The projection to the block `i`. -/
noncomputable def blockHom (e : A ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k) (i : ι) :
    A →ₐ[k] Matrix (Fin (d i)) (Fin (d i)) k :=
  (Pi.evalAlgHom k (fun i => Matrix (Fin (d i)) (Fin (d i)) k) i).comp e.toAlgHom

/-- The trace of the block `i`. -/
noncomputable def blockTrace (e : A ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k) (i : ι) :
    Module.Dual k A :=
  Matrix.traceLinearMap (Fin (d i)) k k ∘ₗ (blockHom e i).toLinearMap

variable (e : A ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k)

/-- The projection to the block `i` evaluates `e`. -/
theorem blockHom_apply (i : ι) (a : A) : blockHom e i a = e a i := rfl

/-- The trace of the block `i` is the trace of the projection. -/
theorem blockTrace_apply (i : ι) (a : A) : blockTrace e i a = Matrix.trace (blockHom e i a) :=
  rfl

/-- A block trace is a trace form. -/
theorem blockTrace_mul_comm (i : ι) (x y : A) :
    blockTrace e i (x * y) = blockTrace e i (y * x) := by
  simp only [blockTrace_apply, map_mul]
  exact Matrix.trace_mul_comm _ _

/-- The value of a block trace at one is the size of the block. -/
theorem blockTrace_one (i : ι) : blockTrace e i 1 = (d i : k) := by
  simp [blockTrace_apply]

/-- Two elements with equal blocks are equal. -/
theorem ext_blockHom {x y : A} (h : ∀ i, blockHom e i x = blockHom e i y) : x = y :=
  e.injective (funext h)

variable [∀ i, NeZero (d i)]

/-- A central element acts on every block by the scalar in the corner of the block. -/
theorem blockHom_eq_scalar {z : A} (hz : ∀ a, z * a = a * z) (i : ι) :
    blockHom e i z = blockHom e i z 0 0 • (1 : Matrix (Fin (d i)) (Fin (d i)) k) := by
  classical
  have h : blockHom e i z ∈ Set.range (Matrix.scalar (Fin (d i))) := by
    refine Matrix.mem_range_scalar_of_commute_single fun a b _ => ?_
    have h := congrArg (blockHom e i) (hz (e.symm (Pi.single i (Matrix.single a b 1))))
    rw [map_mul, map_mul] at h
    have h' : blockHom e i (e.symm (Pi.single i (Matrix.single a b 1))) = Matrix.single a b 1 := by
      rw [blockHom_apply, AlgEquiv.apply_symm_apply, Pi.single_eq_same]
    rw [h'] at h
    exact h.symm
  obtain ⟨c, hc⟩ := h
  rw [← hc]
  ext a b
  by_cases hab : a = b <;> simp [Matrix.scalar_apply, Matrix.diagonal, hab]

variable [DecidableEq ι]

/-- The matrix unit at the corner of the block `i`. -/
noncomputable def blockUnit (i : ι) : A :=
  e.symm (Pi.single i (Matrix.single 0 0 1))

/-- The blocks of a matrix unit. -/
theorem blockHom_blockUnit (i j : ι) :
    blockHom e j (blockUnit e i) =
      Pi.single (M := fun j => Matrix (Fin (d j)) (Fin (d j)) k) i (Matrix.single 0 0 1) j := by
  rw [blockHom_apply, blockUnit, AlgEquiv.apply_symm_apply]

/-- The matrix unit is an idempotent. -/
theorem isIdempotentElem_blockUnit (i : ι) : IsIdempotentElem (blockUnit e i) := by
  change blockUnit e i * blockUnit e i = blockUnit e i
  rw [blockUnit, ← map_mul, ← Pi.single_mul, Matrix.single_mul_single_same, mul_one]

/-- The block traces are dual to the matrix units. -/
theorem blockTrace_blockUnit (i j : ι) :
    blockTrace e i (blockUnit e j) = if i = j then 1 else 0 := by
  rw [blockTrace_apply, blockHom_blockUnit]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- A trace form is a combination of the block traces, with its values at the matrix units as
coefficients. -/
theorem eq_sum_smul_blockTrace [Fintype ι] {p : Module.Dual k A}
    (hp : ∀ x y, p (x * y) = p (y * x)) :
    p = ∑ i, p (blockUnit e i) • blockTrace e i := by
  classical
  let q : Module.Dual k (Π i, Matrix (Fin (d i)) (Fin (d i)) k) := p ∘ₗ e.symm.toLinearMap
  have hq : q = ∑ i, p (blockUnit e i) •
      (Matrix.traceLinearMap (Fin (d i)) k k ∘ₗ LinearMap.proj i) := by
    refine LinearMap.pi_ext fun i M => ?_
    have hs : ∀ N, Pi.single (M := fun j => Matrix (Fin (d j)) (Fin (d j)) k) i N =
        LinearMap.single k (fun j => Matrix (Fin (d j)) (Fin (d j)) k) i N := fun N => rfl
    rw [hs, ← LinearMap.comp_apply q, ← LinearMap.comp_apply (∑ j, _)]
    congr 1
    refine Matrix.ext_linearMap k fun u v => LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_single, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, Matrix.traceLinearMap_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
    have huv : Pi.single (M := fun j => Matrix (Fin (d j)) (Fin (d j)) k) i (Matrix.single u v 1) =
        Pi.single i (Matrix.single u 0 1) * Pi.single i (Matrix.single 0 v 1) := by
      rw [← Pi.single_mul, Matrix.single_mul_single_same, mul_one]
    change p (e.symm (Pi.single i (Matrix.single u v 1))) = _
    rw [huv, map_mul, hp, ← map_mul, ← Pi.single_mul, Pi.single_eq_same]
    by_cases huv' : u = v
    · subst huv'
      simp [blockUnit]
    · simp [Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm huv'), huv']
  refine LinearMap.ext fun a => ?_
  have h := LinearMap.congr_fun hq (e a)
  simpa [q, blockTrace_apply, blockHom_apply] using h

/-- A representation has the dimension of the image of an idempotent as its trace there, an
integer. -/
theorem exists_intCast_trace {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {f : Module.End k V} (hf : IsIdempotentElem f) :
    ∃ N : ℤ, LinearMap.trace k V f = (N : k) := by
  have h := (LinearMap.isProj_range_iff_isIdempotentElem f).2 hf
  exact ⟨Module.finrank k (LinearMap.range f), by rw [h.trace]; simp⟩

include e in
/-- Every simple module has the dimension of one of the blocks. -/
theorem exists_finrank_eq [Fintype ι] (V : Type*) [AddCommGroup V] [Module k V] [Module A V]
    [IsScalarTower k A V] [IsSimpleModule A V] : ∃ i, Module.finrank k V = d i := by
  classical
  let E : Π i, Fin (d i) → Fin (d i) → A := fun i u v =>
    e.symm (Pi.single i (Matrix.single u v 1))
  have hEE : ∀ i u v w, E i u v * E i v w = E i u w := fun i u v w => by
    simp only [E]
    rw [← map_mul, ← Pi.single_mul, Matrix.single_mul_single_same, mul_one]
  have hone : (1 : A) = ∑ i, ∑ u, E i u u := by
    apply e.injective
    funext i
    simp only [map_one, map_sum, E, AlgEquiv.apply_symm_apply, Finset.sum_apply, Pi.one_apply]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne (Ne.symm hj)])
      (by simp)]
    ext a b
    rw [Matrix.one_apply, Matrix.sum_apply, Finset.sum_eq_single a
      (fun u _ hu => by simp [hu]) (by simp)]
    by_cases hab : a = b <;> simp [hab]
  obtain ⟨v₀, hv₀⟩ : ∃ v : V, v ≠ 0 := by
    have := IsSimpleModule.nontrivial A V
    exact exists_ne 0
  obtain ⟨i, w, hw, hw0⟩ : ∃ i w, E i 0 0 • w = w ∧ (w : V) ≠ 0 := by
    by_contra! h
    apply hv₀
    rw [← one_smul A v₀, hone, Finset.sum_smul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_eq_zero fun u _ => ?_
    have h0 : E i 0 u • v₀ = 0 := by
      refine h i _ ?_
      rw [smul_smul, hEE]
    rw [← hEE i u 0 u, mul_smul, h0, smul_zero]
  refine ⟨i, ?_⟩
  let φ : (Fin (d i) → k) →ₗ[k] V := Fintype.linearCombination k fun u => E i u 0 • w
  have hφ : ∀ c, φ c = ∑ u, c u • E i u 0 • w := fun c => rfl
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun c hc => funext fun u => ?_
    have h := congrArg (fun x => E i 0 u • x) hc
    simp only [hφ, Finset.smul_sum, smul_zero] at h
    rw [Finset.sum_eq_single u ?_ (by simp), smul_comm, smul_smul, hEE, hw] at h
    · simpa [hw0] using h
    · intro u' _ hu'
      rw [smul_comm, smul_smul]
      have : E i 0 u * E i u' 0 = 0 := by
        simp only [E]
        rw [← map_mul, ← Pi.single_mul, Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hu'),
          Pi.single_zero, map_zero]
      rw [this, zero_smul, smul_zero]
  have hmem : ∀ x : A, ∀ u, x • E i u 0 • w ∈ LinearMap.range φ := by
    intro x u
    refine ⟨fun r => blockHom e i x r u, ?_⟩
    rw [hφ, smul_smul]
    have hx : x * E i u 0 = ∑ r, blockHom e i x r u • E i r 0 := by
      apply e.injective
      funext j
      simp only [map_mul, map_sum, map_smul, E, AlgEquiv.apply_symm_apply, Pi.mul_apply,
        Finset.sum_apply, Pi.smul_apply]
      by_cases hj : j = i
      · subst hj
        ext a b
        by_cases hb : (0 : Fin (d j)) = b
        · subst hb
          simp [Matrix.sum_apply, Matrix.single_apply, blockHom_apply]
        · simp [Matrix.sum_apply, Matrix.mul_apply, hb]
      · simp [Pi.single_eq_of_ne hj]
    rw [hx, Finset.sum_smul]
    simp only [smul_assoc]
  let W : Submodule A V :=
    { carrier := LinearMap.range φ
      add_mem' := fun ha hb => add_mem ha hb
      zero_mem' := zero_mem _
      smul_mem' := by
        rintro x _ ⟨c, rfl⟩
        rw [hφ, Finset.smul_sum]
        refine Submodule.sum_mem _ fun u _ => ?_
        rw [smul_comm]
        exact Submodule.smul_mem _ _ (hmem x u) }
  have hW : W = ⊤ := (eq_bot_or_eq_top W).resolve_left fun h => hw0 (by
    have : w ∈ W := by
      refine ⟨Pi.single 0 1, ?_⟩
      rw [hφ, Finset.sum_eq_single 0 (fun u _ hu => by simp [Pi.single_eq_of_ne hu]) (by simp)]
      simp [hw]
    simpa [h] using this)
  have hsurj : Function.Surjective φ := fun v => by
    have : v ∈ W := by simp [hW]
    exact this
  simpa using (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).finrank_eq.symm

section Bialgebra

variable {B : Type*} [Ring B] [Bialgebra k B]
  (e : B ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k)

/-- The counit of a split semisimple bialgebra takes integral values at the matrix units. -/
theorem exists_intCast_counit (l : ι) :
    ∃ N : ℤ, Coalgebra.counit (R := k) (blockUnit e l) = (N : k) := by
  rcases IsIdempotentElem.iff_eq_zero_or_one.1
    ((isIdempotentElem_blockUnit e l).map (Bialgebra.counitAlgHom k B)) with h | h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨1, by simpa using h⟩

/-- The structure constants of the product of two block traces are integers. -/
theorem exists_intCast_convMul (i j l : ι) :
    ∃ N : ℤ, (WithConv.toConv (blockTrace e i) * WithConv.toConv (blockTrace e j)).ofConv
      (blockUnit e l) = (N : k) := by
  let σ : ∀ i, B →ₐ[k] Module.End k (Fin (d i) → k) := fun i =>
    Matrix.toLinAlgEquiv'.toAlgHom.comp (blockHom e i)
  have hσ : ∀ i x, LinearMap.trace k _ (σ i x) = blockTrace e i x := fun i x =>
    Matrix.trace_toLin'_eq (blockHom e i x)
  let ρ : B →ₐ[k] Module.End k ((Fin (d i) → k) ⊗[k] (Fin (d j) → k)) :=
    (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
      ((Algebra.TensorProduct.map (σ i) (σ j)).comp (Bialgebra.comulAlgHom k B))
  obtain ⟨N, hN⟩ := exists_intCast_trace ((isIdempotentElem_blockUnit e l).map ρ)
  refine ⟨N, hN ▸ ?_⟩
  simp only [ρ, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    LinearMap.convMul_apply]
  induction (Coalgebra.comul (R := k) (blockUnit e l)) using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v =>
    rw [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
      TensorProduct.map_tmul, LinearMap.mul'_apply, ← hσ, ← hσ]
    exact (LinearMap.trace_tensorProduct' _ _).symm

end Bialgebra

/-- The coefficients of a block trace composed with the antipode are integers. -/
theorem exists_intCast_antipode {H : Type*} [Ring H] [HopfAlgebra k H]
    (e : H ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k) (i l : ι) :
    ∃ N : ℤ, blockTrace e i (HopfAlgebra.antipode k (blockUnit e l)) = (N : k) := by
  have h1 : IsIdempotentElem (HopfAlgebra.antipode k (blockUnit e l)) := by
    change _ * _ = _
    rw [← HopfAlgebra.antipode_mul_antidistrib, (isIdempotentElem_blockUnit e l).eq]
  obtain ⟨N, hN⟩ :=
    exists_intCast_trace ((h1.map (blockHom e i)).map Matrix.toLinAlgEquiv'.toAlgHom)
  exact ⟨N, (Matrix.trace_toLin'_eq _).symm.trans hN⟩

end SplitAlgebra
