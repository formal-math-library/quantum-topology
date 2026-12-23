import Canon.Lemmas.Links2.Proofs.QuantumGroup.QuantumMatrixAlgebra
import Canon.Lemmas.QuantumGroup.SimplyConnected
import Canon.Lemmas.QuantumMatrix.GlPairing
import Canon.Published2.QuantumMatrix.SlPairing

/-!
# The pairings of the quantum matrix algebra and of `O_q(SL_n)`

The matrix coefficients of the vector representation of `U_q(gl_n)` and the pairing with the
quantum matrix algebra are the official ones. The proofs map `O_q(SL_n)` to the dual of any
bialgebra `U` over the part of `U_q(gl_n)` of degree zero. This part is `U_q(sl_n)`, and the map is
the official pairing of `O_q(SL_n)` with `U_q(sl_n)`, read along the map from `U` to `U_q(sl_n)`.

## Main results

* `Published2.Links.GlPairing.entry_eq`: the matrix coefficients.
* `Published2.Links.GlPairing.glPairing_equiv`: the pairing with the quantum matrix algebra.
* `Published2.Links.GlPairing.existsUnique_comp_slToGl`: the maps to `U_q(sl_n)`.
* `Published2.Links.GlPairing.toDual_eq_slPairing`: the map to the dual of `U`.
-/

noncomputable section

open QuantumGroup TensorProduct

universe u

namespace Published2.Links.GlPairing

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ} (hq : q ^ 2 ≠ 1)

/-- The matrix coefficients of the vector representation. -/
theorem entry_eq (a b : Fin n) :
    QuantumGroup.GlPairing.entry hq a b = QuantumMatrix.vectorCoefficient q hq a b := by
  rw [QuantumGroup.GlPairing.entry, Pi.basisFun_apply]
  rfl

/-- The pairing of the quantum matrix algebra with `U_q(gl_n)`. -/
theorem glPairing_equiv (a : OqM k q n) :
    QuantumMatrix.glPairing q n hq (QuantumMatrixAlgebra.equiv k q n a) =
      QuantumGroup.GlPairing.pairM hq a := by
  refine (QuantumMatrixAlgebra.lift_equiv _ _ a).trans ?_
  simp only [Matrix.of_apply, ← entry_eq]
  rfl

section Lattice

variable {n : ℕ}

/-- The sum of the first `m` coordinates. -/
def partialSum (n m : ℕ) : (Fin n → ℤ) →+ ℤ :=
  ∑ a with a.val < m, Pi.evalAddMonoidHom (fun _ : Fin n => ℤ) a

/-- The value of a partial sum. -/
theorem partialSum_apply (m : ℕ) (v : Fin n → ℤ) : partialSum n m v = ∑ a with a.val < m, v a := by
  simp [partialSum]

/-- The partial sums determine a vector. -/
theorem eq_zero_of_partialSum {v : Fin n → ℤ} (h : ∀ m, partialSum n m v = 0) : v = 0 := by
  funext a
  have h1 := h (a + 1)
  rw [partialSum_apply, show ({b | b.val < a.val + 1} : Finset (Fin n)) =
    insert a ({b | b.val < a.val} : Finset (Fin n)) by ext b; simp [Fin.ext_iff]; omega,
    Finset.sum_insert (by simp), ← partialSum_apply, h, add_zero] at h1
  exact h1

/-- The partial sums of an element of the root lattice are its coefficients. -/
theorem partialSum_rootSum (m : ℕ) (μ : Fin (n - 1) →₀ ℤ) :
    partialSum n (m + 1) (Uq.rootSum (glLattice n) μ) = if h : m < n - 1 then μ ⟨m, h⟩ else 0 := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    split_ifs <;> simp
  | single i c =>
    have h1 : partialSum n (m + 1) ((glLattice n).root i) = if i.val = m then 1 else 0 := by
      rw [partialSum_apply, glLattice, LatticeDatum.root_mk]
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply, Finset.sum_ite_eq',
        Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_zsmul, map_zsmul,
      show Finsupp.single i 1 = (RootDatum.rootLattice (glCartan n)).root i from rfl,
      Uq.rootSum_root, h1]
    have := i.isLt
    split_ifs with h2 h3 h3
    · simp [RootDatum.rootLattice, ← h2]
    · omega
    · simp [RootDatum.rootLattice, Fin.ext_iff, h2]
    · simp

/-- The root lattice of `gl_n` is a subgroup of the lattice of its torus. -/
theorem rootSum_injective : Function.Injective (Uq.rootSum (glLattice n)) := fun μ ν h =>
  Finsupp.ext fun i => by
    have := congrArg (partialSum n (i + 1)) h
    simpa [partialSum_rootSum] using this

/-- It consists of the vectors with sum zero. -/
theorem mem_range_rootSum {v : Fin n → ℤ} (hv : ∑ a, v a = 0) :
    v ∈ Set.range (Uq.rootSum (glLattice n)) := by
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => partialSum n (i + 1) v,
    sub_eq_zero.1 (eq_zero_of_partialSum fun m => ?_)⟩
  rcases m with _ | m
  · simp [partialSum_apply]
  · rw [map_sub, partialSum_rootSum]
    split_ifs with hm
    · simp
    · rw [partialSum_apply, Finset.filter_true_of_mem fun a _ => by omega, hv, sub_zero]

end Lattice

/-- The part of `U_q(gl_n)` of degree zero is the image of `U_q(sl_n)`. -/
theorem mem_range_slToGl {u : Uq k q (glLattice n)}
    (hu : u ∈ Algebra.adjoin k (Set.range (Uq.E k q (glLattice n)) ∪
      Set.range (Uq.F k q (glLattice n)) ∪
      Uq.K k q (glLattice n) '' {μ : Fin n → ℤ | ∑ a, μ a = 0})) :
    u ∈ (Uq.ofRootLattice q (glLattice n)).range := by
  refine Algebra.adjoin_le ?_ hu
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, hμ, rfl⟩)
  · exact ⟨_, Uq.ofRootLattice_E q _ i⟩
  · exact ⟨_, Uq.ofRootLattice_F q _ i⟩
  · obtain ⟨ν, rfl⟩ := mem_range_rootSum hμ
    exact ⟨_, Uq.ofRootLattice_K q _ ν⟩

section Restriction

variable {U : Type*} [Semiring U] [Bialgebra k U] (j : U →ₐc[k] Uq k q (glLattice n))
  (hj : ∀ u, j u ∈ Algebra.adjoin k (Set.range (Uq.E k q (glLattice n)) ∪
    Set.range (Uq.F k q (glLattice n)) ∪
    Uq.K k q (glLattice n) '' {μ : Fin n → ℤ | ∑ a, μ a = 0}))

include hj in
/-- A map of bialgebras to the part of `U_q(gl_n)` of degree zero comes from exactly one map to
`U_q(sl_n)`. -/
theorem existsUnique_comp_slToGl :
    ∃! j' : U →ₐc[k] Uq k q (RootDatum.rootLattice (glCartan n)),
      (QuantumMatrix.slToGl k q n).comp j' = j := by
  have hinj := Uq.ofRootLattice_injective (q := q) (k := k) (rootSum_injective (n := n))
  let f : U →ₐ[k] Uq k q (RootDatum.rootLattice (glCartan n)) :=
    (AlgEquiv.ofInjective (Uq.ofRootLattice q (glLattice n)) hinj).symm.toAlgHom.comp
      ((j : U →ₐ[k] Uq k q (glLattice n)).codRestrict _ fun u => mem_range_slToGl (hj u))
  have hf : ∀ u, QuantumMatrix.slToGl k q n (f u) = j u := fun u =>
    congrArg Subtype.val (AlgEquiv.apply_symm_apply
      (AlgEquiv.ofInjective (Uq.ofRootLattice q (glLattice n)) hinj) _)
  refine ⟨BialgHom.ofAlgHom f (AlgHom.ext fun u => ?_) (AlgHom.ext fun u => ?_), BialgHom.ext hf,
    fun j' h => BialgHom.ext fun u => hinj ((DFunLike.congr_fun h u).trans (hf u).symm)⟩
  · change Coalgebra.counit (f u) = Coalgebra.counit u
    rw [← CoalgHomClass.counit_comp_apply (QuantumMatrix.slToGl k q n), hf,
      CoalgHomClass.counit_comp_apply]
  · let g := (Uq.ofRootLattice q (glLattice n) : _ →ₐ[k] Uq k q (glLattice n)).toLinearMap
    have hfg : ∀ w, TensorProduct.map g g (Algebra.TensorProduct.map f f w) =
        TensorProduct.map (j : U →ₗ[k] Uq k q (glLattice n)) j w := fun w => by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => exact congrArg₂ (· ⊗ₜ[k] ·) (hf x) (hf y)
    refine TensorProduct.map_injective_of_flat_flat g g hinj hinj ?_
    refine (hfg _).trans ((CoalgHomClass.map_comp_comul_apply j u).trans ?_)
    rw [← hf]
    exact (CoalgHomClass.map_comp_comul_apply (QuantumMatrix.slToGl k q n) (f u)).symm

/-- **The map to the dual.** The map from `O_q(SL_n)` to the dual of `U` is the official pairing
with `U_q(sl_n)`, read along the map from `U` to `U_q(sl_n)`. -/
theorem toDual_eq_slPairing (j' : U →ₐc[k] Uq k q (RootDatum.rootLattice (glCartan n)))
    (h : (QuantumMatrix.slToGl k q n).comp j' = j) (a : (OqSL k q n).1) (u : U) :
    QuantumGroup.GlPairing.toDual hq j hj a u = QuantumMatrix.slPairing q n hq a (j' u) := by
  have key : (QuantumMatrix.slPairing q n hq).comp OqM.toOqSL =
      (QuantumMatrix.restrictSl k q n).comp (QuantumGroup.GlPairing.pairM hq) :=
    OqM.hom_ext fun a b => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, OqM.toOqSL_x, QuantumMatrix.slPairing, OqSL.lift_x,
        QuantumGroup.GlPairing.pairM, OqM.lift_x, entry_eq]
      rfl
  obtain ⟨b, rfl⟩ := OqM.toOqSL_surjective a
  rw [QuantumGroup.GlPairing.toDual_toOqSL, ← h]
  exact congrArg (fun f => f (j' u)) (DFunLike.congr_fun key b).symm

end Restriction

end Published2.Links.GlPairing
