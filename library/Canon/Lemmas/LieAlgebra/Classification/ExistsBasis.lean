/-
Every Lie algebra with non-degenerate Killing form has a basis with the Cartan matrix of a base.
-/
import Mathlib.Algebra.Lie.Basis.Base
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-!
# Existence of a basis of a semisimple Lie algebra

Let `L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field of
characteristic zero, `H` a splitting Cartan subalgebra and `b` a base of the root system of `H`.
We construct a basis of `L` in the sense of `LieAlgebra.Basis` (generators `h i`, `e i`, `f i`
with the Chevalley-Serre relations that do not involve `ad e` or `ad f` twice), indexed by the
simple roots, whose matrix is the Cartan matrix of `b`. With the isomorphism theorem
`LieAlgebra.Basis.equivOfReindex` this reduces the classification of the simple Lie algebras to
that of the Cartan matrices.

## Main results

* `LieAlgebra.IsKilling.lie_ne_zero_of_mem_rootSpace`: if `α`, `β` and `α + β` are roots, the
  bracket of non-zero root vectors of `α` and `β` is not zero.
* `LieAlgebra.IsKilling.rootSpace_le_of_isPos`, `LieAlgebra.IsKilling.rootSpace_neg_le_of_isPos`:
  a Lie subalgebra that contains the root spaces of the simple roots (of their negatives)
  contains those of all positive roots (of their negatives).
* `LieAlgebra.IsKilling.exists_basis_cartanMatrix`: the basis, for a given base.
* `LieAlgebra.IsKilling.exists_cartanSubalgebra_base_basis`: over an algebraically closed field,
  a Cartan subalgebra, a base and a basis exist.
-/

namespace LieAlgebra.IsKilling

open LieModule Module Set

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- A non-zero vector of the root space of a root spans it. -/
lemma exists_smul_eq_of_mem_rootSpace {α : Weight K H L} (hα : α.IsNonZero) {x y : L}
    (hx : x ∈ rootSpace H α) (hx0 : x ≠ 0) (hy : y ∈ rootSpace H α) : ∃ c : K, c • x = y := by
  simpa using (finrank_eq_one_iff_of_nonzero' ⟨x, hx⟩ (by simpa using hx0)).mp
    (finrank_rootSpace_eq_one _ hα) ⟨_, hy⟩

/-- If `α`, `β` and `α + β` are roots, the bracket of non-zero root vectors of `α` and of `β`
is non-zero. -/
lemma lie_ne_zero_of_mem_rootSpace {α β : Weight K H L} (hα : α.IsNonZero) (hβ : β.IsNonZero)
    (hαβ : rootSpace H (α + β : H → K) ≠ ⊥) {e x : L} (he : e ∈ rootSpace H α) (he0 : e ≠ 0)
    (hx : x ∈ rootSpace H β) (hx0 : x ≠ 0) : ⁅e, x⁆ ≠ 0 := by
  obtain ⟨h, e', f, isSl2, he', hf⟩ := exists_isSl2Triple_of_weight_isNonZero hα
  obtain rfl := isSl2.h_eq_coroot hα he' hf
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_mem_rootSpace hα he' isSl2.e_ne_zero he
  have hc : c ≠ 0 := by rintro rfl; simp at he0
  obtain ⟨xt, hxt, hxt0⟩ := (chainTop α β).exists_ne_zero
  have prim : isSl2.HasPrimitiveVectorWith xt (chainLength α β : K) :=
    have := lie_mem_genWeightSpace_of_mem_genWeightSpace he' hxt
    ⟨hxt0, (chainLength_smul _ _ hxt).symm, by rwa [genWeightSpace_add_chainTop _ _ hα] at this⟩
  have hp1 : 1 ≤ chainTopCoeff α β := by
    have := (rootSpace_zsmul_add_ne_bot_iff α β hα 1).mp (by simpa using hαβ)
    lia
  have hpm : chainTopCoeff α β ≤ chainLength α β := chainTopCoeff_le_chainLength α β
  obtain ⟨n, hn⟩ : ∃ n, chainTopCoeff α β = n + 1 := ⟨chainTopCoeff α β - 1, by lia⟩
  have hy : (toEnd K L L f ^ (n + 1)) xt ∈ rootSpace H β := by
    have := toEnd_pow_apply_mem hf hxt (n + 1)
    rw [coe_chainTop', hn] at this
    convert this using 2
    module
  have hy0 : (toEnd K L L f ^ (n + 1)) xt ≠ 0 :=
    prim.pow_toEnd_f_ne_zero_of_eq_nat rfl (by lia)
  obtain ⟨d, rfl⟩ := exists_smul_eq_of_mem_rootSpace hβ hy hy0 hx
  have hd : d ≠ 0 := by rintro rfl; simp at hx0
  rw [smul_lie, lie_smul, smul_smul, prim.lie_e_pow_succ_toEnd_f n, smul_smul]
  refine smul_ne_zero (mul_ne_zero (mul_ne_zero hc hd) (mul_ne_zero ?_ ?_))
    (prim.pow_toEnd_f_ne_zero_of_eq_nat rfl (by lia))
  · exact_mod_cast Nat.succ_ne_zero n
  · rw [sub_ne_zero]
    exact_mod_cast (by lia : chainLength α β ≠ n)


/-- A Lie subalgebra containing the root spaces of two roots `α` and `β` contains the root space
of a root `γ = α + β`. -/
lemma rootSpace_le_of_add {S : LieSubalgebra K L} {α β γ : Weight K H L} (hα : α.IsNonZero)
    (hβ : β.IsNonZero) (hγ0 : γ.IsNonZero) (hγ : (γ : H → K) = α + β)
    (hαS : ∀ x ∈ rootSpace H α, x ∈ S) (hβS : ∀ x ∈ rootSpace H β, x ∈ S) :
    ∀ x ∈ rootSpace H γ, x ∈ S := by
  obtain ⟨e, he, he0⟩ := α.exists_ne_zero
  obtain ⟨x, hx, hx0⟩ := β.exists_ne_zero
  have h1 : ⁅e, x⁆ ≠ 0 := lie_ne_zero_of_mem_rootSpace hα hβ
    (by rw [← hγ]; exact γ.genWeightSpace_ne_bot) he he0 hx hx0
  have h2 : ⁅e, x⁆ ∈ rootSpace H γ := by
    have := lie_mem_genWeightSpace_of_mem_genWeightSpace he hx
    rwa [← hγ] at this
  intro y hy
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_mem_rootSpace hγ0 h2 h1 hy
  exact S.smul_mem c (S.lie_mem (hαS e he) (hβS x hx))

/-- A Lie subalgebra containing the root spaces of the simple roots of a base contains the root
space of every positive root. -/
lemma rootSpace_le_of_isPos (b : (rootSystem H).Base) {S : LieSubalgebra K L}
    (hS : ∀ i ∈ b.support, ∀ x ∈ rootSpace H (i : Weight K H L), x ∈ S) {i : H.root}
    (hi : b.IsPos i) : ∀ x ∈ rootSpace H (i : Weight K H L), x ∈ S := by
  refine hi.induction_on_add (p := fun i => ∀ x ∈ rootSpace H (i : Weight K H L), x ∈ S) hS ?_
  intro i j k hk hi hj
  refine rootSpace_le_of_add (α := (j : Weight K H L)) (β := (i : Weight K H L))
    (γ := (k : Weight K H L)) (LieSubalgebra.isNonZero_coe_root j)
    (LieSubalgebra.isNonZero_coe_root i) (LieSubalgebra.isNonZero_coe_root k) ?_ (hS j hj) hi
  have := congrArg (fun φ : Dual K H => (φ : H → K)) hk
  funext x
  have hx := congrFun this x
  simp only [rootSystem_root_apply, LinearMap.add_apply, Weight.toLinear_apply] at hx
  rw [hx, Pi.add_apply, add_comm]

/-- A Lie subalgebra containing the root spaces of the negatives of the simple roots of a base
contains the root space of the negative of every positive root. -/
lemma rootSpace_neg_le_of_isPos (b : (rootSystem H).Base) {S : LieSubalgebra K L}
    (hS : ∀ i ∈ b.support, ∀ x ∈ rootSpace H (-(i : Weight K H L) : Weight K H L), x ∈ S)
    {i : H.root} (hi : b.IsPos i) :
    ∀ x ∈ rootSpace H (-(i : Weight K H L) : Weight K H L), x ∈ S := by
  refine hi.induction_on_add
    (p := fun i => ∀ x ∈ rootSpace H (-(i : Weight K H L) : Weight K H L), x ∈ S) hS ?_
  intro i j k hk hi hj
  refine rootSpace_le_of_add (α := -(j : Weight K H L)) (β := -(i : Weight K H L))
    (LieSubalgebra.isNonZero_coe_root j).neg (LieSubalgebra.isNonZero_coe_root i).neg
    (LieSubalgebra.isNonZero_coe_root k).neg ?_ (hS j hj) hi
  have := congrArg (fun φ : Dual K H => (φ : H → K)) hk
  funext x
  have hx := congrFun this x
  simp only [rootSystem_root_apply, LinearMap.add_apply, Weight.toLinear_apply] at hx
  rw [Weight.coe_neg, Weight.coe_neg, Weight.coe_neg, Pi.add_apply, Pi.neg_apply, Pi.neg_apply,
    Pi.neg_apply, hx]
  ring


/-- Every finite-dimensional Lie algebra with non-degenerate Killing form, with a splitting
Cartan subalgebra `H`, has a basis in the sense of `LieAlgebra.Basis` for every base `b` of the
root system of `H`: it is indexed by the simple roots, its matrix is the Cartan matrix of
`b` and its `h i` are the simple coroots. -/
theorem exists_basis_cartanMatrix_coroot (b : (rootSystem H).Base) :
    ∃ B : LieAlgebra.Basis b.support H, B.A = b.cartanMatrix ∧
      ∀ i, B.h i = ((coroot ((i : H.root) : Weight K H L) : H) : L) := by
  have key : ∀ i : b.support, ∃ e f : L,
      IsSl2Triple ((coroot ((i : H.root) : Weight K H L) : H) : L) e f ∧
        e ∈ rootSpace H ((i : H.root) : Weight K H L) ∧
        f ∈ rootSpace H (-((i : H.root) : Weight K H L) : Weight K H L) := by
    intro i
    obtain ⟨h, e, f, t, he, hf⟩ :=
      exists_isSl2Triple_of_weight_isNonZero (LieSubalgebra.isNonZero_coe_root (i : H.root))
    exact ⟨e, f, t.h_eq_coroot (LieSubalgebra.isNonZero_coe_root (i : H.root)) he hf ▸ t, he, hf⟩
  choose e f ht he hf using key
  have hab : IsLieAbelian H := inferInstance
  have hspan : Submodule.span K
      (range fun i : b.support => ((coroot ((i : H.root) : Weight K H L) : H) : L)) =
      H.toSubmodule := by
    have h1 : Submodule.span K ((rootSystem H).coroot '' b.support) = ⊤ := by
      rw [b.span_coroot_support]
      exact RootPairing.IsRootSystem.span_coroot_eq_top
    have h2 : (range fun i : b.support => ((coroot ((i : H.root) : Weight K H L) : H) : L)) =
        H.toSubmodule.subtype '' ((rootSystem H).coroot '' b.support) := by
      ext x
      simp
    rw [h2, Submodule.span_image, h1, Submodule.map_top, Submodule.range_subtype]
  have hhh : ∀ i j : b.support, ⁅((coroot ((i : H.root) : Weight K H L) : H) : L),
      ((coroot ((j : H.root) : Weight K H L) : H) : L)⁆ = 0 := by
    intro i j
    rw [← LieSubalgebra.coe_bracket, trivial_lie_zero, ZeroMemClass.coe_zero]
  refine ⟨{ A := b.cartanMatrix
            h := fun i => ((coroot ((i : H.root) : Weight K H L) : H) : L)
            e := e
            f := f
            cartan_eq_lieSpan := ?_
            span_ef := ?_
            linInd := ?_
            nondegen := b.cartanMatrix_nondegenerate
            sl2 := ht
            lie_h_h := hhh
            lie_h_e := ?_
            lie_h_f := ?_
            lie_e_f_ne := ?_ }, rfl, fun _ => rfl⟩
  · -- the Cartan subalgebra is spanned by the simple coroots
    apply LieSubalgebra.toSubmodule_injective
    rw [LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero, hspan]
    rintro - ⟨i, rfl⟩ - ⟨j, rfl⟩
    exact hhh i j
  · -- generation
    set S := LieSubalgebra.lieSpan K L (range e ∪ range f) with hSdef
    have heS : ∀ i, e i ∈ S := fun i => LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩)
    have hfS : ∀ i, f i ∈ S := fun i => LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)
    have hHS : ∀ x ∈ H, x ∈ S := by
      intro x hx
      rw [← LieSubalgebra.mem_toSubmodule, ← hspan] at hx
      refine Submodule.span_le.mpr ?_ hx
      rintro - ⟨i, rfl⟩
      change ((coroot ((i : H.root) : Weight K H L) : H) : L) ∈ S
      rw [← (ht i).lie_e_f]
      exact S.lie_mem (heS i) (hfS i)
    have hpos : ∀ i ∈ b.support, ∀ x ∈ rootSpace H (i : Weight K H L), x ∈ S := by
      intro i hi x hx
      obtain ⟨c, rfl⟩ := exists_smul_eq_of_mem_rootSpace (LieSubalgebra.isNonZero_coe_root i)
        (he ⟨i, hi⟩) (ht ⟨i, hi⟩).e_ne_zero hx
      exact S.smul_mem c (heS _)
    have hneg : ∀ i ∈ b.support,
        ∀ x ∈ rootSpace H (-(i : Weight K H L) : Weight K H L), x ∈ S := by
      intro i hi x hx
      obtain ⟨c, rfl⟩ := exists_smul_eq_of_mem_rootSpace
        (LieSubalgebra.isNonZero_coe_root i).neg (hf ⟨i, hi⟩) (ht ⟨i, hi⟩).f_ne_zero hx
      exact S.smul_mem c (hfS _)
    rw [eq_top_iff]
    rintro x -
    have hx : x ∈ ⨆ χ : Weight K H L, genWeightSpace L χ := by
      simp [iSup_genWeightSpace_eq_top' K H L]
    induction hx using LieSubmodule.iSup_induction' with
    | zero => exact S.zero_mem
    | add y z _ _ hy hz => exact S.add_mem hy hz
    | mem χ y hy =>
      by_cases hχ : χ.IsZero
      · refine hHS y ?_
        have hy0 : y ∈ rootSpace H (0 : H → K) := by rwa [← hχ]
        rwa [rootSpace_zero_eq, LieSubalgebra.mem_toLieSubmodule] at hy0
      · let i : H.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩
        let _ := (rootSystem H).indexNeg
        rcases RootPairing.Base.IsPos.or_neg b i with hi | hi
        · exact rootSpace_le_of_isPos b hpos hi y hy
        · have hmem := rootSpace_neg_le_of_isPos b hneg hi y
          have hneg_i : (((-i : H.root) : Weight K H L) : H → K) = -(χ : H → K) := by
            have h1 : (rootSystem H).root (-i) = -(rootSystem H).root i := by
              change (rootSystem H).root ((rootSystem H).reflectionPerm i i) = _
              rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
            funext x
            exact congrArg (fun φ : Dual K H => φ x) h1
          have hχ' : (-((-i : H.root) : Weight K H L) : Weight K H L) = χ := by
            ext x
            rw [Weight.coe_neg, hneg_i, neg_neg]
          rw [hχ'] at hmem
          exact hmem hy
  · -- linear independence of the simple coroots
    exact b.linearIndepOn_coroot.linearIndependent.map' H.toSubmodule.subtype
      (Submodule.ker_subtype _)
  · intro i j
    have h1 := lie_eq_smul_of_mem_rootSpace (he i) (coroot ((j : H.root) : Weight K H L))
    have h2 : ((b.cartanMatrix i j : ℤ) : K) =
        ((i : H.root) : Weight K H L) (coroot ((j : H.root) : Weight K H L)) := by
      simpa using b.algebraMap_cartanMatrixIn_apply ℤ i j
    rw [← Int.cast_smul_eq_zsmul K, h2]
    exact h1
  · intro i j
    have h1 := lie_eq_smul_of_mem_rootSpace (hf i) (coroot ((j : H.root) : Weight K H L))
    have h2 : ((b.cartanMatrix i j : ℤ) : K) =
        ((i : H.root) : Weight K H L) (coroot ((j : H.root) : Weight K H L)) := by
      simpa using b.algebraMap_cartanMatrixIn_apply ℤ i j
    rw [← Int.cast_smul_eq_zsmul K, Int.cast_neg, h2]
    exact h1
  · intro i j hij
    have hmem := lie_mem_genWeightSpace_of_mem_genWeightSpace (he i) (hf j)
    have hbot : rootSpace H ((((i : H.root) : Weight K H L) : H → K) +
        ((-((j : H.root) : Weight K H L) : Weight K H L) : H → K)) = ⊥ := by
      by_contra hne
      let χ : Weight K H L := ⟨_, hne⟩
      have hχ : (χ : H → K) = (((i : H.root) : Weight K H L) : H → K) -
          (((j : H.root) : Weight K H L) : H → K) := by
        funext x
        simp [χ, sub_eq_add_neg]
      by_cases hχ0 : χ.IsZero
      · apply hij
        have h1 : ((i : H.root) : Weight K H L) = ((j : H.root) : Weight K H L) := by
          ext x
          have h2 := congrFun hχ x
          rw [hχ0] at h2
          simpa [sub_eq_zero] using h2.symm
        exact Subtype.ext (Subtype.ext h1)
      · refine b.sub_notMem_range_root i.2 j.2
          ⟨⟨χ, by simpa [LieSubalgebra.root] using hχ0⟩, ?_⟩
        ext x
        simpa using congrFun hχ x
    have h0 : ⁅e i, f j⁆ ∈ rootSpace H ((((i : H.root) : Weight K H L) : H → K) +
        ((-((j : H.root) : Weight K H L) : Weight K H L) : H → K)) := hmem
    rw [hbot] at h0
    simpa using h0

/-- A basis whose matrix is the Cartan matrix of a given base exists. -/
theorem exists_basis_cartanMatrix (b : (rootSystem H).Base) :
    ∃ B : LieAlgebra.Basis b.support H, B.A = b.cartanMatrix :=
  (exists_basis_cartanMatrix_coroot b).imp fun _ h => h.1

/-- Over an algebraically closed field of characteristic zero, a finite-dimensional Lie algebra
with non-degenerate Killing form has a Cartan subalgebra `H`, a base `b` of the root system of
`H` and a basis in the sense of `LieAlgebra.Basis` whose matrix is the Cartan matrix of `b`. -/
theorem exists_cartanSubalgebra_base_basis (K L : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L] :
    ∃ (H : LieSubalgebra K L) (_ : H.IsCartanSubalgebra) (b : (rootSystem H).Base)
      (B : LieAlgebra.Basis b.support H), B.A = b.cartanMatrix := by
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isCartanSubalgebra_engel K L
  obtain ⟨b⟩ := (rootSystem (LieSubalgebra.engel K x)).nonempty_base
  exact ⟨LieSubalgebra.engel K x, hx, b, exists_basis_cartanMatrix b⟩

end LieAlgebra.IsKilling
