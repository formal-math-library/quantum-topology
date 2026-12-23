/-
Rational representations are locally finite, with regular matrix entries.
-/
import Mathlib.Data.Finsupp.Encodable
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky
import Mathlib.RingTheory.MvPolynomial
import Canon.LinearAlgebraicGroup.Representation

/-!
# Rational representations and morphisms of algebraic groups

A representation of a complex linear algebraic group is called rational in the books if every
vector lies in an invariant subspace of finite dimension on which the group acts by a morphism of
algebraic groups to `GL m ℂ`, that is, by matrices whose entries are regular functions.  This is
the same as `LinearAlgebraicGroup.IsRational`: all matrix coefficients are regular.

## Main statements

* `LinearAlgebraicGroup.isRational_iff_forall_exists_matrix`: the two definitions agree.
-/

open Cardinal

namespace LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {R : Representation ℂ G V}

variable (n) in
/-- The algebra of regular functions on `GL n ℂ` has countable dimension. -/
theorem rank_regularFunctions_le_aleph0 : Module.rank ℂ (regularFunctions n ℂ) ≤ ℵ₀ := by
  set s : Set (GL n ℂ → ℂ) :=
    Set.range (fun (p : n × n) (g : GL n ℂ) => (g : Matrix n n ℂ) p.1 p.2) ∪
      {fun g : GL n ℂ => ((g : Matrix n n ℂ).det)⁻¹} with hs
  have hc : Countable s := ((Set.finite_range _).union (Set.finite_singleton _)).countable
  have hr : (regularFunctions n ℂ).toSubmodule =
      LinearMap.range (MvPolynomial.aeval (R := ℂ) ((↑) : s → GL n ℂ → ℂ)).toLinearMap := by
    rw [regularFunctions, ← hs, Algebra.adjoin_eq_range]
    rfl
  change Module.rank ℂ (regularFunctions n ℂ).toSubmodule ≤ ℵ₀
  rw [hr]
  refine (rank_range_le _).trans ?_
  rw [MvPolynomial.rank_eq_lift, lift_le_aleph0]
  exact mk_le_aleph0

/-- A representation is rational exactly when every vector lies in an invariant subspace of finite
dimension on which the group acts by matrices whose entries are regular functions: `b` is a basis
of the subspace and `f` the matrix. -/
theorem isRational_iff_forall_exists_matrix :
    IsRational G R ↔ ∀ v : V, ∃ (m : ℕ) (b : Fin m → V) (f : Matrix (Fin m) (Fin m) (GL n ℂ → ℂ)),
      LinearIndependent ℂ b ∧ v ∈ Submodule.span ℂ (Set.range b) ∧
        (∀ i j, f i j ∈ regularFunctions n ℂ) ∧ ∀ (g : G) j, R g (b j) = ∑ i, f i j g • b i := by
  constructor
  · intro h v
    set W : Submodule ℂ V := Submodule.span ℂ (Set.range fun g : G => R g v) with hW
    have hWR : ∀ g : G, ∀ w ∈ W, R g w ∈ W := fun g w hw => by
      have h1 : W ≤ W.comap (R g) := by
        rw [hW, Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact Submodule.subset_span ⟨g * k, by simp⟩
      exact h1 hw
    have hvW : v ∈ W := Submodule.subset_span ⟨1, by simp⟩
    -- the matrix coefficients with `v` embed the dual of `W` in the regular functions on `G`
    let c : Module.Dual ℂ W →ₗ[ℂ] G → ℂ :=
      { toFun := fun φ g => φ ⟨R g v, hWR g v hvW⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hc : Function.Injective c := by
      refine (injective_iff_map_eq_zero c).2 fun φ hφ => LinearMap.ext fun w => ?_
      obtain ⟨φ', hφ'⟩ := φ.exists_extend
      have h1 : W ≤ LinearMap.ker φ' := by
        rw [hW, Submodule.span_le]
        rintro _ ⟨g, rfl⟩
        exact (DFunLike.congr_fun hφ' ⟨R g v, hWR g v hvW⟩).trans (congrFun hφ g)
      exact (DFunLike.congr_fun hφ' w).symm.trans (h1 w.2)
    let r : regularFunctions n ℂ →ₗ[ℂ] G → ℂ :=
      { toFun := fun f g => f.1 g
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hcr : ∀ φ, c φ ∈ LinearMap.range r := fun φ => by
      obtain ⟨φ', hφ'⟩ := φ.exists_extend
      obtain ⟨f, hf, hfg⟩ := h v φ'
      exact ⟨⟨f, hf⟩, funext fun g => (hfg g).symm.trans
        (DFunLike.congr_fun hφ' ⟨R g v, hWR g v hvW⟩)⟩
    have hrank : Module.rank ℂ (Module.Dual ℂ W) ≤ ℵ₀ := by
      have h1 := LinearMap.lift_rank_le_of_injective (c.codRestrict _ hcr)
        (fun _ _ he => hc (congrArg Subtype.val he))
      have h2 : Module.rank ℂ (LinearMap.range r) ≤ ℵ₀ := by
        rw [← lift_le_aleph0]
        exact (lift_rank_range_le r).trans (lift_le_aleph0.2 (rank_regularFunctions_le_aleph0 n))
      rw [← lift_le_aleph0]
      exact h1.trans (lift_le_aleph0.2 h2)
    have hfin : FiniteDimensional ℂ W := by
      rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff]
      by_contra hlt
      exact absurd ((lift_rank_lt_rank_dual (not_lt.1 hlt)).trans_le hrank)
        (not_lt.2 (by simpa using not_lt.1 hlt))
    let b := Module.finBasis ℂ W
    choose φ hφ using fun i => (b.coord i).exists_extend
    choose f hf hfg using fun i j => h (b j : V) (φ i)
    refine ⟨_, fun i => (b i : V), f, ?_, ?_, hf, fun g j => ?_⟩
    · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    · rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨b.repr ⟨v, hvW⟩, Eq.trans ?_ (congrArg Subtype.val (b.sum_repr ⟨v, hvW⟩))⟩
      rw [Submodule.coe_sum]
      rfl
    · have h1 := congrArg Subtype.val (b.sum_repr ⟨R g (b j), hWR g _ (b j).2⟩)
      refine h1.symm.trans ?_
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hfg, Submodule.coe_smul]
      exact congrArg (· • (b i : V))
        (DFunLike.congr_fun (hφ i) ⟨R g (b j), hWR g _ (b j).2⟩).symm
  · intro h v φ
    obtain ⟨m, b, f, -, hv, hf, hb⟩ := h v
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hv
    refine ⟨∑ j, a j • ∑ i, φ (b i) • f i j, sum_mem fun j _ => Subalgebra.smul_mem _
      (sum_mem fun i _ => Subalgebra.smul_mem _ (hf i j) _) _, fun g => ?_⟩
    simp [hb, Finset.sum_apply, mul_comm]

end LinearAlgebraicGroup
