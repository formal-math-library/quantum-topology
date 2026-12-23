/-
Averaging over finitely many commuting actions of groups with normalised integrals.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Action
import Canon.Lemmas.InvariantTheory.Comodule.Finiteness

/-!
# Averaging over commuting actions

For finitely many commuting actions of smooth groups with normalised integrals there is a
linear projection of the algebra onto the functions fixed by all of them which is linear over
these functions and preserves every subspace stable under the actions.  Hence the functions fixed
by commuting actions of one group form an algebra of finite type when the algebra is one.

## Main results

* `GarsideBaxter.MooreTachikawa.exists_averaging`: the projection.
* `GarsideBaxter.MooreTachikawa.fg_fixed`: the fixed functions are finitely generated.
-/

noncomputable section

open TensorProduct HopfAlgebra RightComodule

namespace GarsideBaxter.MooreTachikawa

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
  {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions] {μ : G.functions →ₗ[ℂ] ℂ}

/-- A form on the group moves an element to a multiple of itself, up to a subspace that holds the
differences of its translates. -/
theorem reynolds_sub_smul_mem (a : HamiltonianAction P G) (φ : G.functions →ₗ[ℂ] ℂ)
    {W : Submodule ℂ A} {x : A} (h : ∀ g, a.act g x - x ∈ W) :
    a.coaction.reynolds φ x - φ 1 • x ∈ W := by
  obtain ⟨y, hy⟩ := mem_range_rTensor_of_forall_point (N := W)
    (z := a.coaction.coact x - x ⊗ₜ 1) fun g ↦ by
      rw [map_sub, map_sub, ← reynolds_apply, ← a.act_eq_reynolds]
      simpa using h g
  have key : TensorProduct.rid ℂ A (φ.lTensor A (W.subtype.rTensor G.functions y)) =
      a.coaction.reynolds φ x - φ 1 • x := by
    rw [hy, map_sub, map_sub, ← reynolds_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  rw [← key, rid_lTensor_rTensor]
  exact (TensorProduct.rid ℂ W (φ.lTensor W y)).2

/-- The Reynolds operator moves an element within a subspace that holds the differences of its
translates. -/
theorem reynolds_sub_mem (a : HamiltonianAction P G) (hμ : IsNormalizedIntegral μ)
    {W : Submodule ℂ A} {x : A} (h : ∀ g, a.act g x - x ∈ W) :
    a.coaction.reynolds μ x - x ∈ W := by
  simpa only [hμ.map_one, one_smul] using reynolds_sub_smul_mem a μ h

section Family

variable {κ : Type} {G : κ → ComplexAlgebraicGroup} [∀ k, Algebra.Smooth ℂ (G k).functions]
  {μ : ∀ k, (G k).functions →ₗ[ℂ] ℂ} {d : ∀ k, HamiltonianAction P (G k)}

/-- The averaging over a finite set of the actions. -/
theorem exists_averaging_finset (hμ : ∀ k, IsNormalizedIntegral (μ k))
    (hcomm : ∀ k l, k ≠ l → ∀ g h x, (d k).act g ((d l).act h x) = (d l).act h ((d k).act g x))
    (t : Finset κ) :
    ∃ R : A →ₗ[ℂ] A, (∀ x, ∀ k ∈ t, ∀ g, (d k).act g (R x) = R x) ∧
      (∀ s, (∀ k ∈ t, ∀ g, (d k).act g s = s) → ∀ x, R (s * x) = s * R x) ∧
      (∀ W : Submodule ℂ A, (∀ k g, ∀ x ∈ W, (d k).act g x ∈ W) → ∀ x ∈ W, R x ∈ W) ∧
      ∀ W : Submodule ℂ A, (∀ k g, ∀ x ∈ W, (d k).act g x ∈ W) →
        ∀ x, (∀ k ∈ t, ∀ g, (d k).act g x - x ∈ W) → R x - x ∈ W := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨LinearMap.id, by simp, by simp, fun W _ x hx ↦ hx, by simp⟩
  | insert k t hk ih =>
    obtain ⟨R, hR₁, hR₂, hR₃, hR₄⟩ := ih
    have hfix : ∀ x g, (d k).act g ((d k).coaction.reynolds (μ k) x) =
        (d k).coaction.reynolds (μ k) x := fun x g ↦ by
      rw [(d k).act_eq_reynolds, reynolds_point_of_mem_invariants _ g
        ((d k).coaction.reynolds_mem_invariants (hμ k) x)]
    have heq : ∀ l ∈ t, ∀ g x, (d l).act g ((d k).coaction.reynolds (μ k) x) =
        (d k).coaction.reynolds (μ k) ((d l).act g x) := fun l hl g x ↦
      (isEquivariant_of_forall_point (P := (d k).coaction) (Q := (d k).coaction)
        (f := ((d l).act g).toLinearMap) fun h y ↦ by
          simp only [AlgHom.toLinearMap_apply, ← (d k).act_eq_reynolds]
          exact hcomm l k (fun e ↦ hk (e ▸ hl)) g h y).reynolds_apply (μ k) x
    have hstab : ∀ W : Submodule ℂ A, (∀ k g, ∀ x ∈ W, (d k).act g x ∈ W) →
        ∀ x ∈ W, (d k).coaction.reynolds (μ k) x ∈ W := fun W hW x hx ↦
      (isStable_of_forall_point fun g y hy ↦
        (d k).act_eq_reynolds g y ▸ hW k g y hy).reynolds_mem (μ k) hx
    refine ⟨(d k).coaction.reynolds (μ k) ∘ₗ R, fun x l hl g ↦ ?_, fun s hs x ↦ ?_,
      fun W hW x hx ↦ hstab W hW _ (hR₃ W hW x hx), fun W hW x hx ↦ ?_⟩
    · rcases Finset.mem_insert.mp hl with rfl | hl
      · exact hfix _ g
      · rw [LinearMap.comp_apply, heq l hl, hR₁ x l hl]
    · rw [LinearMap.comp_apply, LinearMap.comp_apply,
        hR₂ s (fun l hl ↦ hs l (Finset.mem_insert_of_mem hl)),
        (d k).isAlgebraCoaction.reynolds_mul (μ k)
          ((d k).mem_invariants (hs k (Finset.mem_insert_self k t)))]
    · have h₁ := hstab W hW _ (hR₄ W hW x fun l hl ↦ hx l (Finset.mem_insert_of_mem hl))
      have h₂ := reynolds_sub_mem (d k) (hμ k) (hx k (Finset.mem_insert_self k t))
      rw [map_sub] at h₁
      simpa using add_mem h₁ h₂

/-- A projection onto the functions fixed by commuting actions of finitely many groups. -/
theorem exists_averaging [Finite κ] (hμ : ∀ k, IsNormalizedIntegral (μ k))
    (hcomm : ∀ k l, k ≠ l → ∀ g h x, (d k).act g ((d l).act h x) = (d l).act h ((d k).act g x))
    {S : Subalgebra ℂ A} (hS : ∀ x, x ∈ S ↔ ∀ k g, (d k).act g x = x) :
    ∃ R : A →ₗ[ℂ] A, (∀ x, R x ∈ S) ∧ (∀ s ∈ S, ∀ x, R (s * x) = s * R x) ∧
      (∀ W : Submodule ℂ A, (∀ k g, ∀ x ∈ W, (d k).act g x ∈ W) → ∀ x ∈ W, R x ∈ W) ∧
      ∀ W : Submodule ℂ A, (∀ k g, ∀ x ∈ W, (d k).act g x ∈ W) →
        ∀ x, (∀ k g, (d k).act g x - x ∈ W) → R x - x ∈ W := by
  have := Fintype.ofFinite κ
  obtain ⟨R, h₁, h₂, h₃, h₄⟩ := exists_averaging_finset (d := d) hμ hcomm Finset.univ
  exact ⟨R, fun x ↦ (hS _).mpr fun k ↦ h₁ x k (Finset.mem_univ k),
    fun s hs ↦ h₂ s fun k _ ↦ (hS s).mp hs k, h₃,
    fun W hW x hx ↦ h₄ W hW x fun k _ ↦ hx k⟩

end Family

variable {κ : Type} {d : κ → HamiltonianAction P G}

/-- The functions fixed by finitely many commuting actions are finitely generated. -/
theorem fg_fixed [Finite κ] [Algebra.FiniteType ℂ A] (hμ : IsNormalizedIntegral μ)
    (hcomm : ∀ k l, k ≠ l → ∀ g h x, (d k).act g ((d l).act h x) = (d l).act h ((d k).act g x))
    {S : Subalgebra ℂ A} (hS : ∀ x, x ∈ S ↔ ∀ k g, (d k).act g x = x) : S.FG := by
  classical
  have key : ∀ t : Finset κ, ∃ T : Subalgebra ℂ A, T.FG ∧
      ∀ x, x ∈ T ↔ ∀ k ∈ t, ∀ g, (d k).act g x = x := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => exact ⟨⊤, Algebra.FiniteType.out, by simp⟩
    | insert k t hk ih =>
      obtain ⟨T, hTfg, hT⟩ := ih
      have : Algebra.FiniteType ℂ T := (Subalgebra.fg_iff_finiteType T).mp hTfg
      have hst : (d k).coaction.IsStable (Subalgebra.toSubmodule T) :=
        isStable_of_forall_point fun g x hx ↦ (hT _).mpr fun l hl h ↦ by
          rw [← (d k).act_eq_reynolds, hcomm l k (fun e ↦ hk (e ▸ hl)), (hT x).mp hx l hl h]
      let Q := (d k).isAlgebraCoaction.restrict T hst
      have hQ := (d k).isAlgebraCoaction.isAlgebraCoaction_restrict T hst
      have hval := (d k).isAlgebraCoaction.isEquivariant_val T hst
      refine ⟨hQ.invariantSubalgebra.map T.val, (fg_invariantSubalgebra hQ hμ).map _,
        fun x ↦ ⟨?_, fun hx ↦ ?_⟩⟩
      · rintro ⟨y, hy, rfl⟩ l hl g
        rcases Finset.mem_insert.mp hl with rfl | hl
        · rw [(d l).act_eq_reynolds]
          exact reynolds_point_of_mem_invariants _ g
            (hval.map_mem_invariants (m := y) hy)
        · exact (hT _).mp y.2 l hl g
      · have hxT : x ∈ T := (hT x).mpr fun l hl ↦ hx l (Finset.mem_insert_of_mem hl)
        refine ⟨⟨x, hxT⟩, mem_invariants_of_forall_point (P := Q) fun g ↦ Subtype.ext ?_, rfl⟩
        exact (hval.reynolds_apply g.toLinearMap ⟨x, hxT⟩).trans
          (((d k).act_eq_reynolds g x).symm.trans (hx k (Finset.mem_insert_self k t) g))
  have := Fintype.ofFinite κ
  obtain ⟨T, hTfg, hT⟩ := key Finset.univ
  rwa [show S = T from SetLike.ext fun x ↦
    (hS x).trans ((hT x).trans ⟨fun h k ↦ h k (Finset.mem_univ k), fun h k _ ↦ h k⟩).symm]

end GarsideBaxter.MooreTachikawa
