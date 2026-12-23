import Canon.Lemmas.Lie.Hopf.Antipode
import Canon.Lemmas.RingTheory.BalancedTensorGenerators
import Canon.Lie.VermaModule

/-!
# The Verma module as an induced module

Let `g` be a semisimple Lie algebra with a splitting Cartan subalgebra `h` and a system of
positive roots, `B = h ⊕ n` the Borel subalgebra and `K_{λ - ρ}` its one-dimensional module on
which `n` acts by zero and `h` acts by `λ - ρ`.

## Main statement

* `LieAlgebra.IsKilling.existsUnique_shiftedVermaModule_addEquiv`: the Verma module `M(λ)`, which
  `ShiftedVermaModule` gives as a quotient of `U(g)`, is the tensor product
  `U(g) ⊗_{U(B)} K_{λ - ρ}`, by exactly one isomorphism that takes `u ⊗ v` to the class of `u`.
-/

noncomputable section

open LieModule Module MulOpposite UniversalEnvelopingAlgebra

namespace LieAlgebra.IsKilling

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base) (l : Dual K H)

/-- In the Verma module `M(λ)` every element `r` of the enveloping algebra of the Borel subalgebra
acts on the generator by the number by which it acts on `K_{λ - ρ}`. -/
theorem mk_lift_eq_of_smul_eq (B : LieSubalgebra K L)
    (hB : B.toSubmodule = H.toSubmodule ⊔
      ⨆ α : {α : H.root // b.IsPos α}, (rootSpace H (α.1.1 : H → K)).toSubmodule)
    {V : Type*} [AddCommGroup V] [Module K V] [Module (UniversalEnvelopingAlgebra K B) V]
    [IsScalarTower K (UniversalEnvelopingAlgebra K B) V] {v : V} (hv : v ≠ 0)
    (hn : ∀ α : H.root, b.IsPos α → ∀ x : B, (x : L) ∈ rootSpace H (α.1 : H → K) → ι K x • v = 0)
    (hh : ∀ (x : B) (hx : (x : L) ∈ H), ι K x • v = (l - halfSumPos H b) ⟨x, hx⟩ • v)
    (r : UniversalEnvelopingAlgebra K B) {c : K} (hc : r • v = c • v) :
    (Submodule.Quotient.mk (lift K ((ι K).comp B.incl) r) : ShiftedVermaModule H b l) =
      c • Submodule.Quotient.mk 1 := by
  have hs (u : UniversalEnvelopingAlgebra K L) :
      (Submodule.Quotient.mk u : ShiftedVermaModule H b l) = u • Submodule.Quotient.mk 1 := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  let S : Submodule K L :=
    { carrier := {x | ∃ hx : x ∈ B, ∃ c : K, ι K (⟨x, hx⟩ : B) • v = c • v ∧
        (Submodule.Quotient.mk (ι K x) : ShiftedVermaModule H b l) = c • Submodule.Quotient.mk 1}
      add_mem' := by
        rintro x y ⟨hx, c, hc, hc'⟩ ⟨hy, d, hd, hd'⟩
        refine ⟨add_mem hx hy, c + d, ?_, ?_⟩
        · rw [add_smul, ← hc, ← hd, ← add_smul, ← map_add]
          rfl
        · rw [map_add, Submodule.Quotient.mk_add, hc', hd', add_smul]
      zero_mem' := ⟨zero_mem B, 0, by
        rw [zero_smul, show (⟨0, zero_mem B⟩ : B) = 0 from rfl, map_zero, zero_smul], by
        rw [map_zero, Submodule.Quotient.mk_zero, zero_smul]⟩
      smul_mem' := by
        rintro a x ⟨hx, c, hc, hc'⟩
        refine ⟨B.smul_mem a hx, a * c, ?_, ?_⟩
        · rw [mul_smul, ← hc, ← smul_assoc, ← map_smul]
          rfl
        · rw [map_smul, mul_smul, ← hc', ← Submodule.Quotient.mk_smul] }
  have hBS : B.toSubmodule ≤ S := by
    conv_lhs => rw [hB]
    refine sup_le (fun x hx => ?_) (iSup_le fun α x hx => ?_)
    · have hxB : x ∈ B := (le_sup_left.trans_eq hB.symm : H.toSubmodule ≤ B.toSubmodule) hx
      refine ⟨hxB, _, hh ⟨x, hxB⟩ hx, ?_⟩
      rw [← Submodule.Quotient.mk_smul, ← Algebra.algebraMap_eq_smul_one]
      exact (Submodule.Quotient.eq _).2 (Ideal.subset_span (Or.inr ⟨⟨x, hx⟩, rfl⟩))
    · have hxB : x ∈ B := (((le_iSup (fun α : {α : H.root // b.IsPos α} =>
        (rootSpace H (α.1.1 : H → K)).toSubmodule) α).trans le_sup_right).trans_eq hB.symm) hx
      refine ⟨hxB, 0, by rw [hn α.1 α.2 ⟨x, hxB⟩ hx, zero_smul], ?_⟩
      rw [zero_smul]
      exact (Submodule.Quotient.mk_eq_zero _).2 (Ideal.subset_span (Or.inl ⟨α.1, α.2, x, hx, rfl⟩))
  have key : ∀ r : UniversalEnvelopingAlgebra K B, ∃ c : K, r • v = c • v ∧
      (Submodule.Quotient.mk (lift K ((ι K).comp B.incl) r) : ShiftedVermaModule H b l) =
        c • Submodule.Quotient.mk 1 := by
    intro r
    induction r using UniversalEnvelopingAlgebra.induction_on with
    | algebraMap a =>
      refine ⟨a, algebraMap_smul _ _ _, ?_⟩
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Submodule.Quotient.mk_smul]
    | ι x =>
      obtain ⟨_, c, hc, hc'⟩ := hBS x.2
      exact ⟨c, hc, by rw [lift_ι_apply]; exact hc'⟩
    | mul r s hr hs' =>
      obtain ⟨c, hc, hc'⟩ := hr
      obtain ⟨d, hd, hd'⟩ := hs'
      refine ⟨d * c, ?_, ?_⟩
      · rw [mul_smul, hd, smul_comm, hc, mul_smul]
      · rw [map_mul, ← smul_eq_mul, Submodule.Quotient.mk_smul, hd', smul_comm, ← hs, hc', mul_smul]
    | add r s hr hs' =>
      obtain ⟨c, hc, hc'⟩ := hr
      obtain ⟨d, hd, hd'⟩ := hs'
      exact ⟨c + d, by rw [add_smul, hc, hd, add_smul], by
        rw [map_add, Submodule.Quotient.mk_add, hc', hd', add_smul]⟩
  obtain ⟨d, hd, hd'⟩ := key r
  rw [hd', smul_left_injective K hv (hd.symm.trans hc)]

/-- **The Verma module is induced from the Borel subalgebra.**  Let `B = h ⊕ n` be the Borel
subalgebra of the base `b`, acting on `U(g)` by multiplication on the right, and let `V` be its
one-dimensional module `K_{λ - ρ}`: it is spanned by a vector `v ≠ 0` on which the root spaces of
the positive roots act by zero and the Cartan subalgebra `h` acts by `λ - ρ`.  Then there is
exactly one isomorphism `U(g) ⊗_{U(B)} V ≃ M(λ)` of modules over `U(g)` that takes `u ⊗ v` to the
class of `u`. -/
theorem existsUnique_shiftedVermaModule_addEquiv (B : LieSubalgebra K L)
    (hB : B.toSubmodule = H.toSubmodule ⊔
      ⨆ α : {α : H.root // b.IsPos α}, (rootSpace H (α.1.1 : H → K)).toSubmodule)
    [Module (UniversalEnvelopingAlgebra K B)ᵐᵒᵖ (UniversalEnvelopingAlgebra K L)]
    (hr : ∀ (r : UniversalEnvelopingAlgebra K B) (u : UniversalEnvelopingAlgebra K L),
      op r • u = u * lift K ((ι K).comp B.incl) r)
    {V : Type*} [AddCommGroup V] [Module K V] [Module (UniversalEnvelopingAlgebra K B) V]
    [IsScalarTower K (UniversalEnvelopingAlgebra K B) V] {v : V} (hv : v ≠ 0)
    (hV : ∀ w : V, ∃ c : K, c • v = w)
    (hn : ∀ α : H.root, b.IsPos α → ∀ x : B, (x : L) ∈ rootSpace H (α.1 : H → K) → ι K x • v = 0)
    (hh : ∀ (x : B) (hx : (x : L) ∈ H), ι K x • v = (l - halfSumPos H b) ⟨x, hx⟩ • v) :
    ∃! e : BalancedTensorProduct (UniversalEnvelopingAlgebra K B) (UniversalEnvelopingAlgebra K L)
        V ≃+ ShiftedVermaModule H b l,
      (∀ u, e (BalancedTensorProduct.tmul _ u v) = Submodule.Quotient.mk u) ∧
        ∀ a u w, e (BalancedTensorProduct.tmul _ (a * u) w) =
          a • e (BalancedTensorProduct.tmul _ u w) := by
  let e₀ : K ≃ₗ[K] V := LinearEquiv.ofBijective (LinearMap.toSpanSingleton K V v)
    ⟨smul_left_injective K hv, hV⟩
  have he₀ (w : V) : e₀.symm w • v = w := e₀.apply_symm_apply w
  have hev (a : K) : e₀.symm (a • v) = a := e₀.symm_apply_apply a
  have hs (u : UniversalEnvelopingAlgebra K L) :
      (Submodule.Quotient.mk u : ShiftedVermaModule H b l) = u • Submodule.Quotient.mk 1 := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  let f : UniversalEnvelopingAlgebra K L →+ V →+ ShiftedVermaModule H b l :=
    AddMonoidHom.mk' (fun u => AddMonoidHom.mk'
      (fun w => e₀.symm w • (Submodule.Quotient.mk u : ShiftedVermaModule H b l))
      fun w w' => by rw [map_add, add_smul])
      fun u u' => AddMonoidHom.ext fun w => by
        change e₀.symm w • (Submodule.Quotient.mk (u + u') : ShiftedVermaModule H b l) =
          e₀.symm w • (Submodule.Quotient.mk u : ShiftedVermaModule H b l) +
            e₀.symm w • (Submodule.Quotient.mk u' : ShiftedVermaModule H b l)
        rw [Submodule.Quotient.mk_add, smul_add]
  have hf (u : UniversalEnvelopingAlgebra K L) (r : UniversalEnvelopingAlgebra K B) (w : V) :
      f (op r • u) w = f u (r • w) := by
    change e₀.symm w • (Submodule.Quotient.mk (op r • u) : ShiftedVermaModule H b l) =
      e₀.symm (r • w) • (Submodule.Quotient.mk u : ShiftedVermaModule H b l)
    obtain ⟨c, hc⟩ := hV (r • v)
    have hw : r • w = (e₀.symm w * c) • v := by
      rw [mul_smul, hc, smul_comm, he₀]
    rw [hw, hev, hr, ← smul_eq_mul, Submodule.Quotient.mk_smul,
      mk_lift_eq_of_smul_eq H b l B hB hv hn hh r hc.symm, mul_smul, smul_comm u c, ← hs]
  have hadd (u u' : UniversalEnvelopingAlgebra K L) :
      BalancedTensorProduct.tmul (UniversalEnvelopingAlgebra K B) (u + u') v =
        BalancedTensorProduct.tmul _ u v + BalancedTensorProduct.tmul _ u' v := by
    simp [BalancedTensorProduct.tmul, TensorProduct.add_tmul]
  have hneg (u : UniversalEnvelopingAlgebra K L) :
      BalancedTensorProduct.tmul (UniversalEnvelopingAlgebra K B) (-u) v =
        -BalancedTensorProduct.tmul _ u v := by
    simp [BalancedTensorProduct.tmul, TensorProduct.neg_tmul]
  -- every element of the tensor product is `u ⊗ v`
  have hT (z : BalancedTensorProduct (UniversalEnvelopingAlgebra K B)
      (UniversalEnvelopingAlgebra K L) V) : ∃ u, BalancedTensorProduct.tmul _ u v = z := by
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp [BalancedTensorProduct.tmul]⟩
    | tmul u w =>
      refine ⟨e₀.symm w • u, ?_⟩
      have h1 : e₀.symm w • u =
          op (algebraMap K (UniversalEnvelopingAlgebra K B) (e₀.symm w)) • u := by
        rw [hr, AlgHom.commutes, ← Algebra.commutes, Algebra.smul_def]
      rw [h1, BalancedTensorProduct.op_smul_tmul, algebraMap_smul, he₀]
      rfl
    | add x y hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨u', hu'⟩ := hy
      refine ⟨u + u', ?_⟩
      rw [map_add, ← hu, ← hu']
      simp [BalancedTensorProduct.tmul, TensorProduct.add_tmul]
  -- the elements of the left ideal vanish in the tensor product
  have hI (u : UniversalEnvelopingAlgebra K L) (hu : u ∈ vermaIdeal H b l) :
      BalancedTensorProduct.tmul (UniversalEnvelopingAlgebra K B) u v = 0 := by
    have hB1 (a : UniversalEnvelopingAlgebra K L) (x : B) :
        BalancedTensorProduct.tmul (UniversalEnvelopingAlgebra K B) (a * ι K (x : L)) v =
          BalancedTensorProduct.tmul _ a (ι K x • v) := by
      rw [← BalancedTensorProduct.op_smul_tmul, hr, lift_ι_apply]
      rfl
    suffices h : ∀ a : UniversalEnvelopingAlgebra K L,
        BalancedTensorProduct.tmul (UniversalEnvelopingAlgebra K B) (a * u) v = 0 by
      simpa using h 1
    induction hu using Submodule.span_induction with
    | mem u hu =>
      rintro a
      rcases hu with ⟨α, hα, x, hx, rfl⟩ | ⟨h, rfl⟩
      · have hxB : x ∈ B := (((le_iSup (fun α : {α : H.root // b.IsPos α} =>
          (rootSpace H (α.1.1 : H → K)).toSubmodule) ⟨α, hα⟩).trans le_sup_right).trans_eq
            hB.symm) hx
        rw [hB1 a ⟨x, hxB⟩, hn α hα ⟨x, hxB⟩ hx]
        simp [BalancedTensorProduct.tmul]
      · have hxB : (h : L) ∈ B :=
          (le_sup_left.trans_eq hB.symm : H.toSubmodule ≤ B.toSubmodule) h.2
        have h1 : a * algebraMap K (UniversalEnvelopingAlgebra K L) ((l - halfSumPos H b) h) =
            op (algebraMap K (UniversalEnvelopingAlgebra K B) ((l - halfSumPos H b) h)) • a := by
          rw [hr, AlgHom.commutes]
        rw [mul_sub, sub_eq_add_neg, hadd, hneg, hB1 a ⟨h, hxB⟩, hh ⟨h, hxB⟩ h.2, h1,
          BalancedTensorProduct.op_smul_tmul, algebraMap_smul]
        exact add_neg_cancel _
    | zero => intro a; simp [BalancedTensorProduct.tmul]
    | add x y _ _ hx hy => exact fun a => by rw [mul_add, hadd, hx, hy, add_zero]
    | smul c x _ hx => exact fun a => by rw [smul_eq_mul, ← mul_assoc]; exact hx _
  let F := BalancedTensorProduct.lift f hf
  have hF (u : UniversalEnvelopingAlgebra K L) (w : V) :
      F (BalancedTensorProduct.tmul _ u w) = e₀.symm w • Submodule.Quotient.mk u := rfl
  have hF1 (u : UniversalEnvelopingAlgebra K L) :
      F (BalancedTensorProduct.tmul _ u v) = Submodule.Quotient.mk u := by
    rw [hF, ← one_smul K v, hev, one_smul]
  have hbij : Function.Bijective F := by
    refine ⟨(injective_iff_map_eq_zero F).2 fun z hz => ?_, fun m => ?_⟩
    · obtain ⟨u, rfl⟩ := hT z
      rw [hF1] at hz
      exact hI u ((Submodule.Quotient.mk_eq_zero _).1 hz)
    · obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      exact ⟨_, hF1 u⟩
  refine ⟨AddEquiv.ofBijective F hbij, ⟨hF1, fun a u w => ?_⟩, fun e he => AddEquiv.ext fun z => ?_⟩
  · change F _ = a • F _
    rw [hF, hF, ← smul_eq_mul, Submodule.Quotient.mk_smul, smul_comm]
  · obtain ⟨u, rfl⟩ := hT z
    exact (he.1 u).trans (hF1 u).symm

end LieAlgebra.IsKilling

end
