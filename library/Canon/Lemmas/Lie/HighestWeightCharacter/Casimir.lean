/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Lie.HighestWeightCharacter.Symmetry
import Mathlib.LinearAlgebra.Trace

/-!
# The Casimir element on the weight spaces of a highest weight module

Dual families for the Killing form, made of a basis of the Cartan subalgebra and of root vectors
`e α`, `f α` of the positive roots, give a central element `∑ h h' + ∑ (e α f α + f α e α)` of the
enveloping algebra.  On a finite-dimensional highest weight module its trace on a weight space
gives Freudenthal's formula, with `(λ, ν)` the value of `λ` at the element of the Cartan
subalgebra that represents `ν`.

## Main results

* `LieAlgebra.IsKilling.exists_rootVectors`: opposite root vectors.
* `LieAlgebra.IsKilling.commute_casimir`: the element of dual families is central.
* `LieAlgebra.IsKilling.exists_traces_of_highest`: the traces of the products of opposite root
  vectors, their recursion along a root string and their sum.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module UniversalEnvelopingAlgebra

namespace LieAlgebra.IsKilling

open formalCharacter

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- Opposite root vectors with Killing product one. -/
theorem exists_rootVectors :
    ∃ e f : H.root → L, ∀ α : H.root, e α ∈ rootSpace H (α.1 : H → K) ∧
      f α ∈ rootSpace H (((rootSystem H).reflectionPerm α α).1 : H → K) ∧
        killingForm K L (e α) (f α) = 1 := by
  suffices h : ∀ α : H.root, ∃ e f : L, e ∈ rootSpace H (α.1 : H → K) ∧
      f ∈ rootSpace H (((rootSystem H).reflectionPerm α α).1 : H → K) ∧
        killingForm K L e f = 1 by
    choose e f h using h
    exact ⟨e, f, h⟩
  intro α
  obtain ⟨e, _, t, he, -⟩ := exists_sl2_of_root α
  obtain ⟨w, hw, hne⟩ : ∃ w ∈ rootSpace H (-(α.1 : H → K)), killingForm K L e w ≠ 0 := by
    by_contra! hcon
    exact t.e_ne_zero (by
      simpa using mem_ker_killingForm_of_mem_rootSpace_of_forall_rootSpace_neg K L H he hcon)
  refine ⟨e, (killingForm K L e w)⁻¹ • w, he, ?_, by simp [hne]⟩
  rw [coe_reflectionPerm_self]
  exact Submodule.smul_mem _ _ hw

omit [CharZero K] [FiniteDimensional K L] [IsKilling K L] in
/-- The element of two families that expand every vector in each other is central. -/
theorem commute_casimir {ι' : Type*} [Fintype ι'] {v v' : ι' → L}
    (hv : ∀ y, ∑ i, killingForm K L y (v' i) • v i = y)
    (hv' : ∀ y, ∑ i, killingForm K L (v i) y • v' i = y)
    (a : UniversalEnvelopingAlgebra K L) : Commute (∑ i, ι K (v i) * ι K (v' i)) a := by
  set Z := ∑ i, ι K (v i) * ι K (v' i) with hZ
  have hz : ∀ z : L, Commute Z (ι K z) := fun z => by
    have h1 : ∀ i, ι K (v i) * ι K (v' i) * ι K z - ι K z * (ι K (v i) * ι K (v' i)) =
        -(ι K ⁅z, v i⁆ * ι K (v' i) + ι K (v i) * ι K ⁅z, v' i⁆) := fun i => by
      simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, sub_mul, mul_sub, mul_assoc]
      abel
    have h2 : ∑ i, ι K ⁅z, v i⁆ * ι K (v' i) + ∑ i, ι K (v i) * ι K ⁅z, v' i⁆ = 0 := by
      have hl : ∀ i, ι K ⁅z, v i⁆ =
          ∑ j, killingForm K L ⁅z, v i⁆ (v' j) • ι K (v j) := fun i => by
        conv_lhs => rw [← hv ⁅z, v i⁆, map_sum]
        simp only [map_smul]
      have hr : ∀ i, ι K ⁅z, v' i⁆ =
          ∑ j, killingForm K L (v j) ⁅z, v' i⁆ • ι K (v' j) := fun i => by
        conv_lhs => rw [← hv' ⁅z, v' i⁆, map_sum]
        simp only [map_smul]
      simp only [hl, hr, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [traceForm_apply_lie_apply', neg_smul, neg_add_cancel]
    show Z * ι K z = ι K z * Z
    rw [← sub_eq_zero, hZ, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_neg_distrib, Finset.sum_add_distrib, h2,
      neg_zero]
  induction a using UniversalEnvelopingAlgebra.induction_left with
  | one => exact Commute.one_right Z
  | smul r a ha => exact ha.smul_right r
  | add a c ha hc => exact ha.add_right hc
  | ι_mul x a ha => exact (hz x).mul_right ha

variable {b : (rootSystem H).Base} {V : Type*} [AddCommGroup V] [Module K V]
  [Module (UniversalEnvelopingAlgebra K L) V]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) V]

/-- Opposite root vectors of Killing product one bracket to the element that represents the
root. -/
theorem lie_rootVectors {α : H.root} {e f : L} (he : e ∈ rootSpace H (α.1 : H → K))
    (hf : f ∈ rootSpace H (((rootSystem H).reflectionPerm α α).1 : H → K))
    (hef : killingForm K L e f = 1) :
    ⁅e, f⁆ = ((cartanEquivDual H).symm ((rootSystem H).root α) : L) := by
  rw [coe_reflectionPerm_self] at hf
  rw [lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg he hf, hef, one_smul]
  rfl

/-- A product of root vectors of opposite roots preserves the weight spaces. -/
theorem ι_ι_smul_mem_weightSpace {α : H.root} {e f : L} (he : e ∈ rootSpace H (α.1 : H → K))
    (hf : f ∈ rootSpace H (((rootSystem H).reflectionPerm α α).1 : H → K)) {ν : Dual K H} {w : V}
    (hw : w ∈ weightSpace H V ν) : (ι K e * ι K f) • w ∈ weightSpace H V ν := by
  have h := ι_smul_mem_weightSpace he (ι_smul_mem_weightSpace hf hw)
  rwa [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, neg_add_cancel_right,
    ← mul_smul] at h

variable (H) in
omit [IsTriangularizable K H L] [CharZero K] [IsKilling K L] [FiniteDimensional K L]
  [H.IsCartanSubalgebra] in
/-- An element of the enveloping algebra that preserves a weight space, as an operator on it. -/
theorem exists_restrict {u : UniversalEnvelopingAlgebra K L} {ν : Dual K H}
    (hu : ∀ w ∈ weightSpace H V ν, u • w ∈ weightSpace H V ν) :
    ∃ T : Module.End K (weightSpace H V ν), ∀ w, (T w : V) = u • (w : V) :=
  ⟨(Algebra.lsmul K K V u).restrict hu, fun _ => rfl⟩

variable [FiniteDimensional K V] {g : V} {μ : Dual K H}

open scoped Classical in
/-- **Freudenthal's formula.**  In a finite-dimensional module generated by a vector of highest
weight `μ` there are numbers `T α ν`, the traces of `e α f α` on the weight spaces, which satisfy
the recursion along the strings of the positive roots and whose sum is the value of the Casimir
element. -/
theorem exists_traces_of_highest
    (hn : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ι K x • g = 0)
    (hh : ∀ h : H, ι K (h : L) • g = μ h • g)
    (hgen : ∀ m : V, ∃ u : UniversalEnvelopingAlgebra K L, u • g = m) :
    ∃ T : H.root → Dual K H → K,
      (∀ α ν, weightSpace H V ν = ⊥ → T α ν = 0) ∧
      (∀ α ν, T α ν - T α (ν + (rootSystem H).root α) =
        ν ((cartanEquivDual H).symm ((rootSystem H).root α)) * finrank K (weightSpace H V ν)) ∧
      ∀ ν, ∑ α : H.root with b.IsPos α, 2 * T α ν =
        (μ ((cartanEquivDual H).symm μ) - ν ((cartanEquivDual H).symm ν) +
          ∑ α : H.root with b.IsPos α, (μ + ν) ((cartanEquivDual H).symm ((rootSystem H).root α))) *
            finrank K (weightSpace H V ν) := by
  classical
  obtain ⟨e, f, hef⟩ := exists_rootVectors (H := H)
  have hmap : ∀ (α : H.root) ν, ∀ w ∈ weightSpace H V ν,
      (ι K (e α) * ι K (f α)) • w ∈ weightSpace H V ν :=
    fun α ν w hw => ι_ι_smul_mem_weightSpace (hef α).1 (hef α).2.1 hw
  choose Tend hTend using fun α ν => exists_restrict (V := V) H (hmap α ν)
  -- the values of the commutator
  have hbr : ∀ (α : H.root) (w : V), (ι K (e α) * ι K (f α)) • w = (ι K (f α) * ι K (e α)) • w +
      ι K ((cartanEquivDual H).symm ((rootSystem H).root α) : L) • w := fun α w => by
    rw [mul_smul, mul_smul, ι_smul_ι_smul, lie_rootVectors (hef α).1 (hef α).2.1 (hef α).2.2]
  -- opposite order, read on the neighbouring weight space
  have hopp : ∀ (α : H.root) ν, ∃ Q : Module.End K (weightSpace H V ν),
      (∀ w, (Q w : V) = (ι K (f α) * ι K (e α)) • (w : V)) ∧
        LinearMap.trace K _ Q = LinearMap.trace K _ (Tend α (ν + (rootSystem H).root α)) := by
    intro α ν
    have hup : ∀ w ∈ weightSpace H V ν,
        ι K (e α) • w ∈ weightSpace H V (ν + (rootSystem H).root α) :=
      fun w hw => ι_smul_mem_weightSpace (hef α).1 hw
    have hdown : ∀ w ∈ weightSpace H V (ν + (rootSystem H).root α),
        ι K (f α) • w ∈ weightSpace H V ν := fun w hw => by
      have h := ι_smul_mem_weightSpace (hef α).2.1 hw
      rwa [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
        add_neg_cancel_right] at h
    let E := (Algebra.lsmul K K V (ι K (e α))).restrict hup
    let F := (Algebra.lsmul K K V (ι K (f α))).restrict hdown
    refine ⟨F ∘ₗ E, fun w => (mul_smul _ _ _).symm, ?_⟩
    rw [LinearMap.trace_comp_comm']
    exact congrArg _ (LinearMap.ext fun w => Subtype.ext ((mul_smul _ _ _).symm.trans
      (hTend α _ w).symm))
  have hstring : ∀ α ν, LinearMap.trace K _ (Tend α ν) -
      LinearMap.trace K _ (Tend α (ν + (rootSystem H).root α)) =
        ν ((cartanEquivDual H).symm ((rootSystem H).root α)) * finrank K (weightSpace H V ν) := by
    intro α ν
    obtain ⟨Q, hQ, hQt⟩ := hopp α ν
    rw [← hQt, ← map_sub, ← LinearMap.trace_id K (weightSpace H V ν), ← smul_eq_mul, ← map_smul]
    refine congrArg _ (LinearMap.ext fun w => Subtype.ext ?_)
    rw [LinearMap.sub_apply, Submodule.coe_sub, hTend, hQ, hbr, add_sub_cancel_left,
      mem_weightSpace_iff.1 w.2]
    rfl
  refine ⟨fun α ν => LinearMap.trace K _ (Tend α ν), fun α ν hν => ?_, hstring, fun ν => ?_⟩
  · have : Subsingleton (weightSpace H V ν) := Submodule.subsingleton_iff_eq_bot.2 hν
    simp only [Subsingleton.elim (Tend α ν) 0, map_zero]
  -- the dual families
  let P : Finset H.root := Finset.univ.filter fun α => b.IsPos α
  let bH := finBasis K H
  let h' : Fin (finrank K H) → H := fun k => (cartanEquivDual H).symm (bH.coord k)
  let v : Fin (finrank K H) ⊕ P ⊕ P → L :=
    Sum.elim (fun k => (bH k : L)) (Sum.elim (fun α => e α) fun α => f α)
  let v' : Fin (finrank K H) ⊕ P ⊕ P → L :=
    Sum.elim (fun k => (h' k : L)) (Sum.elim (fun α => f α) fun α => e α)
  have hHκ : ∀ x y : H, killingForm K L (x : L) y = cartanEquivDual H x y := fun x y => by
    rw [cartanEquivDual_apply_apply]
    rfl
  have hH0 : ∀ y : H, (y : L) ∈ rootSpace H (0 : H → K) := fun y => by
    rw [← LieSubmodule.mem_toSubmodule, rootSpace_zero_eq]
    exact y.2
  have hroot0 : ∀ (α : H.root) {x : L}, x ∈ rootSpace H (α.1 : H → K) → ∀ y : H,
      killingForm K L x y = 0 := fun α x hx y => by
    refine killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H hx (hH0 y) ?_
    rw [add_zero]
    exact fun h => (Finset.mem_filter.1 α.2).2 h
  have horth : ∀ {β γ : H.root} {x y : L}, x ∈ rootSpace H (β.1 : H → K) →
      y ∈ rootSpace H (γ.1 : H → K) → γ ≠ (rootSystem H).reflectionPerm β β →
        killingForm K L x y = 0 := fun {β γ x y} hx hy hne => by
    refine killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H hx hy fun h => hne ?_
    refine Subtype.ext (DFunLike.coe_injective ?_)
    rw [coe_reflectionPerm_self, eq_neg_of_add_eq_zero_right h]
  have hnotpos : ∀ {β γ : H.root}, b.IsPos β → b.IsPos γ →
      γ ≠ (rootSystem H).reflectionPerm β β := fun {β γ} hβ hγ h => by
    let := (rootSystem H).indexNeg
    rw [h] at hγ
    exact ((RootPairing.Base.IsPos.neg_iff_not b β).1 hγ) hβ
  have hrefl : ∀ β : H.root, (rootSystem H).reflectionPerm ((rootSystem H).reflectionPerm β β)
      ((rootSystem H).reflectionPerm β β) = β := fun β => by
    refine Subtype.ext (DFunLike.coe_injective ?_)
    rw [coe_reflectionPerm_self, coe_reflectionPerm_self, neg_neg]
  have hv : ∀ y, ∑ i, killingForm K L y (v' i) • v i = y := by
    let Φ : L →ₗ[K] L := ∑ i, ((killingForm K L).flip (v' i)).smulRight (v i)
    suffices h : ⊤ ≤ LinearMap.eqLocus Φ LinearMap.id by
      intro y
      simpa [Φ, LinearMap.sum_apply] using h (Submodule.mem_top (x := y))
    intro y _
    have hy : y ∈ ⨆ χ : LieModule.Weight K H L, genWeightSpace L (χ : H → K) := by
      rw [iSup_genWeightSpace_eq_top']
      trivial
    refine LieSubmodule.iSup_induction (motive := fun z => z ∈ LinearMap.eqLocus Φ LinearMap.id) _
      hy (fun χ y hy => ?_) (Submodule.zero_mem _) fun _ _ => Submodule.add_mem _
    · show Φ y = y
      rw [show Φ y = ∑ i, killingForm K L y (v' i) • v i from LinearMap.sum_apply ..]
      simp only [Fintype.sum_sum_type, v, v', Sum.elim_inl, Sum.elim_inr]
      by_cases hχ : χ.IsZero
      · obtain ⟨y, rfl⟩ : ∃ y' : H, (y' : L) = y := by
          have h0 : y ∈ rootSpace H (0 : H → K) := by rwa [hχ.eq] at hy
          rw [← LieSubmodule.mem_toSubmodule, rootSpace_zero_eq] at h0
          exact ⟨⟨y, h0⟩, rfl⟩
        have he : ∀ α : P, killingForm K L (y : L) (e α) = 0 := fun α => by
          rw [traceForm_comm]; exact hroot0 _ (hef α).1 y
        have hf : ∀ α : P, killingForm K L (y : L) (f α) = 0 := fun α => by
          rw [traceForm_comm]; exact hroot0 _ (hef α).2.1 y
        simp only [he, hf, zero_smul, Finset.sum_const_zero, add_zero, h', hHκ]
        have hc : ∀ k, cartanEquivDual H y ((cartanEquivDual H).symm (bH.coord k)) =
            bH.repr y k := fun k => by
          rw [← hHκ, traceForm_comm, hHκ, LinearEquiv.apply_symm_apply, Basis.coord_apply]
        simp only [hc]
        have h := congrArg (H.toSubmodule.subtype) (bH.sum_repr y)
        simp only [map_sum, map_smul] at h
        exact h
      · let β : H.root := ⟨χ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hχ⟩⟩
        have hy' : y ∈ rootSpace H (β.1 : H → K) := hy
        have hline : ∀ {γ : H.root} {x : L}, x ∈ rootSpace H (γ.1 : H → K) → x ≠ 0 →
            ∀ z ∈ rootSpace H (γ.1 : H → K), ∃ c : K, c • x = z := fun {γ x} hx hx0 z hz => by
          obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨x, hx⟩ : rootSpace H (γ.1 : H → K))
            (by simpa [Subtype.ext_iff] using hx0)).1
              (finrank_rootSpace_eq_one γ.1 (Finset.mem_filter.1 γ.2).2) ⟨z, hz⟩
          exact ⟨c, congrArg Subtype.val hc⟩
        have hHzero : ∀ k, killingForm K L y (h' k : L) = 0 := fun k => hroot0 β hy' _
        simp only [hHzero, zero_smul, Finset.sum_const_zero, zero_add]
        let := (rootSystem H).indexNeg
        rcases RootPairing.Base.IsPos.or_neg b β with hβ | hβ
        · have he : ∀ α : P, killingForm K L y (e α) = 0 := fun α =>
            horth hy' (hef α).1 (hnotpos hβ (Finset.mem_filter.1 α.2).2)
          simp only [he, zero_smul, Finset.sum_const_zero, add_zero]
          rw [Finset.sum_eq_single (⟨β, Finset.mem_filter.2 ⟨Finset.mem_univ _, hβ⟩⟩ : P)]
          · obtain ⟨c, rfl⟩ := hline (hef β).1 (fun h => by simpa [h] using (hef β).2.2) y hy'
            rw [map_smul, LinearMap.smul_apply, (hef β).2.2, smul_eq_mul, mul_one]
          · intro α _ hα
            rw [horth hy' (hef α).2.1 fun h => hα ?_, zero_smul]
            have := congrArg (fun γ : H.root => (rootSystem H).reflectionPerm γ γ) h
            simp only [hrefl] at this
            exact Subtype.ext this
          · simp
        · change b.IsPos ((rootSystem H).reflectionPerm β β) at hβ
          have hf : ∀ α : P, killingForm K L y (f α) = 0 := fun α => by
            refine horth hy' (hef α).2.1 fun h => ?_
            have := congrArg (fun γ : H.root => (rootSystem H).reflectionPerm γ γ) h
            simp only [hrefl] at this
            exact hnotpos (Finset.mem_filter.1 α.2).2 hβ (by rw [this])
          simp only [hf, zero_smul, Finset.sum_const_zero, zero_add]
          rw [Finset.sum_eq_single
            (⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hβ⟩⟩ : P)]
          · have hfne : f ((rootSystem H).reflectionPerm β β) ≠ 0 := fun h => by
              simpa [h] using (hef ((rootSystem H).reflectionPerm β β)).2.2
            have hmem := (hef ((rootSystem H).reflectionPerm β β)).2.1
            rw [hrefl] at hmem
            obtain ⟨c, rfl⟩ := hline hmem hfne y hy'
            rw [map_smul, LinearMap.smul_apply, traceForm_comm, (hef _).2.2, smul_eq_mul, mul_one]
          · intro α _ hα
            rw [horth hy' (hef α).1 fun h => hα (Subtype.ext h), zero_smul]
          · simp
  have hv' : ∀ y, ∑ i, killingForm K L (v i) y • v' i = y := fun y => by
    refine sub_eq_zero.1 ((killingForm_nondegenerate K L).2 _ fun z => ?_)
    rw [map_sub, sub_eq_zero, map_sum]
    conv_rhs => rw [← hv z, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  -- the Casimir element is a scalar
  set c : K := μ ((cartanEquivDual H).symm μ) +
    ∑ α : H.root with b.IsPos α, μ ((cartanEquivDual H).symm ((rootSystem H).root α))
  set Z := ∑ i, ι K (v i) * ι K (v' i)
  have hZw : ∀ {ρ : Dual K H} {w : V}, w ∈ weightSpace H V ρ → Z • w =
      ρ ((cartanEquivDual H).symm ρ) • w + ∑ α ∈ P, ((ι K (e α) * ι K (f α)) • w +
        (ι K (f α) * ι K (e α)) • w) := by
    intro ρ w hw
    have hcart : ∀ k, (ι K (bH k : L) * ι K (h' k : L)) • w = (ρ (h' k) * ρ (bH k)) • w :=
      fun k => by
        rw [mul_smul, mem_weightSpace_iff.1 hw, smul_comm, mem_weightSpace_iff.1 hw, smul_smul]
    have hsum : ∑ k, ρ (h' k) * ρ (bH k) = ρ ((cartanEquivDual H).symm ρ) := by
      have h := congrArg ρ (bH.sum_repr ((cartanEquivDual H).symm ρ))
      rw [← h, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : bH.repr ((cartanEquivDual H).symm ρ) k = ρ (h' k) := by
        rw [← Basis.coord_apply, ← (cartanEquivDual H).apply_symm_apply (bH.coord k), ← hHκ,
          traceForm_comm, hHκ, LinearEquiv.apply_symm_apply]
      rw [map_smul, smul_eq_mul, hk]
    simp only [Z, Fintype.sum_sum_type, v, v', Sum.elim_inl, Sum.elim_inr, add_smul,
      Finset.sum_smul, hcart]
    rw [← Finset.sum_smul, hsum, ← Finset.sum_add_distrib, Finset.sum_coe_sort P fun α =>
      (ι K (e α) * ι K (f α)) • w + (ι K (f α) * ι K (e α)) • w]
  have hg : g ∈ weightSpace H V μ := mem_weightSpace_iff.2 hh
  have hZg : Z • g = c • g := by
    rw [hZw hg, add_smul, Finset.sum_smul]
    refine congrArg _ (Finset.sum_congr rfl fun α hα => ?_)
    rw [hbr, mul_smul, hn α (Finset.mem_filter.1 hα).2 _ (hef α).1, smul_zero, zero_add, add_zero,
      hh]
  have hscalar : ∀ w : V, Z • w = c • w := fun w => by
    obtain ⟨u, rfl⟩ := hgen w
    rw [← mul_smul, (commute_casimir hv hv' u).eq, mul_smul, hZg, smul_comm]
  -- traces
  choose Q hQ hQt using fun α => hopp α ν
  have hend : ν ((cartanEquivDual H).symm ν) • (LinearMap.id : Module.End K (weightSpace H V ν)) +
      ∑ α ∈ P, (Tend α ν + Q α) = c • LinearMap.id := by
    refine LinearMap.ext fun w => Subtype.ext ?_
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Submodule.coe_add, AddSubmonoidClass.coe_finsetSum,
      Submodule.coe_smul, hTend, hQ]
    rw [← hZw w.2, hscalar]
  have htr := congrArg (LinearMap.trace K (weightSpace H V ν)) hend
  simp only [map_add, map_sum, map_smul, LinearMap.trace_id, hQt, smul_eq_mul] at htr
  have hsplit : ∑ α ∈ P, 2 * LinearMap.trace K _ (Tend α ν) =
      ∑ α ∈ P, (LinearMap.trace K _ (Tend α ν) +
          LinearMap.trace K _ (Tend α (ν + (rootSystem H).root α))) +
        ∑ α ∈ P, ν ((cartanEquivDual H).symm ((rootSystem H).root α)) *
          finrank K (weightSpace H V ν) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by linear_combination hstring α ν
  rw [← Finset.sum_mul] at hsplit
  simp only [c, LinearMap.add_apply, Finset.sum_add_distrib] at htr hsplit ⊢
  linear_combination hsplit + htr

end LieAlgebra.IsKilling

end
