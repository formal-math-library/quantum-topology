import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.GluedVacuum
import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.Spinor
import Canon.Lemmas.FurtherNotions.FermionTwist.SignedMaps
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Endomorphisms of Fock spaces

The Fock space of a bordism is a module over the Fock spaces of its ends, which are algebras.  It is
an invertible bimodule: together they give all its endomorphisms.

## Main definitions

* `FurtherNotions.EndValues.IsGlued.right l`: the action of the incoming end, from the left.

## Main results

* `FurtherNotions.Fock.finrank_eq`: the dimension of a Fock space.
* `FurtherNotions.EndValues.IsGlued.isTensorProduct`: the endomorphisms of the Fock space of a bordism
  are the tensor product of the Fock spaces of its ends.
-/

noncomputable section

namespace FurtherNotions

open CliffordAlgebra (contractLeft)
open LinearMap (BilinForm)
open Module (Dual finrank Basis)
open TensorProduct

section Contraction

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The part of an element of an exterior algebra that contains the vector `p`. -/
theorem map_add_ι_mul_contractLeft (d : Dual K M) (p : M) (x : ExteriorAlgebra K M) :
    ExteriorAlgebra.map (.id - d.smulRight p) x + ExteriorAlgebra.ι K p * contractLeft d x = x := by
  induction x using exterior_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap, mul_zero, add_zero]
  | add x y hx hy => rw [map_add, map_add, mul_add, add_add_add_comm, hx, hy]
  | ι_mul m x hx =>
    have e : contractLeft d (ExteriorAlgebra.ι K m * x) =
        d m • x - ExteriorAlgebra.ι K m * contractLeft d x :=
      CliffordAlgebra.contractLeft_ι_mul _ _ x
    have h := congrArg (ExteriorAlgebra.ι K p * ·) hx
    simp only [mul_add, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, add_zero] at h
    have h' := congrArg (ExteriorAlgebra.ι K m * ·) hx
    simp only [mul_add, ← mul_assoc] at h'
    rw [map_mul, ExteriorAlgebra.map_apply_ι, e, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, map_sub, map_smul, sub_mul, smul_mul_assoc, h, mul_sub,
      mul_smul_comm, ← mul_assoc, ← h',
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := K) m p), neg_mul]
    abel

/-- A subspace of an exterior algebra that is stable under contractions contains one. -/
theorem one_mem_of_contractLeft_mem [FiniteDimensional K M] {U : Submodule K (ExteriorAlgebra K M)}
    (hU : ∀ d, ∀ x ∈ U, contractLeft d x ∈ U) (h : U ≠ ⊥) : 1 ∈ U := by
  let b := Module.finBasis K M
  obtain ⟨x, hx, hx0, h⟩ : ∃ x ∈ U, x ≠ 0 ∧ ∀ i ∈ Finset.univ, contractLeft (b.coord i) x = 0 := by
    induction (Finset.univ : Finset (Fin (finrank K M))) using Finset.induction_on with
    | empty =>
      obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 h
      exact ⟨x, hx, hx0, fun i hi => (Finset.notMem_empty i hi).elim⟩
    | insert i s _ ih =>
      obtain ⟨x, hx, hx0, h⟩ := ih
      by_cases hi : contractLeft (b.coord i) x = 0
      · exact ⟨x, hx, hx0, (Finset.forall_mem_insert _ _ _).2 ⟨hi, h⟩⟩
      · refine ⟨_, hU _ x hx, hi, (Finset.forall_mem_insert _ _ _).2
          ⟨CliffordAlgebra.contractLeft_contractLeft _ _, fun j hj => ?_⟩⟩
        rw [CliffordAlgebra.contractLeft_comm, h j hj, map_zero, neg_zero]
  have hb (s : Finset (Fin (finrank K M))) (k) : (∑ i ∈ s, (b.coord i).smulRight (b i)) (b k) =
      if k ∈ s then b k else 0 := by
    simp [Finsupp.single_apply]
  have key (s : Finset (Fin (finrank K M))) :
      ExteriorAlgebra.map (.id - ∑ i ∈ s, (b.coord i).smulRight (b i)) x = x := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, sub_zero, ExteriorAlgebra.map_id, AlgHom.id_apply]
    | insert i s hi ih =>
      have e : (.id - ∑ i ∈ insert i s, (b.coord i).smulRight (b i) : M →ₗ[K] M) =
          (.id - ∑ i ∈ s, (b.coord i).smulRight (b i)) ∘ₗ (.id - (b.coord i).smulRight (b i)) := by
        refine b.ext fun k => ?_
        rw [LinearMap.sub_apply, hb, LinearMap.comp_apply, LinearMap.sub_apply _ _ (b k),
          LinearMap.smulRight_apply, Basis.coord_apply, b.repr_self]
        by_cases hk : k = i
        · simp [hk]
        · simp only [LinearMap.id_apply, Finsupp.single_eq_of_ne' hk, zero_smul, sub_zero,
            LinearMap.sub_apply, hb, Finset.mem_insert, hk, false_or]
      have h' := map_add_ι_mul_contractLeft (b.coord i) (b i) x
      rw [h i (Finset.mem_univ i), mul_zero, add_zero] at h'
      rw [e, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, h', ih]
  have h1 : (.id - ∑ i, (b.coord i).smulRight (b i) : M →ₗ[K] M) = 0 := b.ext fun k => by
    rw [LinearMap.sub_apply, hb, if_pos (Finset.mem_univ k), LinearMap.id_apply, sub_self,
      LinearMap.zero_apply]
  obtain ⟨c, hc⟩ : ∃ c, algebraMap K _ c = ExteriorAlgebra.map (0 : M →ₗ[K] M) x := by
    generalize x = y
    induction y using exterior_induction with
    | algebraMap r => exact ⟨r, (AlgHom.commutes _ r).symm⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
    | ι_mul m x _ => exact ⟨0, by rw [map_mul, ExteriorAlgebra.map_apply_ι, LinearMap.zero_apply,
        map_zero, map_zero, zero_mul]⟩
  rw [← h1, key] at hc
  have hc0 : c ≠ 0 := fun e => hx0 (by rw [← hc, e, map_zero])
  have := U.smul_mem c⁻¹ hx
  rwa [← hc, Algebra.algebraMap_eq_smul_one, inv_smul_smul₀ hc0] at this

end Contraction

namespace Fock

variable {K : Type*} [Field K] {V P X : Type*} [AddCommGroup V] [Module K V] [AddCommGroup P]
  [Module K P] [AddCommGroup X] [Module K X] {Q : QuadraticForm K V}

/-- Let every functional on the spinors come from a boundary value.  A linear map on the Fock space
that does not vanish on the unit is injective if boundary values of spinors preserve its kernel. -/
theorem injective_of_act {D : Filling Q P} [FiniteDimensional K P]
    (hQ : ∀ d : Dual K V, ∃ a, ∀ v, QuadraticMap.polar Q a v = d v)
    (hD : Function.Surjective D.pair) {f : Fock D →ₗ[K] X}
    (hf : ∀ v, D.pair v = 0 → ∀ x, f x = 0 → f (act D v x) = 0) (h1 : f (one D) ≠ 0) :
    Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
  obtain ⟨x, rfl⟩ := mk_surjective D x
  by_contra h0
  refine h1 (one_mem_of_contractLeft_mem (U := LinearMap.ker (f ∘ₗ mk D)) (fun d x hx => ?_)
    ((Submodule.ne_bot_iff _).2 ⟨x, hx, fun e => h0 (by rw [e, map_zero])⟩))
  obtain ⟨v, hv⟩ := hQ (d ∘ₗ D.pair)
  have hv0 : D.pair v = 0 := D.pair_eq_zero v fun w hw => by
    rw [hv, LinearMap.comp_apply, hw, map_zero]
  have hd : D.extend v = d := LinearMap.ext fun p => by
    obtain ⟨w, rfl⟩ := hD p
    have := D.extend_add_extend v w
    rwa [hv0, map_zero, add_zero, hv] at this
  have := hf v hv0 _ hx
  rwa [act_mk, preAct_apply, hv0, map_zero, zero_mul, zero_add, hd] at this

/-- The Fock space of a closed manifold is a line. -/
theorem finrank_closed (C : Type*) [AddCommGroup C] [Module K C] [FiniteDimensional K C] :
    finrank K (Fock (Filling.closed (K := K) C)) = 1 := by
  refine le_antisymm ?_ (finrank_closed_pos C)
  have hκ : (Filling.closed (K := K) C).IsKernel (N := Dual K C) .id :=
    ⟨Function.injective_id, fun d _ => ⟨d, rfl⟩, fun n _ => map_zero n⟩
  obtain ⟨b, c, h⟩ := hκ.exists_dual rfl
  refine finrank_le_one (mk _ (ExteriorAlgebra.ιMulti K _ c)) fun x => ?_
  refine Submodule.mem_span_singleton.1 (le_of_eq (eq_top_of_vacuum_mem hκ rfl (fun v x _ => ?_)
    fun d => ?_).symm (Submodule.mem_top (x := x)))
  · rw [Subsingleton.elim v 0, map_zero, LinearMap.zero_apply]
    exact zero_mem _
  · rw [vacuum_eq_smul hκ rfl h]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The dimension of a Fock space. -/
theorem finrank_eq [FiniteDimensional K P] (D : Filling Q P) :
    finrank K (Fock D) = 2 ^ finrank K (LinearMap.range D.pair) := by
  refine le_antisymm ?_ (two_pow_le_finrank D)
  obtain ⟨C, hC⟩ := (LinearMap.range D.pair).exists_isCompl
  let f : Reduction (D.ofRange.prod (Filling.closed C)) D := .ofEquiv
    (LinearEquiv.prodUnique (R := K) (M := V) (M₂ := PUnit)) (Submodule.prodEquivOfIsCompl _ C hC)
    (fun v => add_zero (Q v.1))
    fun _ => (Submodule.coe_prodEquivOfIsCompl' _ C hC _).trans (add_zero _)
  have h := LinearMap.finrank_le_finrank_of_surjective f.map_surjective
  rwa [← (LinearEquiv.ofBijective _ (bijective_wedge D.ofRange (Filling.closed C))).finrank_eq,
    Module.finrank_tensorProduct, finrank_ofRange, finrank_closed, mul_one] at h

end Fock

namespace EndValues

section Dimension

variable {K : Type*} [Field K] [NeZero (2 : K)] {A₀ A₁ H : Type*} [AddCommGroup A₀] [Module K A₀]
  [AddCommGroup A₁] [Module K A₁] [AddCommGroup H] [Module K H] {b₀ : BilinForm K A₀}
  {b₁ : BilinForm K A₁} (E : EndValues b₁ b₀ H)

/-- The functionals of boundary values are the functionals on the boundary values of spinors. -/
theorem range_pair_filling : LinearMap.range E.filling.pair =
    LinearMap.range (E.outgoing.prod E.incoming).dualMap := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨a, rfl⟩
    exact ⟨(endsForm b₁ b₀).polarBilin a, rfl⟩
  · rintro _ ⟨d, rfl⟩
    obtain ⟨a, ha⟩ := E.exists_polar_eq d
    exact ⟨a, LinearMap.ext fun x => ha _⟩

theorem surjective_pair_filling (h : ∀ x, E.outgoing x = 0 → E.incoming x = 0 → x = 0) :
    Function.Surjective E.filling.pair :=
  LinearMap.range_eq_top.1 (E.range_pair_filling.trans (LinearMap.range_eq_top.2
    (LinearMap.dualMap_surjective_of_injective ((injective_iff_map_eq_zero _).2 fun x hx =>
      h x (congrArg Prod.fst hx) (congrArg Prod.snd hx)))))

/-- The dimension of the Fock space of a bordism. -/
theorem finrank_sq [FiniteDimensional K H] :
    finrank K (Fock E.filling) ^ 2 = 2 ^ (finrank K A₁ + finrank K A₀) := by
  have := E.finite_outgoing
  have := E.finite_incoming
  have h : LinearMap.ker E.filling.pair = LinearMap.range (E.outgoing.prod E.incoming) :=
    Submodule.ext fun a =>
      ((exists_congr fun _ => Prod.ext_iff).trans pair_eq_zero_iff.symm).symm
  have h' := E.filling.pair.finrank_range_add_finrank_ker
  rw [h, range_pair_filling, LinearMap.finrank_range_dualMap_eq_finrank_range,
    Module.finrank_prod] at h'
  rw [Fock.finrank_eq, range_pair_filling, LinearMap.finrank_range_dualMap_eq_finrank_range,
    ← pow_mul, mul_two, h']

end Dimension

namespace IsGlued

variable {A₀ A₁ H H₀ H₁ : Type*} [AddCommGroup A₀] [Module ℝ A₀] [AddCommGroup A₁] [Module ℝ A₁]
  [AddCommGroup H] [Module ℝ H] [AddCommGroup H₀] [Module ℝ H₀] [AddCommGroup H₁] [Module ℝ H₁]
  [FiniteDimensional ℝ H] [FiniteDimensional ℝ H₀] [FiniteDimensional ℝ H₁] {b₀ : BilinForm ℝ A₀}
  {b₁ : BilinForm ℝ A₁} {E : EndValues b₁ b₀ H} {I₁ : EndValues b₁ b₁ H₁} {I₀ : EndValues b₀ b₀ H₀}
  {k₂ : H →ₗ[ℝ] H₁} {k₁ l₂ : H →ₗ[ℝ] H} {l₁ : H →ₗ[ℝ] H₀}

/-- The action of the Fock space of the incoming end, with the sign for writing it on the left. -/
def right (l : IsGlued E I₀ E l₂ l₁) : Fock I₀.filling →ₗ[ℝ] Module.End ℝ (Fock E.filling) :=
  signed (Fock.parity _) (Fock.parity _) l.mul.flip

theorem right_act (l : IsGlued E I₀ E l₂ l₁) (a : A₁) (c : A₀) (y : Fock I₀.filling)
    (x : Fock E.filling) : l.right (Fock.act _ (c, c) y) x =
      Fock.act _ (a, c) (l.right y x) - l.right (Fock.parity _ y) (Fock.act _ (a, c) x) := by
  induction y using induction_homogeneous (Fock.parity_parity _) with
  | hadd y y' h h' =>
    simp only [map_add, LinearMap.add_apply, h, h']
    abel
  | h q y hy =>
  induction x using induction_homogeneous (Fock.parity_parity _) with
  | hadd x x' h h' =>
    simp only [map_add, h, h']
    abel
  | h p x hx =>
  have hy' : Fock.parity _ (Fock.act I₀.filling (c, c) y) =
      (-1 : ℤ) ^ (q + 1) • Fock.act I₀.filling (c, c) y := by
    rw [Fock.parity_act, hy, map_zsmul, pow_succ, mul_neg_one, neg_smul]
  have hx' : Fock.parity _ (Fock.act E.filling (a, c) x) =
      (-1 : ℤ) ^ (p + 1) • Fock.act E.filling (a, c) x := by
    rw [Fock.parity_act, hx, map_zsmul, pow_succ, mul_neg_one, neg_smul]
  rw [right, signed_apply hy' hx, signed_apply hy hx, hy, map_zsmul, map_zsmul,
    LinearMap.smul_apply, signed_apply hy hx', LinearMap.flip_apply, LinearMap.flip_apply,
    LinearMap.flip_apply, l.act_mul a c c, hx, map_zsmul, LinearMap.smul_apply, smul_add, smul_smul,
    smul_smul, ← pow_add, ← pow_add, show q + q * (p + 1) = q * p + 2 * q by ring,
    neg_one_pow_add_two_mul, add_sub_cancel_left, add_one_mul]

theorem parity_right (l : IsGlued E I₀ E l₂ l₁) (y : Fock I₀.filling) (x : Fock E.filling) :
    Fock.parity _ (l.right y x) = l.right (Fock.parity _ y) (Fock.parity _ x) := by
  rw [right, signed_eq, signed_eq]
  simp only [LinearMap.flip_apply, map_add, l.parity_mul, Fock.parity_parity, map_smul, map_sub,
    LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply]

theorem right_one (l : IsGlued E I₀ E l₂ l₁) (h₀ : I₀.outgoing = I₀.incoming) (hl : l₂ = .id)
    (x : Fock E.filling) : l.right (Fock.one _) x = x := by
  rw [right, signed_eq, Fock.parity_one, sub_self, smul_zero, map_zero, LinearMap.zero_apply,
    add_zero, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero, LinearMap.flip_apply, l.mul_one h₀ hl]

/-- The endomorphisms of the Fock space of a bordism are the tensor product of the Fock spaces of
its ends, `I₁` and `I₀`. -/
theorem isTensorProduct (k : IsGlued I₁ E E k₂ k₁) (l : IsGlued E I₀ E l₂ l₁)
    (h₁ : I₁.outgoing = I₁.incoming) (h₀ : I₀.outgoing = I₀.incoming) (hk : k₁ = .id)
    (hl : l₂ = .id) :
    IsTensorProduct ((LinearMap.mul ℝ (Module.End ℝ (Fock E.filling))).compl₁₂ k.mul l.right) := by
  let F := TensorProduct.lift
    ((LinearMap.mul ℝ (Module.End ℝ (Fock E.filling))).compl₁₂ k.mul l.right)
  let W := LinearEquiv.ofBijective _ (Fock.bijective_wedge I₁.filling I₀.filling)
  have key (a : A₁) (c : A₀) (z : Fock (I₁.filling.prod I₀.filling)) (x : Fock E.filling) :
      F (W.symm (Fock.act _ ((a, a), c, c) z)) x = Fock.act _ (a, c) (F (W.symm z) x) -
        Fock.parity _ (F (W.symm z) (Fock.parity _ (Fock.act _ (a, c) x))) := by
    obtain ⟨t, rfl⟩ := W.surjective z
    induction t with
    | zero => simp only [map_zero, LinearMap.zero_apply, sub_self]
    | add t t' h h' =>
      simp only [map_add, LinearMap.add_apply, h, h']
      abel
    | tmul u y =>
      have e : W.symm (Fock.act _ ((a, a), c, c) (W (u ⊗ₜ y))) =
          Fock.act _ (a, a) u ⊗ₜ y + Fock.parity _ u ⊗ₜ Fock.act _ (c, c) y :=
        W.symm_apply_eq.2 (map_add W (_ ⊗ₜ _) (_ ⊗ₜ _) ▸ Fock.act_wedge _ _ ((a, a), c, c) u y)
      rw [e, W.symm_apply_apply, map_add]
      change k.mul _ (l.right y x) + k.mul _ (l.right _ x) = Fock.act _ _ (k.mul u (l.right y x)) -
        Fock.parity _ (k.mul u (l.right y _))
      rw [l.right_act a c, k.act_mul a a c, k.parity_mul, l.parity_right, Fock.parity_parity,
        map_sub]
      abel
  have hi : Function.Injective F := by
    refine Function.Injective.of_comp_right (g := W.symm) (Fock.injective_of_act
      (D := I₁.filling.prod I₀.filling) (f := F ∘ₗ W.symm.toLinearMap) (fun d => ?_)
        ((I₁.surjective_pair_filling fun x _ hx => ?_).prodMap
          (I₀.surjective_pair_filling fun x hx _ => ?_))
            (fun v hv z hz => ?_) fun h => ?_) W.symm.surjective
    · obtain ⟨a, ha⟩ := I₁.exists_polar_eq (d ∘ₗ .inl _ _ _)
      obtain ⟨b, hb⟩ := I₀.exists_polar_eq (d ∘ₗ .inr _ _ _)
      refine ⟨(a, b), fun v => (QuadraticMap.polar_prod _ _ _ _).trans ?_⟩
      rw [ha, hb]
      refine (map_add d (v.1, 0) (0, v.2)).symm.trans (congrArg d ?_)
      exact Prod.ext (add_zero _) (zero_add _)
    · obtain ⟨y, ⟨rfl, hy⟩, -⟩ := k.existsUnique x 0 (hx.trans (map_zero _).symm)
      rw [hk, LinearMap.id_apply] at hy
      rw [hy, map_zero]
    · obtain ⟨y, ⟨hy, rfl⟩, -⟩ := l.existsUnique 0 x ((map_zero _).trans hx.symm)
      rw [hl, LinearMap.id_apply] at hy
      rw [hy, map_zero]
    · obtain ⟨⟨a, a'⟩, c, c'⟩ := v
      obtain ⟨x, hx, hx'⟩ := (pair_eq_zero_iff (a := (a, a'))).1 (congrArg Prod.fst hv)
      obtain ⟨y, hy, hy'⟩ := (pair_eq_zero_iff (a := (c, c'))).1 (congrArg Prod.snd hv)
      obtain rfl : a = a' := hx.symm.trans ((LinearMap.congr_fun h₁ x).trans hx')
      obtain rfl : c = c' := hy.symm.trans ((LinearMap.congr_fun h₀ y).trans hy')
      refine LinearMap.ext fun x => (key a c z x).trans ?_
      rw [show F (W.symm z) = 0 from hz, LinearMap.zero_apply, LinearMap.zero_apply, map_zero,
        map_zero, sub_zero]
    · have e : W.symm (Fock.one _) = Fock.one _ ⊗ₜ Fock.one _ := W.symm_apply_eq.2 (by
        refine Eq.trans ?_ (Fock.wedge_mk I₁.filling I₀.filling 1 1).symm
        rw [map_one, map_one, _root_.mul_one, Fock.one])
      have : Nontrivial (Fock E.filling) := Module.nontrivial_of_finrank_pos (R := ℝ)
        (Fock.finrank_eq E.filling ▸ Nat.two_pow_pos _)
      obtain ⟨x, hx⟩ := exists_ne (0 : Fock E.filling)
      have := LinearMap.congr_fun ((congrArg F e).symm.trans h) x
      change k.mul _ (l.right _ x) = 0 at this
      rw [l.right_one h₀ hl, k.one_mul h₁ hk] at this
      exact hx this
  have := Module.Finite.of_injective F hi
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hi⟩
  rw [Module.finrank_tensorProduct, Module.finrank_linearMap, ← Nat.pow_left_inj two_ne_zero,
    mul_pow, mul_pow, I₁.finrank_sq, I₀.finrank_sq, E.finrank_sq]
  ring

end IsGlued

end EndValues

end FurtherNotions

end
