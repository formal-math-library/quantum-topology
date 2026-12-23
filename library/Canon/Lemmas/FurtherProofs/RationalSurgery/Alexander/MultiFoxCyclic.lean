/-
The order of the Alexander module of a square presentation, for a cyclic quotient.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Alexander.MultiFoxCrowell

/-!
# The Alexander module of a presented group over a cyclic quotient

Let `G` be presented by generators and relators, let `ψ` map `G` onto the cyclic group `A`, and
let `ψ g` generate `A`.  Then the free differential identifies the Alexander module with the
module presented by the differentials of the relators and of `g`
(`Alexander.exists_presentation_of_generator`).  So when the differentials of the relators are
the rows of a square matrix `M` killed from the left by a vector with a unit at `q`, and `ψ x_q`
generates `A`, the principal cofactor of `M` at `q` is an order of the Alexander module
(`Alexander.isOrder_adjugate_of_generator`).
-/

namespace FurtherProofs.RationalSurgery.Alexander

open _root_.Alexander
open _root_.AddMonoidAlgebra

variable {α : Type*} [DecidableEq α] [Fintype α] {A : Type*} [AddCommGroup A]
  {G : Type*} [Group G] {ι : Type*} (r : ι → FreeGroup α) (π : FreeGroup α →* G)
  (ψ : G →* Multiplicative A) (hπ : Function.Surjective π)
  (hker : π.ker = Subgroup.normalClosure (Set.range r)) (hψ : Function.Surjective ψ)

include hπ hker in
/-- **The Alexander module over a cyclic quotient.**  If the image of `g` generates `A` and is not
the neutral element, the Alexander module is presented by the free differentials of the relators
and of `g`. -/
theorem exists_presentation_of_generator [IsDomain (AddMonoidAlgebra ℤ A)] (g : FreeGroup α)
    (hgen : ∀ a : A, ∃ k : ℤ, a = k • (ψ (π g)).toAdd)
    (hne : (single (ψ (π g)).toAdd (1 : ℤ) - 1 : AddMonoidAlgebra ℤ A) ≠ 0) :
    ∃ p : (α → AddMonoidAlgebra ℤ A) →ₗ[AddMonoidAlgebra ℤ A] MultiModule ψ hψ,
      Function.Surjective p ∧ LinearMap.ker p = multiRelWith r π ψ g := by
  set f : MultiModule ψ hψ →ₗ[AddMonoidAlgebra ℤ A]
      (α → AddMonoidAlgebra ℤ A) ⧸ multiRelWith r π ψ g :=
    (Submodule.mapQ (multiRel r (ψ.comp π)) (multiRelWith r π ψ g) LinearMap.id
      (multiRel_le_multiRelWith r π ψ g)).comp (multiModuleToQuot r π ψ hπ hker hψ) with hf
  have hfmk : ∀ (w : FreeGroup α) (hw : π w ∈ ψ.ker),
      f (MultiModule.mk ψ hψ ⟨π w, hw⟩) = Submodule.Quotient.mk (multiRow (ψ.comp π) w) := by
    intro w hw
    rw [hf, LinearMap.comp_apply, multiModuleToQuot_mk, Submodule.mapQ_apply, LinearMap.id_apply]
  have hspan : multiRelWith r π ψ g = Submodule.span (AddMonoidAlgebra ℤ A)
      {multiRow (ψ.comp π) g} ⊔ multiRel r (ψ.comp π) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (sup_le ?_ (multiRel_le_multiRelWith r π ψ g))
    · rintro _ ⟨(_ | i), rfl⟩
      · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 (multiRow_mem_multiRelWith r π ψ g)
  -- a combination of the relations has augmentation zero
  have haug : ∀ v ∈ multiRel r (ψ.comp π), augLinear (ψ.comp π) v = 0 := by
    intro v hv
    unfold multiRel at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      change augLinear (ψ.comp π) (multiRow (ψ.comp π) (r i)) = 0
      rw [augLinear_multiRow, comp_relator_eq_one r π ψ hker i, toAdd_one, ← one_def, sub_self]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, hx, smul_zero]
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using MultiModule.induction_on with
    | h k =>
      obtain ⟨k, hk⟩ := k
      obtain ⟨w, rfl⟩ := hπ k
      rw [hfmk, Submodule.Quotient.mk_eq_zero, hspan, Submodule.mem_sup] at hx
      obtain ⟨y, hy, z, hz, hyz⟩ := hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have hw : (ψ.comp π) w = 1 := hk
      have h1 := congrArg (augLinear (ψ.comp π)) hyz
      rw [map_add, map_smul, augLinear_multiRow, augLinear_multiRow, haug z hz, add_zero, hw,
        toAdd_one, ← one_def, sub_self, smul_eq_mul, mul_eq_zero] at h1
      rw [h1.resolve_right hne, zero_smul, zero_add] at hyz
      apply multiModuleToQuot_injective r π ψ hπ hker hψ
      rw [multiModuleToQuot_mk, map_zero, Submodule.Quotient.mk_eq_zero, ← hyz]
      exact hz
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro q -
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [pi_eq_sum_univ v, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    -- the generator `x_j` times a power of `g` lies in the kernel
    obtain ⟨k, hk⟩ := hgen (ψ (π (FreeGroup.of j))).toAdd
    have hw : π (FreeGroup.of j * g ^ (-k)) ∈ ψ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_zpow, map_mul, map_zpow]
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_zpow, hk, neg_smul, add_neg_cancel, toAdd_one]
    refine ⟨MultiModule.mk ψ hψ ⟨π (FreeGroup.of j * g ^ (-k)), hw⟩, ?_⟩
    have hpow : ∀ e : ℤ, multiRow (ψ.comp π) (g ^ e) ∈
        Submodule.span (AddMonoidAlgebra ℤ A) {multiRow (ψ.comp π) g} := by
      intro e
      have hg := Submodule.mem_span_singleton_self (R := AddMonoidAlgebra ℤ A)
        (multiRow (ψ.comp π) g)
      induction e with
      | zero => rw [zpow_zero, multiRow_one]; exact Submodule.zero_mem _
      | succ i hi =>
        rw [zpow_add_one, multiRow_mul]
        exact Submodule.add_mem _ hi (Submodule.smul_mem _ _ hg)
      | pred i hi =>
        rw [zpow_sub_one, multiRow_mul, multiRow_inv]
        exact Submodule.add_mem _ hi
          (Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.smul_mem _ _ hg)))
    rw [hfmk, Submodule.mkQ_apply, Submodule.Quotient.eq, hspan, multiRow_mul, multiRow_of]
    refine Submodule.mem_sup_left ?_
    have heq : (Pi.single j 1 : α → AddMonoidAlgebra ℤ A) = fun i => if j = i then 1 else 0 := by
      funext i
      rw [Pi.single_apply]
      simp only [eq_comm]
    rw [← heq, add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (hpow (-k))
  refine ⟨(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).symm.toLinearMap.comp
    (multiRelWith r π ψ g).mkQ, fun x => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ (f x)
    refine ⟨v, ?_⟩
    rw [LinearMap.comp_apply, hv]
    exact (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).symm_apply_apply x
  · rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]

include hπ hker in
/-- **A square presentation over a cyclic quotient.**  Let the free differentials of the relators
span the rows of a square matrix `M` that is killed from the left by a vector with a unit at `q`,
and let the image of `x_q` generate `A`.  Then the principal cofactor of `M` at `q` is an order
of the Alexander module. -/
theorem isOrder_adjugate_of_generator [IsDomain (AddMonoidAlgebra ℤ A)]
    (M : Matrix α α (AddMonoidAlgebra ℤ A))
    (hM : multiRel r (ψ.comp π) = Submodule.span (AddMonoidAlgebra ℤ A) (Set.range M))
    (l : α → AddMonoidAlgebra ℤ A) (hl : Matrix.vecMul l M = 0) (q : α) (hlq : IsUnit (l q))
    (hgen : ∀ a : A, ∃ k : ℤ, a = k • (ψ (π (FreeGroup.of q))).toAdd)
    (hne : (single (ψ (π (FreeGroup.of q))).toAdd (1 : ℤ) - 1 : AddMonoidAlgebra ℤ A) ≠ 0) :
    Module.IsOrderB (AddMonoidAlgebra ℤ A) (MultiModule ψ hψ) (M.adjugate q q) := by
  obtain ⟨p, hp, hpker⟩ := exists_presentation_of_generator r π ψ hπ hker hψ _ hgen hne
  -- the row `q` follows from the others and may be replaced by the differential of `x_q`
  set B : Matrix α α (AddMonoidAlgebra ℤ A) := M.updateRow q (Pi.single q 1) with hB
  have hBspan : LinearMap.ker p = Submodule.span (AddMonoidAlgebra ℤ A) (Set.range B) := by
    have h1 : multiRelWith r π ψ (FreeGroup.of q) = Submodule.span (AddMonoidAlgebra ℤ A)
        {(Pi.single q 1 : α → AddMonoidAlgebra ℤ A)} ⊔ multiRel r (ψ.comp π) := by
      refine le_antisymm (Submodule.span_le.2 ?_) (sup_le ?_ (multiRel_le_multiRelWith r π ψ _))
      · rintro _ ⟨(_ | i), rfl⟩
        · refine Submodule.mem_sup_left ?_
          change multiRow (ψ.comp π) (FreeGroup.of q) ∈ _
          rw [multiRow_of]
          exact Submodule.mem_span_singleton_self _
        · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
      · rw [Submodule.span_singleton_le_iff_mem, ← multiRow_of]
        exact multiRow_mem_multiRelWith r π ψ _
    rw [hpker, h1, hM]
    refine le_antisymm (sup_le ?_ (Submodule.span_le.2 ?_)) (Submodule.span_le.2 ?_)
    · exact (Submodule.span_singleton_le_iff_mem _ _).2
        (Submodule.subset_span ⟨q, by rw [hB, Matrix.updateRow_self]⟩)
    · rintro _ ⟨i, rfl⟩
      by_cases hi : i = q
      · subst hi
        obtain ⟨u, hu⟩ := hlq
        have h2 : ∑ j, l j • M j = 0 := by
          rw [← hl]
          funext t
          simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← hu, add_eq_zero_iff_eq_neg] at h2
        have h3 : M i = (↑u⁻¹ : AddMonoidAlgebra ℤ A) • -∑ j ∈ Finset.univ.erase i, l j • M j := by
          rw [← h2, smul_smul, Units.inv_mul, one_smul]
        rw [SetLike.mem_coe, h3]
        refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_))
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ?_⟩)
        rw [hB, Matrix.updateRow_ne (Finset.mem_erase.1 hj).1]
      · exact Submodule.subset_span ⟨i, by rw [hB, Matrix.updateRow_ne hi]⟩
    · rintro _ ⟨i, rfl⟩
      by_cases hi : i = q
      · subst hi
        rw [hB, Matrix.updateRow_self]
        exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
      · rw [hB, Matrix.updateRow_ne hi]
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
  have hdet : B.det = M.adjugate q q := by rw [Matrix.adjugate_apply]
  rw [Module.isOrder_iff_elementaryIdeal_zero_of_surjective B p hp hBspan,
    Matrix.elementaryIdeal_zero_square, hdet]
  exact ⟨le_rfl, fun e he => Ideal.span_singleton_le_span_singleton.1 he⟩

end FurtherProofs.RationalSurgery.Alexander
