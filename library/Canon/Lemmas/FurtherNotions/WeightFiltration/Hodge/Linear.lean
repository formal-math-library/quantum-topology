/-
Mixed Hodge structures from a semisimple endomorphism.
-/
import Canon.AlgebraicGeometry.Perverse.MixedHodge
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-!
# Mixed Hodge structures from a semisimple endomorphism

Let `μ` be a complex number of absolute value `1` that is not a root of unity.  A pure Hodge
structure of weight `k` is given by the endomorphism `T` that is `μ ^ a` on the part of type
`(a, k - a)`; the relation of the types with their conjugates says that `T (conj x)` is
`μ ^ k • conj (T x)`.  In the same way an endomorphism of the complexification of a filtered
rational space with the eigenvalues `1, μ, μ ^ 2, …` that satisfies this on the graded pieces gives
a mixed Hodge structure.

## Main definitions

* `FurtherNotions.WeightFiltration.conjTensor V`: complex conjugation on `ℂ ⊗[ℚ] V`.

## Main results

* `FurtherNotions.WeightFiltration.exists_mixedHodgeStructure`: the mixed Hodge structure.
-/

open Module Polynomial
open scoped TensorProduct

noncomputable section

namespace FurtherNotions.WeightFiltration

/-! ### Semisimple endomorphisms -/

section Semisimple

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A] {T : End K A} {U U' : Submodule K A}

/-- An eigenvector of a semisimple endomorphism modulo an invariant subspace is an eigenvector up to
an element of this subspace. -/
theorem mem_eigenspace_inf_sup (hT : T.IsSemisimple) (hU : U' ≤ U) (hU' : ∀ x ∈ U', T x ∈ U')
    {ν : K} {x : A} (hx : x ∈ U) (h : T x - ν • x ∈ U') : x ∈ T.eigenspace ν ⊓ U ⊔ U' := by
  obtain ⟨C, hC, hUC⟩ := End.isSemisimple_iff.1 hT U' hU'
  obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.1 (hUC.sup_eq_top ▸ Submodule.mem_top (x := x))
  have h1 : T c - ν • c ∈ U' := by
    have := U'.sub_mem h (U'.sub_mem (hU' u hu) (U'.smul_mem ν hu))
    rwa [map_add, smul_add, add_sub_add_comm, add_sub_cancel_left] at this
  have h2 := hUC.disjoint.le_bot ⟨h1, C.sub_mem (hC hc) (C.smul_mem ν hc)⟩
  rw [add_comm]
  exact Submodule.add_mem_sup ⟨End.mem_eigenspace_iff.2 (sub_eq_zero.1 h2),
    (U.add_mem_iff_right (hU hu)).1 hx⟩ hu

variable {ι : Type*} {e : ι → K}

/-- An endomorphism that is a zero of a polynomial with simple roots is semisimple. -/
theorem isSemisimple_of_aeval_prod (he : Function.Injective e) {s : Finset ι}
    (h : aeval T (∏ a ∈ s, (X - C (e a))) = 0) : T.IsSemisimple :=
  End.isSemisimple_of_squarefree_aeval_eq_zero
    (separable_prod_X_sub_C_iff'.2 fun _ _ _ _ hab => he hab).squarefree h

/-- The eigenvalues of an endomorphism are the roots of a polynomial of which it is a zero. -/
theorem exists_eq_of_hasEigenvalue {s : Finset ι} (h : aeval T (∏ a ∈ s, (X - C (e a))) = 0) {ν : K}
    (hν : T.HasEigenvalue ν) : ∃ a, e a = ν := by
  obtain ⟨x, hx⟩ := hν.exists_hasEigenvector
  have h1 := End.aeval_apply_of_hasEigenvector (p := ∏ a ∈ s, (X - C (e a))) hx
  rw [h, LinearMap.zero_apply, eq_comm, smul_eq_zero_iff_left hx.2, eval_prod,
    Finset.prod_eq_zero_iff] at h1
  obtain ⟨a, -, ha⟩ := h1
  exact ⟨a, by simpa [sub_eq_zero, eq_comm] using ha⟩

variable [FiniteDimensional K A] [IsAlgClosed K]

/-- If the eigenvalues of a semisimple endomorphism are the `e a`, an invariant subspace is the sum
of its intersections with the eigenspaces. -/
theorem le_iSup_eigenspace_inf (hT : T.IsSemisimple) (he : ∀ ν, T.HasEigenvalue ν → ∃ a, e a = ν)
    (hU : ∀ x ∈ U, T x ∈ U) : U ≤ ⨆ a, T.eigenspace (e a) ⊓ U := by
  refine (Submodule.eq_iSup_inf_genEigenspace 1 hU hT.iSup_eigenspace_eq_top).trans_le
    (iSup_le fun ν => ?_)
  by_cases hν : T.HasEigenvalue ν
  · obtain ⟨a, rfl⟩ := he ν hν
    exact (inf_comm _ _).trans_le (le_iSup (fun a => T.eigenspace (e a) ⊓ U) a)
  · rw [End.hasEigenvalue_iff, not_not] at hν
    exact inf_le_right.trans (hν.trans_le bot_le)

/-- An invariant subspace is compatible with the sums of eigenspaces. -/
theorem biSup_eigenspace_inf_le (hT : T.IsSemisimple) (he : ∀ ν, T.HasEigenvalue ν → ∃ a, e a = ν)
    (he' : Function.Injective e) (hU : ∀ x ∈ U, T x ∈ U) (s : Set ι) :
    (⨆ a ∈ s, T.eigenspace (e a)) ⊓ U ≤ ⨆ a ∈ s, T.eigenspace (e a) ⊓ U := by
  rintro x ⟨hx, hxU⟩
  have h1 : U ≤ (⨆ a ∈ s, T.eigenspace (e a) ⊓ U) ⊔ ⨆ a ∈ sᶜ, T.eigenspace (e a) ⊓ U := by
    refine (le_iSup_eigenspace_inf hT he hU).trans (iSup_le fun a => ?_)
    by_cases ha : a ∈ s
    · exact le_sup_of_le_left (le_iSup₂_of_le a ha le_rfl)
    · exact le_sup_of_le_right (le_iSup₂_of_le a ha le_rfl)
  have h2 (t : Set ι) : ⨆ a ∈ t, T.eigenspace (e a) ⊓ U ≤ ⨆ a ∈ t, T.eigenspace (e a) :=
    iSup₂_mono fun _ _ => inf_le_left
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (h1 hxU)
  have h3 := ((T.eigenspaces_iSupIndep.comp he').disjoint_biSup_biSup
    (disjoint_compl_right (a := s))).le_bot
      ⟨(Submodule.add_mem_iff_right _ (h2 s hy)).1 hx, h2 sᶜ hz⟩
  rwa [(Submodule.mem_bot K).1 h3, add_zero]

end Semisimple

/-! ### Conjugation -/

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

variable (V) in
/-- Complex conjugation on `ℂ ⊗[ℚ] V`. -/
def conjTensor : ℂ ⊗[ℚ] V →ₛₗ[starRingEnd ℂ] ℂ ⊗[ℚ] V where
  toFun := TensorProduct.map (AlgHom.toLinearMap (RingHom.toRatAlgHom (starRingEnd ℂ)))
    LinearMap.id
  map_add' := map_add _
  map_smul' c x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => simp [TensorProduct.smul_tmul', RingHom.toRatAlgHom_apply]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- The conjugate of `z ⊗ v` is the conjugate of `z`, tensored with `v`. -/
@[simp] theorem conjTensor_tmul (z : ℂ) (v : V) :
    conjTensor V (z ⊗ₜ v) = (starRingEnd ℂ z) ⊗ₜ v := rfl

/-- The conjugation of `ℂ ⊗[ℚ] V` is an involution. -/
@[simp] theorem conjTensor_conjTensor (x : ℂ ⊗[ℚ] V) : conjTensor V (conjTensor V x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Rational subspaces are stable under conjugation. -/
theorem conjTensor_mem_baseChange {W : Submodule ℚ V} {x : ℂ ⊗[ℚ] V} (hx : x ∈ W.baseChange ℂ) :
    conjTensor V x ∈ W.baseChange ℂ := by
  rw [Submodule.baseChange_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    simpa using Submodule.tmul_mem_baseChange_of_mem 1 hv
  | zero => simp
  | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
  | smul c x _ hx => simpa using Submodule.smul_mem _ _ hx

/-- The conjugate of a subspace. -/
theorem mem_span_conjTensor_iff {F : Submodule ℂ (ℂ ⊗[ℚ] V)} {x : ℂ ⊗[ℚ] V} :
    x ∈ Submodule.span ℂ (conjTensor V '' F) ↔ conjTensor V x ∈ F := by
  refine ⟨fun hx => ?_, fun hx => Submodule.subset_span ⟨_, hx, conjTensor_conjTensor x⟩⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    rwa [conjTensor_conjTensor]
  | zero => simp
  | add x y _ _ hx hy => simpa using F.add_mem hx hy
  | smul c x _ hx => simpa using F.smul_mem _ hx

/-! ### The mixed Hodge structure -/

variable [FiniteDimensional ℚ V]

/-- An endomorphism of the complexification of a filtered rational space that is opposed to its
conjugate on the graded pieces gives a **mixed Hodge structure**, whose Hodge filtration is that by
the exponents of the eigenvalues. -/
theorem exists_mixedHodgeStructure {W : ℤ → Submodule ℚ V} (hW : Monotone W)
    (hW' : ∃ a b, W a = ⊥ ∧ W b = ⊤) {μ : ℂ} (hμ : Function.Injective fun a : ℤ => μ ^ a)
    (hμ' : starRingEnd ℂ μ = μ⁻¹) {T : End ℂ (ℂ ⊗[ℚ] V)} {s : Finset ℤ}
    (hsT : aeval T (∏ a ∈ s, (X - C (μ ^ a))) = 0)
    (hTW : ∀ k, ∀ x ∈ (W k).baseChange ℂ, T x ∈ (W k).baseChange ℂ)
    (hTσ : ∀ k, ∀ x ∈ (W k).baseChange ℂ,
      T (conjTensor V x) - μ ^ k • conjTensor V (T x) ∈ (W (k - 1)).baseChange ℂ) :
    ∃ M : MixedHodgeStructure V, M.weight = W ∧
      ∀ p, M.hodge p = ⨆ a ∈ Set.Ici p, T.eigenspace (μ ^ a) := by
  have h0 : μ ≠ 0 := by
    rintro rfl
    exact absurd (hμ (a₁ := 1) (a₂ := 2) (by simp)) (by norm_num)
  have hT := isSemisimple_of_aeval_prod hμ hsT
  have hT' ν := exists_eq_of_hasEigenvalue hsT (ν := ν)
  have hUU' (k : ℤ) : (W (k - 1)).baseChange ℂ ≤ (W k).baseChange ℂ :=
    Submodule.baseChange_mono ℂ (hW (sub_le_self k zero_le_one))
  -- the conjugates of eigenvectors
  have hconj {k a : ℤ} {x : ℂ ⊗[ℚ] V} (hx : x ∈ T.eigenspace (μ ^ a) ⊓ (W k).baseChange ℂ) :
      T (conjTensor V x) - μ ^ (k - a) • conjTensor V x ∈ (W (k - 1)).baseChange ℂ := by
    have h1 := hTσ k x hx.2
    rwa [End.mem_eigenspace_iff.1 hx.1, map_smulₛₗ, smul_smul, map_zpow₀, hμ', inv_zpow,
      ← div_eq_mul_inv, ← zpow_sub₀ h0] at h1
  refine ⟨{
    weight := W
    weight_mono := hW
    weight_finite := hW'
    hodge p := ⨆ a ∈ Set.Ici p, T.eigenspace (μ ^ a)
    hodge_anti p q hpq := biSup_mono fun a ha => hpq.trans ha
    hodge_finite := ?_
    opposed_sup k p := ?_
    opposed_inf k p := ?_ }, rfl, fun _ => rfl⟩
  · have hfin := WellFoundedGT.finite_ne_bot_of_iSupIndep (T.eigenspaces_iSupIndep.comp hμ)
    obtain ⟨a, ha⟩ := hfin.bddBelow
    obtain ⟨b, hb⟩ := hfin.bddAbove
    refine ⟨a, b + 1, top_le_iff.1 ?_, iSup₂_eq_bot.2 fun c hc => ?_⟩
    · refine (le_iSup_eigenspace_inf (U := ⊤) hT hT' fun _ _ => trivial).trans
        (iSup_le fun c => inf_le_left.trans ?_)
      by_cases h : T.eigenspace (μ ^ c) = ⊥
      · exact h.trans_le bot_le
      · exact le_iSup₂_of_le c (ha h) le_rfl
    · by_contra h
      exact absurd (hb h) (by simpa using hc)
  · refine le_antisymm (sup_le (sup_le inf_le_right (hUU' k)) (sup_le inf_le_right (hUU' k)))
      ((le_iSup_eigenspace_inf hT hT' (hTW k)).trans (iSup_le fun a x hx => ?_))
    rcases le_or_gt p a with ha | ha
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left
        ⟨Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem ha hx.1), hx.2⟩)
    · obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (mem_eigenspace_inf_sup hT (hUU' k)
        (hTW _) (conjTensor_mem_baseChange hx.2) (hconj hx))
      rw [← conjTensor_conjTensor x, ← hyz, map_add]
      refine Submodule.mem_sup_right (Submodule.add_mem_sup ⟨Submodule.subset_span ⟨y, ?_, rfl⟩,
        conjTensor_mem_baseChange hy.2⟩ (conjTensor_mem_baseChange hz))
      exact Submodule.mem_iSup_of_mem (k - a) (Submodule.mem_iSup_of_mem
        (by simp only [Set.mem_Ici]; omega) hy.1)
  · refine le_antisymm (fun x hx => ?_) (le_inf le_sup_right le_sup_right)
    -- the types of the two parts are different in the quotient
    set U' := (W (k - 1)).baseChange ℂ
    let S : End ℂ (_ ⧸ U') := U'.mapQ U' T (hTW (k - 1))
    have hU' (t : Set ℤ) : U' ≤ (⨆ a ∈ t, S.eigenspace (μ ^ a)).comap U'.mkQ := fun y hy => by
      rw [Submodule.mem_comap, show U'.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero _).2 hy]
      exact Submodule.zero_mem _
    have h1 : ⨆ a ∈ Set.Ici p, T.eigenspace (μ ^ a) ≤
        (⨆ a ∈ Set.Ici p, S.eigenspace (μ ^ a)).comap U'.mkQ :=
      iSup₂_le fun a ha y hy => Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem ha
        (End.mem_eigenspace_iff.2 (congrArg U'.mkQ (End.mem_eigenspace_iff.1 hy))))
    have h2 : ⨆ a ∈ Set.Ici (k - p + 1), T.eigenspace (μ ^ a) ⊓ (W k).baseChange ℂ ≤
        (⨆ a ∈ (Set.Ici p)ᶜ, S.eigenspace (μ ^ a)).comap (U'.mkQ.comp (conjTensor V)) :=
      iSup₂_le fun a ha y hy => Submodule.mem_iSup_of_mem (k - a) (Submodule.mem_iSup_of_mem
        (by simp only [Set.mem_Ici, Set.mem_compl_iff] at ha ⊢; omega)
        (End.mem_eigenspace_iff.2 (sub_eq_zero.1 ((Submodule.Quotient.mk_eq_zero _).2 (hconj hy)))))
    have hdis := (S.eigenspaces_iSupIndep.comp hμ).disjoint_biSup_biSup
      (disjoint_compl_right (a := Set.Ici p))
    refine (Submodule.Quotient.mk_eq_zero _).1 (hdis.le_bot
      ⟨sup_le (inf_le_left.trans h1) (hU' _) hx.1, sup_le (fun y hy => ?_) (hU' _) hx.2⟩)
    have h3 := h2 (biSup_eigenspace_inf_le hT hT' hμ (hTW k) _
      ⟨mem_span_conjTensor_iff.1 hy.1, conjTensor_mem_baseChange hy.2⟩)
    rwa [Submodule.mem_comap, LinearMap.comp_apply, conjTensor_conjTensor] at h3

end FurtherNotions.WeightFiltration
