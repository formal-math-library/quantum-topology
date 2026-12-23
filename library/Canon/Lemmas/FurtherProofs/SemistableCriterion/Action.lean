/-
Semistable bundles with a family of maps between them.
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Comparison
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Galois
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Lines
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
import Mathlib.Tactic.Qify

/-!
# Semistable bundles and representations

A vector bundle of maps between two vector bundles has no larger slope than the difference of the
slopes of the two: a line of the bundle of maps, which exists on a finite extension, is a map that
is not zero.  So the bundle of a representation of a group is semistable exactly if the adjoint
bundle is.

## Main results

* `CurveField.IsSemistableFamily.bundleDegree_restrict_le_of_injective`,
  `CurveField.IsSemistableFamily.of_irreducible`.
-/

noncomputable section

open Module AlgebraicSet TensorProduct

universe u

namespace CurveField

/-- **The extension of scalars of an injective family of linear maps** is an injective family. -/
theorem exists_injective_baseChange {K K' A V₁ V₂ A' V₁' V₂' : Type*} [Field K] [Field K']
    [Algebra K K'] [AddCommGroup A] [Module K A] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] [AddCommGroup A'] [Module K A'] [Module K' A']
    [IsScalarTower K K' A'] [AddCommGroup V₁'] [Module K V₁'] [Module K' V₁']
    [IsScalarTower K K' V₁'] [AddCommGroup V₂'] [Module K V₂'] [Module K' V₂']
    [IsScalarTower K K' V₂'] [FiniteDimensional K V₁] {ι : A →ₗ[K] A'} (hι : IsBaseChange K' ι)
    {ι₁ : V₁ →ₗ[K] V₁'} (hι₁ : IsBaseChange K' ι₁) {ι₂ : V₂ →ₗ[K] V₂'} (hι₂ : IsBaseChange K' ι₂)
    {β : A →ₗ[K] V₁ →ₗ[K] V₂} (hβ : Function.Injective β) :
    ∃ β' : A' →ₗ[K'] V₁' →ₗ[K'] V₂', Function.Injective β' ∧
      ∀ a v, β' (ι a) (ι₁ v) = ι₂ (β a v) := by
  have hγ := hι₁.linearMapLeftRight hι₂
  have h (t : K' ⊗[K] A) : hι.lift (hι₁.linearMapLeftRightHom ι₂ ∘ₗ β) (hι.equiv t) =
      hγ.equiv (β.lTensor K' t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]
    | tmul c a =>
      rw [hι.equiv_tmul, map_smul, hι.lift_eq, LinearMap.lTensor_tmul, hγ.equiv_tmul,
        LinearMap.comp_apply]
  refine ⟨hι.lift (hι₁.linearMapLeftRightHom ι₂ ∘ₗ β),
    (Function.Injective.of_comp_iff' _ hι.equiv.bijective).1 fun s t hst =>
      Module.Flat.lTensor_preserves_injective_linearMap _ hβ
        (hγ.equiv.injective ((h s).symm.trans (hst.trans (h t)))), fun a v => ?_⟩
  rw [hι.lift_eq, LinearMap.comp_apply, IsBaseChange.linearMapLeftRightHom_comp_apply]

section Change

variable {k K : Type u} {K' : Type u} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [IsCurveField k K] [FiniteDimensional K K'] [IsAlgClosed k]
  {A V₁ V₂ A' V₁' V₂' : Type*} [AddCommGroup A] [Module k A] [Module K A] [IsScalarTower k K A]
  [AddCommGroup V₁] [Module k V₁] [Module K V₁] [IsScalarTower k K V₁]
  [AddCommGroup V₂] [Module k V₂] [Module K V₂] [IsScalarTower k K V₂]
  [AddCommGroup A'] [Module k A'] [Module K A'] [Module K' A'] [IsScalarTower k K' A']
  [IsScalarTower K K' A']
  [AddCommGroup V₁'] [Module k V₁'] [Module K V₁'] [Module K' V₁'] [IsScalarTower k K' V₁']
  [IsScalarTower K K' V₁']
  [AddCommGroup V₂'] [Module k V₂'] [Module K V₂'] [Module K' V₂'] [IsScalarTower k K' V₂']
  [IsScalarTower K K' V₂']
  {M : Place k K → Submodule k A} {L₁ : Place k K → Submodule k V₁}
  {L₂ : Place k K → Submodule k V₂}

omit [IsScalarTower k K A] [IsScalarTower k K V₁] [IsScalarTower k K V₂] [IsScalarTower K K' A']
  [IsScalarTower K K' V₁'] [IsScalarTower K K' V₂'] in
/-- Inverse images of maps that respect the lattices respect the inverse images. -/
theorem pull_apply_mem {ι : A →ₗ[K] A'} {ι₁ : V₁ →ₗ[K] V₁'} {ι₂ : V₂ →ₗ[K] V₂'}
    {β : A →ₗ[K] V₁ →ₗ[K] V₂} {β' : A' →ₗ[K'] V₁' →ₗ[K'] V₂'}
    (h : ∀ a v, β' (ι a) (ι₁ v) = ι₂ (β a v)) (hβ : ∀ x, ∀ a ∈ M x, ∀ v ∈ L₁ x, β a v ∈ L₂ x)
    (y : Place k K') {a : A'} (ha : a ∈ pull ι M y) {v : V₁'} (hv : v ∈ pull ι₁ L₁ y) :
    β' a v ∈ pull ι₂ L₂ y := by
  induction ha using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha =>
    rw [← algebraMap_smul K' c a, map_smul, LinearMap.smul_apply, algebraMap_smul]
    exact Submodule.smul_mem _ c ha
  | mem a ha =>
    obtain ⟨f, hf, a, ha, rfl⟩ := ha
    induction hv using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw
    | smul c v _ hv =>
      rw [← algebraMap_smul K' c v, map_smul, algebraMap_smul]
      exact Submodule.smul_mem _ c hv
    | mem v hv =>
      obtain ⟨g, hg, v, hv, rfl⟩ := hv
      exact Submodule.subset_span ⟨f * g, mul_mem hf hg, β a v, hβ _ a ha v hv, by
        rw [map_smul, map_smul, LinearMap.smul_apply, h, smul_smul, mul_comm]⟩

end Change

section Bundle

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {V : Type*}
  [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V] [IsAlgClosed k]
  [IsCurveField k K] [FiniteDimensional K V] {L : Place k K → Submodule k V}

/-- The whole bundle as a subbundle. -/
theorem bundleDegree_restrict_top (hL : IsLatticeFamily L) :
    bundleDegree (restrict L ⊤) = bundleDegree L := by
  rw [bundleDegree, bundleDegree, chi_restrict_top hL, finrank_top]

/-- A subbundle of a subbundle is a subbundle. -/
theorem bundleDegree_restrict_restrict (hL : IsLatticeFamily L) (W : Submodule K V)
    (U : Submodule K W) :
    bundleDegree (restrict (restrict L W) U) = bundleDegree (restrict L (U.map W.subtype)) := by
  rw [bundleDegree, bundleDegree, chi_restrict_restrict hL, Submodule.finrank_map_subtype_eq]

/-- The lattices of a line of a bundle. -/
theorem IsLatticeFamily.exists_line (hL : IsLatticeFamily L) {v : V} (hv : v ≠ 0) :
    ∃ N : Place k K → Submodule k K, IsLatticeFamily N ∧
      bundleDegree N = bundleDegree (CurveField.restrict L (Submodule.span K {v})) ∧
      ∀ x, ∀ c ∈ N x, c • v ∈ L x := by
  let e := LinearEquiv.toSpanNonzeroSingleton K V v hv
  let N (x : Place k K) : Submodule k K :=
    (CurveField.restrict L (Submodule.span K {v}) x).comap (e.toLinearMap.restrictScalars k)
  have hN : IsLatticeFamily N := (hL.restrict _).of_equiv e.symm fun x w => by
    rw [Submodule.mem_comap, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
  refine ⟨N, hN, ?_, fun x c hc => hc⟩
  rw [bundleDegree, bundleDegree, e.finrank_eq, chi_congr (L' := CurveField.restrict L _)
    hN.isFiniteFamily (e.restrictScalars k) fun _ _ => Iff.rfl]

end Bundle

section Action

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsCurveField k K] [IsAlgClosed k]
  [CharZero k] {A V₁ V₂ : Type u} [AddCommGroup A] [Module k A] [Module K A] [IsScalarTower k K A]
  [AddCommGroup V₁] [Module k V₁] [Module K V₁] [IsScalarTower k K V₁]
  [AddCommGroup V₂] [Module k V₂] [Module K V₂] [IsScalarTower k K V₂]
  [FiniteDimensional K A] [FiniteDimensional K V₁] [FiniteDimensional K V₂]
  {M : Place k K → Submodule k A} {L₁ : Place k K → Submodule k V₁}
  {L₂ : Place k K → Submodule k V₂}

/-- **The slope of a bundle of maps** between two bundles is at most the difference of their
slopes. -/
theorem bundleDegree_le_of_injective [Nontrivial A] (hM : IsLatticeFamily M)
    (hL₁ : IsLatticeFamily L₁) (hL₂ : IsLatticeFamily L₂) {β : A →ₗ[K] V₁ →ₗ[K] V₂}
    (hinj : Function.Injective β) (hβ : ∀ x, ∀ a ∈ M x, ∀ v ∈ L₁ x, β a v ∈ L₂ x) {μ₁ μ₂ : ℚ}
    (h₁ : ∀ W : Submodule K V₁, (bundleDegree (restrict L₁ W) : ℚ) ≤ μ₁ * finrank K W)
    (h₁' : (bundleDegree L₁ : ℚ) = μ₁ * finrank K V₁)
    (h₂ : ∀ W : Submodule K V₂, (bundleDegree (restrict L₂ W) : ℚ) ≤ μ₂ * finrank K W) :
    (bundleDegree M : ℚ) ≤ (μ₂ - μ₁) * finrank K A := by
  have hA : (0 : ℚ) < finrank K A := by exact_mod_cast finrank_pos
  by_contra! hlt
  obtain ⟨q, hq, hq'⟩ := exists_between ((lt_div_iff₀ hA).2 hlt)
  obtain ⟨K', A', _, _, _, _, _, _, _, _, _, _, _, ι, v, hι, hv, hdeg⟩ := hasLine hM hq'
  have := isCurveField_of_finiteDimensional k K K'
  have hι₁ := TensorProduct.isBaseChange K V₁ K'
  have hι₂ := TensorProduct.isBaseChange K V₂ K'
  obtain ⟨β', hinj', hβ'⟩ := exists_injective_baseChange hι hι₁ hι₂ hinj
  have hφ : β' v ≠ 0 := fun h => hv (hinj' (h.trans (map_zero _).symm))
  have : FiniteDimensional K' A' := Module.Finite.equiv hι.equiv
  have hM' := hM.pull hι
  have hL₁' := hL₁.pull hι₁
  have hL₂' := hL₂.pull hι₂
  obtain ⟨N, hN, hNdeg, hNv⟩ := hM'.exists_line hv
  have h3 := bundleDegree_quotient_ker_add_le hL₁' hL₂' hN (β' v) fun y c hc w hw => by
    rw [← LinearMap.smul_apply, ← map_smul]
    exact pull_apply_mem hβ' hβ y (hNv y c hc) hw
  have h4 := bundleDegree_restrict_add_quotient hL₁' (β' v).ker
  have h5 := bundleDegree_restrict_pull_le hL₁ hι₁ h₁ (β' v).ker
  have h6 := bundleDegree_restrict_pull_le hL₂ hι₂ h₂ (β' v).range
  have h7 := (β' v).finrank_range_add_finrank_ker
  have h8 := bundleDegree_pull hL₁ hι₁
  have hr : (0 : ℚ) < finrank K' (β' v).range := by
    exact_mod_cast Nat.pos_of_ne_zero fun h => hφ
      (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h))
  have hd : (0 : ℚ) < finrank K K' := by exact_mod_cast finrank_pos
  rw [finrank_baseChange] at h7
  rw [← hNdeg] at hdeg
  have h9 := mul_pos (mul_pos hd hr) (sub_pos.2 hq)
  have h10 := mul_le_mul_of_nonneg_left hdeg hr.le
  qify at h3 h4 h7 h8
  rw [h8, h₁', ← h7] at h4
  linarith

variable {V : Type u} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  [FiniteDimensional K V] {L : Place k K → Submodule k V} {β : A →ₗ[K] V →ₗ[K] V}

omit [IsCurveField k K] [IsAlgClosed k] [CharZero k] [FiniteDimensional K V] in
/-- The subbundles of a semistable bundle have no positive degree. -/
theorem IsSemistableFamily.bundleDegree_restrict_le (hL : IsSemistableFamily L)
    (W : Submodule K V) : bundleDegree (CurveField.restrict L W) ≤ 0 :=
  sub_nonpos.2 (hL.chi_restrict_le W)

/-- **The adjoint bundle of a semistable bundle is semistable**: a bundle of endomorphisms of a
semistable bundle has no subbundles of positive degree. -/
theorem IsSemistableFamily.bundleDegree_restrict_le_of_injective (hL : IsSemistableFamily L)
    (hM : IsLatticeFamily M) (hβ : ∀ x, ∀ a ∈ M x, ∀ v ∈ L x, β a v ∈ L x)
    (hinj : Function.Injective β) (W : Submodule K A) :
    bundleDegree (CurveField.restrict M W) ≤ 0 := by
  rcases eq_or_ne W ⊥ with rfl | hW
  · rw [bundleDegree_restrict_bot]
  have := Submodule.nontrivial_iff_ne_bot.2 hW
  have h (U : Submodule K V) :
      (bundleDegree (CurveField.restrict L U) : ℚ) ≤ 0 * finrank K U := by
    rw [zero_mul]
    exact_mod_cast hL.bundleDegree_restrict_le U
  have h1 := bundleDegree_le_of_injective (hM.restrict W) hL.toIsLatticeFamily
    hL.toIsLatticeFamily (β := β ∘ₗ W.subtype) (hinj.comp W.subtype_injective)
    (fun x a ha v hv => hβ x a ha v hv) h (by rw [bundleDegree, hL.chi_eq]; simp) h
  rw [sub_self, zero_mul] at h1
  exact_mod_cast h1

/-- **A bundle with a semistable adjoint bundle is semistable** if the representation is
irreducible. -/
theorem IsSemistableFamily.of_irreducible (hM : IsSemistableFamily M) (hL : IsLatticeFamily L)
    (hL0 : bundleDegree L = 0) (hβ : ∀ x, ∀ a ∈ M x, ∀ v ∈ L x, β a v ∈ L x)
    (hirr : ∀ U : Submodule K V, (∀ a, ∀ u ∈ U, β a u ∈ U) → U = ⊥ ∨ U = ⊤) :
    IsSemistableFamily L := by
  refine ⟨hL, sub_eq_zero.1 hL0, fun W => sub_nonpos.1 ?_⟩
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [Subsingleton.elim W ⊥]
    exact (bundleDegree_restrict_bot L).le
  obtain ⟨U, hU0, hU⟩ := exists_maximal_slope hL
  have hr : 0 < finrank K U := Nat.pos_of_ne_zero fun h => hU0 (Submodule.finrank_eq_zero.1 h)
  obtain ⟨d, hdU⟩ : ∃ d, bundleDegree (CurveField.restrict L U) = d := ⟨_, rfl⟩
  simp only [hdU] at hU
  suffices hd : d ≤ 0 from
    nonpos_of_mul_nonpos_left ((hU W).1.trans (mul_nonpos_of_nonpos_of_nonneg hd (by simp)))
      (Nat.cast_pos.2 hr)
  by_contra! hd
  have hUtop : U ≠ ⊤ := by
    rintro rfl
    exact hd.ne (hL0.symm.trans ((bundleDegree_restrict_top hL).symm.trans hdU))
  let T : A →ₗ[K] U →ₗ[K] V ⧸ U := (β.compr₂ U.mkQ).compl₂ U.subtype
  have hT : T.ker ≠ ⊤ := fun h => hUtop <| (hirr U fun a u hu => by
    have ha : a ∈ T.ker := h ▸ Submodule.mem_top
    exact (Submodule.Quotient.mk_eq_zero U).1 (LinearMap.congr_fun (LinearMap.mem_ker.1 ha)
      ⟨u, hu⟩)).resolve_left hU0
  have : Nontrivial (A ⧸ T.ker) := Submodule.Quotient.nontrivial_iff.2 hT
  have hr' : (0 : ℚ) < finrank K U := Nat.cast_pos.2 hr
  have hn : (0 : ℚ) < finrank K V := Nat.cast_pos.2 finrank_pos
  have hA : (0 : ℚ) < finrank K (A ⧸ T.ker) := Nat.cast_pos.2 finrank_pos
  have h1 := bundleDegree_le_of_injective (hM.toIsLatticeFamily.quotient T.ker) (hL.restrict U)
    (hL.quotient U) (β := T.ker.liftQ T le_rfl)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)) (μ₁ := d / finrank K U)
    (μ₂ := d / finrank K U - 1 / (finrank K V * finrank K U)) ?_ (fun X => ?_) ?_ fun X => ?_
  · have h2 := bundleDegree_restrict_add_quotient hM.toIsLatticeFamily T.ker
    have h3 := hM.bundleDegree_restrict_le T.ker
    have h4 : bundleDegree M = 0 := by rw [bundleDegree, hM.chi_eq, sub_self]
    have h5 : (0 : ℚ) ≤ bundleDegree (CurveField.quotient M T.ker) := by
      exact_mod_cast (by omega : 0 ≤ bundleDegree (CurveField.quotient M T.ker))
    have h6 : 0 < 1 / (finrank K V * finrank K U : ℚ) * finrank K (A ⧸ T.ker) := by positivity
    linarith
  · rintro x _ ⟨a, ha, rfl⟩ v hv
    exact ⟨β a v, hβ x a ha v hv, rfl⟩
  · rw [bundleDegree_restrict_restrict hL, ← Submodule.finrank_map_subtype_eq, div_mul_eq_mul_div,
      le_div_iff₀ hr']
    exact_mod_cast (hU (X.map U.subtype)).1
  · rw [hdU, div_mul_cancel₀ _ hr'.ne']
  · obtain ⟨h2, h3⟩ := hU (X.comap U.mkQ)
    rw [← bundleDegree_restrict_quotient hL, finrank_comap_mkQ, hdU] at h2 h3
    push_cast at h2 h3
    have h4 : bundleDegree (CurveField.restrict (CurveField.quotient L U) X) * finrank K U *
        finrank K V + finrank K X ≤ d * finrank K X * finrank K V := by
      rcases eq_or_ne X ⊥ with rfl | hX
      · rw [bundleDegree_restrict_bot, finrank_bot]
        simp
      · have h5 := lt_of_le_of_ne h2 fun h => hX <| (Submodule.eq_bot_iff _).2 fun v hv => by
          obtain ⟨v, rfl⟩ := U.mkQ_surjective v
          exact (Submodule.Quotient.mk_eq_zero U).2 (h3 h hv)
        have h6 : finrank K X ≤ finrank K V := X.finrank_le.trans U.finrank_quotient_le
        nlinarith
    have h5 : d / finrank K U - 1 / (finrank K V * finrank K U : ℚ) =
      (d * finrank K V - 1) / (finrank K V * finrank K U) := by field_simp
    rw [h5, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hn hr')]
    qify at h4
    linarith

end Action

end CurveField
