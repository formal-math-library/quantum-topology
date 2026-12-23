/-
A semistable bundle has a frame of sections in blocks.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.Blocks
import Canon.Lemmas.FurtherProofs.BundleQuotient.Theta
import Canon.Lemmas.FurtherProofs.SemistableCriterion.ExtendedDegree
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowCohomology
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Sections

/-!
# Frames of semistable bundles

A semistable bundle with values in a representation in blocks is the sum of its blocks, and none of
them has more sections than its rank allows. So the sections of a twist of large degree have a basis
in blocks, with as many members in each block as a frame.

## Main definitions

* `BundleQuotient.BlockRepresentation.fibreComponent`: components at the generic point.

## Main results

* `CurveField.IsSemistableFamily.exists_basis_H0_twist`: bases of sections of a sum of subbundles.
* `BundleQuotient.Setting.exists_isFrame`: frames of semistable bundles.
-/

noncomputable section

open TensorProduct Module AlgebraicSet CurveField
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- A map to rows over an extension that vanish outside `p`. -/
theorem LinearMap.finrank_range_le_card {F Q M ι : Type*} [Field F] [CommRing Q] [Nontrivial Q]
    [Algebra F Q] [AddCommGroup M] [Module F M] [FiniteDimensional F M] [Fintype ι]
    {r : Q ⊗[F] M →ₗ[Q] ι → Q} (hr : Function.Injective r) (f : M →ₗ[F] M) {p : ι → Prop}
    [DecidablePred p] (hf : ∀ v i, ¬ p i → r (1 ⊗ₜ f v) i = 0) :
    finrank F (LinearMap.range f) ≤ Fintype.card {i // p i} := by
  let β := Module.finBasis F (LinearMap.range f)
  have h₁ := (Module.Flat.linearIndependent_one_tmul (S := Q)
    (β.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _))).map' r
      (LinearMap.ker_eq_bot.2 hr)
  let γ j (i : {i // p i}) : Q := r (1 ⊗ₜ (β j).1) i
  have h₂ (j) : Function.extend Subtype.val (γ j) 0 = r (1 ⊗ₜ (β j).1) := funext fun i ↦ by
    by_cases hi : p i
    · exact Subtype.val_injective.extend_apply (γ j) 0 ⟨i, hi⟩
    · obtain ⟨v, hv⟩ := (β j).2
      rw [Function.extend_apply' _ _ _ fun ⟨i', h⟩ ↦ hi (h ▸ i'.2), ← hv, hf v i hi, Pi.zero_apply]
  have h₃ : LinearIndependent Q γ := by
    refine .of_comp (Function.ExtendByZero.linearMap Q Subtype.val) ?_
    rw [show ⇑(Function.ExtendByZero.linearMap Q Subtype.val) ∘ γ = _ from funext h₂]
    exact h₁
  simpa using h₃.fintype_card_le_finrank

/-- A space that is spanned by subspaces has a basis in them if their dimensions allow it. -/
theorem Module.exists_basis_forall_mem {K S J ι : Type*} [Field K] [AddCommGroup S] [Module K S]
    [FiniteDimensional K S] [Fintype J] [DecidableEq ι] {W : ι → Submodule K S} (hW : ⨆ b, W b = ⊤)
    (β : J → ι) (hβ : ∀ b, finrank K (W b) ≤ Fintype.card {j // β j = b})
    (hJ : Fintype.card J = finrank K S) : ∃ w : Basis J K S, ∀ j, w j ∈ W (β j) := by
  have e (b) : Fin (finrank K (W b)) ↪ {j // β j = b} :=
    (Function.Embedding.nonempty_of_card_le (by simpa using hβ b)).some
  let v b : {j // β j = b} → W b := Function.extend (e b) (finBasis K (W b)) 0
  let w j : S := v (β j) ⟨j, rfl⟩
  have hwv : ∀ b (j : {j // β j = b}), w j = v b j := by
    rintro _ ⟨j, rfl⟩
    rfl
  have hv b i : w (e b i) = finBasis K (W b) i :=
    (hwv b _).trans (congrArg _ ((e b).injective.extend_apply _ _ i))
  have hw : ⊤ ≤ Submodule.span K (Set.range w) := by
    refine hW.ge.trans (iSup_le fun b x hx ↦ ?_)
    have h := congrArg Subtype.val ((finBasis K (W b)).sum_repr ⟨x, hx⟩)
    rw [Submodule.coe_sum] at h
    rw [← show _ = x from h]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨e b i, hv b i⟩)
  exact ⟨basisOfTopLeSpanOfCardEqFinrank w hw hJ, fun j ↦ by simp [w]⟩

namespace CurveField.IsSemistableFamily

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V] [IsAlgClosed k] [IsCurveField k K] [FiniteDimensional K V]
  [CharZero k] {L : Place k K → Submodule k V} (h : IsSemistableFamily L) {D : Place k K →₀ ℤ}
  {e : ℕ} (he : degree D + 1 - genus k K = e) (hg : genus k K < e)
include h he hg

/-- A twist of a semistable bundle by a divisor of large degree has no first cohomology. -/
theorem subsingleton_H1_twist : Subsingleton (H1 (twist L D)) := by
  have h₁ := chi_restrict_twist h.toIsLatticeFamily he ⊤
  rw [chi_restrict_top (h.twist D), chi_restrict_top h.toIsLatticeFamily, finrank_top, h.chi_eq,
    sub_self, zero_add, chi, h.finrank_H0_twist he hg] at h₁
  have := (h.twist D).isFiniteFamily.2
  refine (finrank_zero_iff (R := k)).1 ?_
  push_cast at h₁
  omega

/-- The sections of a twist of a semistable bundle in a subbundle. -/
theorem finrank_comap_H0_twist_le (U : Submodule K V) :
    finrank k ((U.restrictScalars k).comap (H0 (twist L D)).subtype) ≤ finrank K U * e := by
  have h₁ := finrank_H0_twist_le (h.toIsLatticeFamily.restrict U) (fun W ↦ by
    rw [chi_restrict_restrict h.toIsLatticeFamily, ← Submodule.finrank_map_subtype_eq]
    exact h.chi_restrict_le _) he hg
  have := ((h.toIsLatticeFamily.restrict U).twist D).isFiniteFamily.1
  refine le_trans ?_ h₁.1
  let f : (U.restrictScalars k).comap (H0 (twist L D)).subtype →ₗ[k]
      H0 (twist (CurveField.restrict L U) D) :=
    { toFun := fun v ↦ ⟨⟨v.1, v.2⟩, mem_H0.2 fun x ↦ mem_H0.1 v.1.2 x⟩
      map_add' := fun v w ↦ rfl
      map_smul' := fun c v ↦ rfl }
  exact LinearMap.finrank_le_finrank_of_injective (f := f) fun v w hvw ↦
    Subtype.ext (Subtype.ext (congrArg (fun u ↦ (u.1 : V)) hvw))

/-- The sections of a twist of a semistable bundle that is a sum of subbundles. -/
theorem exists_basis_H0_twist {ι J : Type*} [DecidableEq ι] [Fintype J] {U : ι → Submodule K V}
    (hU : H0 (twist L D) ≤ ⨆ b, H0 (twist L D) ⊓ (U b).restrictScalars k) (β : J → ι)
    (hβ : ∀ b, finrank K (U b) * e ≤ Fintype.card {j // β j = b})
    (hJ : Fintype.card J = finrank K V * e) :
    ∃ w : Basis J k (H0 (twist L D)), ∀ j, (w j : V) ∈ U (β j) := by
  have := (h.twist D).isFiniteFamily.1
  refine exists_basis_forall_mem (W := fun b ↦ ((U b).restrictScalars k).comap (H0 _).subtype)
    ?_ β (fun b ↦ (h.finrank_comap_H0_twist_le he hg _).trans (hβ b))
    (hJ.trans (h.finrank_H0_twist he hg).symm)
  refine Submodule.map_injective_of_injective (Submodule.subtype_injective _) ?_
  simp only [Submodule.map_iSup, Submodule.map_comap_subtype, Submodule.map_top,
    Submodule.range_subtype]
  exact le_antisymm (iSup_le fun _ ↦ inf_le_left) hU

end CurveField.IsSemistableFamily

namespace BundleQuotient

/-- The rows over a field in a block have at most the dimension of the block. -/
theorem BlockRepresentation.finrank_range_rowComponent_le {k H F : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [Field F] [Algebra k F] (V : BlockRepresentation k H)
    (Q : AffineTorsor k H F) (b : ℕ) :
    finrank F (LinearMap.range (V.rowComponent Q b)) ≤ Fintype.card {i // V.block i = b} := by
  have := Q.isTorsor.faithfullyFlat
  have : Nontrivial Q := (FaithfulSMul.algebraMap_injective F Q).nontrivial
  have : FiniteDimensional F (Q.rows V.c) := Q.isTorsor.finite_equivariantRows V.isComatrix
  let r : Q ⊗[F] Q.rows V.c →ₗ[Q] Fin V.n → Q := Q.isTorsor.rowsMap V.c
  refine LinearMap.finrank_range_le_card (r := r) (Q.isTorsor.bijective_rowsMap V.isComatrix).1 _
    fun v i hi ↦ ?_
  refine (congrFun (Q.isTorsor.rowsMap_tmul 1 _) i).trans ?_
  rw [one_smul, V.rowComponent_apply, if_neg hi]

/-- A section over a chart is the sum of its components. -/
theorem BlockRepresentation.sum_rowComponent {k H B : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing B] [Algebra k B] (V : BlockRepresentation k H)
    {P : AffineTorsor k H B} (v : P.rows V.c) :
    ∑ b ∈ Finset.univ.image V.block, V.rowComponent P b v = v := by
  refine Subtype.ext (funext fun i ↦ ?_)
  rw [Submodule.coe_sum, Finset.sum_apply,
    Finset.sum_eq_single_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
  · exact if_pos rfl
  · exact fun b _ hb ↦ if_neg hb.symm

section Fibre

variable {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field K] [Algebra k K]
  [Field F] [Algebra k F] [Algebra K F] [IsScalarTower k K F] {C : TwoChartCurve k}
  (V : BlockRepresentation k H) (T : TwoChartTorsor H C K) (ψ : K ⊗[k] C.A →ₐ[K] F)

/-- The component of a vector of the generic fibre in the block `b`. -/
def BlockRepresentation.fibreComponent (b : ℕ) : T.Fibre ψ V.c →ₗ[F] T.Fibre ψ V.c :=
  V.rowComponent (T.generic ψ) b

variable {T ψ}

/-- Restriction to the generic fibre commutes with components. -/
theorem BlockRepresentation.fibreComponent_toFibre₀ (b : ℕ) (v : T.P₀.rows V.c) :
    V.fibreComponent T ψ b (T.toFibre₀ ψ V.c v) = T.toFibre₀ ψ V.c (V.rowComponent T.P₀ b v) :=
  (V.mapRows_rowComponent (T.genericHom₀ ψ) b v).symm

/-- The dimension of a block of the generic fibre. -/
theorem BlockRepresentation.finrank_range_fibreComponent_le (b : ℕ) :
    finrank F (LinearMap.range (V.fibreComponent T ψ b)) ≤ Fintype.card {i // V.block i = b} :=
  V.finrank_range_rowComponent_le (T.generic ψ) b

/-- A vector of the generic fibre is the sum of its components. -/
theorem BlockRepresentation.sum_fibreComponent (v : T.Fibre ψ V.c) :
    ∑ b ∈ Finset.univ.image V.block, V.fibreComponent T ψ b v = v :=
  V.sum_rowComponent (P := T.generic ψ) v

/-- Components are in their block. -/
theorem BlockRepresentation.fibreComponent_fibreComponent (b : ℕ) (v : T.Fibre ψ V.c) :
    V.fibreComponent T ψ b (V.fibreComponent T ψ b v) = V.fibreComponent T ψ b v :=
  V.rowComponent_eq_self_iff.2 fun _ hi ↦ if_neg hi

end Fibre

namespace Setting

variable {k H K F : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {C : TwoChartCurve k} (D : Setting C H) [Field K] [IsAlgClosed K] [Algebra k K]
  [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)] [Field F] [Algebra K F]
  [IsCurveField K F] {ψ : K ⊗[k] C.A →ₐ[K] F} (hψ : TwoChartCurve.IsFunctionField ψ)
include hψ

/-- The degree of the twist. -/
theorem degree_add_one_sub_genus :
    degree (D.m • poleDivisor (k := K) (ψ (C.coord K))) + 1 - genus K F = D.e := by
  have hs : LinearMap.range (C.twistedDifference D.m) = ⊤ := LinearMap.range_eq_top.2 fun a ↦ by
    obtain ⟨⟨p, q⟩, h⟩ := D.surjective_twistedDifference a
    refine ⟨(p, C.s * q), ?_⟩
    rw [← h, TwoChartCurve.twistedDifference_apply, TwoChartCurve.twistedDifference_apply,
      map_mul, ← mul_assoc]
    congr 2
    rw [← sub_add_cancel D.m 1, zpow_add, zpow_one, Units.val_mul, mul_assoc, add_sub_cancel_right]
    convert mul_one _
    exact C.mul_eq_one
  have := Submodule.Quotient.subsingleton_iff.2 hs
  rw [hψ.degree_poleDivisor, D.finrank_ker, finrank_zero_of_subsingleton, Nat.cast_zero, sub_zero]

/-- **A semistable bundle has a frame of sections in blocks**, and no first cohomology one twist
below. -/
theorem exists_isFrame [CharZero k] [Algebra k F] [IsScalarTower k K F] {T : TwoChartTorsor H C K}
    (hT : IsSemistableFamily (T.lattice ψ D.c))
    (he : finrank k (C.A ⧸ LinearMap.range (C.twistedDifference (-1))) + 1 < D.e) :
    Function.Surjective (T.cech D.c (D.m - 1)) ∧ ∃ w, T.IsFrame D.c D.m w ∧
      ∀ j, D.component T (D.frameBlock j) (w j) = w j := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := T.finiteDimensional_fibre ψ D.isComatrix
  let P : Place K F →₀ ℤ := poleDivisor (ψ (C.coord K))
  obtain ⟨hP₀, hP₁, hP : 0 < degree P⟩ := poleDivisor_spec (k := K) hψ.transcendental
  have hdeg : degree (D.m • P) + 1 - genus K F = D.e := D.degree_add_one_sub_genus hψ
  have hneg : degree ((-1 : ℤ) • P) + 1 - genus K F = _ := hψ.degree_poleDivisor (-1)
  have h₁ := degree_zsmul (-1) P
  have hg : genus K F < D.e := by omega
  constructor
  · refine (T.surjective_cech_iff hψ D.isComatrix hP₀ hP₁ _).2
      (hT.subsingleton_H1_twist (e := (D.e - degree P).toNat) ?_ ?_)
    · change degree ((D.m - 1) • P) + 1 - genus K F = _
      have h : degree ((D.m - 1) • P) = degree (D.m • P) - degree P := by
        rw [degree_zsmul, degree_zsmul, sub_mul, one_mul]
      omega
    · omega
  have hH0 (v) : v ∈ H0 (twist (T.lattice ψ D.c) (D.m • P)) ↔
      ∃ w ∈ T.sections D.c D.m, T.toFibre₀ ψ D.c w.1 = v :=
    T.mem_H0_twist_iff hψ D.isComatrix hP₀ hP₁ D.m v
  have hU : H0 (twist (T.lattice ψ D.c) (D.m • P)) ≤
      ⨆ b, H0 (twist (T.lattice ψ D.c) (D.m • P)) ⊓
        (LinearMap.range (D.fibreComponent T ψ b)).restrictScalars K := fun v hv ↦ by
    rw [← D.sum_fibreComponent v]
    refine sum_mem fun b _ ↦ Submodule.mem_iSup_of_mem b ⟨?_, v, rfl⟩
    obtain ⟨w, hw, rfl⟩ := (hH0 v).1 hv
    exact (hH0 _).2 ⟨_, D.component_mem_sections hw b, (D.fibreComponent_toFibre₀ b w.1).symm⟩
  obtain ⟨u, hu⟩ := hT.exists_basis_H0_twist hdeg hg hU D.frameBlock
    (fun b ↦ (Nat.mul_le_mul_right _ (D.finrank_range_fibreComponent_le b)).trans
      (D.card_frameBlock b).ge)
    ((Fintype.card_fin _).trans (D.a_eq_mul.trans
      (congrArg (· * D.e) (T.finrank_fibre ψ D.isComatrix).symm)))
  choose w hw hwu using fun j ↦ (hH0 _).1 (u j).2
  refine ⟨w, (T.isFrame_iff_linearIndependent hψ D.isComatrix hP₀ hP₁ D.m hw).2 ?_, fun j ↦ ?_⟩
  · simp only [hwu]
    refine ⟨u.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _), ?_⟩
    have h := congrArg (Submodule.map (Submodule.subtype _)) u.span_eq
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at h
  · refine T.eq_of_toFibre₀_eq hψ D.isComatrix (D.component_mem_sections (hw j) _) (hw j) ?_
    obtain ⟨v, hv⟩ := hu j
    refine (D.fibreComponent_toFibre₀ _ (w j).1).symm.trans ?_
    rw [hwu, ← hv, D.fibreComponent_fibreComponent]

end Setting

end BundleQuotient
