/-
The index of a Fredholm operator is locally constant.
-/
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Local constancy of the Fredholm index

Near a Fredholm operator `T` every operator `S` maps a complement of the kernel of `T` onto a
complement of a fixed complement of the range of `T`, so its index is the difference of the
dimensions of these two finite-dimensional spaces.  The left shift of `ℓ²` has index one.

## Main results

* `KTheory.eventually_index_eq`: the index is locally constant.
* `KTheory.index_leftShift`: the index of the left shift is one.
-/

open Topology Submodule

noncomputable section

namespace KTheory

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The index of an operator: the dimension of the kernel minus the codimension of the range. -/
def index (u : X →L[ℝ] Y) : ℤ :=
  (Module.finrank ℝ u.ker : ℤ) - (Module.finrank ℝ (Y ⧸ u.range) : ℤ)

omit [CompleteSpace X] [CompleteSpace Y] in
/-- An operator which maps a subspace isomorphically onto a complement of another has as index the
difference of the dimensions of their complements. -/
theorem index_eq_of_bijective (u : X →L[ℝ] Y) (X₀ X₁ : Submodule ℝ X) (Y₀ : Submodule ℝ Y)
    [FiniteDimensional ℝ X₀] [FiniteDimensional ℝ Y₀] (hX : IsCompl X₁ X₀)
    (hb : Function.Bijective fun p : X₁ × Y₀ => u p.1.1 + p.2.1) :
    index u = (Module.finrank ℝ X₀ : ℤ) - Module.finrank ℝ Y₀ := by
  let Φ : (X₁ × Y₀) ≃ₗ[ℝ] Y :=
    LinearEquiv.ofBijective ((u.toLinearMap.domRestrict X₁).coprod Y₀.subtype) hb
  let π : Y →ₗ[ℝ] Y₀ := (LinearMap.snd ℝ X₁ Y₀).comp Φ.symm.toLinearMap
  let σ : Y →ₗ[ℝ] X₁ := (LinearMap.fst ℝ X₁ Y₀).comp Φ.symm.toLinearMap
  let A : X₀ →ₗ[ℝ] Y₀ := π.comp (u.toLinearMap.domRestrict X₀)
  have hπ : ∀ y, u (σ y).1 + (π y).1 = y := fun y => Φ.apply_symm_apply y
  have hπ₁ : ∀ x : X₁, π (u x.1) = 0 := fun x => by
    have e : Φ.symm (u x.1) = (x, 0) := by
      rw [LinearEquiv.symm_apply_eq]
      exact (add_zero _).symm
    exact congrArg Prod.snd e
  have hπ₀ : ∀ y : Y₀, π y.1 = y := fun y => by
    have e : Φ.symm y.1 = (0, y) := by
      rw [LinearEquiv.symm_apply_eq]
      exact (by simp : (y : Y) = u ((0 : X₁) : X) + y)
    exact congrArg Prod.snd e
  let F : LinearMap.ker A →ₗ[ℝ] u.ker :=
    { toFun := fun a => ⟨a.1.1 - (σ (u a.1.1)).1, by
        have h := hπ (u a.1.1)
        rw [show π (u a.1.1) = 0 from a.2, ZeroMemClass.coe_zero, add_zero] at h
        show u (a.1.1 - _) = 0
        rw [map_sub, h, sub_self]⟩
      map_add' := fun a b => Subtype.ext (by simp only [coe_add, map_add]; abel)
      map_smul' := fun c a => Subtype.ext (by simp [smul_sub]) }
  have hF : Function.Bijective F := by
    refine ⟨(injective_iff_map_eq_zero F).mpr fun a ha => ?_, fun x => ?_⟩
    · have h : a.1.1 = (σ (u a.1.1)).1 := sub_eq_zero.mp (congrArg Subtype.val ha)
      have : a.1.1 ∈ X₁ ⊓ X₀ := ⟨h ▸ (σ (u a.1.1)).2, a.1.2⟩
      rw [hX.inf_eq_bot] at this
      exact Subtype.ext (Subtype.ext ((Submodule.mem_bot ℝ).mp this))
    · obtain ⟨x₁, hx₁, x₀, hx₀, hx⟩ :=
        Submodule.mem_sup.mp (hX.sup_eq_top.ge (Submodule.mem_top (x := x.1)))
      have hu : u x₁ + u x₀ = 0 := by
        rw [← map_add, hx]; exact x.2
      have hA : π (u x₀) = 0 := by
        rw [eq_neg_of_add_eq_zero_right hu, map_neg, hπ₁ ⟨x₁, hx₁⟩, neg_zero]
      refine ⟨⟨⟨x₀, hx₀⟩, hA⟩, Subtype.ext ?_⟩
      have hσ : σ (u x₀) = -⟨x₁, hx₁⟩ := by
        have e : Φ.symm (u x₀) = (-⟨x₁, hx₁⟩, 0) := by
          rw [LinearEquiv.symm_apply_eq, eq_neg_of_add_eq_zero_right hu]
          show -u x₁ = u (-x₁) + 0
          rw [map_neg, add_zero]
        exact congrArg Prod.fst e
      show x₀ - (σ (u x₀)).1 = x.1
      rw [hσ, ← hx]
      simp [add_comm]
  let G : Y →ₗ[ℝ] Y₀ ⧸ LinearMap.range A := (LinearMap.range A).mkQ.comp π
  have hG : LinearMap.ker G = u.range := by
    ext y
    rw [LinearMap.mem_ker]
    show Submodule.Quotient.mk (π y) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨(σ y).1 + (a.1 - (σ (u a.1)).1), ?_⟩
      have h1 := hπ (u a.1)
      have h2 := hπ y
      rw [← ha] at h2
      show u _ = y
      rw [map_add, map_sub]
      calc u (σ y).1 + (u a.1 - u (σ (u a.1)).1)
          = u (σ y).1 + (π (u a.1)).1 := by rw [sub_eq_of_eq_add' h1.symm]
        _ = y := h2
    · rintro ⟨x, rfl⟩
      obtain ⟨x₁, hx₁, x₀, hx₀, rfl⟩ :=
        Submodule.mem_sup.mp (hX.sup_eq_top.ge (Submodule.mem_top (x := x)))
      refine ⟨⟨x₀, hx₀⟩, ?_⟩
      show π (u x₀) = π (u (x₁ + x₀))
      rw [map_add u, map_add π, hπ₁ ⟨x₁, hx₁⟩, zero_add]
  have hGs : Function.Surjective G := fun q => by
    obtain ⟨y₀, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨y₀.1, congrArg Submodule.Quotient.mk (hπ₀ y₀)⟩
  have e₁ := (LinearEquiv.ofBijective F hF).finrank_eq
  have e₂ := ((Submodule.quotEquivOfEq _ _ hG.symm).trans
    (LinearMap.quotKerEquivOfSurjective G hGs)).finrank_eq
  rw [index, ← e₁, e₂]
  have e₃ := A.finrank_range_add_finrank_ker
  have e₄ := (LinearMap.range A).finrank_quotient_add_finrank
  omega

/-- **The index is locally constant on Fredholm operators.** -/
theorem eventually_index_eq {T : X →L[ℝ] Y} (hT : T.IsFredholm) :
    ∀ᶠ S in 𝓝 T, index S = index T := by
  obtain ⟨pkg⟩ := hT.nonempty_fredholmPackage
  let X₀ := pkg.decDom.X₀
  let X₁ := pkg.decDom.X₁
  let Y₀ := pkg.decCodom.X₀
  have hX₀ : FiniteDimensional ℝ X₀ := pkg.decDom.finite_X₀
  have hY₀ : FiniteDimensional ℝ Y₀ := pkg.decCodom.finite_X₀
  have : CompleteSpace X₁ := pkg.decDom.isTopCompl.isClosed.completeSpace_coe
  have : CompleteSpace Y₀ := FiniteDimensional.complete ℝ Y₀
  let Φ : (X →L[ℝ] Y) → (X₁ × Y₀ →L[ℝ] Y) := fun S =>
    S.comp (X₁.subtypeL.comp (ContinuousLinearMap.fst ℝ X₁ Y₀)) +
      Y₀.subtypeL.comp (ContinuousLinearMap.snd ℝ X₁ Y₀)
  have hΦ : Continuous Φ := (continuous_id.clm_comp continuous_const).add continuous_const
  have hT' : Function.Bijective (Φ T) := by
    have hc := pkg.decCodom.isTopCompl.isCompl
    have hTx : ∀ x : X₁, T x.1 = (pkg.equiv x).1 := fun x => by
      conv_lhs => rw [pkg.eq_equiv]
      simp [X₁]
    have hΦT : ∀ p : X₁ × Y₀, Φ T p = (pkg.equiv p.1).1 + p.2.1 := fun p => by
      show T p.1.1 + p.2.1 = _
      rw [hTx]
    refine ⟨(injective_iff_map_eq_zero (Φ T)).mpr fun p hp => ?_, fun y => ?_⟩
    · rw [hΦT] at hp
      have hm : (pkg.equiv p.1).1 ∈ pkg.decCodom.X₁ ⊓ Y₀ :=
        ⟨(pkg.equiv p.1).2, eq_neg_of_add_eq_zero_left hp ▸ Y₀.neg_mem p.2.2⟩
      rw [hc.inf_eq_bot, Submodule.mem_bot] at hm
      rw [hm, zero_add] at hp
      have h0 : pkg.equiv p.1 = 0 := Subtype.ext hm
      exact Prod.ext (pkg.equiv.injective (h0.trans (map_zero pkg.equiv).symm)) (Subtype.ext hp)
    · obtain ⟨a, ha, b, hb, rfl⟩ :=
        Submodule.mem_sup.mp (hc.sup_eq_top.ge (Submodule.mem_top (x := y)))
      exact ⟨(pkg.equiv.symm ⟨a, ha⟩, ⟨b, hb⟩), by rw [hΦT, pkg.equiv.apply_symm_apply]⟩
  have hopen : ∀ᶠ S in 𝓝 T, Φ S ∈ Set.range (ContinuousLinearEquiv.toContinuousLinearMap : ((X₁ × Y₀) ≃L[ℝ] Y) → (X₁ × Y₀ →L[ℝ] Y)) :=
    hΦ.continuousAt (ContinuousLinearEquiv.isOpen.mem_nhds
      ⟨ContinuousLinearEquiv.ofBijective (Φ T) (LinearMap.ker_eq_bot.mpr hT'.1)
        (LinearMap.range_eq_top.mpr hT'.2), ContinuousLinearMap.ext fun _ => rfl⟩)
  filter_upwards [hopen] with S ⟨e, he⟩
  have hS : Function.Bijective (Φ S) := he ▸ ContinuousLinearEquiv.bijective e
  rw [index_eq_of_bijective S X₀ X₁ Y₀ pkg.decDom.isTopCompl.isCompl hS,
    index_eq_of_bijective T X₀ X₁ Y₀ pkg.decDom.isTopCompl.isCompl hT']

/-- The index of an invertible operator is zero. -/
theorem index_of_isUnit {u : X →L[ℝ] X} (hu : IsUnit u) : index u = 0 := by
  obtain ⟨v, rfl⟩ := hu
  have hi : Function.Injective (v : X →L[ℝ] X) := fun a b h => by
    have := congrArg (↑v⁻¹ : X →L[ℝ] X) h
    rwa [← mul_apply_eq_comp, ← mul_apply_eq_comp, Units.inv_mul] at this
  have hs : Function.Surjective (v : X →L[ℝ] X) := fun y =>
    ⟨(↑v⁻¹ : X →L[ℝ] X) y, by rw [← mul_apply_eq_comp, Units.mul_inv]; rfl⟩
  rw [index, LinearMap.ker_eq_bot.mpr hi, LinearMap.range_eq_top.mpr hs]
  simp [Module.finrank_zero_of_subsingleton]

/-- The left shift of `ℓ²`, `(x₀, x₁, …) ↦ (x₁, x₂, …)`. -/
def leftShift : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => x (n + 1), memℓp_gen ((summable_nat_add_iff 1).mpr
        ((lp.memℓp x).summable (by norm_num)))⟩
      map_add' := fun _ _ => lp.ext (funext fun _ => rfl)
      map_smul' := fun _ _ => lp.ext (funext fun _ => rfl) } 1 fun x => by
    rw [one_mul]
    refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg x) fun s => ?_
    exact le_of_eq_of_le (Finset.sum_map s (addRightEmbedding 1)
      fun n => ‖x n‖ ^ (2 : ENNReal).toReal).symm (lp.sum_rpow_le_norm_rpow (by norm_num) x _)

/-- A sequence moved one step to the right. -/
def shiftSeq (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => f n

theorem memℓp_shiftSeq (x : lp (fun _ : ℕ => ℝ) 2) : Memℓp (shiftSeq fun m => x m) 2 :=
  memℓp_gen ((summable_nat_add_iff
    (f := fun n : ℕ => ‖shiftSeq (fun m => x m) n‖ ^ (2 : ENNReal).toReal) 1).mp
      ((lp.memℓp x).summable (by norm_num)))

/-- The right shift of `ℓ²`, `(x₀, x₁, …) ↦ (0, x₀, x₁, …)`. -/
def rightShiftFun (x : lp (fun _ : ℕ => ℝ) 2) : lp (fun _ : ℕ => ℝ) 2 :=
  ⟨shiftSeq fun m => x m, memℓp_shiftSeq x⟩

theorem leftShift_rightShiftFun (x : lp (fun _ : ℕ => ℝ) 2) : leftShift (rightShiftFun x) = x :=
  lp.ext (funext fun _ => rfl)

theorem leftShift_ker : leftShift.ker =
    ℝ ∙ (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2) := by
  ext x
  rw [Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨x 0, lp.ext (funext fun n => ?_)⟩
    rcases n with _ | n
    · simp
    · have : x (n + 1) = 0 := congrFun (congrArg (fun w : lp (fun _ : ℕ => ℝ) 2 => ⇑w) h) n
      simp [this, lp.single_apply]
  · rintro ⟨c, rfl⟩
    refine lp.ext (funext fun n => ?_)
    show (c • lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2) (n + 1) = 0
    simp [lp.single_apply]

theorem leftShift_range : leftShift.range = ⊤ :=
  LinearMap.range_eq_top.mpr fun x => ⟨rightShiftFun x, leftShift_rightShiftFun x⟩

/-- The left shift is a Fredholm operator. -/
theorem isFredholm_leftShift : leftShift.IsFredholm where
  isStrictMap := (leftShift.isOpenMap fun x =>
    ⟨rightShiftFun x, leftShift_rightShiftFun x⟩).isStrictMap leftShift.continuous
  isClosed_range := by rw [leftShift_range]; exact isClosed_univ
  finite_ker := by rw [leftShift_ker]; infer_instance
  finite_coker := by rw [leftShift_range]; exact Submodule.CoFG.top
  closedComplemented_ker := by
    rw [leftShift_ker]
    exact Submodule.ClosedComplemented.of_finiteDimensional _

/-- **The index of the left shift is one.** -/
theorem index_leftShift : index leftShift = 1 := by
  have hne : (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2) ≠ 0 := fun h => by
    simpa [lp.single_apply] using congrFun (congrArg (fun w : lp (fun _ : ℕ => ℝ) 2 => ⇑w) h) 0
  rw [index, leftShift_ker, leftShift_range, finrank_span_singleton hne]
  simp [Module.finrank_zero_of_subsingleton]

end KTheory

end
