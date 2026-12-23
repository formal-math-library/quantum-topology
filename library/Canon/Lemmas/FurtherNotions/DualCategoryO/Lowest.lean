/-
Uniqueness of graded duals and the lowest ℓ-weights of the prefundamental representations of O*.
-/
import Canon.Lemmas.FurtherNotions.DualCategoryO.InverseParameter
import Canon.Lemmas.FurtherNotions.DualCategoryO.Prefundamental

/-!
# Uniqueness and lowest ℓ-weights

A module has one graded dual up to isomorphism, and it is simple if its graded dual is.  So
`R^±_{i,a}` is simple and unique up to isomorphism; its weight space of weight `1` is a line, on
which the `φ^+_j(z)` act by the ℓ-weight of `L^±_{i,a}`.

## Main statements

* `FurtherNotions.GradedDual.nonempty_equiv_of_isGradedDual`.
* `FurtherNotions.GradedDual.isSimpleModule_of_isGradedDual`.
* `FurtherNotions.GradedDual.nonempty_equiv_of_isDualPrefundamental`.
* `FurtherNotions.GradedDual.exists_lowestVector`.
-/

open Module MulOpposite QuantumGroup QuantumGroup.QuantumAffine GarsideBaxter.Borel
open scoped ModuleCat

namespace FurtherNotions.GradedDual

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- **The graded dual is unique up to isomorphism.** -/
theorem nonempty_equiv_of_isGradedDual {V D D' : ModuleCat.{0} (borel C q)}
    (hD : IsGradedDual C q V D) (hD' : IsGradedDual C q V D') : Nonempty (D ≃ₗ[borel C q] D') := by
  obtain ⟨S, hSk, hSe, hS0⟩ := exists_borelAntipode hC hind hq
  obtain ⟨φ, hφ, hrange, -, hadj⟩ := exists_pairing hD
  obtain ⟨φ', hφ', hrange', -, hadj'⟩ := exists_pairing hD'
  have hadj := hadj S hSk hSe hS0
  have hadj' := hadj' S hSk hSe hS0
  have hr : LinearMap.range φ = LinearMap.range φ' := Submodule.ext fun l =>
    (hrange l).trans (hrange' l).symm
  let f : D ≃ₗ[ℂ] D' := (LinearEquiv.ofInjective φ hφ).trans
    ((LinearEquiv.ofEq _ _ hr).trans (LinearEquiv.ofInjective φ' hφ').symm)
  have hf : ∀ u, φ' (f u) = φ u := fun u => congrArg Subtype.val
    ((LinearEquiv.ofInjective φ' hφ').apply_symm_apply (LinearEquiv.ofEq _ _ hr ⟨φ u, u, rfl⟩))
  refine ⟨{ f with map_smul' := fun b u => hφ' (LinearMap.ext fun v => ?_) }⟩
  obtain ⟨x, hx⟩ := S.surjective (op b)
  obtain rfl : unop (S x) = b := congrArg unop hx
  exact (LinearMap.congr_fun (hf _) v).trans ((hadj x u v).trans
    ((LinearMap.congr_fun (hf u) _).symm.trans (hadj' x _ v).symm))

/-- **A module with a simple graded dual is simple.** -/
theorem isSimpleModule_of_isGradedDual {V D : ModuleCat.{0} (borel C q)}
    (hD : IsGradedDual C q V D) [IsSimpleModule (borel C q) D] : IsSimpleModule (borel C q) V := by
  classical
  obtain ⟨S, hSk, hSe, hS0⟩ := exists_borelAntipode hC hind hq
  obtain ⟨φ, hφ, hrange, hr, hadj⟩ := exists_pairing hD
  have hadj := hadj S hSk hSe hS0
  have hindep := iSupIndep_weightSpace C q V
  have hsep : ∀ v : V, (∀ u, φ u v = 0) → v = 0 := fun v h =>
    (injective_iff_map_eq_zero φ.flip).1 (FiniteForms.flip_injective hindep hD.1 hrange hr) v
      (LinearMap.ext h)
  have := IsSimpleModule.nontrivial (borel C q) D
  obtain ⟨u, hu⟩ := exists_ne (0 : D)
  have : Nontrivial V := not_subsingleton_iff_nontrivial.1 fun h =>
    hu (hφ (LinearMap.ext fun v => by rw [Subsingleton.elim v 0, map_zero, map_zero]))
  refine { eq_bot_or_eq_top := fun W => ?_ }
  let P : Submodule (borel C q) D :=
    { carrier := {u | ∀ w ∈ W, φ u w = 0}
      zero_mem' := fun w _ => by simp
      add_mem' := fun {u u'} h h' w hw => by
        rw [map_add, LinearMap.add_apply, h w hw, h' w hw, add_zero]
      smul_mem' := fun b u h w hw => by
        obtain ⟨x, hx⟩ := S.surjective (op b)
        obtain rfl : unop (S x) = b := congrArg unop hx
        rw [hadj]
        exact h _ (W.smul_mem x hw) }
  obtain hP | hP := eq_bot_or_eq_top P
  · refine Or.inr (eq_top_iff.2 fun v _ => ?_)
    obtain ⟨s, f, hf, rfl⟩ := GarsideBaxter.QChar.exists_sum_eq hD.1 v
    refine W.sum_mem fun ω hω => by_contra fun hW => ?_
    obtain ⟨l, hl, hker⟩ := Submodule.exists_le_ker_of_notMem
      (p := (W.restrictScalars ℂ).comap (QuantumAffine.Borel.weightSpace C q V ω).subtype)
      (v := ⟨f ω, hf ω hω⟩) hW
    obtain ⟨u, -, hu⟩ := FiniteForms.exists_mem_of_dual hindep hD.1 hrange hr ω l
    have huP : u ∈ P := fun w hw => by
      obtain ⟨t, g, hg, rfl⟩ := GarsideBaxter.QChar.exists_sum_eq hD.1 w
      have hmem := GarsideBaxter.QChar.mem_of_sum_mem W t g hg hw
      rw [map_sum]
      refine Finset.sum_eq_zero fun ν hν => ?_
      rw [hu, LinearMap.comp_apply]
      obtain rfl | hne := eq_or_ne ν ω
      · refine hker (Submodule.mem_comap.2 ?_)
        rw [Submodule.subtype_apply,
          GarsideBaxter.Transfer.componentProjection_apply_of_mem hindep hD.1 (hg ν hν)]
        exact hmem ν hν
      · rw [GarsideBaxter.Transfer.componentProjection_apply_of_ne hindep hD.1 hne (hg ν hν),
          map_zero]
    rw [hP, Submodule.mem_bot] at huP
    refine hl ?_
    have h := LinearMap.congr_fun hu (f ω)
    rw [huP, map_zero, LinearMap.zero_apply, LinearMap.comp_apply] at h
    rw [h]
    exact congrArg l (Subtype.ext
      (GarsideBaxter.Transfer.componentProjection_apply_of_mem hindep hD.1 (hf ω hω)).symm)
  · exact Or.inl (eq_bot_iff.2 fun w hw => hsep w fun u =>
      (hP ▸ Submodule.mem_top : u ∈ P) w hw)

/-- **`R^±_{i,a}` is unique up to isomorphism.** -/
theorem nonempty_equiv_of_isDualPrefundamental {V V' : ModuleCat.{0} (borel C q)} {i : I} {a : ℂˣ}
    {s : ℤˣ} (hV : IsDualPrefundamental C q i a s V) (hV' : IsDualPrefundamental C q i a s V') :
    Nonempty (V ≃ₗ[borel C q] V') := by
  obtain ⟨f, hf⟩ := isGradingTwist_prefundamental hC hind hq (a := 1) hV (by rwa [mul_one])
  refine ⟨{ f with map_smul' := fun b => ?_ }⟩
  obtain ⟨x, rfl⟩ := generatorHom_surjective C q b
  change ∀ v, f (generatorHom C q x • v) = generatorHom C q x • f v
  induction x using FreeAlgebra.induction with
  | grade0 r => intro v; simp [Algebra.algebraMap_eq_smul_one]
  | add x y hx hy => intro v; simp [add_smul, hx, hy]
  | mul x y hx hy => intro v; simp [mul_smul, hx, hy]
  | grade1 y =>
    intro v
    rw [generatorHom, FreeAlgebra.lift_ι_apply]
    rcases y with ⟨t, j⟩ | j | p
    · exact (hf v).1 t j
    · exact (hf v).2.1 j
    · exact (one_smul ℂ _).symm.trans ((hf v).2.2 p.1.1 p.1.2 p.2)

/-- **`R^±_{i,a}` is of lowest ℓ-weight `(1 - za)^{±1}`.** -/
theorem exists_lowestVector {V : ModuleCat.{0} (borel C q)} {i : I} {a : ℂˣ} {s : ℤˣ}
    (hV : IsDualPrefundamental C q i a s V) :
    ∃ v : V, v ≠ 0 ∧ QuantumAffine.Borel.weightSpace C q V 1 = ℂ ∙ v ∧
      ∀ (j : I) (m : ℕ), ∃ h : toLoop C q (phi C q 1 j m) ∈ borel C q, (⟨_, h⟩ : borel C q) • v =
        PowerSeries.coeff m (QuantumAffine.Borel.prefundamentalLWeight i a s j) • v := by
  have hqq := mul_inv_cancel q
  have hqq' := inv_mul_cancel q
  have hq' : ¬ IsOfFinOrder q⁻¹ := by rwa [isOfFinOrder_inv_iff]
  obtain ⟨L, β, hLO, hL, hβ, hrange, hr, hadj⟩ := exists_inverse_pairing hC hind hq hqq hqq' hV
  obtain ⟨hO, D, hD, -⟩ := hV
  have hindep := iSupIndep_weightSpace C q V
  have := ((isCategoryO_iff hD).1 ((isCategoryODual_iff hD).1 hO)).1 1
  have := GarsideBaxter.Borel.nontrivial_of_isSimpleOfLWeight hL
  obtain ⟨ω, l, hl0, -, hω, hl, -, hφ, htop⟩ := exists_highestVector hC hind hq' hL.2
  obtain rfl : ω = 1 := funext fun j => Units.ext (by
    rw [hω, Pi.one_apply, Units.val_one]
    obtain rfl | hj := eq_or_ne j i
    · obtain rfl | rfl := Int.units_eq_one_or s <;> simp [QuantumAffine.Borel.prefundamentalLWeight]
    · simp [QuantumAffine.Borel.prefundamentalLWeight, hj])
  have hline := weightSpace_top_eq_span hC hq' hl htop
  have hdim : finrank ℂ (QuantumAffine.Borel.weightSpace C q V 1) = 1 := by
    rw [← Subspace.dual_finrank_eq, ← (LinearEquiv.ofBijective
      ((LinearMap.domRestrict' (QuantumAffine.Borel.weightSpace C q V 1)).comp
        (β.domRestrict (QuantumAffine.Borel.weightSpace C q⁻¹ L 1)))
      (FiniteForms.restrict_bijective hindep hD.1 hβ hrange hr 1)).finrank_eq, hline,
      finrank_span_singleton hl0]
  obtain ⟨⟨v, hv⟩, hv0, hspan⟩ := finrank_eq_one_iff'.1 hdim
  refine ⟨v, fun h => hv0 (Subtype.ext h), le_antisymm (fun w hw => ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).2 hv), fun j m => ⟨phi_mem_borel hC hind hq j m, ?_⟩⟩
  · obtain ⟨c, hc⟩ := hspan ⟨w, hw⟩
    exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩
  refine FiniteForms.flip_injective hindep hD.1 hrange hr
    (FiniteForms.ext_of_iSup hLO.1 fun ν x hx => ?_)
  have hι : unop (invertBorel hqq hqq'
      (⟨_, phi_mem_borel hC hind hq j m⟩ : borel C q)) = ⟨_, phi_mem_borel hC hind hq' j m⟩ :=
    Subtype.ext ((coe_unop_invertBorel _ _ _).trans (congrArg unop (invertLoop_phi hqq 1 j m)))
  rw [LinearMap.flip_apply, LinearMap.flip_apply, ← hadj, hι, map_smul (β x), smul_eq_mul,
    ← act_apply (phi_mem_borel hC hind hq' j m)]
  change β (phiPlus C q⁻¹ L j m x) v = _
  obtain rfl | hν := eq_or_ne ν 1
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hline ▸ hx)
    rw [map_smul, hφ, smul_comm, map_smul β, LinearMap.smul_apply, smul_eq_mul]
  · rw [(hr ν _).1 (GarsideBaxter.QChar.phiPlus_mem_weightSpace
      (fun i n => phi_mem_borel hC hind hq' i n) (j, m) hx) 1 hν.symm v hv,
      (hr ν x).1 hx 1 hν.symm v hv, mul_zero]

end FurtherNotions.GradedDual
