/-
Vacua as forms on the vectors of lowest energy of the module at one point.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Node.TopMap

/-!
# Vacua and the top level at one point

A vacuum is determined by its values at the vectors of lowest energy of the module at one point,
and there it can be any form which the functions without pole at this point leave invariant.

## Main definitions

* `LevelVacua.topForms`: the invariant forms with values at the top level of one module.

## Main results

* `LevelVacua.exists_jointBlock_of_top`: the extension of these forms to the module.
* `LevelVacua.exists_equiv_topForms`: the vacua are these forms.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent Module FarTopology.ConformalBlocks

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

variable (D : LevelData) {ι : Type*} [Fintype ι] [DecidableEq ι] (lab : ι → D.Label) (a : D.Label)
  (O : Submodule ℂ (Option ι → LaurentSeries ℂ))

/-- The forms on the top level of the module at the new point and the modules at the other points
which are invariant under the families without pole at the new point. -/
def topForms : Submodule ℂ (topSpace (D.rep a) →ₗ[ℂ] Dual ℂ (⨂[ℂ] i, D.module (lab i))) where
  carrier := {Φ | ∀ c : O, VanishesBelow 0 (newPart O c) → ∀ x z,
    (newPart O c).coeff 0 • Φ (topAction (D.rep a) x z) +
      Φ z ∘ₗ tupleAction (fun i => D.rep (lab i)) (oldPart O c) x = 0}
  add_mem' := fun h h' c hc x z => by
    rw [LinearMap.add_apply, LinearMap.add_apply, smul_add, LinearMap.add_comp, add_add_add_comm,
      h c hc, h' c hc, add_zero]
  zero_mem' := by simp
  smul_mem' r Φ h c hc x z := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_comp, smul_comm, ← smul_add,
      h c hc, smul_zero]

variable {D lab a O}

/-- A family with the value one at the new point. -/
theorem apply_topAction_of_mem_topForms
    {Φ : topSpace (D.rep a) →ₗ[ℂ] Dual ℂ (⨂[ℂ] i, D.module (lab i))} (hΦ : Φ ∈ topForms D lab a O)
    {c : O} (hc : VanishesBelow 1 (newPart O c - HahnSeries.single 0 1)) (x : D.algebra)
    (z : topSpace (D.rep a)) : Φ (topAction (D.rep a) x z) +
      Φ z ∘ₗ tupleAction (fun i => D.rep (lab i)) (oldPart O c) x = 0 := by
  have h0 : (newPart O c).coeff 0 = 1 := by
    have h := hc 0 one_pos
    rwa [HahnSeries.coeff_sub, HahnSeries.coeff_single_same, sub_eq_zero] at h
  have h := hΦ c (fun k hk => by
    have h := hc k (by omega)
    rwa [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne hk.ne, sub_zero] at h) x z
  rwa [h0, one_smul] at h

/-- **Invariant forms on the top level extend** to the module. -/
theorem exists_jointBlock_of_top (hO : IsExpansionIdeal O)
    (hfin : ∃ T : Submodule ℂ (⨂[ℂ] i, D.module (lab i)), T.FG ∧ T ⊔ Submodule.span ℂ
      {w | ∃ (c : O) (x : D.algebra) (v : ⨂[ℂ] i, D.module (lab i)), VanishesBelow 2 (newPart O c) ∧
        w = tupleAction (fun i => D.rep (lab i)) (oldPart O c) x v} = ⊤)
    (hjet : ∃ c ∈ O, VanishesBelow 2 (c none - HahnSeries.single (1 : ℤ) (1 : ℂ)))
    {Φ : topSpace (D.rep a) →ₗ[ℂ] Dual ℂ (⨂[ℂ] i, D.module (lab i))} (hΦ : Φ ∈ topForms D lab a O) :
    ∃ Ψ : D.module a →ₗ[ℂ] Dual ℂ (⨂[ℂ] i, D.module (lab i)),
      IsJointBlock (fun i => D.rep (lab i)) O (D.rep a) Ψ ∧
        Ψ ∘ₗ (topSpace (D.rep a)).subtype = Φ := by
  have hv := D.isIntegrable a
  have hθ : D.topVector a ≠ 0 := fun h => hv.ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ : ∃ c : O, VanishesBelow 1 (newPart O c - HahnSeries.single 0 1) := by
    obtain ⟨c, hcO, hc⟩ := hO.approx (HahnSeries.single 0 (1 : ℂ))
    exact ⟨⟨c, hcO⟩, hc⟩
  have hone := apply_topAction_of_mem_topForms hΦ hc
  by_cases h0 : Φ (D.topVector a) = 0
  · have h : LinearMap.ker Φ = ⊤ := LevelData.topSpace_eq_top a
      (fun h => hθ ((Submodule.mem_bot ℂ).1 (h ▸ h0))) fun x z hz => by
        have h1 := hone x z
        rw [LinearMap.mem_ker] at hz ⊢
        rwa [hz, LinearMap.zero_comp, add_zero] at h1
    exact ⟨0, fun c x m => by simp, (LinearMap.ker_eq_top.1 h).symm⟩
  have hblock : IsHighestBlock (fun i => D.rep (lab i)) O D.datum.borel
      (D.datum.weightForm fun i => a.1 i) (Φ (D.topVector a)) := by
    refine ⟨fun d hd x => ?_, fun d hd x hx => ?_⟩
    · have h := hΦ d (hd.mono zero_le_one) x (D.topVector a)
      rwa [hd 0 one_pos, zero_smul, zero_add] at h
    · have h := apply_topAction_of_mem_topForms hΦ hd x (D.topVector a)
      rw [show topAction (D.rep a) x (D.topVector a) = D.datum.weightForm (fun i => a.1 i) x •
        D.topVector a from Subtype.ext ((AffineDatum.isHighest_iff.1 hv.toIsHighest).eigen x hx),
        map_smul] at h
      exact (neg_eq_of_add_eq_zero_right h).symm
  have hpow : ∀ x k, Φ (D.topVector a) ∘ₗ
      (tupleAction (fun i => D.rep (lab i)) (oldPart O c) x ^ k) =
        (-1 : ℂ) ^ k • Φ ((topAction (D.rep a) x ^ k) (D.topVector a)) := fun x k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, pow_zero, one_smul]; rfl
    | succ k ih =>
      rw [pow_succ, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ih, LinearMap.smul_comp,
        eq_neg_of_add_eq_zero_right (hone x _), pow_succ' (topAction (D.rep a) x),
        Module.End.mul_apply, pow_succ, mul_neg_one, neg_smul, smul_neg]
  have := LevelData.finite_topSpace a
  obtain ⟨b, hb, Ψ, ⟨hΨ, hΨv⟩, -⟩ := exists_jointBlock D lab hO hfin hjet h0 hblock
    fun i => ⟨c, hc, by
      rw [hpow, pow_f_apply_eq_zero D (topAction (D.rep a)) (θ := D.topVector a) (i := i)
        (Subtype.ext (hv.raise i)) (Subtype.ext (hv.weight i)), map_zero, smul_zero]⟩
  obtain rfl : b = a := Subtype.ext hb
  refine ⟨Ψ, hΨ, sub_eq_zero.1 <| LinearMap.ker_eq_top.1 <| LevelData.topSpace_eq_top b
    (fun h => hθ ((Submodule.mem_bot ℂ).1 (h ▸ sub_eq_zero.2 hΨv))) fun x z hz => ?_⟩
  have h1 := hone x z
  have h2 := hΨ c x z
  rw [op_eq_op_one D z.2 hc] at h2
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hz ⊢
  change Ψ z = Φ z at hz
  rw [hz] at h2
  exact add_right_cancel (h2.trans h1.symm)

/-- A loop without pole acts on the top level by its value. -/
theorem op_eq_smul_topAction {f : LaurentSeries ℂ} (hf : VanishesBelow 0 f) (x : D.algebra)
    (z : topSpace (D.rep a)) :
    op (D.rep a) f x z = (f.coeff 0 • topAction (D.rep a) x z : topSpace (D.rep a)) := by
  have h := mem_topSpace.1 z.2 _ hf.sub_const x
  have h1 : HahnSeries.single 0 (f.coeff 0) = f.coeff 0 • (1 : LaurentSeries ℂ) := by
    ext n
    by_cases hn : n = 0 <;> simp [hn, HahnSeries.coeff_one]
  rw [op, TensorProduct.sub_tmul, map_sub, map_sub, LinearMap.sub_apply, sub_eq_zero, h1,
    ← TensorProduct.smul_tmul', map_smul, map_smul] at h
  exact h

variable (D)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] [Nonempty ι]

/-- **Vacua are invariant forms on the top level** of the module at one point. -/
theorem exists_equiv_topForms (Q : InsertionData X (Option ι)) (lab : Option ι → D.Label) :
    ∃ e : conformalBlocks Q (fun j => D.rep (lab j)) ≃ₗ[ℂ]
        topForms D (fun i => lab (some i)) (lab none) Q.expansions,
      ∀ ψ z, (e ψ).1 z = insertNone.compr₂ ψ.1 z.1 := by
  have hO := Q.isExpansionSpace_expansions.isExpansionIdeal
  let F : conformalBlocks Q (fun j => D.rep (lab j)) →ₗ[ℂ]
      topForms D (fun i => lab (some i)) (lab none) Q.expansions :=
    { toFun := fun ψ => ⟨insertNone.compr₂ ψ.1 ∘ₗ (topSpace (D.rep (lab none))).subtype,
        fun c hc x z => by
          have h := (mem_conformalBlocks_option Q).1 ψ.2 c x z
          rw [op_eq_smul_topAction hc, Submodule.coe_smul, map_smul] at h
          exact h⟩
      map_add' := fun ψ ψ' => rfl
      map_smul' := fun r ψ => rfl }
  refine ⟨LinearEquiv.ofBijective F ⟨fun ψ ψ' h => Subtype.ext <| ext_insertNone fun m t => ?_,
    fun Φ => ?_⟩, fun ψ z => rfl⟩
  · exact LinearMap.congr_fun₂ (((mem_conformalBlocks_option Q).1 ψ.2).ext hO
      ((mem_conformalBlocks_option Q).1 ψ'.2) (mem_topSpace.1 (D.topVector (lab none)).2)
      (eq_top_of_loop_apply_mem D _)
      (LinearMap.congr_fun (congrArg Subtype.val h) (D.topVector (lab none)))) m t
  · obtain ⟨V, hV, -, hstab, hgen⟩ := exists_stable_generators D fun i => lab (some i)
    have := Q.finite_quotient_secondOrder
    obtain ⟨Ψ, hΨ, hΨΦ⟩ := exists_jointBlock_of_top hO
      (exists_fg_vanishingPart_two (fun i => D.rep (lab (some i))) hV hstab hgen D.span_nilpotents
        fun i x hx n => D.exists_pow_apply_eq_zero _ hx _) (Q.exists_expansions_approx _ 2) Φ.2
    refine ⟨⟨ofPartial Ψ, (mem_conformalBlocks_option Q).2 ?_⟩, Subtype.ext ?_⟩
    · rwa [ofPartial_insertNone]
    · change insertNone.compr₂ (ofPartial (H := fun j => D.module (lab j)) Ψ) ∘ₗ _ = Φ.1
      rw [ofPartial_insertNone, hΨΦ]

end LevelVacua

end
