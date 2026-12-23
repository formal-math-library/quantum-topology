/-
The factorisation of the vacua at a node of a connected curve.
-/
import Canon.Lemmas.ConformalBlock.Factorisation.NodeForms
import Canon.Lemmas.FurtherProofs.LevelVacua.DiagonalInvariants
import Canon.Lemmas.FurtherProofs.LevelVacua.Node.TopMap

/-!
# Factorisation at a node of a connected curve

Let a nodal curve be obtained from a connected one by gluing two points.  Its coinvariants are
those of the diagonal in the coinvariants of the functions which vanish at both points.  So their
number is at most the sum, over the labels, of the numbers of coinvariants of the connected curve
with the modules of the label and of its dual at the two points.

## Main definitions

* `LevelVacua.branchLabels`: a label and its dual at the two branches.

## Main results

* `LevelVacua.finite_and_finrank_nodal_le_of_connected`.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent Module FarTopology.ConformalBlocks

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

variable (D : LevelData)

/-- The labels with a weight and its dual at the two branches. -/
abbrev branchLabels {ι : Type*} (lab : ι → D.Label) (a : D.Label) : Option (Option ι) → D.Label :=
  fun j => j.elim (D.dual a) fun j => j.elim a lab

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (Q : InsertionData X (Option (Option ι))) (lab : ι → D.Label)

/-- The coinvariants of the functions which vanish at both branches are finite-dimensional. -/
theorem finite_quotient_nodeTuples : Module.Finite ℂ ((⨂[ℂ] i, D.module (lab i)) ⧸
    tupleRelations (fun i => D.rep (lab i)) (nodeTuples Q)) := by
  obtain ⟨V, hfg, -, hstab, hgen⟩ := exists_stable_generators D lab
  rw [nodeTuples_eq]
  exact Q.forgetNone.forgetNone.finite_quotient_tupleRelations_nodeExpansions
    (fun i => D.rep (lab i)) (fun h => Option.some_ne_none _ (Q.point_injective h))
    Q.forgetNone.point_none_notMem (fun ⟨i, hi⟩ => Option.some_ne_none _ (Q.point_injective hi))
    hfg hstab hgen D.span_nilpotents fun i x hx n => D.exists_pow_apply_eq_zero _ hx _

/-- Highest weight vectors of the first copy come from top levels. -/
theorem hasTopMaps_contragredient {c₁ c₂ : ι → LaurentSeries ℂ}
    (hsp : IsSplitPair (nodeTuples Q) c₁ c₂) {c : vanishingPart Q.expansions 1}
    (hc : VanishesBelow 1 (newPart _ c - HahnSeries.single 0 1)) (hc₁ : c₁ = oldPart _ c) :
    HasTopMaps D (splitAction (fun i => D.rep (lab i)) hsp).contragredient := by
  have := finite_quotient_nodeTuples D Q lab
  have := Q.finite_quotient_vanishingPart_two
  obtain ⟨V, hfg, -, hstab, hgen⟩ := exists_stable_generators D lab
  set B := splitAction (fun i => D.rep (lab i)) hsp with hB
  have hR : ∀ x (ψ : BranchForms D lab (vanishingPart Q.expansions 1)) t,
      B.contragredient (x, 0) ψ (Submodule.Quotient.mk t) = -ψ (Submodule.Quotient.mk
        (tupleAction (fun i => D.rep (lab i)) (oldPart _ c) x t)) := fun x ψ t => by
    rw [LieHom.contragredient_apply, hB, splitAction_mk, ← hc₁, map_zero, LinearMap.zero_apply,
      add_zero]
  exact fun θ w h0 hθ => exists_topMap D lab
    Q.isExpansionIdeal_vanishingPart (exists_fg_vanishingPart_two _ hfg hstab hgen
      D.span_nilpotents fun i x hx n => D.exists_pow_apply_eq_zero _ hx _)
    (Q.exists_vanishingPart_approx _ le_rfl)
    (R := B.contragredient.comp (LieHom.inl ℂ D.algebra D.algebra)) hc hR h0 hθ

section Blocks

variable (lab : Option (Option ι) → D.Label) {c₁ c₂ : ι → LaurentSeries ℂ}
  (hsp : IsSplitPair (nodeTuples Q) c₁ c₂)

/-- Highest weight vectors of the two copies satisfy the relations of integrable modules. -/
theorem apply_mk_pow_f_eq_zero {a b : D.Label} {θ}
    (hθ : θ ∈ highestPairs D (splitAction (fun i => D.rep (lab (some (some i)))) hsp).contragredient
      a b) (i : D.index) (t : ⨂[ℂ] i, D.module (lab (some (some i)))) :
    θ (Submodule.Quotient.mk ((tupleAction (fun i => D.rep (lab (some (some i)))) c₁
        (D.datum.gen.f i) ^ (a.1 i + 1)) t)) = 0 ∧
      θ (Submodule.Quotient.mk ((tupleAction (fun i => D.rep (lab (some (some i)))) c₂
        (D.datum.gen.f i) ^ (b.1 i + 1)) t)) = 0 := by
  have := finite_quotient_nodeTuples D Q fun i => lab (some (some i))
  set B := splitAction (fun i => D.rep (lab (some (some i)))) hsp with hB
  obtain ⟨⟨he, he'⟩, hh, hh'⟩ := AffineDatum.mem_highestForms_iff.1 hθ i
  have h1 := LinearMap.congr_fun (pow_f_apply_eq_zero D
    (B.contragredient.comp (LieHom.inl ℂ D.algebra D.algebra)) he hh) (Submodule.Quotient.mk t)
  have h2 := LinearMap.congr_fun (pow_f_apply_eq_zero D
    (B.contragredient.comp (LieHom.inr ℂ D.algebra D.algebra)) he' hh') (Submodule.Quotient.mk t)
  have h3 := splitAction_fst_pow_mk (fun j => D.rep (lab j)) hsp (D.datum.gen.f i)
  have h4 : ∀ n : ℕ, ((-1 : ℂ)) ^ n ≠ 0 := fun n => pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  constructor
  · have h5 := (LieHom.contragredient_pow_apply B (D.datum.gen.f i, 0) θ (a.1 i + 1)
      (Submodule.Quotient.mk t)).symm.trans h1
    rw [hB, (h3 _ t).1] at h5
    exact (mul_eq_zero.1 h5).resolve_left (h4 _)
  · have h5 := (LieHom.contragredient_pow_apply B (0, D.datum.gen.f i) θ (b.1 i + 1)
      (Submodule.Quotient.mk t)).symm.trans h2
    rw [hB, (h3 _ t).2] at h5
    exact (mul_eq_zero.1 h5).resolve_left (h4 _)

/-- **Reciprocity at a node**: the vacua with two labels at the branches are the node blocks of the
two weights. -/
theorem nonempty_conformalBlocks_equiv_nodeBlocks {c : vanishingPart Q.expansions 1}
    (hc : VanishesBelow 1 (newPart _ c - HahnSeries.single 0 1)) (hc₁ : c₁ = oldPart _ c)
    {d : Option (Option ι) → LaurentSeries ℂ} (hd : d ∈ Q.expansions)
    (hd1 : VanishesBelow 1 (d none - HahnSeries.single 0 1)) (hd2 : VanishesBelow 1 (d (some none)))
    (hc₂ : c₂ = fun i => d (some (some i)))
    (f : highestPairs D (splitAction (fun i => D.rep (lab (some (some i)))) hsp).contragredient
      (lab (some none)) (lab none) ≃ₗ[ℂ] nodeBlocks Q (fun j => D.rep (lab j)) D.datum.borel
        (D.datum.weightForm fun i => (lab (some none)).1 i)
        (D.datum.weightForm fun i => (lab none).1 i))
    (hf : ∀ ψ t, (f ψ).1 t = ψ.1 (Submodule.Quotient.mk t)) :
    Nonempty (conformalBlocks Q (fun j => D.rep (lab j)) ≃ₗ[ℂ]
      nodeBlocks Q (fun j => D.rep (lab j)) D.datum.borel
        (D.datum.weightForm fun i => (lab (some none)).1 i)
        (D.datum.weightForm fun i => (lab none).1 i)) := by
  have := finite_quotient_nodeTuples D Q fun i => lab (some (some i))
  obtain ⟨V, hfg, -, hstab, hgen⟩ := exists_stable_generators D fun j => lab (some j)
  have hEF : D.datum.form D.datum.E D.datum.F ≠ 0 := by
    rw [D.datum.form_E_F]
    exact one_ne_zero
  have hval : ∀ ψ hψ t, ψ t = (f.symm ⟨ψ, hψ⟩).1 (Submodule.Quotient.mk t) := fun ψ hψ t => by
    rw [← hf, LinearEquiv.apply_symm_apply]
  have hrel := fun ψ hψ => apply_mk_pow_f_eq_zero D Q lab hsp (f.symm ⟨ψ, hψ⟩).2
  obtain ⟨e, -⟩ := exists_conformalBlocks_equiv_nodeBlocks (Q := Q) (ρ := fun j => D.rep (lab j))
    (isLevelWeight_label D (lab (some none))) (isLevelWeight_label D (lab none))
    D.datum.E_lie_E_lie D.datum.form_E_E hEF AffineDatum.E_mem_borel
    (fun j => exists_pow_op_E_eq_zero D (lab (some j))) hfg hstab hgen D.span_nilpotents
    (fun j x hx n => D.exists_pow_apply_eq_zero _ hx _)
    (AffineDatum.isHighest_iff.1 (D.isIntegrable _).toIsHighest) (eq_top_of_loop_apply_mem D _)
    (AffineDatum.isHighest_iff.1 (D.isIntegrable _).toIsHighest) (eq_top_of_loop_apply_mem D _)
    (Set.range fun i => (D.datum.gen.f i, (lab (some none)).1 i + 1))
    (Set.range fun i => (D.datum.gen.f i, (lab none).1 i + 1))
    (fun W _ _ π w hw hE hR => exists_hom_of_isHighestVector D _ π hw hE fun i => hR _ ⟨i, rfl⟩)
    (fun W _ _ π w hw hE hR => exists_hom_of_isHighestVector D _ π hw hE fun i => hR _ ⟨i, rfl⟩)
    (by
      rintro ψ hψ _ ⟨i, rfl⟩
      exact ⟨c, hc, LinearMap.ext fun t => hc₁ ▸ (hval ψ hψ _).trans (hrel ψ hψ i t).1⟩)
    (by
      rintro ψ hψ _ ⟨i, rfl⟩
      exact ⟨d, hd, hd1, hd2, LinearMap.ext fun t =>
        hc₂ ▸ (hval ψ hψ _).trans (hrel ψ hψ i t).2⟩)
  exact ⟨e⟩

end Blocks

/-- **The factorisation at a node of a connected curve.** -/
theorem finite_and_finrank_nodal_le_of_connected [Fintype D.Label] :
    Module.Finite ℂ ((⨂[ℂ] i, D.module (lab i)) ⧸
        tupleRelations (fun i => D.rep (lab i)) (nodeTuples Q ⊔ ℂ ∙ 1)) ∧
      finrank ℂ ((⨂[ℂ] i, D.module (lab i)) ⧸
          tupleRelations (fun i => D.rep (lab i)) (nodeTuples Q ⊔ ℂ ∙ 1)) ≤
        ∑ a : D.Label, finrank ℂ ((⨂[ℂ] j, D.module (branchLabels D lab a j)) ⧸
          conformalRelations Q fun j => D.rep (branchLabels D lab a j)) := by
  have hfin := finite_quotient_nodeTuples D Q lab
  have hle := tupleRelations_mono (fun i => D.rep (lab i))
    (le_sup_left : nodeTuples Q ≤ nodeTuples Q ⊔ ℂ ∙ 1)
  refine ⟨Module.Finite.of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle), ?_⟩
  let a₀ : D.Label := ⟨0, by simp⟩
  obtain ⟨c₁, c₂, hsp, ⟨c, hc, hc₁⟩, ⟨d, hd, hd1, hd2, hc₂⟩, hf, hdiag⟩ :=
    exists_nodeAction Q fun j => D.rep (branchLabels D lab a₀ j)
  have hblock : ∀ a : D.Label,
      finrank ℂ (highestPairs D (splitAction (fun i => D.rep (lab i)) hsp).contragredient a
        (D.dual a)) = finrank ℂ ((⨂[ℂ] j, D.module (branchLabels D lab a j)) ⧸
          conformalRelations Q fun j => D.rep (branchLabels D lab a j)) := fun a => by
    obtain ⟨f, hf⟩ := hf D.datum.borel (D.datum.weightForm fun i => a.1 i)
      (D.datum.weightForm fun i => (D.dual a).1 i)
    obtain ⟨e⟩ := nonempty_conformalBlocks_equiv_nodeBlocks D Q (branchLabels D lab a) hsp hc
      hc₁ hd hd1 hd2 hc₂ f hf
    exact (f.trans (e.symm.trans (Submodule.dualQuotEquivDualAnnihilator _).symm)).finrank_eq.trans
      Subspace.dual_finrank_eq
  refine le_trans ?_ ((finrank_diagInvariants_le (hasTopMaps_contragredient D Q lab hsp hc
    hc₁)).trans (Finset.sum_congr rfl fun a _ => hblock a).le)
  set N := tupleRelations (fun i => D.rep (lab i)) (nodeTuples Q)
  set N' := tupleRelations (fun i => D.rep (lab i)) (nodeTuples Q ⊔ ℂ ∙ 1)
  rw [← Subspace.dual_finrank_eq]
  let F : Dual ℂ ((⨂[ℂ] i, D.module (lab i)) ⧸ N') →ₗ[ℂ]
      diagInvariants D (splitAction (fun i => D.rep (lab i)) hsp).contragredient :=
    (Submodule.factor hle).dualMap.codRestrict _ fun φ => (Submodule.mem_iInf _).2 fun x =>
      LinearMap.mem_ker.2 ((hdiag ((Submodule.factor hle).dualMap φ)).1
        ((Submodule.mem_dualAnnihilator _).2 fun w hw => (congrArg φ
          ((Submodule.Quotient.mk_eq_zero N').2 hw)).trans (map_zero φ)) x)
  refine LinearMap.finrank_le_finrank_of_injective (f := F) fun φ φ' h => ?_
  exact LinearMap.dualMap_injective_of_surjective (Submodule.factor_surjective hle)
    (congrArg Subtype.val h)

end LevelVacua

end
