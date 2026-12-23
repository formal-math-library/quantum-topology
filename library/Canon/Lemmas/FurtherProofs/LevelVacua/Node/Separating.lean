/-
The factorisation of the vacua at a separating node.
-/
import Canon.Lemmas.ConformalBlock.Factorisation.SeparatingReciprocity
import Canon.Lemmas.ConformalBlock.Factorisation.TensorHighestVectors
import Canon.Lemmas.FurtherProofs.LevelVacua.DiagonalInvariants
import Canon.Lemmas.FurtherProofs.LevelVacua.Node.TopMap

/-!
# Factorisation at a separating node

Let a nodal curve be obtained from two curves by gluing a point of the one to a point of the other.
Its coinvariants are those of the diagonal in the tensor product of the coinvariants of the
functions on the two curves which vanish at these points.  So their number is at most the sum, over
the labels, of the products of the numbers of coinvariants of the two curves with the module of the
label at the one point and that of its dual at the other.

## Main definitions

* `LevelVacua.highestVectors`: the highest weight vectors of a label.
* `LevelVacua.pointTuples`: the functions which vanish at a point.
* `LevelVacua.pointAction`: the Lie algebra on the forms which they kill.

## Main results

* `LevelVacua.finite_and_finrank_nodal_le_of_separating`.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent Module FarTopology.ConformalBlocks

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

variable {D : LevelData}

section Factors

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (R : D.algebra →ₗ⁅ℂ⁆ End ℂ M) (S : D.algebra →ₗ⁅ℂ⁆ End ℂ N)

/-- The highest weight vectors of a label. -/
def highestVectors (a : D.Label) : Submodule ℂ M :=
  ⨅ x : D.datum.borel, LinearMap.ker (R x - D.datum.weightForm (fun i => a.1 i) x • 1)

variable {R S}

/-- Highest weight vectors, written out. -/
theorem mem_highestVectors {a : D.Label} {v : M} : v ∈ highestVectors R a ↔
    ∀ x ∈ D.datum.borel, R x v = D.datum.weightForm (fun i => a.1 i) x • v := by
  simp [highestVectors, sub_eq_zero]

variable (R S)

/-- The highest weight vectors of a tensor product are tensors of highest weight vectors. -/
theorem finrank_highestPairs_factorsAction_le [FiniteDimensional ℂ M] [FiniteDimensional ℂ N]
    (a b : D.Label) : finrank ℂ (highestPairs D (factorsAction R S) a b) ≤
      finrank ℂ (highestVectors R a) * finrank ℂ (highestVectors S b) := by
  have h : highestPairs D (factorsAction R S) a b = LinearMap.range
      (TensorProduct.map (highestVectors R a).subtype (highestVectors S b).subtype) := by
    rw [highestVectors, highestVectors, ← TensorProduct.iInf_ker_rTensor_inf_iInf_ker_lTensor]
    have hr : ∀ x, factorsAction R S (x, 0) = (R x).rTensor N := fun x =>
      TensorProduct.ext' fun s t => by simp [factorsAction_tmul]
    have hl : ∀ x, factorsAction R S (0, x) = (S x).lTensor M := fun x =>
      TensorProduct.ext' fun s t => by simp [factorsAction_tmul]
    ext w
    simp only [mem_highestForms, hr, hl, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
      LinearMap.rTensor_sub, LinearMap.lTensor_sub, LinearMap.rTensor_smul,
      LinearMap.lTensor_smul, Module.End.one_eq_id, LinearMap.rTensor_id, LinearMap.lTensor_id,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero, Subtype.forall]
    exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩,
      fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩
  rw [h, ← finrank_tensorProduct]
  exact LinearMap.finrank_range_le _

/-- The coinvariants of the diagonal in a tensor product, by the invariants of the diagonal in the
product of the contragredient representations. -/
theorem finrank_quotient_diagRelations_le [FiniteDimensional ℂ M] [FiniteDimensional ℂ N] :
    finrank ℂ ((M ⊗[ℂ] N) ⧸ diagRelations (factorsAction R S)) ≤
      finrank ℂ (diagInvariants D (factorsAction R.contragredient S.contragredient)) := by
  let d := TensorProduct.dualDistribEquiv ℂ M N
  have hd : ∀ x t, d (factorsAction R.contragredient S.contragredient (x, x) t) =
      -(d t ∘ₗ factorsAction R S (x, x)) := fun x t => by
    induction t with
    | zero => simp
    | tmul φ ψ =>
      refine TensorProduct.ext' fun u v => ?_
      simp [d, factorsAction_tmul, TensorProduct.dualDistribEquiv,
        TensorProduct.dualDistribEquivOfBasis, LieHom.contragredient_apply]
      ring
    | add t t' h h' => simp [h, h', LinearMap.add_comp]; abel
  set Q := diagRelations (factorsAction R S)
  rw [← Subspace.dual_finrank_eq]
  refine LinearMap.finrank_le_finrank_of_injective (f := (d.symm.toLinearMap ∘ₗ
    Q.mkQ.dualMap).codRestrict (diagInvariants D _) fun φ => (Submodule.mem_iInf _).2 fun x => ?_)
    fun φ φ' h => ?_
  · rw [LinearMap.mem_ker, ← d.map_eq_zero_iff, hd, neg_eq_zero, LinearMap.comp_apply,
      LinearEquiv.coe_coe, d.apply_symm_apply]
    refine LinearMap.ext fun t => (congrArg φ ((Submodule.Quotient.mk_eq_zero Q).2 ?_)).trans
      (map_zero φ)
    exact Submodule.mem_iSup_of_mem x (LinearMap.mem_range_self _ t)
  · exact LinearMap.dualMap_injective_of_surjective Q.mkQ_surjective
      (d.symm.injective (congrArg Subtype.val h))

variable {R}

/-- Highest weight vectors of the first factor come from top levels. -/
theorem hasTopMaps_factorsAction (hR : ∀ (θ : M) (c : D.index → ℂ), θ ≠ 0 →
    (∀ i, R (D.datum.gen.e i) θ = 0 ∧ R (D.datum.gen.h i) θ = c i • θ) →
      ∃ (a : D.Label) (f : topSpace (D.rep a) →ₗ[ℂ] M),
        f (D.topVector a) = θ ∧ ∀ x u, f (topAction (D.rep a) x u) = R x (f u)) :
    HasTopMaps D (factorsAction R S) := by
  classical
  intro z c hz hzc
  let b := Module.Basis.ofVectorSpace ℂ N
  let e := TensorProduct.equivFinsuppOfBasisRight (M := M) b
  have he : ∀ x (w : M ⊗[ℂ] N) j, e (factorsAction R S (x, 0) w) j = R x (e w j) := by
    intro x w j
    induction w with
    | zero => simp
    | tmul m n => simp [e, factorsAction_tmul]
    | add u v hu hv => simp [hu, hv]
  have hzj : ∀ i j, R (D.datum.gen.e i) (e z j) = 0 ∧ R (D.datum.gen.h i) (e z j) = c i • e z j :=
    fun i j => by
      rw [← he, ← he, (hzc i).1, (hzc i).2]
      simp
  have hlab : ∀ {a : D.Label} {f : topSpace (D.rep a) →ₗ[ℂ] M} {θ : M}, θ ≠ 0 →
      f (D.topVector a) = θ → (∀ x u, f (topAction (D.rep a) x u) = R x (f u)) →
      (∀ i, R (D.datum.gen.h i) θ = c i • θ) → ∀ i, (a.1 i : ℂ) = c i := by
    rintro a f θ hθ rfl hf hc i
    have h := (hf (D.datum.gen.h i) (D.topVector a)).symm.trans
      ((congrArg f (topAction_topVector i).2).trans (map_smul f _ _))
    rw [hc i] at h
    exact (smul_left_injective ℂ hθ h).symm
  obtain ⟨j₀, hj₀⟩ : ∃ j, e z j ≠ 0 := by
    by_contra! h
    exact hz (e.map_eq_zero_iff.1 (Finsupp.ext h))
  obtain ⟨a, f₀, hf₀, hf₀'⟩ := hR _ c hj₀ fun i => hzj i j₀
  have ha := hlab hj₀ hf₀ hf₀' fun i => (hzj i j₀).2
  have hex : ∀ j, ∃ f : topSpace (D.rep a) →ₗ[ℂ] M, f (D.topVector a) = e z j ∧
      ∀ x u, f (topAction (D.rep a) x u) = R x (f u) := fun j => by
    rcases eq_or_ne (e z j) 0 with h0 | h0
    · exact ⟨0, h0.symm, fun x u => (map_zero (R x)).symm⟩
    · obtain ⟨a', f, hf, hf'⟩ := hR _ c h0 fun i => hzj i j
      obtain rfl : a' = a := Subtype.ext (funext fun i => Nat.cast_injective (R := ℂ)
        ((hlab h0 hf hf' (fun i => (hzj i j).2) i).trans (ha i).symm))
      exact ⟨f, hf, hf'⟩
  choose f hf hf' using hex
  refine ⟨a, ∑ j ∈ (e z).support, (TensorProduct.mk ℂ M N).flip (b j) ∘ₗ f j, ?_, fun x u => ?_⟩
  · have h := e.symm_apply_apply z
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum] at h
    simpa [hf] using h
  · simp [hf', map_sum, factorsAction_tmul]

end Factors

variable (D)

section Branch

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {ι : Type*}

/-- The tuples of the functions vanishing at `none`. -/
abbrev pointTuples (P : InsertionData X (Option ι)) : Submodule ℂ (ι → LaurentSeries ℂ) :=
  P.forgetNone.nodeExpansions (P.point none) (P.point none)

variable [CompactSpace X] [Fintype ι] [DecidableEq ι] (P : InsertionData X (Option ι))

/-- The action by constants on the forms killed by the functions vanishing at `none`. -/
abbrev pointAction (lab : ι → D.Label) : D.algebra →ₗ⁅ℂ⁆ End ℂ (Dual ℂ ((⨂[ℂ] i, D.module (lab i)) ⧸
    tupleRelations (fun i => D.rep (lab i)) (pointTuples P))) :=
  (constAction (fun i => D.rep (lab i))
    (P.forgetNone.isSplitPair_pointExpansions (P.point none))).contragredient

/-- The powers of the action by constants on a class. -/
theorem constAction_pow_mk (lab : ι → D.Label) {E : Submodule ℂ (ι → LaurentSeries ℂ)}
    (hs : IsSplitPair E 1 0) (x : D.algebra) (k : ℕ) (t : ⨂[ℂ] i, D.module (lab i)) :
    (constAction (fun i => D.rep (lab i)) hs x ^ k) (Submodule.Quotient.mk t) =
      Submodule.Quotient.mk ((tupleAction (fun i => D.rep (lab i)) 1 x ^ k) t) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, constAction_mk, ih]

/-- The forms of highest weight at the branch. -/
theorem map_dualMap_highestVectors (lab : ι → D.Label) (a : D.Label) :
    (highestVectors (pointAction D P lab) a).map
        (tupleRelations (fun i => D.rep (lab i)) (pointTuples P)).mkQ.dualMap =
      pointBlocks P (fun i => D.rep (lab i)) D.datum.borel
        (D.datum.weightForm fun i => a.1 i) := by
  ext φ
  rw [Submodule.mem_map, mem_pointBlocks]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    refine ⟨(Submodule.mem_dualAnnihilator _).2 fun w hw => ?_, fun x hx =>
      LinearMap.ext fun t => ?_⟩
    · rw [LinearMap.dualMap_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hw,
        map_zero]
    · have h := LinearMap.congr_fun (mem_highestVectors.1 hψ x hx) (Submodule.Quotient.mk t)
      rw [LieHom.contragredient_apply, constAction_mk, neg_eq_iff_eq_neg] at h
      simpa using h
  · rintro ⟨hφ, hwt⟩
    have hle : tupleRelations (fun i => D.rep (lab i)) (pointTuples P) ≤ LinearMap.ker φ :=
      fun w hw => (Submodule.mem_dualAnnihilator _).1 hφ w hw
    refine ⟨Submodule.liftQ _ φ hle, mem_highestVectors.2 fun x hx => ?_,
      Submodule.liftQ_mkQ _ φ hle⟩
    refine Submodule.linearMap_qext _ (LinearMap.ext fun t => ?_)
    have h := LinearMap.congr_fun (hwt x hx) t
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LieHom.contragredient_apply,
      constAction_mk, LinearMap.smul_apply, Submodule.liftQ_apply] at h ⊢
    rw [h, LinearMap.neg_apply, neg_neg, LinearMap.smul_apply]

variable [ConnectedSpace X] [Nonempty ι]

/-- The coinvariants of the functions which vanish at the branch are finite-dimensional. -/
theorem finite_quotient_pointTuples (lab : ι → D.Label) : Module.Finite ℂ
    ((⨂[ℂ] i, D.module (lab i)) ⧸ tupleRelations (fun i => D.rep (lab i)) (pointTuples P)) := by
  obtain ⟨V, hfg, -, hstab, hgen⟩ := exists_stable_generators D lab
  exact P.forgetNone.finite_quotient_tupleRelations_pointExpansions _ (fun i => D.rep (lab i))
    P.point_none_notMem hfg hstab hgen D.span_nilpotents
    fun i x hx n => D.exists_pow_apply_eq_zero _ hx _

/-- Highest weight vectors at the branch come from top levels. -/
theorem exists_topMap_pointAction (lab : ι → D.Label) (θ) (c : D.index → ℂ) (h0 : θ ≠ 0)
    (hθ : ∀ i, pointAction D P lab (D.datum.gen.e i) θ = 0 ∧
      pointAction D P lab (D.datum.gen.h i) θ = c i • θ) :
    ∃ (a : D.Label) (f : topSpace (D.rep a) →ₗ[ℂ] _), f (D.topVector a) = θ ∧
      ∀ x u, f (topAction (D.rep a) x u) = pointAction D P lab x (f u) := by
  have key : ∀ E : Submodule ℂ (ι → LaurentSeries ℂ), E = vanishingPart P.expansions 1 →
      ∀ hs : IsSplitPair E 1 0, Module.Finite ℂ
        ((⨂[ℂ] i, D.module (lab i)) ⧸ tupleRelations (fun i => D.rep (lab i)) E) →
      ∀ θ : Dual ℂ ((⨂[ℂ] i, D.module (lab i)) ⧸ tupleRelations (fun i => D.rep (lab i)) E),
        θ ≠ 0 → (∀ i, (constAction (fun i => D.rep (lab i)) hs).contragredient
            (D.datum.gen.e i) θ = 0 ∧ (constAction (fun i => D.rep (lab i)) hs).contragredient
            (D.datum.gen.h i) θ = c i • θ) →
        ∃ (a : D.Label) (f : topSpace (D.rep a) →ₗ[ℂ] _), f (D.topVector a) = θ ∧
          ∀ x u, f (topAction (D.rep a) x u) =
            (constAction (fun i => D.rep (lab i)) hs).contragredient x (f u) := by
    rintro _ rfl hs hfin θ h0 hθ
    have := P.finite_quotient_secondOrder
    obtain ⟨V, hfg, -, hstab, hgen⟩ := exists_stable_generators D lab
    refine exists_topMap D lab P.isExpansionSpace_expansions.isExpansionIdeal
      (exists_fg_vanishingPart_two _ hfg hstab hgen D.span_nilpotents
        fun i x hx n => D.exists_pow_apply_eq_zero _ hx _)
      (P.exists_expansions_approx _ 2) (c := ⟨1, P.one_mem_expansions⟩) ?_ ?_ h0 hθ
    · change VanishesBelow 1 ((1 : LaurentSeries ℂ) - HahnSeries.single 0 1)
      rw [HahnSeries.single_zero_one, sub_self]
      exact VanishesBelow.zero 1
    · exact fun x ψ t => congrArg (fun u => -ψ u) (constAction_mk _ hs x t)
  exact key _ (Submodule.ext fun _ => P.mem_pointExpansions_iff) _
    (finite_quotient_pointTuples D P lab) θ h0 hθ

/-- **Reciprocity at a branch**: the vacua with a label at the branch are counted by the highest
weight vectors of this label. -/
theorem finrank_highestVectors_pointAction (lab : Option ι → D.Label) :
    finrank ℂ (highestVectors (pointAction D P fun i => lab (some i)) (lab none)) =
      finrank ℂ ((⨂[ℂ] j, D.module (lab j)) ⧸ conformalRelations P fun j => D.rep (lab j)) := by
  have := finite_quotient_pointTuples D P fun i => lab (some i)
  set N := tupleRelations (fun i => D.rep (lab (some i))) (pointTuples P)
  obtain ⟨V, hfg, -, hstab, hgen⟩ := exists_stable_generators D fun j => lab (some j)
  have hlev := isLevelWeight_label D (lab none)
  obtain ⟨e, -⟩ := exists_conformalBlocks_equiv_pointBlocks (ρ := fun j => D.rep (lab j)) P
    (sub_sub_cancel _ _) hlev.lie_eq_zero hlev.apply_self hlev.lie_self
    D.datum.E_lie_E_lie D.datum.form_E_E (D.datum.form_E_F.trans_ne one_ne_zero)
    AffineDatum.E_mem_borel (fun i => exists_pow_op_E_eq_zero D (lab (some i))) hfg hstab hgen
    D.span_nilpotents (fun i x hx n => D.exists_pow_apply_eq_zero _ hx _)
    (AffineDatum.isHighest_iff.1 (D.isIntegrable _).toIsHighest) (eq_top_of_loop_apply_mem D _)
    (Set.range fun i => (D.datum.gen.f i, (lab none).1 i + 1))
    (fun W _ _ π w hw hE hR => exists_hom_of_isHighestVector D _ π hw hE fun i => hR _ ⟨i, rfl⟩)
    (by
      rintro φ hφ _ ⟨i, rfl⟩
      rw [← map_dualMap_highestVectors] at hφ
      obtain ⟨ψ, hψ, rfl⟩ := hφ
      have he := mem_highestVectors.1 hψ _ (D.datum.e_mem_borel i)
      have hh := mem_highestVectors.1 hψ _ (D.datum.h_mem_borel i)
      rw [AffineDatum.weightForm_eq_zero _ (LieSubalgebra.subset_lieSpan (Set.mem_range_self i)),
        zero_smul] at he
      rw [AffineDatum.weightForm_h] at hh
      refine LinearMap.ext fun t => ?_
      have h := LinearMap.congr_fun (pow_f_apply_eq_zero D _ he hh) (Submodule.Quotient.mk t)
      rw [LieHom.contragredient_pow_apply, constAction_pow_mk, LinearMap.zero_apply,
        mul_eq_zero] at h
      exact h.resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)))
  let f : highestVectors (pointAction D P fun i => lab (some i)) (lab none) ≃ₗ[ℂ]
      pointBlocks P (fun i => D.rep (lab (some i))) D.datum.borel
        (D.datum.weightForm fun i => (lab none).1 i) :=
    (Submodule.equivMapOfInjective N.mkQ.dualMap
      (LinearMap.dualMap_injective_of_surjective N.mkQ_surjective) _).trans
        (LinearEquiv.ofEq _ _ (map_dualMap_highestVectors D P _ _))
  exact (f.trans (e.symm.trans (Submodule.dualQuotEquivDualAnnihilator _).symm)).finrank_eq.trans
    Subspace.dual_finrank_eq

end Branch

/-- **The factorisation at a separating node.** -/
theorem finite_and_finrank_nodal_le_of_separating {X₁ : Type*} [TopologicalSpace X₁]
    [ChartedSpace ℂ X₁] [RiemannSurface X₁] [CompactSpace X₁] [ConnectedSpace X₁] {ι₁ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁] {X₂ : Type*} [TopologicalSpace X₂]
    [ChartedSpace ℂ X₂] [RiemannSurface X₂] [CompactSpace X₂] [ConnectedSpace X₂] {ι₂ : Type*}
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂] [Fintype D.Label]
    (P₁ : InsertionData X₁ (Option ι₁)) (P₂ : InsertionData X₂ (Option ι₂))
    (lab : ι₁ ⊕ ι₂ → D.Label) :
    Module.Finite ℂ ((⨂[ℂ] k, D.module (lab k)) ⧸ tupleRelations (fun k => D.rep (lab k))
        (sumTuples (pointTuples P₁) (pointTuples P₂) ⊔ ℂ ∙ 1)) ∧
      finrank ℂ ((⨂[ℂ] k, D.module (lab k)) ⧸ tupleRelations (fun k => D.rep (lab k))
          (sumTuples (pointTuples P₁) (pointTuples P₂) ⊔ ℂ ∙ 1)) ≤
        ∑ a : D.Label, finrank ℂ ((⨂[ℂ] j, D.module (Option.elim j a fun i => lab (.inl i))) ⧸
            conformalRelations P₁ fun j => D.rep (Option.elim j a fun i => lab (.inl i))) *
          finrank ℂ ((⨂[ℂ] j, D.module (Option.elim j (D.dual a) fun i => lab (.inr i))) ⧸
            conformalRelations P₂ fun j =>
              D.rep (Option.elim j (D.dual a) fun i => lab (.inr i))) := by
  have := finite_quotient_pointTuples D P₁ fun i => lab (.inl i)
  have := finite_quotient_pointTuples D P₂ fun i => lab (.inr i)
  let e := sumCoinvariantsEquiv (fun k => D.rep (lab k))
    (P₁.forgetNone.isSplitPair_pointExpansions (P₁.point none))
    (P₂.forgetNone.isSplitPair_pointExpansions (P₂.point none))
  refine ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans_le ?_⟩
  refine (finrank_quotient_diagRelations_le _ _).trans ((finrank_diagInvariants_le
    (hasTopMaps_factorsAction _ (exists_topMap_pointAction D P₁ _))).trans
      (Finset.sum_le_sum fun a _ => (finrank_highestPairs_factorsAction_le _ _ a _).trans ?_))
  exact Nat.mul_le_mul
    (finrank_highestVectors_pointAction D P₁ fun j => Option.elim j a fun i => lab (.inl i)).le
    (finrank_highestVectors_pointAction D P₂ fun j =>
      Option.elim j (D.dual a) fun i => lab (.inr i)).le

end LevelVacua

end
