/-
The ranks at points of a space of sections.
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Sections

/-!
# Values at points

A space of sections of a vector bundle that spans a subspace of dimension `m` of the generic fibre
has rank `m` at almost all points; the defects add up to at most the degree of the subbundle.

## Main definitions

* `CurveField.rankAt`, `CurveField.valueAt`.

## Main results

* `CurveField.card_mul_finrank_span_le`.
-/

open AlgebraicSet Module

namespace CurveField

section Linear

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The dimension of a subspace modulo an inverse image is that of its image in the quotient. -/
theorem quotDim_comap {W : Type*} [AddCommGroup W] [Module k W] (j : W →ₗ[k] V)
    (A : Submodule k W) (C : Submodule k V) :
    quotDim A (C.comap j) = finrank k (A.map (C.mkQ ∘ₗ j)) := by
  have h : (C.comap j).comap A.subtype = LinearMap.ker (C.mkQ ∘ₗ j ∘ₗ A.subtype) := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.comap_comp]
  rw [quotDim, (Submodule.quotEquivOfEq _ _ h).finrank_eq,
    (LinearMap.quotKerEquivRange _).finrank_eq, ← LinearMap.comp_assoc, LinearMap.range_comp,
    Submodule.range_subtype]

/-- The dimension of a subspace modulo another one is that of its image in the quotient. -/
theorem quotDim_eq_finrank_map (A C : Submodule k V) : quotDim A C = finrank k (A.map C.mkQ) :=
  quotDim_comap LinearMap.id A C

/-- The tower inequality. -/
theorem quotDim_le_add {A B : Submodule k V} (C : Submodule k V) (hB : B ≤ A)
    (h : IsFiniteOver A B) (h' : IsFiniteOver B C) : quotDim A C ≤ quotDim A B + quotDim B C := by
  obtain ⟨h1, h2⟩ := isFiniteOver_trans (inf_le_left : B ⊓ C ≤ B) hB
  have h3 := h1.2 ⟨h, (quotDim_inf B C).1.2 h'⟩
  have h4 := (isFiniteOver_trans (inf_le_inf_right C hB) (inf_le_left : A ⊓ C ≤ A)).2 h3
  rw [h2 h3, (quotDim_inf B C).2, (quotDim_inf A C).2] at h4
  omega

end Linear

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {V : Type*} [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V] {L : Place k K → Submodule k V}

/-- The rank at a place of a space of sections of a bundle. -/
noncomputable def rankAt (L : Place k K → Submodule k V) (S : Submodule k V) (x : Place k K) : ℕ :=
  quotDim S (twist L (-Finsupp.single x 1) x)

/-- The fibre of a bundle at a place. -/
abbrev fibreAt (L : Place k K → Submodule k V) (x : Place k K) : Type _ :=
  L x ⧸ (twist L (-Finsupp.single x 1) x).comap (L x).subtype

/-- The values of the sections at a place. -/
noncomputable def valueAt (L : Place k K → Submodule k V) (x : Place k K) :
    H0 L →ₗ[k] fibreAt L x :=
  Submodule.mkQ _ ∘ₗ Submodule.inclusion fun _ hv => mem_H0.1 hv x

/-- The sections without value at a place. -/
theorem valueAt_eq_zero_iff {x : Place k K} {s : H0 L} :
    valueAt L x s = 0 ↔ (s : V) ∈ twist L (-Finsupp.single x 1) x :=
  Submodule.Quotient.mk_eq_zero _

/-- The dimension of the values at a place of a space of sections is its rank. -/
theorem finrank_map_valueAt (S : Submodule k (H0 L)) (x : Place k K) :
    finrank k (S.map (valueAt L x)) = rankAt L (S.map (H0 L).subtype) x := by
  let ι : fibreAt L x →ₗ[k] V ⧸ twist L (-Finsupp.single x 1) x :=
    Submodule.mapQ _ _ (L x).subtype le_rfl
  have hι : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun v hv => by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
    exact (Submodule.Quotient.mk_eq_zero _).2 ((Submodule.Quotient.mk_eq_zero _).1 hv :)
  rw [rankAt, quotDim_eq_finrank_map, ← Submodule.map_comp,
    (Submodule.equivMapOfInjective ι hι _).finrank_eq, ← Submodule.map_comp]
  rfl

variable [IsAlgClosed k] [IsCurveField k K]

/-- The fibre of a bundle at a point has the dimension of the rank. -/
theorem quotDim_twist_single (hL : IsLatticeFamily L) (x : Place k K) :
    IsFiniteOver (L x) (twist L (-Finsupp.single x 1) x) ∧
      quotDim (L x) (twist L (-Finsupp.single x 1) x) = finrank K V := by
  classical
  obtain ⟨b, hb⟩ := hL.exists_basis x
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  have h1 := twist_eq_basisLattice (E := -Finsupp.single x 1) hb hπ0 (by simp [hπ])
  have hle : twist L (-Finsupp.single x 1) x ≤ L x := fun v hv => by
    have h := hv 1 (Or.inr (by simp))
    rwa [one_smul] at h
  obtain ⟨h2, h3⟩ := relIndex_basisLattice b
    (b.map (LinearEquiv.smulOfUnit (Units.mk0 π hπ0))) x
  rw [← hb, ← h1] at h2 h3
  refine ⟨h2.2, ?_⟩
  rw [relIndex, (isFiniteOver_of_le hle).2,
    show (b.map (LinearEquiv.smulOfUnit (Units.mk0 π hπ0)) : Fin (finrank K V) → V) =
      fun i => π • b i from rfl, (b.det).map_smul_univ, smul_eq_mul, b.det_self, mul_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← zpow_natCast, ord_zpow, hπ] at h3
  omega

omit [IsAlgClosed k] [IsCurveField k K] in
/-- Multiples by elements that vanish at a place. -/
theorem smul_mem_twist_single (hL : IsLatticeFamily L) {x : Place k K} {a : K} (ha : a ∈ ordGE x 1)
    {v : V} (hv : v ∈ L x) : a • v ∈ twist L (-Finsupp.single x 1) x := fun f hf => by
  rw [Finsupp.neg_apply, Finsupp.single_eq_same] at hf
  have h := mul_mem_ordGE hf ha
  rw [neg_add_cancel, ordGE_zero] at h
  rw [smul_smul]
  exact hL.smul_mem h hv

/-- At each place the defect of the rank is at most the index of the lattice that the sections
generate. -/
theorem finrank_le_rankAt_add [FiniteDimensional K V] (hL : IsLatticeFamily L) {S : Submodule k V}
    (hS : S ≤ H0 L) {W : Submodule K V} (b : Basis (Fin (finrank K W)) K W)
    (hb : ∀ i, (b i : V) ∈ S)
    (x : Place k K) :
    finrank K W ≤ rankAt L S x + quotDim (restrict L W x) (basisLattice b x) := by
  have hW := hL.restrict W
  obtain ⟨h1, h2⟩ := quotDim_twist_single hW x
  have hle : basisLattice b x ≤ restrict L W x :=
    basisLattice_le b x (fun f hf v hv => hW.smul_mem hf hv) fun i => mem_H0.1 (hS (hb i)) x
  obtain ⟨b', hb'⟩ := hW.exists_basis x
  have hfin : IsFiniteOver (restrict L W x) (basisLattice b x) := by
    rw [hb']
    exact (relIndex_basisLattice b b' x).1.1
  refine h2.symm.trans_le ((quotDim_le_add _ hle hfin (h1.inf_right hle)).trans ?_)
  rw [add_comm]
  refine Nat.add_le_add_right ?_ _
  rw [twist_restrict, rankAt, quotDim_eq_finrank_map S]
  refine (quotDim_comap (W.subtype.restrictScalars k) _ _).trans_le ?_
  have := hL.isFiniteFamily.1
  have : FiniteDimensional k S := Submodule.finiteDimensional_of_le hS
  refine Submodule.finrank_mono ?_
  rintro _ ⟨w, hw, rfl⟩
  choose c hc using fun i => exists_sub_algebraMap_ord_pos x (hw i)
  refine ⟨∑ i, c i • (b i : V), S.sum_mem fun i _ => S.smul_mem _ (hb i), ?_⟩
  refine (Submodule.Quotient.eq _).2 ?_
  have h3 : ∑ i, c i • (b i : V) - (w : V) =
      ∑ i, -(b.repr w i - algebraMap k K (c i)) • (b i : V) := by
    conv_lhs => rw [← b.sum_repr w, Submodule.coe_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [neg_sub, sub_smul, algebraMap_smul, Submodule.coe_smul]
  change ∑ i, c i • (b i : V) - (w : V) ∈ _
  rw [h3]
  refine Submodule.sum_mem _ fun i _ => smul_mem_twist_single hL (neg_mem ?_)
    (mem_H0.1 (hS (hb i)) x)
  exact (hc i).imp (fun h => sub_eq_zero.2 h) fun h => h

/-- **The defects of the ranks of a space of sections** add up to at most the degree of the
subbundle that it generates at the general point. -/
theorem card_mul_finrank_span_le [FiniteDimensional K V] (hL : IsLatticeFamily L)
    {S : Submodule k V} (hS : S ≤ H0 L) (F : Finset (Place k K)) :
    (F.card * finrank K (Submodule.span K (S : Set V)) : ℤ) ≤ ∑ x ∈ F, rankAt L S x +
      (chi (restrict L (Submodule.span K (S : Set V))) -
        finrank K (Submodule.span K (S : Set V)) * (1 - genus k K : ℤ)) := by
  classical
  set W := Submodule.span K (S : Set V) with hW
  obtain ⟨f, hf, hspan, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (S : Set V)
  have hli' : LinearIndependent K fun i => (⟨f i, Submodule.subset_span (hf i)⟩ : W) :=
    LinearIndependent.of_comp W.subtype hli
  let b : Basis (Fin (finrank K W)) K W :=
    Basis.mk hli' (hli'.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge
  have hb : ∀ i, (b i : V) = f i := fun i => by simp [b]
  have hbS : ∀ i, (b i : V) ∈ S := fun i => hb i ▸ hf i
  have hLW := hL.restrict W
  have hfin := hLW.finite_setOf_ne b
  have hle : ∀ x, basisLattice b x ≤ restrict L W x := fun x =>
    basisLattice_le b x (fun f hf v hv => hLW.smul_mem hf hv) fun i => mem_H0.1 (hS (hbS i)) x
  have hidx : ∀ x, relIndex (restrict L W x) (basisLattice b x) =
      quotDim (restrict L W x) (basisLattice b x) := fun x => by
    rw [relIndex, (isFiniteOver_of_le (hle x)).2, Nat.cast_zero, sub_zero]
  obtain ⟨h1, h2⟩ := chi_basisLattice (k := k) b
  obtain ⟨-, h3⟩ := chi_eq_add_sum (L := fun x => basisLattice b x) (L' := restrict L W)
    (F ∪ hfin.toFinset)
    (fun x hx => (not_not.1 fun h => hx (Finset.mem_union_right _ (hfin.mem_toFinset.2 h)) :
      restrict L W x = basisLattice b x).symm)
    (fun x _ => by
      obtain ⟨b', hb'⟩ := hLW.exists_basis x
      rw [hb']
      exact (relIndex_basisLattice b b' x).1) h1
  rw [h3, h2, Fintype.card_fin, add_sub_cancel_left, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.sum_le_sum fun x _ => Nat.cast_le.2 (finrank_le_rankAt_add hL hS b hbS x)).trans ?_
  push_cast
  rw [Finset.sum_add_distrib]
  refine Int.add_le_add_left ?_ _
  simp only [hidx]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ =>
    Nat.cast_nonneg _

end CurveField
