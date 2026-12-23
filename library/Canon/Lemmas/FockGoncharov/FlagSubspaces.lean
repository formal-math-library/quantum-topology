/-
Complete flags as chains of subspaces, with generic triples and dual systems in terms of them.
-/
import Canon.FockGoncharov.HigherTeichmuller.FramingActions
import Canon.Lemmas.Checks.DualFlag
import Canon.Lemmas.FockGoncharov.FlagMinor
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Complete flags and subspaces

The cosets of the triangular matrices are the chains of subspaces of `K^m` with one member in each
dimension.

## Main definitions and statements

* `FockGoncharov.leadingSpan g a`: the span of the first `a` columns of a matrix.
* `FockGoncharov.existsUnique_flag_equiv_chain`: the complete flags are the chains of subspaces.
* `FockGoncharov.isGenericTriple_iff_leadingSpan`: three flags are in generic position when any
  three members whose dimensions add up to `m` span the space.
* `FockGoncharov.isDualSystem_iff_leadingSpan`: the dual of a framed local system by the pairing of
  `K^m` with itself.
-/

open Matrix Module
open scoped MatrixGroups

namespace FockGoncharov

variable {K : Type*} [Field K] {m : ℕ}

/-- The span of the first `a` columns of an invertible matrix. -/
def leadingSpan (g : GL (Fin m) K) (a : ℕ) : Submodule K (Fin m → K) :=
  Submodule.span K (g.val.col '' {j | (j : ℕ) < a})

theorem monotone_leadingSpan (g : GL (Fin m) K) : Monotone (leadingSpan g) := fun _ _ h =>
  Submodule.span_mono (Set.image_mono fun _ hj => lt_of_lt_of_le hj h)

theorem linearIndependent_col (g : GL (Fin m) K) : LinearIndependent K g.val.col :=
  linearIndependent_cols_of_isUnit g.isUnit

theorem finrank_leadingSpan (g : GL (Fin m) K) {a : ℕ} (ha : a ≤ m) :
    finrank K (leadingSpan g a) = a := by
  have h : {j : Fin m | (j : ℕ) < a} = Set.range (Fin.castLE ha) :=
    Set.ext fun j => ⟨fun hj => ⟨⟨j, hj⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩
  rw [leadingSpan, h, ← Set.range_comp, finrank_span_eq_card
    ((linearIndependent_col g).comp _ (Fin.castLE_injective ha)), Fintype.card_fin]

/-- A vector lies in the span of the first `a` columns when its later coordinates with respect to
the columns vanish. -/
theorem mem_leadingSpan_iff {g : GL (Fin m) K} {a : ℕ} {v : Fin m → K} :
    v ∈ leadingSpan g a ↔ ∀ i : Fin m, a ≤ i → (g⁻¹.val *ᵥ v) i = 0 := by
  constructor
  · intro h i hi
    refine (Submodule.span_le (p := LinearMap.ker (LinearMap.proj i ∘ₗ g⁻¹.val.mulVecLin))).2 ?_ h
    rintro _ ⟨j, hj, rfl⟩
    have e : g⁻¹.val *ᵥ g.val.col j = Pi.single j 1 := by
      rw [← mulVec_single_one, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        one_mulVec]
    show (g⁻¹.val *ᵥ g.val.col j) i = 0
    rw [e]
    exact Pi.single_eq_of_ne (fun e => (hi.trans_lt (e ▸ hj)).false) _
  · intro h
    have e : v = g.val *ᵥ (g⁻¹.val *ᵥ v) := by
      rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    rw [e, mulVec_eq_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [op_smul_eq_smul]
    by_cases hj : (j : ℕ) < a
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · rw [h j (not_lt.1 hj), zero_smul]
      exact Submodule.zero_mem _

/-- Two matrices have the same flag exactly when their leading columns span the same spaces. -/
theorem mk_eq_mk_iff_leadingSpan {g h : GL (Fin m) K} :
    (g : Flag K m) = h ↔ ∀ a ≤ m, leadingSpan g a = leadingSpan h a := by
  constructor
  · intro e a ha
    have hb : (h⁻¹ * g).val.IsUpperTriangular := QuotientGroup.eq.1 e.symm
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) (by
      rw [finrank_leadingSpan g ha, finrank_leadingSpan h ha])
    rintro _ ⟨j, hj, rfl⟩
    refine mem_leadingSpan_iff.2 fun i hi => ?_
    rw [← mulVec_single_one, mulVec_mulVec, mulVec_single_one]
    exact hb (Fin.lt_def.2 (lt_of_lt_of_le hj hi))
  · intro e
    refine (QuotientGroup.eq.2 (show (h⁻¹ * g).val.IsUpperTriangular from fun i j hij => ?_)).symm
    have hj : g.val.col j ∈ leadingSpan h (j + 1) :=
      e (j + 1) j.2 ▸ Submodule.subset_span ⟨j, Nat.lt_succ_self _, rfl⟩
    have := mem_leadingSpan_iff.1 hj i hij
    rwa [← mulVec_single_one, mulVec_mulVec, mulVec_single_one] at this

/-- A chain of subspaces with one member in each dimension is spanned by the columns of a
matrix. -/
theorem exists_leadingSpan_eq {W : Fin (m + 1) → Submodule K (Fin m → K)} (hW : Monotone W)
    (hd : ∀ a, finrank K (W a) = a) :
    ∃ g : GL (Fin m) K, ∀ a : Fin (m + 1), leadingSpan g a = W a := by
  classical
  have hlt (j : Fin m) : ∃ v ∈ W j.succ, v ∉ W j.castSucc := by
    by_contra h
    push Not at h
    have := Submodule.finrank_mono (show W j.succ ≤ W j.castSucc from h)
    rw [hd, hd] at this
    exact absurd this (by simp)
  choose v hv hv' using hlt
  have hmem {i : Fin m} {a : Fin (m + 1)} (h : i.castSucc < a) : v i ∈ W a :=
    hW (Fin.castSucc_lt_iff_succ_le.1 h) (hv i)
  have hdet : (Matrix.of v)ᵀ.det ≠ 0 := fun h => by
    obtain ⟨c, hc, h0⟩ := exists_mulVec_eq_zero_iff.2 h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
    obtain ⟨j, hj, hmax⟩ := (Finset.univ.filter fun i => c i ≠ 0).exists_max_image id
      ⟨i, by simpa using hi⟩
    have hcj : c j ≠ 0 := (Finset.mem_filter.1 hj).2
    rw [mulVec_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h0
    refine hv' j ((Submodule.smul_mem_iff _ hcj).1 ?_)
    rw [show c j • v j = MulOpposite.op (c j) • (Matrix.of v)ᵀᵀ j from (op_smul_eq_smul _ _).symm,
      eq_neg_of_add_eq_zero_left h0]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun k hk => ?_)
    rw [op_smul_eq_smul]
    by_cases hck : c k = 0
    · rw [hck, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (hmem (Fin.castSucc_lt_castSucc_iff.2 (lt_of_le_of_ne
        (hmax k (by simpa using hck)) (Finset.ne_of_mem_erase hk))))
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ hdet, fun a =>
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_⟩
  · rintro _ ⟨j, hj, rfl⟩
    exact hmem (Fin.lt_def.2 hj)
  · rw [hd, finrank_leadingSpan _ a.is_le]

/-- **The complete flags are the chains of subspaces with one member in each dimension**: there is
exactly one bijection under which the flag of a matrix is the chain of the spans of its first
columns. -/
theorem existsUnique_flag_equiv_chain :
    ∃! e : Flag K m ≃ {W : Fin (m + 1) → Submodule K (Fin m → K) //
        Monotone W ∧ ∀ a, finrank K (W a) = a},
      ∀ (g : GL (Fin m) K) (a : Fin (m + 1)), (e g).1 a = leadingSpan g a := by
  let f : Flag K m → {W : Fin (m + 1) → Submodule K (Fin m → K) //
      Monotone W ∧ ∀ a, finrank K (W a) = a} :=
    Quotient.lift (fun g => ⟨fun a => leadingSpan g a, fun _ _ h => monotone_leadingSpan g h,
      fun a => finrank_leadingSpan g a.is_le⟩) fun g h e => Subtype.ext <| funext fun a =>
        mk_eq_mk_iff_leadingSpan.1 (Quotient.sound e : (g : Flag K m) = h) a a.is_le
  have hf : Function.Bijective f := by
    refine ⟨fun F G h => ?_, fun ⟨W, hW, hd⟩ => ?_⟩
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective F
      obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective G
      exact mk_eq_mk_iff_leadingSpan.2 fun a ha =>
        congrFun (congrArg Subtype.val h) ⟨a, Nat.lt_succ_of_le ha⟩
    · obtain ⟨g, hg⟩ := exists_leadingSpan_eq hW hd
      exact ⟨g, Subtype.ext (funext hg)⟩
  refine ⟨.ofBijective f hf, fun g a => rfl, fun e he => Equiv.ext fun F => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective F
  exact Subtype.ext (funext fun a => he g a)

/-! ### Generic triples -/

/-- A minor of frames does not vanish exactly when the leading vectors of the frames span. -/
theorem wedgeMinor_ne_zero_iff {k : ℕ} {g : Fin k → GL (Fin m) K} {a : Fin k → ℕ}
    (ha : ∑ i, a i = m) : HigherTeichmuller.wedgeMinor (HigherTeichmuller.colFrames g) a ≠ 0 ↔
      ⨆ i, leadingSpan (g i) (a i) = ⊤ := by
  have hle (i : Fin k) : a i ≤ m :=
    (Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ i)).trans ha.le
  let e : Fin m ≃ (i : Fin k) × Fin (a i) := (finCongr ha.symm).trans finSigmaFinEquiv.symm
  let v : ((i : Fin k) × Fin (a i)) → Fin m → K := fun p => (g p.1).val.col (p.2.castLE (hle p.1))
  have hspan : Submodule.span K (Set.range v) = ⨆ i, leadingSpan (g i) (a i) := by
    rw [Set.range_sigma_eq_iUnion_range, Submodule.span_iUnion]
    refine iSup_congr fun i => congrArg _ (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨j, rfl⟩
      exact ⟨j.castLE (hle i), j.2, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
  rw [HigherTeichmuller.wedgeMinor, dif_pos ha, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
    ← linearIndependent_rows_iff_isUnit]
  show LinearIndependent K (v ∘ e) ↔ _
  rw [linearIndependent_equiv, linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan,
    ← Fintype.card_congr e, Fintype.card_fin]
  refine ⟨fun h => Submodule.eq_top_of_finrank_eq ?_, fun h => ?_⟩
  · rw [← h, finrank_fin_fun]
  · rw [h, finrank_top, finrank_fin_fun]

/-- **Three flags are in generic position exactly when any three of their members whose dimensions
add up to `m` span the space**, which is then their direct sum. -/
theorem isGenericTriple_iff_leadingSpan (g : Fin 3 → GL (Fin m) K) :
    IsGenericTriple (fun i => (g i : Flag K m)) ↔
      ∀ a : Fin 3 → ℕ, ∑ i, a i = m → ⨆ i, leadingSpan (g i) (a i) = ⊤ :=
  (isGenericTriple_mk_iff g).trans (forall₂_congr fun _ ha => wedgeMinor_ne_zero_iff ha)

/-! ### Dual systems -/

/-- A flag is dual to another exactly when its members are the annihilators of those of the
other. -/
theorem isDualFlag_mk_iff_leadingSpan {g h : GL (Fin m) K} :
    IsDualFlag (g : Flag K m) h ↔ ∀ k l, k + l = m → ∀ φ : Fin m → K,
      φ ∈ leadingSpan h l ↔ ∀ v ∈ leadingSpan g k, v ⬝ᵥ φ = 0 := by
  have key (g : GL (Fin m) K) {a : ℕ} (ha : a ≤ m) :
      Submodule.span K (flagFrame (g : Flag K m) '' {j | (j : ℕ) < a}) = leadingSpan g a :=
    mk_eq_mk_iff_leadingSpan.1 (Quotient.out_eq (g : Flag K m)) a ha
  rw [Checks.DualFlag.isDualFlag_iff_annihilator]
  exact forall₃_congr fun k l hkl => by rw [key g (by omega), key h (by omega)]

/-- A class is the contragredient of another exactly when their matrices preserve the pairing of
`K^m` with itself up to a factor. -/
theorem mk_eq_contragredient_iff {A B : GL (Fin m) K} :
    ProjGenLinGroup.mk B = contragredient (ProjGenLinGroup.mk A) ↔
      ∃ c : Kˣ, ∀ v φ, (A.val *ᵥ v) ⬝ᵥ (B.val *ᵥ φ) = c * (v ⬝ᵥ φ) := by
  have e (v φ : Fin m → K) : (A.val *ᵥ v) ⬝ᵥ (B.val *ᵥ φ) = v ⬝ᵥ ((A.valᵀ * B.val) *ᵥ φ) := by
    rw [← mulVec_mulVec, mulVec_transpose, dotProduct_comm v, ← dotProduct_mulVec, dotProduct_comm]
  rw [eq_comm]
  refine ProjGenLinGroup.mk_eq_mk_iff.trans (exists_congr fun c => ?_)
  rw [← eq_inv_mul_iff_mul_eq, ← Units.val_inj]
  show Matrix.scalar (Fin m) c.val = A.valᵀ * B.val ↔ _
  constructor
  · intro h v φ
    rw [e, ← h]
    simp
  · intro h
    refine (ext_of_mulVec_single fun j => dotProduct_eq _ _ fun v => ?_).symm
    rw [dotProduct_comm, ← e, h, dotProduct_comm _ v]
    simp [mul_comm]

/-- **The dual of a framed local system** is the system of the dual spaces with the annihilators of
the flags: the transports along a path preserve the pairing up to a factor, and near each marked
point the members of the flags are the annihilators of one another. -/
theorem isDualSystem_iff_leadingSpan {M : Type*} [TopologicalSpace M] {P : Finset M}
    {L L' : FramedLocalSystem K m P} : IsDualSystem L L' ↔
      (∀ (x y : ↥((P : Set M)ᶜ)) (γ : Path x y) (A B : GL (Fin m) K),
        transport L.localSystem γ = ProjGenLinGroup.mk A →
        transport L'.localSystem γ = ProjGenLinGroup.mk B →
          ∃ c : Kˣ, ∀ v φ, (A.val *ᵥ v) ⬝ᵥ (B.val *ᵥ φ) = c * (v ⬝ᵥ φ)) ∧
      ∀ p : P, ∀ᶠ z in Filter.comap Subtype.val (nhds (p : M)), ∀ g h : GL (Fin m) K,
        L.flag p z = g → L'.flag p z = h → ∀ k l, k + l = m → ∀ φ : Fin m → K,
          φ ∈ leadingSpan h l ↔ ∀ v ∈ leadingSpan g k, v ⬝ᵥ φ = 0 := by
  refine and_congr (forall₃_congr fun x y γ => ⟨fun h A B hA hB => ?_, fun h => ?_⟩)
    (forall_congr' fun p => Filter.eventually_congr (.of_forall fun z =>
      ⟨fun h g k hg hk => ?_, fun h => ?_⟩))
  · rw [hA, hB] at h
    exact mk_eq_contragredient_iff.1 h
  · obtain ⟨A, hA⟩ := ProjGenLinGroup.mk_surjective (transport L.localSystem γ)
    obtain ⟨B, hB⟩ := ProjGenLinGroup.mk_surjective (transport L'.localSystem γ)
    rw [← hA, ← hB]
    exact mk_eq_contragredient_iff.2 (h A B hA.symm hB.symm)
  · rw [hg, hk] at h
    exact isDualFlag_mk_iff_leadingSpan.1 h
  · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (L.flag p z)
    obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective (L'.flag p z)
    rw [← hg, ← hk]
    exact isDualFlag_mk_iff_leadingSpan.2 (h g k hg.symm hk.symm)

end FockGoncharov
