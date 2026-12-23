/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.MatrixUnits
import Canon.Lemmas.KTheory.Sections.Cover

/-!
# Sections near a fixed point

The sections over the closed invariant neighbourhoods of a fixed point have the sections over
the point as limit.  So an invariant idempotent over the point is the restriction of one over a
neighbourhood.  The rank of an idempotent value is locally constant in the frame.

## Main results

* `KTheory.CompactOperatorBundle.isLimitCone_fixedPoint`: the limit at a fixed point.
* `KTheory.CompactOperatorBundle.exists_invariant_idempotent`: invariant idempotents extend.
* `KTheory.eventually_finrank_range_eq`: the rank of a continuous family of idempotents.
-/

open Topology Module

noncomputable section

namespace KTheory

/-- An idempotent near one of finite rank has its rank. -/
theorem eventually_finrank_range_eq {P H : Type*} [TopologicalSpace P] [NormedAddCommGroup H]
    [NormedSpace ℂ H] {f : P → H →L[ℂ] H} (hf : Continuous f) (hi : ∀ p, IsIdempotentElem (f p))
    {p₀ : P} (hfin : FiniteDimensional ℂ (f p₀ : H →ₗ[ℂ] H).range) :
    ∀ᶠ p in 𝓝 p₀, finrank ℂ (f p : H →ₗ[ℂ] H).range = finrank ℂ (f p₀ : H →ₗ[ℂ] H).range := by
  have key : ∀ A B : H →L[ℂ] H, IsIdempotentElem B → ‖A - B‖ < 1 →
      Function.Injective (((A : H →ₗ[ℂ] H).domRestrict (B : H →ₗ[ℂ] H).range).codRestrict
        (A : H →ₗ[ℂ] H).range fun x => ⟨x, rfl⟩) := fun A B hB h => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext ?_
    obtain ⟨x, hx⟩ := v.2
    have hBv : B (v : H) = v := by
      rw [← hx]
      exact DFunLike.congr_fun hB.eq x
    have hAv : A (v : H) = 0 := congrArg Subtype.val hv
    have hle := (A - B).le_opNorm (v : H)
    rw [sub_apply, hAv, hBv, zero_sub, norm_neg] at hle
    exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (v : H)]) (norm_nonneg _))
  have hlim : Filter.Tendsto (fun p => ‖f p₀ - f p‖) (𝓝 p₀) (𝓝 0) :=
    ((continuous_const.sub hf).norm).tendsto' _ _ (by simp)
  filter_upwards [hlim.eventually (gt_mem_nhds one_pos)] with p hp
  have h₁ := key (f p₀) (f p) (hi p) hp
  have h₂ := key (f p) (f p₀) (hi p₀) (norm_sub_rev (f p₀) (f p) ▸ hp)
  have : FiniteDimensional ℂ (f p : H →ₗ[ℂ] H).range := Module.Finite.of_injective _ h₁
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective h₁)
    (LinearMap.finrank_le_finrank_of_injective h₂)

namespace CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] {q : X}

/-- A fixed point as an invariant subset. -/
def pointSet (hq : ∀ g : G, g • q = q) : SubMulAction G X where
  carrier := {q}
  smul_mem' g x hx := by rw [Set.mem_singleton_iff.1 hx]; exact hq g

variable (G q) in
/-- The closed invariant neighbourhoods of a point. -/
abbrev InvariantNhds : Type _ :=
  {S : Set X // IsClosed S ∧ S ∈ 𝓝 q ∧ ∀ g : G, ∀ x ∈ S, g • x ∈ S}ᵒᵈ

/-- A closed invariant neighbourhood as an invariant subset. -/
def InvariantNhds.subset (S : InvariantNhds G q) : SubMulAction G X where
  carrier := (OrderDual.ofDual S).1
  smul_mem' g _ hx := (OrderDual.ofDual S).2.2.2 g _ hx

omit [TopologicalSpace G] [ContinuousSMul G X] in
/-- Such a neighbourhood is closed. -/
theorem InvariantNhds.isClosed (S : InvariantNhds G q) : IsClosed (S.subset : Set X) :=
  (OrderDual.ofDual S).2.1

omit [TopologicalSpace G] [ContinuousSMul G X] in
/-- It is a neighbourhood. -/
theorem InvariantNhds.mem_nhds (S : InvariantNhds G q) : (S.subset : Set X) ∈ 𝓝 q :=
  (OrderDual.ofDual S).2.2.1

instance : Nonempty (InvariantNhds G q) :=
  ⟨OrderDual.toDual ⟨Set.univ, isClosed_univ, Filter.univ_mem, fun _ _ _ => Set.mem_univ _⟩⟩

/-- A closed set with the point in its interior has a closed invariant one inside it. -/
theorem exists_invariantNhds_subset [CompactSpace G] (hq : ∀ g : G, g • q = q) {C : Set X}
    (hC : IsClosed C) (hCq : C ∈ 𝓝 q) : ∃ S : InvariantNhds G q, (S.subset : Set X) ⊆ C := by
  refine ⟨OrderDual.toDual ⟨⋂ g : G, (g • ·) ⁻¹' C,
    isClosed_iInter fun g => hC.preimage (continuous_const_smul g), ?_, fun g x hx => ?_⟩,
    fun x hx => by simpa using Set.mem_iInter.1 hx 1⟩
  · have h : ∀ᶠ x in 𝓝 q, ∀ g ∈ (Set.univ : Set G), g • x ∈ C := by
      refine isCompact_univ.eventually_forall_of_forall_eventually (x₀ := q)
        (P := fun x g => g • x ∈ C) fun g _ => ?_
      exact ((continuous_snd.smul continuous_fst).tendsto' (q, g) q (hq g)).eventually hCq
    filter_upwards [h] with x hx
    exact Set.mem_iInter.2 fun g => hx g (Set.mem_univ g)
  · exact Set.mem_iInter.2 fun g' => by
      simpa [smul_smul] using Set.mem_iInter.1 hx (g' * g)

variable (τ : CompactOperatorBundle G X H P) [IsTopologicalGroup G] [CompactSpace G] [T2Space X]
  [LocallyCompactSpace X]

omit [CompactSpace G] [IsTopologicalGroup G] [T2Space X] [LocallyCompactSpace X]
  [TopologicalSpace G] [ContinuousSMul G X] in
/-- A larger index is a smaller neighbourhood. -/
theorem InvariantNhds.subset_of_le {S T : InvariantNhds G q} (h : S ≤ T) :
    (T.subset : Set X) ⊆ S.subset := h

omit [CompactSpace G] [IsTopologicalGroup G] [T2Space X] [LocallyCompactSpace X]
  [TopologicalSpace G] [ContinuousSMul G X] in
/-- The point is in each of its neighbourhoods. -/
theorem pointSet_subset (hq : ∀ g : G, g • q = q) (S : InvariantNhds G q) :
    (pointSet hq : Set X) ⊆ S.subset :=
  Set.singleton_subset_iff.2 (mem_of_mem_nhds S.mem_nhds)

omit [CompactSpace G] [IsTopologicalGroup G] [LocallyCompactSpace X] [TopologicalSpace G]
  [ContinuousSMul G X] in
/-- A fixed point is closed. -/
theorem isClosed_pointSet (hq : ∀ g : G, g • q = q) : IsClosed (pointSet hq : Set X) :=
  isClosed_singleton

/-- **The sections near a fixed point have the sections over the point as limit.** -/
theorem isLimitCone_fixedPoint (hq : ∀ g : G, g • q = q) :
    AlgAction.IsLimitCone (fun S : InvariantNhds G q => (τ.restrict S.subset).Sections)
      (τ.restrict (pointSet hq)).sectionsAction (fun S => (τ.restrict S.subset).sectionsAction)
      (fun {_ T} h => τ.restrictMap (InvariantNhds.subset_of_le h) T.isClosed)
      (fun S => τ.restrictMap (pointSet_subset hq S) (isClosed_pointSet hq)) := by
  refine τ.isLimitCone_restrictMap _ (fun h => InvariantNhds.subset_of_le h)
    (fun S T => ⟨OrderDual.toDual ⟨(S.subset : Set X) ∩ T.subset, S.isClosed.inter T.isClosed,
      Filter.inter_mem S.mem_nhds T.mem_nhds,
      fun g x hx => ⟨S.subset.smul_mem g hx.1, T.subset.smul_mem g hx.2⟩⟩,
      Set.inter_subset_left, Set.inter_subset_right⟩)
    (fun S => S.isClosed) (isClosed_pointSet hq) (pointSet_subset hq) ?_
  intro x hx
  refine Set.mem_singleton_iff.2 (by_contra fun hne => ?_)
  obtain ⟨C, hC, hCc, hCsub⟩ := exists_mem_nhds_isClosed_subset
    (isClosed_singleton.isOpen_compl.mem_nhds (x := q) (s := {x}ᶜ) (Ne.symm hne))
  obtain ⟨S, hS⟩ := exists_invariantNhds_subset hq hCc hC
  exact hCsub (hS (Set.mem_iInter.1 hx S)) rfl

/-- **An invariant idempotent over a fixed point is the restriction of one over a closed invariant
neighbourhood.** -/
theorem exists_invariant_idempotent (hq : ∀ g : G, g • q = q)
    {e₀ : (τ.restrict (pointSet hq)).Sections} (he : IsIdempotentElem e₀)
    (hinv : ∀ g, (τ.restrict (pointSet hq)).sectionsAction.toFun g e₀ = e₀) :
    ∃ (S : InvariantNhds G q) (e : (τ.restrict S.subset).Sections), IsIdempotentElem e ∧
      (∀ g, (τ.restrict S.subset).sectionsAction.toFun g e = e) ∧
      τ.restrictMap (pointSet_subset hq S) (isClosed_pointSet hq) e = e₀ := by
  set α := (τ.restrict (pointSet hq)).sectionsAction
  have hL := τ.isLimitCone_fixedPoint hq
  borelize G
  obtain ⟨S₀⟩ : Nonempty (InvariantNhds G q) := inferInstance
  let u : Matrix (Fin 1) (Fin 1) (Unitization ℂ (τ.restrict (pointSet hq)).Sections) :=
    Matrix.of fun _ _ => (e₀ : Unitization ℂ (τ.restrict (pointSet hq)).Sections)
  have hu : Intertwines α.unitAction (1 : G →* Matrix (Fin 1) (Fin 1) ℂ)
      (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) u := fun g => by
    simp only [MonoidHom.one_apply, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul,
      Matrix.mul_one]
    ext1 a b
    ext <;> simp [u, AlgAction.unitAction_apply, hinv]
  obtain ⟨U, hU, hUs⟩ := AlgAction.exists_intertwiner_map_eq (hL.equivariant_cone S₀)
    (hL.continuous_cone S₀) continuous_const continuous_const hu fun a b =>
      τ.surjective_restrictMap _ _ S₀.isClosed _
  obtain ⟨S, _, N, hN, hNi, hN0, hNs⟩ := hL.exists_idempotent_lift hU
    (fun a b => by
      simpa [u] using congrArg (Unitization.fstHom ℂ _) (congrFun (congrFun hUs a) b))
    (by
      rw [hUs]
      ext1 a b
      simp [u, Matrix.mul_apply, ← Unitization.inr_mul, he.eq])
  have hsnd : ((N 0 0).snd : Unitization ℂ (τ.restrict S.subset).Sections) = N 0 0 :=
    Unitization.ext (by simp [hN0]) (by simp)
  refine ⟨S, (N 0 0).snd, ?_, fun g => ?_, ?_⟩
  · refine Unitization.inr_injective (R := ℂ) ?_
    rw [Unitization.inr_mul, hsnd]
    have h := congrFun (congrFun hN.eq 0) 0
    rwa [Matrix.mul_apply, Fin.sum_univ_one] at h
  · have h := congrFun (congrFun (hNi g) 0) 0
    simp only [MonoidHom.one_apply, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul,
      Matrix.mul_one, Matrix.map_apply] at h
    simpa [AlgAction.unitAction_apply] using
      congrArg (fun x : Unitization ℂ (τ.restrict S.subset).Sections => x.snd) h
  · have h := congrFun (congrFun (hNs.trans hUs) 0) 0
    simpa [u] using congrArg (fun x : Unitization ℂ (τ.restrict (pointSet hq)).Sections => x.snd) h

end CompactOperatorBundle

end KTheory
