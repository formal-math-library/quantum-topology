/-
Functions with nondegenerate critical points on submanifolds.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Morse functions on submanifolds

A function on the whole space is a Morse function on a submanifold if its critical points there are
finitely many and not degenerate; for convenience they are critical points in the whole space.

## Main definitions

* `SymplecticKhovanov.HasIndex B T k`: the quadratic form `B` has the index `k` on `T`.
* `SymplecticKhovanov.IsMorseOn V f P i`: the Morse function `f` has the critical points `P` and the
  indices `i`.

## Main results

* `SymplecticKhovanov.HasIndex.map_prod`: the index of a sum.
* `SymplecticKhovanov.IsMorseOn.image`: Morse functions are carried along by smooth maps.
* `SymplecticKhovanov.exists_isMorseOn`: Lagrange multipliers.
-/

open Set Filter Function Module Topology
open scoped ContDiff

noncomputable section

namespace SymplecticKhovanov

/-- The quadratic form `B` is not degenerate on the subspace `T`, and has the index `k`. -/
def HasIndex {E : Type*} [AddCommGroup E] [Module ℝ E] (B : E → ℝ) (T : Submodule ℝ E) (k : ℕ) :
    Prop :=
  ∃ A N : Submodule ℝ E, A ⊔ N = T ∧ finrank ℝ N = k ∧ (∀ v ∈ A, v ≠ 0 → 0 < B v) ∧
    ∀ v ∈ N, v ≠ 0 → B v < 0

section Index

variable {E F W : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup W] [Module ℝ W] {B : E → ℝ} {B' : F → ℝ} {C : W → ℝ} {T : Submodule ℝ E}
  {T' : Submodule ℝ F} {k l : ℕ}

theorem hasIndex_zero (h : ∀ v ∈ T, v ≠ 0 → 0 < B v) : HasIndex B T 0 :=
  ⟨T, ⊥, sup_bot_eq T, finrank_bot ℝ E, h, fun _ hv h0 => absurd ((Submodule.mem_bot ℝ).1 hv) h0⟩

theorem hasIndex_finrank (h : ∀ v ∈ T, v ≠ 0 → B v < 0) : HasIndex B T (finrank ℝ T) :=
  ⟨⊥, T, bot_sup_eq T, rfl, fun _ hv h0 => absurd ((Submodule.mem_bot ℝ).1 hv) h0, h⟩

/-- The index of a sum. -/
theorem HasIndex.map_prod [Module.Finite ℝ E] [Module.Finite ℝ F] (h : HasIndex B T k)
    (h' : HasIndex B' T' l) (hB : B 0 = 0) (hB' : B' 0 = 0) {τ : E × F →ₗ[ℝ] W} (hτ : Injective τ)
    (hC : ∀ v ∈ T, ∀ w ∈ T', C (τ (v, w)) = B v + B' w) :
    HasIndex C ((T.prod T').map τ) (k + l) := by
  obtain ⟨A, N, rfl, hk, hA, hN⟩ := h
  obtain ⟨A', N', rfl, hl, hA', hN'⟩ := h'
  refine ⟨(A.prod A').map τ, (N.prod N').map τ, ?_, ?_, ?_, ?_⟩
  · rw [← Submodule.map_sup, Submodule.prod_sup_prod]
  · have h1 : (N.prod N').map τ = LinearMap.range (τ ∘ₗ N.subtype.prodMap N'.subtype) := by
      rw [LinearMap.range_comp, LinearMap.range_prodMap, Submodule.range_subtype,
        Submodule.range_subtype]
    rw [h1, LinearMap.finrank_range_of_inj, finrank_prod, hk, hl]
    exact hτ.comp (N.injective_subtype.prodMap N'.injective_subtype)
  · rintro _ ⟨⟨v, w⟩, ⟨hv, hw⟩, rfl⟩ h0
    rw [hC v (Submodule.mem_sup_left hv) w (Submodule.mem_sup_left hw)]
    by_cases hv0 : v = 0
    · have hw0 : w ≠ 0 := fun hw0 => h0 (by rw [hv0, hw0]; exact map_zero τ)
      simpa [hv0, hB] using hA' w hw hw0
    · by_cases hw0 : w = 0
      · simpa [hw0, hB'] using hA v hv hv0
      · exact add_pos (hA v hv hv0) (hA' w hw hw0)
  · rintro _ ⟨⟨v, w⟩, ⟨hv, hw⟩, rfl⟩ h0
    rw [hC v (Submodule.mem_sup_right hv) w (Submodule.mem_sup_right hw)]
    by_cases hv0 : v = 0
    · have hw0 : w ≠ 0 := fun hw0 => h0 (by rw [hv0, hw0]; exact map_zero τ)
      simpa [hv0, hB] using hN' w hw hw0
    · by_cases hw0 : w = 0
      · simpa [hw0, hB'] using hN v hv hv0
      · exact add_neg (hN v hv hv0) (hN' w hw hw0)

end Index

section Morse

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {V P : Set E} {f : E → ℝ} {i : E → ℕ} {g : E → F} {g' : F → E}

/-- The function `f` has on the submanifold `V` the critical points `P`, finitely many; they are
critical in the whole space, and not degenerate on `V`, with the indices `i`. -/
structure IsMorseOn (V : Set E) (f : E → ℝ) (P : Set E) (i : E → ℕ) : Prop where
  contDiff : ContDiff ℝ ∞ f
  finite : P.Finite
  subset : P ⊆ V
  mem_of_forall : ∀ y ∈ V, (∀ v ∈ tangentConeAt ℝ V y, fderiv ℝ f y v = 0) → y ∈ P
  fderiv_eq_zero : ∀ p ∈ P, fderiv ℝ f p = 0
  hasIndex : ∀ p ∈ P, HasIndex (fun v => fderiv ℝ (fderiv ℝ f) p v v)
    (Submodule.span ℝ (tangentConeAt ℝ V p)) (i p)

/-- The tangent spaces of an image. -/
theorem span_tangentConeAt_image (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g')
    (h : ∀ y ∈ V, g' (g y) = y) {y : E} (hy : y ∈ V) :
    Submodule.span ℝ (tangentConeAt ℝ (g '' V) (g y)) =
      (Submodule.span ℝ (tangentConeAt ℝ V y)).map (fderiv ℝ g y : E →ₗ[ℝ] F) ∧
    ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ V y), fderiv ℝ g' (g y) (fderiv ℝ g y v) = v := by
  have h1 : HasFDerivWithinAt g (fderiv ℝ g y) V y :=
    (hg.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt
  have h2 : HasFDerivWithinAt g' (fderiv ℝ g' (g y)) (g '' V) (g y) :=
    (hg'.differentiable (by simp) (g y)).hasFDerivAt.hasFDerivWithinAt
  have h3 : g' '' (g '' V) = V := by
    rw [image_image]
    exact (image_congr h).trans (image_id' V)
  have e1 : ∀ v ∈ tangentConeAt ℝ V y, fderiv ℝ g' (g y) (fderiv ℝ g y v) = v :=
    ((h2.comp y h1 (mapsTo_image g V)).congr (fun x hx => (h x hx).symm) (h y hy).symm).unique_on
      (hasFDerivWithinAt_id y V)
  have e2 : ∀ w ∈ tangentConeAt ℝ (g '' V) (g y), fderiv ℝ g y (fderiv ℝ g' (g y) w) = w := by
    have h4 : HasFDerivWithinAt g (fderiv ℝ g y) V (g' (g y)) := by rwa [h y hy]
    refine ((h4.comp (g y) h2 fun z hz => ?_).congr (f₁ := id) ?_ ?_).unique_on
      (hasFDerivWithinAt_id (g y) (g '' V))
    · exact h3 ▸ mem_image_of_mem g' hz
    · rintro _ ⟨x, hx, rfl⟩
      exact congrArg g (h x hx).symm
    · exact congrArg g (h y hy).symm
  refine ⟨le_antisymm (Submodule.span_le.2 fun w hw => ?_) ?_, fun v hv => ?_⟩
  · have h4 := h2.mapsTo_tangent_cone hw
    rw [h3, h y hy] at h4
    exact ⟨_, Submodule.subset_span h4, e2 w hw⟩
  · rw [Submodule.map_span]
    exact Submodule.span_mono (image_subset_iff.2 h1.mapsTo_tangent_cone)
  · exact LinearMap.eqOn_span' (f := (fderiv ℝ g' (g y) ∘L fderiv ℝ g y : E →ₗ[ℝ] E))
      (g := LinearMap.id) e1 hv

/-- A Morse function is carried along by smooth maps. -/
theorem IsMorseOn.image (hf : IsMorseOn V f P i) (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g')
    (h : ∀ y ∈ V, g' (g y) = y) :
    IsMorseOn (g '' V) (f ∘ g') (g '' P) (i ∘ g') := by
  have hgd : ∀ y, HasFDerivAt g' (fderiv ℝ g' y) y := fun y =>
    (hg'.differentiable (by simp) y).hasFDerivAt
  have hfd : ∀ y, HasFDerivAt f (fderiv ℝ f y) y := fun y =>
    (hf.contDiff.differentiable (by simp) y).hasFDerivAt
  have hd : ∀ z, fderiv ℝ (f ∘ g') z = (fderiv ℝ f (g' z)).comp (fderiv ℝ g' z) := fun z =>
    ((hfd (g' z)).comp z (hgd z)).fderiv
  refine ⟨hf.contDiff.comp hg', hf.finite.image g, image_mono hf.subset, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩ h1
    refine ⟨y, hf.mem_of_forall y hy fun v hv => ?_, rfl⟩
    have h2 := h1 (fderiv ℝ g y v) (((hg.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt
      (s := V)).mapsTo_tangent_cone hv)
    rwa [hd, ContinuousLinearMap.comp_apply,
      (span_tangentConeAt_image hg hg' h hy).2 v (Submodule.subset_span hv), h y hy] at h2
  · rintro _ ⟨p, hp, rfl⟩
    rw [hd, h p (hf.subset hp), hf.fderiv_eq_zero p hp, ContinuousLinearMap.zero_comp]
  · rintro _ ⟨p, hp, rfl⟩
    have hpV := hf.subset hp
    obtain ⟨A, N, hAN, hN, hA, hN'⟩ := hf.hasIndex p hp
    obtain ⟨h1, h2⟩ := span_tangentConeAt_image hg hg' h hpV
    have h3 : ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ V p),
        fderiv ℝ (fderiv ℝ (f ∘ g')) (g p) (fderiv ℝ g p v) (fderiv ℝ g p v) =
          fderiv ℝ (fderiv ℝ f) p v v := fun v hv => by
      have h4 : HasFDerivAt (fun z => fderiv ℝ f (g' z))
          ((fderiv ℝ (fderiv ℝ f) (g' (g p))).comp (fderiv ℝ g' (g p))) (g p) :=
        ((hf.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
          (g' (g p))).hasFDerivAt.comp (g p) (hgd (g p))
      have h5 := h4.clm_comp ((hg'.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
        (g p)).hasFDerivAt
      rw [funext hd, h5.fderiv]
      simp [h p hpV, hf.fderiv_eq_zero p hp, h2 v hv]
    have hAV : A ≤ Submodule.span ℝ (tangentConeAt ℝ V p) := hAN ▸ le_sup_left
    have hNV : N ≤ Submodule.span ℝ (tangentConeAt ℝ V p) := hAN ▸ le_sup_right
    refine ⟨A.map (fderiv ℝ g p : E →ₗ[ℝ] F), N.map (fderiv ℝ g p : E →ₗ[ℝ] F), ?_, ?_, ?_, ?_⟩
    · rw [← Submodule.map_sup, hAN, h1]
    · rw [comp_apply, h p hpV, ← hN, ← LinearMap.range_domRestrict]
      refine LinearMap.finrank_range_of_inj fun v w hvw => Subtype.ext ?_
      rw [← h2 v (hNV v.2), ← h2 w (hNV w.2)]
      exact congrArg _ hvw
    · rintro _ ⟨v, hv, rfl⟩ h0
      exact (hA v hv fun h => h0 (by simp [h])).trans_eq (h3 v (hAV hv)).symm
    · rintro _ ⟨v, hv, rfl⟩ h0
      exact (h3 v (hNV hv)).trans_lt (hN' v hv fun h => h0 (by simp [h]))

/-- Positive multiples of a Morse function. -/
theorem IsMorseOn.const_smul (hf : IsMorseOn V f P i) {c : ℝ} (hc : 0 < c) :
    IsMorseOn V (c • f) P i := by
  have hd : fderiv ℝ (c • f) = c • fderiv ℝ f := funext fun y =>
    fderiv_const_smul (hf.contDiff.differentiable (by simp) y) c
  have hd' : fderiv ℝ (c • fderiv ℝ f) = c • fderiv ℝ (fderiv ℝ f) := funext fun y =>
    fderiv_const_smul ((hf.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y) c
  refine ⟨contDiff_const.smul hf.contDiff, hf.finite, hf.subset, fun y hy h =>
    hf.mem_of_forall y hy fun v hv => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have h1 := h v hv
    rw [hd] at h1
    exact (mul_eq_zero.1 h1).resolve_left hc.ne'
  · rw [hd, Pi.smul_apply, hf.fderiv_eq_zero p hp, smul_zero]
  · obtain ⟨A, N, hAN, hN, hA, hN'⟩ := hf.hasIndex p hp
    rw [hd, hd']
    exact ⟨A, N, hAN, hN, fun v hv h => mul_pos hc (hA v hv h),
      fun v hv h => mul_neg_of_pos_of_neg hc (hN' v hv h)⟩

/-- **Lagrange multipliers.** A function is changed off the submanifold so that its critical points
on the submanifold are critical in the whole space. -/
theorem exists_isMorseOn [FiniteDimensional ℝ E] (hf : ContDiff ℝ ∞ f) (hP : P.Finite) (hPV : P ⊆ V)
    (hreg : ∀ y ∈ V, (∀ v ∈ tangentConeAt ℝ V y, fderiv ℝ f y v = 0) → y ∈ P)
    (hloc : ∀ p ∈ P, ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
      (∀ᶠ y in 𝓝 p, y ∈ V → g y = f y) ∧ fderiv ℝ g p = 0 ∧
      HasIndex (fun v => fderiv ℝ (fderiv ℝ g) p v v) (Submodule.span ℝ (tangentConeAt ℝ V p))
        (i p)) :
    ∃ f', IsMorseOn V f' P i ∧ EqOn f' f V ∧ ∃ K, IsCompact K ∧ ∀ y ∉ K, f' =ᶠ[𝓝 y] f := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  choose! g hg hgV hg0 hgi using hloc
  have hχ : ∀ p ∈ P, ∃ χ : ContDiffBump p, ∀ y ∈ Metric.closedBall p χ.rOut,
      (y ∈ P → y = p) ∧ (y ∈ V → g p y = f y) := fun p hp => by
    have h0 : ∀ᶠ y in 𝓝 p, y ∉ P \ {p} :=
      (hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 (h0.and (hgV p hp))
    refine ⟨⟨δ / 4, δ / 2, by positivity, by linarith⟩, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := h y (Metric.closedBall_subset_ball (half_lt_self hδ) hy)
    exact ⟨fun h3 => not_not.1 fun h4 => h1 ⟨h3, h4⟩, h2⟩
  choose! χ hχ using hχ
  let f' : E → ℝ := fun y => f y + ∑ p ∈ hP.toFinset, χ p y * (g p y - f y)
  have hf' : ContDiff ℝ ∞ f' := hf.add (ContDiff.sum fun p hp =>
    (χ p).contDiff.mul ((hg p (hP.mem_toFinset.1 hp)).sub hf))
  have hV : EqOn f' f V := fun y hy => by
    refine add_eq_left.2 (Finset.sum_eq_zero fun p hp => ?_)
    by_cases h : y ∈ Metric.closedBall p (χ p).rOut
    · rw [(hχ p (hP.mem_toFinset.1 hp) y h).2 hy, sub_self, mul_zero]
    · rw [(χ p).zero_of_le_dist (not_le.1 h).le, zero_mul]
  have h0 : ∀ p y, y ∉ Metric.closedBall p (χ p).rOut → ∀ᶠ z in 𝓝 y, χ p z = 0 := fun p y h =>
    notMem_tsupport_iff_eventuallyEq.1 (by rwa [(χ p).tsupport_eq])
  have hgf : ∀ p ∈ P, f' =ᶠ[𝓝 p] g p := fun p hp => by
    filter_upwards [(χ p).eventuallyEq_one, hP.eventually_all.2 fun q hq =>
      eventually_imp_distrib_left.2 fun h : q ≠ p => h0 q p fun h1 =>
        h ((hχ q hq p h1).1 hp).symm] with y hy hy'
    have h1 : ∑ q ∈ hP.toFinset, χ q y * (g q y - f y) = χ p y * (g p y - f y) :=
      Finset.sum_eq_single_of_mem p (hP.mem_toFinset.2 hp) fun q hq h => by
        rw [hy' q (hP.mem_toFinset.1 hq) h, zero_mul]
    change f y + _ = _
    rw [h1, hy, Pi.one_apply, one_mul, add_sub_cancel]
  refine ⟨f', ⟨hf', hP, hPV, fun y hy h => hreg y hy fun v hv => ?_, fun p hp => ?_,
    fun p hp => ?_⟩, hV, ⋃ p ∈ P, Metric.closedBall p (χ p).rOut,
    hP.isCompact_biUnion fun p _ => isCompact_closedBall _ _, fun y hy => ?_⟩
  · rw [← h v hv]
    exact (((hf.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt).congr hV
      (hV hy)).unique_on (hf'.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt hv
  · rw [(hgf p hp).fderiv_eq, hg0 p hp]
  · rw [(hgf p hp).fderiv.fderiv_eq]
    exact hgi p hp
  · rw [mem_iUnion₂] at hy
    push Not at hy
    filter_upwards [hP.eventually_all.2 fun p hp => h0 p y (hy p hp)] with z hz
    refine add_eq_left.2 (Finset.sum_eq_zero fun p hp => ?_)
    rw [hz p (hP.mem_toFinset.1 hp), zero_mul]

end Morse

end SymplecticKhovanov
