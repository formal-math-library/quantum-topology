/-
Operators with a cylindrical end and their formal adjoints.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.FarBound

/-!
# Formal adjoints on a cylindrical end

Let `D` and `D'` be formally adjoint operators on a manifold with a cylindrical end.  If `D` is
`d/dt + T` on the products of functions of the time with smooth functions on the slices, then it is
`d/dt + T` on the end in the weak sense, and `-D'` is `d/dt - T`.

## Main results

* `FurtherProofs.PropertyP.IsSliceOperator.adjoint`: adjoints of operators on the slices.
* `FurtherProofs.PropertyP.isEndOperator_of_products`: the criterion, with the formal adjoint.
-/

open Filter Topology InnerProductSpace Set
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

open SpectralFlow FarTopology.InstantonClosed

variable {X 𝓗 𝓔 𝓔' 𝓕 𝓖 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
  [NormedAddCommGroup 𝓔] [NormedSpace ℝ 𝓔] [NormedAddCommGroup 𝓔'] [NormedSpace ℝ 𝓔']
  [NormedAddCommGroup 𝓕] [InnerProductSpace ℝ 𝓕] [NormedAddCommGroup 𝓖] [InnerProductSpace ℝ 𝓖]
  {b : 𝓗 →ₗ[ℝ] HalfLineL2 →ₗ[ℝ] 𝓕} {b' : 𝓗 →ₗ[ℝ] HalfLineL2 →ₗ[ℝ] 𝓖}
  {j T : X →L[ℝ] 𝓗} {i : 𝓔 →L[ℝ] 𝓕} {i' : 𝓔' →L[ℝ] 𝓖} {D : 𝓔 →L[ℝ] 𝓖} {D' : 𝓔' →L[ℝ] 𝓕}
  {K : 𝓗 →L[ℝ] 𝓗} {B : 𝓕 →L[ℝ] 𝓖}

/-- The negative operator has compact resolvent. -/
theorem compactResolvent_neg (hT : CompactResolvent j T) : CompactResolvent j (-T) where
  isCompactOperator := hT.isCompactOperator
  injective := hT.injective
  symm a b := by
    rw [_root_.neg_apply, _root_.neg_apply, inner_neg_left, inner_neg_right, hT.symm]
  exists_bijective := by
    obtain ⟨c, hc⟩ := hT.exists_bijective
    refine ⟨-c, ?_⟩
    have h1 : -T - (-c) • j = -(T - c • j) := by module
    rw [h1]
    exact (Equiv.neg 𝓗).bijective.comp hc

/-- An operator on the slices is added. -/
theorem IsEndOperator.add_sliceOperator (hD : IsEndOperator b b' j T i D)
    (hB : IsSliceOperator b b' K B) : IsEndOperator b b' j (perturbed j T K) i (D + B ∘L i) :=
  fun a h u => by
    have h1 : ⟪b' (j a) (halfLineToLp h), B (i u)⟫ = ⟪b (K (j a)) (halfLineToLp h), i u⟫ :=
      hB.inner_eq _ _ _
    show ⟪_, D u + B (i u)⟫ = ⟪b (T a + K (j a)) _ - _, _⟫
    rw [inner_add_right, hD, h1, map_add, LinearMap.add_apply, ← inner_add_left]
    congr 1
    abel

theorem IsEndOperator.neg_add_sliceOperator (hD : IsEndOperator b b' j (-T) i (-D))
    (hB : IsSliceOperator b b' K B) :
    IsEndOperator b b' j (-perturbed j T K) i (-(D + B ∘L i)) := fun a h u => by
  have h1 : ⟪b' (j a) (halfLineToLp h), B (i u)⟫ = ⟪b (K (j a)) (halfLineToLp h), i u⟫ :=
    hB.inner_eq _ _ _
  have h2 : ⟪_, -D u⟫ = ⟪b (-T a) _ - _, _⟫ := hD a h u
  show ⟪_, -(D u + B (i u))⟫ = ⟪b (-(T a + K (j a))) _ - _, _⟫
  rw [neg_add, inner_add_right, h2, inner_neg_right, h1, neg_add, map_add, LinearMap.add_apply,
    map_neg _ (K (j a)), LinearMap.neg_apply, ← inner_neg_left, ← inner_add_left]
  congr 1
  abel

/-- The operator on products. -/
theorem IsSliceOperator.apply_eq (hB : IsSliceOperator b b' K B) (hb : IsProductMap b)
    (hb' : IsProductMap b') (v : 𝓗) (f : HalfLineL2) : B (b v f) = b' (K v) f := by
  have h1 : ∀ w g, ⟪b' w g, B (b v f) - b' (K v) f⟫ = 0 := fun w g => by
    rw [inner_sub_right, hB.inner_eq, hb, hb', hB.symm w v, sub_self]
  refine sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 ?_)
  rw [inner_sub_right, hB.eq_zero _ _ h1, real_inner_comm, h1, sub_self]

/-- The adjoint is the same operator on the slices. -/
theorem IsSliceOperator.adjoint [CompleteSpace 𝓕] [CompleteSpace 𝓖]
    (hB : IsSliceOperator b b' K B) (hb : IsProductMap b) (hb' : IsProductMap b') :
    IsSliceOperator b' b K (ContinuousLinearMap.adjoint B) where
  symm := hB.symm
  inner_eq v f w := by
    rw [ContinuousLinearMap.adjoint_inner_right, hB.apply_eq hb hb']
  eq_zero z w hz := by
    have h1 : ⟪B z, B z⟫ = 0 := hB.eq_zero _ z fun v f => by rw [hB.inner_eq, hz]
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_zero.1 h1, inner_zero_left]

/-- Products are continuous in each factor. -/
theorem IsProductMap.continuous_left (hb : IsProductMap b) (f : HalfLineL2) :
    Continuous fun v => b v f :=
  AddMonoidHomClass.continuous_of_bound (b.flip f) ‖f‖ fun v => by
    rw [LinearMap.flip_apply, hb.norm_apply, mul_comm]

theorem IsProductMap.continuous_right (hb : IsProductMap b) (v : 𝓗) : Continuous (b v) :=
  AddMonoidHomClass.continuous_of_bound (b v) ‖v‖ fun f => (hb.norm_apply v f).le

/-- Test functions are dense on the half line. -/
theorem denseRange_halfLineToLp : DenseRange halfLineToLp :=
  (denseRange_halfLineStep one_pos).mono (by
    rintro _ ⟨h, rfl⟩
    exact ⟨_, rfl⟩)

/-- The values of the domain are dense. -/
theorem denseRange_of_compactResolvent (hT : CompactResolvent j T) [CompleteSpace 𝓗] :
    DenseRange j := by
  obtain ⟨c, hc⟩ := hT.exists_bijective
  rw [DenseRange, ← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range,
    Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro z hz
  obtain ⟨x, rfl⟩ := hc.2 z
  have h1 : ∀ a, ⟪(T - c • j) a, j x⟫ = 0 := fun a => by
    have h2 : ⟪j a, (T - c • j) x⟫ = 0 := hz _ ⟨a, rfl⟩
    simp only [_root_.sub_apply, _root_.smul_apply, inner_sub_right, inner_sub_left,
      real_inner_smul_left, real_inner_smul_right, hT.symm] at h2 ⊢
    exact h2
  obtain ⟨a, ha⟩ := hc.2 (j x)
  have h2 := h1 a
  rw [ha] at h2
  rw [hT.injective ((inner_self_eq_zero.1 h2).trans (map_zero j).symm), map_zero]

/-- **Operators which are `d/dt + T` on products.**  The operators `D` and `D'` are formally
adjoint, `D` is `d/dt + T` on the products of test functions with the elements of a dense set `S`,
and `D'` preserves the functions on the end. -/
theorem isEndOperator_of_products [CompleteSpace 𝓗] (hT : CompactResolvent j T)
    (hb : IsProductMap b) (hb' : IsProductMap b') {S : Set X} (hS : Dense S)
    (hD : ∀ u w, ⟪D u, i' w⟫ = ⟪i u, D' w⟫)
    (h : ∀ a ∈ S, ∀ h, ∃ u, i u = b (j a) (halfLineToLp h) ∧
      D u = b' (j a) (halfLineToLp (halfLineDeriv h)) + b' (T a) (halfLineToLp h))
    (h' : ∀ a ∈ S, ∀ h, ∃ w, i' w = b' (j a) (halfLineToLp h) ∧
      ∀ z, (∀ v f, ⟪b v f, z⟫ = 0) → ⟪z, D' w⟫ = 0) :
    IsEndOperator b b' j T i D ∧ IsEndOperator b' b j (-T) i' (-D') := by
  have h1 : ∀ a h w, ⟪b (j a) (halfLineToLp h), D' w⟫ =
      ⟪b' (j a) (halfLineToLp (halfLineDeriv h)) + b' (T a) (halfLineToLp h), i' w⟫ := by
    intro a k w
    refine hS.induction (P := fun a => ⟪b (j a) (halfLineToLp k), D' w⟫ =
      ⟪b' (j a) (halfLineToLp (halfLineDeriv k)) + b' (T a) (halfLineToLp k), i' w⟫) ?_ ?_ a
    · intro a ha
      obtain ⟨u, hu, hu'⟩ := h a ha k
      rw [← hu, ← hu', hD]
    · exact isClosed_eq (((hb.continuous_left _).comp j.continuous).inner continuous_const)
        ((((hb'.continuous_left _).comp j.continuous).add
          ((hb'.continuous_left _).comp T.continuous)).inner continuous_const)
  refine ⟨fun a k u => ?_, fun a k w => ?_⟩
  · refine hS.induction (P := fun a => ⟪b' (j a) (halfLineToLp k), D u⟫ =
      ⟪b (T a) (halfLineToLp k) - b (j a) (halfLineToLp (halfLineDeriv k)), i u⟫) ?_ ?_ a
    · intro a ha
      obtain ⟨w, hw, hw'⟩ := h' a ha k
      have h2 : D' w = b (T a) (halfLineToLp k) - b (j a) (halfLineToLp (halfLineDeriv k)) := by
        set y := b (T a) (halfLineToLp k) - b (j a) (halfLineToLp (halfLineDeriv k))
        have h3 : ∀ c l, ⟪b (j c) (halfLineToLp l), D' w - y⟫ = 0 := fun c l => by
          rw [inner_sub_right, h1, hw, inner_add_left, inner_sub_right, hb', hb', hb, hb, hT.symm,
            inner_halfLineDeriv]
          ring
        have h4 : ∀ v f, ⟪b v f, D' w - y⟫ = 0 := fun v f => by
          refine (denseRange_of_compactResolvent hT).induction_on
            (p := fun v => ⟪b v f, D' w - y⟫ = 0) v
            (isClosed_eq ((hb.continuous_left f).inner continuous_const) continuous_const)
            fun c => ?_
          exact denseRange_halfLineToLp.induction_on
            (p := fun f => ⟪b (j c) f, D' w - y⟫ = 0) f
            (isClosed_eq ((hb.continuous_right _).inner continuous_const) continuous_const) (h3 c)
        have h5 : ⟪y, D' w - y⟫ = 0 :=
          (inner_sub_left _ _ _).trans (by rw [h4, h4, sub_zero])
        refine sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 ?_)
        rw [inner_sub_right, hw' _ h4, real_inner_comm, h5, sub_zero]
      rw [← hw, ← h2, real_inner_comm, hD, real_inner_comm]
    · exact isClosed_eq (((hb'.continuous_left _).comp j.continuous).inner continuous_const)
        ((((hb.continuous_left _).comp T.continuous).sub
          ((hb.continuous_left _).comp j.continuous)).inner continuous_const)
  · show ⟪b (j a) (halfLineToLp k), -D' w⟫ = ⟪b' (-T a) (halfLineToLp k) - _, i' w⟫
    rw [inner_neg_right, h1, map_neg, LinearMap.neg_apply, ← inner_neg_left]
    congr 1
    abel

end FurtherProofs.PropertyP
