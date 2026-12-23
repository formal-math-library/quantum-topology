/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.SpectralFamily

/-!
# Functions on a compact group with operators as values

A compact metrisable group acts by translations on the square integrable functions with values in
a Hilbert space of infinite dimension, which form a space isometric to it.  The product of the
space with these functions is again a space of such functions, and on it act, pointwise, the
continuous families of operators on the group, which the translations move.

## Main results

* `FurtherProofs.PushForward.exists_regular`: the translations and the pointwise operators.
-/

open Set MeasureTheory KTheory KTheory.L2Group
open scoped Topology

noncomputable section

namespace FurtherProofs.PushForward

variable {K G : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G]

/-- **Translations and pointwise operators.** -/
theorem exists_regular (hK : ¬ FiniteDimensional ℂ K) {T : K →ₗ[ℂ] K →ₗ[ℂ] K}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (range fun q : K × K => T q.1 q.2)).topologicalClosure = ⊤)
    {θ : unitary (K →L[ℂ] K) × unitary (K →L[ℂ] K) →* unitary (K →L[ℂ] K)}
    (hθ : ∀ u v x y, (θ (u, v)).1 (T x y) = T (u.1 x) (v.1 y)) :
    ∃ (R : G →* unitary (K →L[ℂ] K)) (T' : K →ₗ[ℂ] K →ₗ[ℂ] K)
      (O : (G → unitary (K →L[ℂ] K)) → unitary (K →L[ℂ] K)),
      (∀ v, Continuous fun g => (R g).1 v) ∧
      (∀ v v' w w', inner ℂ (T' v w) (T' v' w') = inner ℂ v v' * inner ℂ w w') ∧
      (Submodule.span ℂ (range fun q : K × K => T' q.1 q.2)).topologicalClosure = ⊤ ∧
      (∀ θ' : unitary (K →L[ℂ] K) × unitary (K →L[ℂ] K) →* unitary (K →L[ℂ] K),
        (∀ u v x y, (θ' (u, v)).1 (T' x y) = T' (u.1 x) (v.1 y)) →
        ∀ U, IsStrongOn U univ → (∀ m m', O (fun h => θ (m, 1) * U h * θ (m', 1)) =
            θ' (m, 1) * O U * θ' (m', 1)) ∧
          ∀ g, θ' (1, R g) * O U = O (fun h => U (g⁻¹ * h)) * θ' (1, R g)) ∧
      ∀ {Z : Type} [TopologicalSpace Z] (U : Z → G → unitary (K →L[ℂ] K)) (s : Set Z),
        IsStrongOn (fun q : Z × G => U q.1 q.2) (s ×ˢ univ) → IsStrongOn (fun z => O (U z)) s := by
  classical
  borelize G
  let μ : Measure G := Measure.haarMeasure ⊤
  have hμ : IsProbabilityMeasure μ :=
    ⟨by simpa [μ] using Measure.haarMeasure_self (G := G) (K₀ := ⊤)⟩
  obtain ⟨J⟩ := exists_equiv_Lp μ hK
  let c : C(G, K) → K := fun φ => J (ofContinuous μ φ)
  let e : (Lp K 2 μ ≃ₗᵢ[ℂ] Lp K 2 μ) → unitary (K →L[ℂ] K) := fun W =>
    Unitary.linearIsometryEquiv.symm (J.symm.trans (W.trans J))
  have he : ∀ W x, (e W).1 (J x) = J (W x) := fun W x => by
    change J (W (J.symm (J x))) = _
    rw [J.symm_apply_apply]
  have hcd : DenseRange c := J.surjective.denseRange.comp (denseRange_ofContinuous μ)
    J.continuous
  have hext : ∀ {A C : unitary (K →L[ℂ] K)}, (∀ φ, A.1 (c φ) = C.1 (c φ)) → A = C := fun {A C} h =>
    Subtype.ext (ContinuousLinearMap.ext fun v => congrFun
      (hcd.equalizer A.1.continuous C.1.continuous (funext h)) v)
  have hU₀ : ∀ {U : G → unitary (K →L[ℂ] K)}, IsStrongOn U univ →
      ∀ v, Continuous fun h => (U h).1 v := fun h v => continuousOn_univ.1 (h v)
  let O : (G → unitary (K →L[ℂ] K)) → unitary (K →L[ℂ] K) := fun U =>
    if hU : IsStrongOn U univ then e (pointwise μ U (hU₀ hU)) else 1
  have hO : ∀ U (hU : IsStrongOn U univ) φ, (O U).1 (c φ) = c (applyMap U (hU₀ hU) φ) :=
    fun U hU φ => by
      simp only [O, dif_pos hU]
      exact (he _ _).trans (congrArg J (pointwise_ofContinuous μ U (hU₀ hU) φ))
  have hts : ∀ g, Function.Surjective (translate μ g : Lp K 2 μ →ₗᵢ[ℂ] Lp K 2 μ) := fun g =>
    LinearIsometry.surjective_of_dense _ _ (span_ofContinuous μ) fun φ =>
      ⟨ofContinuous μ (translateMap g⁻¹ φ), (translate_ofContinuous μ g _).trans
        (congrArg _ (ContinuousMap.ext fun k => by simp))⟩
  let R₀ : G → unitary (K →L[ℂ] K) := fun g => e (LinearIsometryEquiv.ofSurjective _ (hts g))
  have hR₀ : ∀ g φ, (R₀ g).1 (c φ) = c (translateMap g φ) := fun g φ =>
    (he _ _).trans (congrArg J (translate_ofContinuous μ g φ))
  let R : G →* unitary (K →L[ℂ] K) := MonoidHom.mk' R₀ fun g h => hext fun φ => by
    change _ = (R₀ g).1 ((R₀ h).1 (c φ))
    rw [hR₀, hR₀, hR₀]
    exact congrArg c (ContinuousMap.ext fun k => by simp [mul_assoc])
  let B : K →L[ℂ] K →L[ℂ] K := T.mkContinuous₂ 1 fun x y => by
    rw [one_mul]
    exact (norm_tensor_eq hT x y).le
  let T' : K →ₗ[ℂ] K →ₗ[ℂ] K := ((B.compLpₗ₂ 2 μ).compl₂ J.symm.toLinearMap).compr₂ J.toLinearMap
  let b : K → C(G, K) → C(G, K) := fun x φ =>
    ⟨fun h => B x (φ h), (B x).continuous.comp φ.continuous⟩
  have hT'c : ∀ x φ, T' x (c φ) = c (b x φ) := by
    intro x φ
    refine congrArg J (Lp.ext ?_)
    change ((B x).compLp (J.symm (J (ofContinuous μ φ))) : Lp K 2 μ) =ᵐ[μ] _
    rw [J.symm_apply_apply]
    filter_upwards [ContinuousLinearMap.coeFn_compLp (B x) (ofContinuous μ φ),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ φ,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (b x φ)] with h h₁ h₂ h₃
    exact h₁.trans ((congrArg (B x) h₂).trans h₃.symm)
  have hT'v : ∀ v, Continuous (T' v) := fun v =>
    J.continuous.comp (((B v).compLpL 2 μ).continuous.comp J.symm.continuous)
  have hbs : ∀ x (f : C(G, ℂ)) y, b x (smulConst f y) = smulConst f (T x y) := fun x f y =>
    ContinuousMap.ext fun h => map_smul (B x) (f h) y
  have hS : (Submodule.span ℂ (range fun q : C(G, ℂ) × K × K =>
      c (smulConst q.1 (T q.2.1 q.2.2)))).topologicalClosure = ⊤ := by
    refine Submodule.dense_iff_topologicalClosure_eq_top.1 ((J.surjective.denseRange.dense_image
      J.continuous (Submodule.dense_iff_topologicalClosure_eq_top.2
        (span_ofContinuous_smul μ (v := fun q : K × K => T q.1 q.2) hd))).mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    refine (Submodule.span_le (p := (Submodule.span ℂ (range fun q : C(G, ℂ) × K × K =>
      c (smulConst q.1 (T q.2.1 q.2.2)))).comap J.toLinearMap)).2 ?_ hx
    rintro _ ⟨q, rfl⟩
    exact Submodule.subset_span ⟨q, rfl⟩
  have hext' : ∀ {A C : unitary (K →L[ℂ] K)},
      (∀ f x y, A.1 (T' x (c (smulConst f y))) = C.1 (T' x (c (smulConst f y)))) → A = C :=
    fun {A C} h => Subtype.ext (ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.2 hS) (forall_mem_range.2 fun q => by
        rw [← hbs, ← hT'c]
        exact h _ _ _))
  refine ⟨R, T', O, fun v => ?_, fun v v' w w' => ?_, ?_, fun θ' hθ' U hU => ⟨fun m m' => ?_,
    fun g => ?_⟩, fun U s hU => ?_⟩
  · refine continuousOn_univ.1 (isStrongOn_of_dense (u := R) (s := univ) (S := range c)
      (Submodule.dense_iff_topologicalClosure_eq_top.1 (hcd.mono Submodule.subset_span))
      (forall_mem_range.2 fun φ => ?_) v)
    have h : Continuous fun g => translateMap g φ :=
      ContinuousMap.continuous_of_continuous_uncurry _
        (φ.continuous.comp (continuous_fst.inv.mul continuous_snd))
    exact ((J.continuous.comp ((ofContinuous μ).continuous.comp h)).congr fun g =>
      (hR₀ g φ).symm).continuousOn
  · refine hcd.induction_on₂ (p := fun w w' => inner ℂ (T' v w) (T' v' w') =
      inner ℂ v v' * inner ℂ w w') ?_ (fun φ φ' => ?_) w w'
    · exact isClosed_eq (((hT'v v).comp continuous_fst).inner ((hT'v v').comp continuous_snd))
        (continuous_const.mul (continuous_fst.inner continuous_snd))
    · rw [hT'c, hT'c, J.inner_map_map, J.inner_map_map, inner_ofContinuous, inner_ofContinuous,
        ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun h => hT _ _ _ _)
  · refine Submodule.dense_iff_topologicalClosure_eq_top.1
      ((Submodule.dense_iff_topologicalClosure_eq_top.2 hS).mono (Submodule.span_mono ?_))
    rintro _ ⟨q, rfl⟩
    exact ⟨(q.2.1, c (smulConst q.1 q.2.2)), (hT'c _ _).trans (congrArg c (hbs _ _ _))⟩
  · have hm : ∀ m, IsStrongOn (fun _ : G => θ (m, 1)) univ := fun m => isStrongOn_const _ _
    have h' : ∀ m, θ' (m, 1) = O fun _ => θ (m, 1) := fun m => hext' fun f x y => by
      rw [hθ', hT'c, hO _ (hm m)]
      refine (hT'c _ _).trans (congrArg c (ContinuousMap.ext fun h => ?_))
      exact (hθ m 1 x (f h • y)).symm
    rw [h', h']
    refine hext fun φ => ?_
    change _ = (O fun _ => θ (m, 1)).1 ((O U).1 ((O fun _ => θ (m', 1)).1 (c φ)))
    rw [hO _ (hm m'), hO U hU, hO _ (hm m), hO _ (((hm m).mul hU).mul (hm m'))]
    rfl
  · have h' : θ' (1, R g) = R g := hext' fun f x y => by
      rw [hθ', hT'c]
      refine (congrArg (T' x) (hR₀ g _)).trans ((hT'c _ _).trans ?_)
      exact (hR₀ g (b x (smulConst f y))).symm
    have hg : IsStrongOn (fun h => U (g⁻¹ * h)) univ :=
      hU.comp (continuous_const.mul continuous_id).continuousOn (mapsTo_univ _ _)
    rw [h']
    refine hext fun φ => ?_
    change (R₀ g).1 ((O U).1 (c φ)) = (O fun h => U (g⁻¹ * h)).1 ((R₀ g).1 (c φ))
    rw [hO U hU, hR₀, hR₀, hO _ hg]
    rfl
  · intro v
    have hz : ∀ z : s, IsStrongOn (U z) univ := fun z =>
      hU.comp (g := fun h : G => (z.1, h)) (by fun_prop) fun h _ => ⟨z.2, trivial⟩
    rw [continuousOn_iff_continuous_domRestrict]
    refine (J.continuous.comp (continuous_pointwise μ (fun z : s => U z)
      (fun w => continuousOn_univ.1 ((hU w).comp (f := fun q : s × G => (q.1.1, q.2)) (by fun_prop)
        fun q _ => ⟨q.1.2, trivial⟩)) (J.symm v))).congr fun z => ?_
    simp only [Set.domRestrict_apply, O, dif_pos (hz z)]
    rfl

end FurtherProofs.PushForward
