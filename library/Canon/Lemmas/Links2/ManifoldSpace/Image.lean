import Canon.Lemmas.Links2.ManifoldSpace.Family

/-!
# Images of a continuous family of submanifolds

A continuous family of submanifolds of a vector space is mapped to a larger space by an injective
linear map. The images are a continuous family.

## Main results

* `Published2.ManifoldSpace.IsContinuousFamily.image`: images of a family of submanifolds.
* `Published2.ManifoldSpace.IsStructuredFamily.image`: images of a family with structures.
-/

open Set Filter HigherBord Module
open scoped ContDiff Topology

namespace Published2.ManifoldSpace

variable {P V V' Y Y' : Type*} [TopologicalSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [TopologicalSpace Y] [TopologicalSpace Y'] {n : ℕ∞}
  {d : ℕ}

omit [TopologicalSpace P] in
theorem hasFDerivAt_image {p : P} {x : V} {c e : ℕ} {F : P → V → Fin c → ℝ}
    (h : ∀ p, ContDiff ℝ ∞ (F p)) {f : V →L[ℝ] V'} {A : V' →L[ℝ] V} (hA : ∀ v, A (f v) = v)
    {B : V' →L[ℝ] Fin e → ℝ} (Φ : ((Fin c → ℝ) × (Fin e → ℝ)) ≃L[ℝ] (Fin (c + e) → ℝ)) :
    HasFDerivAt (fun y => Φ (F p (A y), B y))
      ((Φ : ((Fin c → ℝ) × (Fin e → ℝ)) →L[ℝ] (Fin (c + e) → ℝ)) ∘L
        ((fderiv ℝ (F p) x ∘L A).prod B)) (f x) := by
  have h1 : HasFDerivAt (F p) (fderiv ℝ (F p) x) (A (f x)) := by
    rw [hA]
    exact ((h p).differentiable (by simp) x).hasFDerivAt
  exact Φ.hasFDerivAt.comp _ ((h1.comp _ A.hasFDerivAt).prodMk B.hasFDerivAt)

/-- Equations for the images of the members of a family under a linear map `f`: the old equations in
the coordinates `A`, and the linear equations `B` of the range of `f`. -/
theorem IsFamilyEquation.image {M : P → Set V} {p : P} {x : V} {c e : ℕ} {F : P → V → Fin c → ℝ}
    (h : IsFamilyEquation n M p x F) {f : V →L[ℝ] V'} {A : V' →L[ℝ] V} (hA : ∀ v, A (f v) = v)
    {B : V' →L[ℝ] Fin e → ℝ} (hB : Function.Surjective B) (hf : ∀ y, B y = 0 ↔ y ∈ range f)
    (Φ : ((Fin c → ℝ) × (Fin e → ℝ)) ≃L[ℝ] (Fin (c + e) → ℝ)) :
    IsFamilyEquation n (fun q => f '' M q) p (f x) fun q y => Φ (F q (A y), B y) where
  contDiff q := Φ.contDiff.comp (((h.contDiff q).comp A.contDiff).prodMk B.contDiff)
  surjective := by
    rw [(hasFDerivAt_image h.contDiff hA Φ).fderiv]
    intro w
    obtain ⟨w₀, h₀⟩ := hB (Φ.symm w).2
    obtain ⟨u, hu⟩ := h.surjective (Φ.symm w).1
    have hBf (v : V) : B (f v) = 0 := (hf _).2 ⟨v, rfl⟩
    refine ⟨w₀ + f (u - A w₀), ?_⟩
    simp [hA, hBf, h₀, hu, -map_sub]
  exists_nhds := by
    obtain ⟨N, hN, hM, hd⟩ := h.exists_nhds
    have hc : Continuous fun z : P × V' => (z.1, A z.2) := by fun_prop
    refine ⟨_, hc.continuousAt.preimage_mem_nhds (by simpa only [hA]), fun z hz => ?_,
      fun k hk => ?_⟩
    · rw [map_eq_zero_iff Φ Φ.injective, Prod.mk_eq_zero, hf, ← hM _ hz]
      constructor
      · rintro ⟨y, hy, h⟩
        exact ⟨by simpa only [← h, hA] using hy, y, h⟩
      · rintro ⟨hy, y, h⟩
        exact ⟨y, by simpa only [← h, hA] using hy, h⟩
    · have h1 (z : P × V') : iteratedFDeriv ℝ k (fun y => Φ (F z.1 (A y), B y)) z.2 =
          (Φ : ((Fin c → ℝ) × (Fin e → ℝ)) →L[ℝ] (Fin (c + e) → ℝ)).compContinuousMultilinearMap
            (((iteratedFDeriv ℝ k (F z.1) (A z.2)).compContinuousLinearMap fun _ => A).prod
              (iteratedFDeriv ℝ k B z.2)) := by
        have h2 := iteratedFDeriv_prodMk (𝕜 := ℝ) (n := k) (x := z.2)
          (((h.contDiff z.1).comp A.contDiff).contDiffAt.of_le (mod_cast le_top))
          B.contDiff.contDiffAt le_rfl
        rw [← A.iteratedFDeriv_comp_right (h.contDiff z.1) _ (mod_cast le_top), ← h2]
        exact Φ.iteratedFDeriv_comp_left
      simp_rw [h1]
      have ha := (ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (F := Fin c → ℝ)
        fun _ : Fin k => A).continuous.comp_continuousOn
          ((hd k hk).comp hc.continuousOn fun _ h => h)
      have hb : Continuous fun z : P × V' => iteratedFDeriv ℝ k B z.2 :=
        (B.contDiff.continuous_iteratedFDeriv (m := k) (n := k) le_rfl).comp continuous_snd
      exact (ContinuousLinearMap.continuous_postcomp_continuousMultilinearMap _).comp_continuousOn
        ((ContinuousMultilinearMap.prodL ℝ _ _ _).continuous.comp_continuousOn
          (ha.prodMk hb.continuousOn))

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']

omit [FiniteDimensional ℝ V] in
/-- Coordinates `A` on the range of an injective linear map `f`, and equations `B` of the range. -/
theorem exists_coordinates {f : V →L[ℝ] V'} (hf : Function.Injective f) :
    ∃ (A : V' →L[ℝ] V) (e : ℕ) (B : V' →L[ℝ] Fin e → ℝ), (∀ v, A (f v) = v) ∧
      Function.Surjective B ∧ (∀ y, B y = 0 ↔ y ∈ range f) ∧ e + finrank ℝ V = finrank ℝ V' := by
  obtain ⟨A, hA⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  let B := (finBasis ℝ (V' ⧸ f.range)).equivFun.toLinearMap ∘ₗ f.range.mkQ
  refine ⟨A.toContinuousLinearMap, finrank ℝ (V' ⧸ f.range), B.toContinuousLinearMap,
    LinearMap.congr_fun hA,
    (finBasis ℝ (V' ⧸ f.range)).equivFun.surjective.comp f.range.mkQ_surjective, fun y => ?_, ?_⟩
  · change (finBasis ℝ (V' ⧸ f.range)).equivFun (f.range.mkQ y) = 0 ↔ _
    simp [Submodule.Quotient.mk_eq_zero]
  · rw [← LinearMap.finrank_range_of_inj hf]
    exact f.range.finrank_quotient_add_finrank

/-- The images of a continuous family of submanifolds under an injective linear map. -/
theorem IsContinuousFamily.image {M : P → Set V} (h : IsContinuousFamily n d univ M)
    {f : V →L[ℝ] V'} (hf : Function.Injective f) :
    IsContinuousFamily n d univ fun p => f '' M p := by
  have hfc : Topology.IsClosedEmbedding f :=
    LinearMap.isClosedEmbedding_of_injective (f := f.toLinearMap) (LinearMap.ker_eq_bot.2 hf)
  refine isContinuousFamily_of_isFamilyEquation (fun _ => subset_univ _) (fun z hz _ => ?_) ?_
  · have hc : IsClosed (Prod.map (id : P → P) f '' {z : P × V | z.2 ∈ M z.1}) :=
      (Topology.IsClosedEmbedding.id.prodMap hfc).isClosedMap _
        (isClosed_of_closure_subset fun z hz => h.mem_of_mem_closure z hz trivial)
    have h1 : {z : P × V' | z.2 ∈ f '' M z.1} =
        Prod.map (id : P → P) f '' {z : P × V | z.2 ∈ M z.1} := by
      ext ⟨p, x⟩
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(p, y), hy, rfl⟩
      · rintro ⟨⟨p, y⟩, hy, h⟩
        cases h
        exact ⟨y, hy, rfl⟩
    rw [h1, hc.closure_eq, ← h1] at hz
    exact hz
  · rintro p _ ⟨x, hx, rfl⟩
    obtain ⟨c, F, hc, hF⟩ := h.exists_isFamilyEquation p x hx
    obtain ⟨A, e, B, hA, hB, hr, he⟩ := exists_coordinates hf
    exact ⟨c + e, _, by omega, hF.image hA hB hr (ContinuousLinearEquiv.ofFinrankEq (by simp))⟩

/-- The tangent spaces of the image of a submanifold under an injective linear map. -/
theorem IsContinuousFamily.tangentSpace_image {M : P → Set V} (h : IsContinuousFamily n d univ M)
    {f : V →L[ℝ] V'} (hf : Function.Injective f) {p : P} {x : V} (hx : x ∈ M p) :
    tangentSpace (f '' M p) (f x) = (tangentSpace (M p) x).map f.toLinearMap := by
  obtain ⟨c, F, hc, hF⟩ := h.exists_isFamilyEquation p x hx
  obtain ⟨A, e, B, hA, hB, hr, he⟩ := exists_coordinates hf
  let Φ : ((Fin c → ℝ) × (Fin e → ℝ)) ≃L[ℝ] (Fin (c + e) → ℝ) := .ofFinrankEq (by simp)
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have : CompleteSpace V' := FiniteDimensional.complete ℝ V'
  rw [tangentSpace_eq_ker hF.isLocalEquation hx,
    tangentSpace_eq_ker (hF.image hA hB hr Φ).isLocalEquation ⟨x, hx, rfl⟩,
    (hasFDerivAt_image hF.contDiff hA Φ).fderiv]
  ext v
  constructor
  · intro hv
    have h1 : (fderiv ℝ (F p) x (A v), B v) = 0 := (map_eq_zero_iff Φ Φ.injective).1 hv
    obtain ⟨u, rfl⟩ := (hr v).1 (congrArg Prod.snd h1)
    exact ⟨u, LinearMap.mem_ker.2 ((congrArg _ (hA u)).symm.trans (congrArg Prod.fst h1)), rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact (map_eq_zero_iff Φ Φ.injective).2
      (Prod.ext ((congrArg _ (hA v)).trans hv) ((hr _).2 ⟨v, rfl⟩))

omit [TopologicalSpace Y] [TopologicalSpace Y'] [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] in
/-- The submanifold under the image of a graph. -/
theorem image_fst_image_map (f : V →L[ℝ] V') (j : Y → Y') (W : Set (V × Y)) :
    Prod.fst '' (Prod.map f j '' W) = f '' (Prod.fst '' W) := by
  simp_rw [image_image, Prod.map_fst]

/-- The images of a continuous family of submanifolds with structures under an injective linear map
and a map of the structures over it. -/
theorem IsStructuredFamily.image {ξ : Y → Submodule ℝ V} {ξ' : Y' → Submodule ℝ V'}
    {W : P → Set (V × Y)} (h : IsStructuredFamily n d univ ξ W) {f : V →L[ℝ] V'}
    (hf : Function.Injective f) {j : Y → Y'} (hj : Continuous j)
    (hξ : ∀ y, ξ' (j y) = (ξ y).map f.toLinearMap) :
    IsStructuredFamily n d univ ξ' fun p => Prod.map f j '' W p where
  eq_of_mem := by
    rintro p _ _ _ ⟨⟨x, y⟩, hy, h1⟩ ⟨⟨x', y'⟩, hy', h2⟩
    cases h1
    obtain ⟨h3, rfl⟩ := Prod.ext_iff.1 h2
    obtain rfl : x' = x := hf h3
    exact congrArg j (h.eq_of_mem hy hy')
  isContinuousFamily := by
    simp_rw [image_fst_image_map]
    exact h.isContinuousFamily.image hf
  eventually_mem := by
    rintro p _ _ ⟨⟨x, y⟩, hy, h1⟩ O hO
    cases h1
    obtain ⟨A, -, -, hA, -⟩ := exists_coordinates hf
    have hc : Continuous fun z : P × V' => (z.1, A z.2) := by fun_prop
    have h1 := h.eventually_mem hy _ (hj.continuousAt.preimage_mem_nhds hO)
    have h2 := hc.tendsto (p, f x)
    simp only [hA] at h2
    refine (h2.eventually h1).mono ?_
    rintro z hz _ ⟨⟨x', y'⟩, hy', h3⟩
    obtain ⟨h4, rfl⟩ := Prod.ext_iff.1 h3
    refine hz y' ?_
    rwa [← show f x' = z.2 from h4, hA]
  tangentSpace_eq := by
    rintro p _ _ ⟨⟨x, y⟩, hy, h1⟩
    cases h1
    rw [image_fst_image_map, h.isContinuousFamily.tangentSpace_image hf ⟨_, hy, rfl⟩,
      h.tangentSpace_eq hy, hξ]

end Published2.ManifoldSpace
