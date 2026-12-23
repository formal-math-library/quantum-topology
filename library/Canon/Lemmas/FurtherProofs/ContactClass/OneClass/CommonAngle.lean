/-
An isotopy that carries one function to another near a common level.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.TranslateField
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.FurtherProofs.ContactClass.CommonGerm.GermIsotopy

/-!
# Functions that agree after an isotopy

Two functions that agree on a compact set and increase together in some direction at each of its
points are joined by their convex combinations.  A field along which both increase, divided by the
speed of the combination, moves the levels of the first function near the set to those of the
second.

## Main results

* `FurtherProofs.ContactClass.exists_isotopy_comp_eq`: the isotopy.
-/

open Function Set Filter Topology FloerTheory.AbsoluteGrading
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A smooth field times a function of the time and the point. -/
theorem contMDiff_smul_field {c : ℝ × M → ℝ}
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ c) {X : M → E}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞
      fun p : ℝ × M => (⟨p.2, c p • X p.2⟩ : TangentBundle 𝓘(ℝ, E) M) := by
  intro p
  have h := hX.comp (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ)) p
  rw [Bundle.contMDiffAt_totalSpace] at h ⊢
  refine ⟨h.1, ((hc p).smul h.2).congr_of_eventuallyEq ?_⟩
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) p.2
  filter_upwards [continuousAt_snd.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' p.2))] with q hq
  exact (e.linear ℝ hq).map_smul (c q) (X q.2)

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

/-- A function that is smooth near a closed set agrees near this set with a smooth function. -/
theorem exists_contMDiff_eventuallyEq {Γ : Set M} (hΓ : IsClosed Γ) {f : M → ℝ}
    (hf : ∀ᶠ x in 𝓝ˢ Γ, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f x) :
    ∃ F : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F ∧ F =ᶠ[𝓝ˢ Γ] f := by
  obtain ⟨U, hU, hΓU, hfU⟩ := eventually_nhdsSet_iff_exists.1 hf
  obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞))
    𝓘(ℝ, E) hU.isClosed_compl hΓ (disjoint_left.2 fun x hx hx' => hx (hΓU hx'))
  refine ⟨fun x => ρ x * f x, fun x => ?_, hρ1.mono fun x hx => by simp [hx]⟩
  by_cases hx : x ∈ U
  · exact ρ.contMDiff.contMDiffAt.mul (hfU x hx)
  · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [hρ0.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [hy]

/-- **Two functions agree near a common set after an isotopy.**  Let the functions `f₁` and `f₂`,
smooth near the compact set `Γ`, agree on it and increase together in some direction at every
point of it.  Then an isotopy that fixes `Γ` and everything off a given neighbourhood carries `f₁`
to `f₂` near `Γ`. -/
theorem exists_isotopy_comp_eq {Γ O : Set M} (hΓ : IsCompact Γ) (hO : IsOpen O) (hΓO : Γ ⊆ O)
    {f₁ f₂ : M → ℝ} (h₁ : ∀ᶠ x in 𝓝ˢ Γ, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f₁ x)
    (h₂ : ∀ᶠ x in 𝓝ˢ Γ, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f₂ x) (h₀ : EqOn f₁ f₂ Γ)
    (hv : ∀ x ∈ Γ, ∃ v : TangentSpace 𝓘(ℝ, E) x, 0 < rate f₁ x v ∧ 0 < rate f₂ x v) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, E) ψ ∧
      (∀ t, ∀ x ∉ O, ψ t x = x) ∧ (∀ t, ∀ x ∈ Γ, ψ t x = x) ∧
        ∀ᶠ x in 𝓝ˢ Γ, f₂ (ψ 1 x) = f₁ x := by
  obtain ⟨F₁, hF₁, he₁⟩ := exists_contMDiff_eventuallyEq hΓ.isClosed h₁
  obtain ⟨F₂, hF₂, he₂⟩ := exists_contMDiff_eventuallyEq hΓ.isClosed h₂
  have hr : ∀ {F f : M → ℝ}, F =ᶠ[𝓝ˢ Γ] f → ∀ x ∈ Γ, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      rate F x v = rate f x v := fun he x hx v => by
    rw [rate, rate, (he.filter_mono (nhds_le_nhdsSet hx)).mfderiv_eq]
    rfl
  -- a field along which both functions increase
  obtain ⟨X, -, hX, -, -, -, hXF⟩ := exists_field_increasing (E := E) (ι := Bool)
    (O := fun _ => univ) (C := fun _ => Γ) (f := fun i => bif i then F₁ else F₂) (N := univ)
    (fun _ => isOpen_univ) (fun _ => hΓ.isClosed) (fun _ => subset_univ _)
    (fun i => by cases i <;> simp [hF₁.contMDiffOn, hF₂.contMDiffOn]) isOpen_univ
    (fun _ => subset_univ _) fun x => by
      by_cases hx : x ∈ Γ
      · obtain ⟨v, hv1, hv2⟩ := hv x hx
        refine ⟨v, fun i _ => ?_⟩
        cases i
        · exact (hr he₂ x hx v).symm ▸ hv2
        · exact (hr he₁ x hx v).symm ▸ hv1
      · exact ⟨0, fun _ h => absurd h hx⟩
  have hg : ∀ {F : M → ℝ}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F →
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun x => rate F x (X x) := fun hF =>
    contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field hF hX.contMDiffOn)
  -- the open set on which the field is used
  set U : Set M := O ∩ ({x | 0 < rate F₁ x (X x)} ∩ {x | 0 < rate F₂ x (X x)})
  have hU : IsOpen U := hO.inter ((isOpen_lt continuous_const (hg hF₁).continuous).inter
    (isOpen_lt continuous_const (hg hF₂).continuous))
  have hΓU : Γ ⊆ U := fun x hx => ⟨hΓO hx, hXF true x hx, hXF false x hx⟩
  obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞))
    𝓘(ℝ, E) hU.isClosed_compl hΓ.isClosed (disjoint_left.2 fun x hx hx' => hx (hΓU hx'))
  have hρU : ∀ x ∉ U, ρ x = 0 := fun x hx => hρ0.self_of_nhdsSet x hx
  -- the speed
  let σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσI : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hσ' : ∀ t ∉ Icc (0 : ℝ) 1, deriv σ t = 0 := fun t ht => by
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · have h : σ =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [eventually_lt_nhds ht] with s hs
        exact Real.smoothTransition.zero_of_nonpos hs.le
      rw [h.deriv_eq, deriv_const]
    · have h : σ =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [eventually_gt_nhds ht] with s hs
        exact Real.smoothTransition.one_of_one_le hs.le
      rw [h.deriv_eq, deriv_const]
  let D : ℝ × M → ℝ := fun p =>
    rate F₁ p.2 (X p.2) + σ p.1 * (rate F₂ p.2 (X p.2) - rate F₁ p.2 (X p.2))
  have hD : ∀ p : ℝ × M, p.2 ∈ U → D p ≠ 0 := fun p hp => by
    have h1 : 0 < rate F₁ p.2 (X p.2) := hp.2.1
    have h2 : 0 < rate F₂ p.2 (X p.2) := hp.2.2
    have h3 := hσI p.1
    refine ne_of_gt ?_
    rcases h3.2.eq_or_lt with h | h
    · simp only [D, h]
      linarith
    · have e : D p = (1 - σ p.1) * rate F₁ p.2 (X p.2) + σ p.1 * rate F₂ p.2 (X p.2) := by
        simp only [D]
        ring
      rw [e]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) h1) (mul_nonneg h3.1 h2.le)
  let c : ℝ × M → ℝ := fun p => -(deriv σ p.1 * (ρ p.2 * (F₂ p.2 - F₁ p.2)) / D p)
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ c := fun p => by
    by_cases hp : p.2 ∈ U
    · have hs := hσ.contMDiff.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, E)) (N := M))
      have hs' := ((contDiff_infty_iff_deriv.1 hσ).2).contMDiff.comp
        (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, E)) (N := M))
      have hsnd : ∀ {f : M → ℝ}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
          ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => f p.2 :=
        fun hf => hf.comp contMDiff_snd
      exact ((hs'.mul ((hsnd ρ.contMDiff).mul ((hsnd hF₂).sub (hsnd hF₁)))) p |>.div₀
        ((hsnd (hg hF₁)).add (hs.mul ((hsnd (hg hF₂)).sub (hsnd (hg hF₁)))) p) (hD p hp)).neg
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually
        (hρ0.filter_mono (nhds_le_nhdsSet (show p.2 ∈ Uᶜ from hp)))] with q hq
      simp [c, hq]
  have hV := contMDiff_smul_field hc hX
  obtain ⟨φ, hφ, hφ0, hvel, ψ, hψ, hψe⟩ := GrayTrick.exists_flow (V := fun t x => c (t, x) • X x)
    hV fun t ht x => by
      simp only [c, hσ' t ht, zero_mul, zero_div, neg_zero, zero_smul]
      rfl
  have hIcc : ∀ s ∈ Icc (0 : ℝ) 1, s ∈ Ioo (-2 : ℝ) 3 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hrest : ∀ x, (∀ t, c (t, x) = 0) → ∀ s ∈ Icc (0 : ℝ) 1, φ s x = x := fun x hx s hs => by
    refine Manifold.eqOn_of_velocity (V := fun t x => c (t, x) • X x) hV (t₀ := 0) (by norm_num)
      (c := fun s => φ s x) (c' := fun _ => x) (fun s hs => hvel s hs x) (fun s _ => ?_) (hφ0 x)
      (hIcc s hs)
    refine (hasMFDerivAt_const x s).congr_mfderiv ?_
    simp only [hx, zero_smul]
    exact (ContinuousLinearMap.ext fun _ => smul_zero _).symm
  have hΓrest : ∀ x ∈ Γ, ∀ s ∈ Icc (0 : ℝ) 1, φ s x = x := fun x hx => hrest x fun t => by
    simp [c, he₁.self_of_nhdsSet hx, he₂.self_of_nhdsSet hx, h₀ hx]
  refine ⟨ψ, hψ, fun t x hx => ?_, fun t x hx => ?_, ?_⟩
  · rw [hψe]
    exact hrest x (fun t => by simp [c, hρU x fun h => hx h.1]) _ (hσI t)
  · rw [hψe]
    exact hΓrest x hx _ (hσI t)
  -- near the set the field is not cut off
  obtain ⟨N, hN, hΓN, hρN⟩ := eventually_nhdsSet_iff_exists.1 hρ1
  obtain ⟨I', W, -, hW, hI, hΓW, hIW⟩ := generalized_tube_lemma isCompact_Icc hΓ
    (hN.preimage hφ.continuous) fun p hp => by
      rw [mem_preimage, hΓrest p.2 hp.2 p.1 hp.1]
      exact hΓN hp.2
  have hend : ∀ x ∈ W, F₂ (φ 1 x) = F₁ x := fun x hx => by
    have hder : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s => F₁ (φ s x) + σ s * (F₂ (φ s x) - F₁ (φ s x))) 0 s := fun s hs => by
      have hy : ρ (φ s x) = 1 := hρN _ (hIW (a := (s, x)) ⟨hI hs, hx⟩)
      have hyD : D (s, φ s x) ≠ 0 := hD (s, φ s x) (by
        by_contra h
        exact one_ne_zero (hy.symm.trans (hρU _ h)))
      have hF : ∀ {F : M → ℝ}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F → HasDerivAt (fun s => F (φ s x))
          (c (s, φ s x) * rate F (φ s x) (X (φ s x))) s := fun hF =>
        (Manifold.hasDerivAt_comp_of_hasMFDerivAt ((hF _).mdifferentiableAt (by simp))
          (hvel s (hIcc s hs) x)).congr_deriv (by rw [map_smul]; rfl)
      refine ((hF hF₁).add (((hσ.differentiable (by simp)) s).hasDerivAt.mul
        ((hF hF₂).sub (hF hF₁)))).congr_deriv ?_
      have e : c (s, φ s x) * D (s, φ s x) = -(deriv σ s * (F₂ (φ s x) - F₁ (φ s x))) := by
        simp only [c, hy, one_mul]
        rw [neg_mul, div_mul_cancel₀ _ hyD]
      simp only [D] at e
      simp only [Pi.sub_apply]
      linear_combination e
    have h := constant_of_has_deriv_right_zero
      (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hder s (Ico_subset_Icc_self hs)).hasDerivWithinAt) 1
      (right_mem_Icc.2 zero_le_one)
    simpa [σ, hφ0] using h
  have hψ1 : ∀ x, ψ 1 x = φ 1 x := fun x => by rw [hψe, Real.smoothTransition.one]
  have hψΓ : MapsTo (ψ 1) Γ Γ := fun x hx => by
    rw [hψ1, hΓrest x hx 1 (right_mem_Icc.2 zero_le_one)]
    exact hx
  filter_upwards [he₁, ((ψ 1).continuous.tendsto_nhdsSet hψΓ).eventually he₂,
    hW.mem_nhdsSet.2 hΓW] with x h1 h2 hx
  rw [← h1, ← h2, hψ1, hend x hx]

end FurtherProofs.ContactClass
