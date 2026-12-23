/-
Extension of contact isotopies of the germ of a contact manifold along a compact set.
-/
import Canon.Lemmas.Manifold.DifferentialForm.SliceIntegral
import Canon.Lemmas.Manifold.GrayStability.Kernel
import Canon.Lemmas.Manifold.GrayStability.Theorem
import Canon.Lemmas.FurtherProofs.ContactClass.CommonGerm.GermIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition.ContactIsotopy

/-!
# Contact isotopies extend

A contact isotopy that is given near a compact set of a closed contact manifold extends to the
manifold.  It extends to a smooth isotopy; the contact forms pulled back along this isotopy are a
family, and the isotopy of Gray's theorem for this family rests where the family is a multiple of
the first form.

## Main results

* `GrayTrick.isGrayFamily_pullback`: the pull-backs of a contact form.
* `GrayTrick.exists_isotopy_forall_apply_eq_mul`: Gray stability for all times.
* `ContactClass.exists_isContactIsotopy_extending_germ`: the extension.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace GrayTrick

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {A : ℝ → (x : M) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ}
  {α : (x : M) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The value of the pull-back of a one-form. -/
theorem pullback_apply_one (f : M → M) (x : M) (v : E) :
    Manifold.pullback 𝓘(ℝ, E) 𝓘(ℝ, E) f α x ![v] = α (f x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v] :=
  (Manifold.pullback_apply f α x ![v]).trans
    (congrArg (α (f x)) (funext fun i => by fin_cases i; rfl))

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The pull-backs of a non-degenerate one-form along a smooth family of diffeomorphisms are a
smooth non-degenerate family. -/
theorem isGrayFamily_pullback (hα : Manifold.IsSmoothForm 𝓘(ℝ, E) α)
    (h0 : ∀ x, ∃ v, α x ![v] ≠ 0)
    (hD : ∀ x u, α x ![u] = 0 →
      (∀ v, α x ![v] = 0 → Manifold.extDeriv 𝓘(ℝ, E) α x ![u, v] = 0) → u = 0)
    {ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M => ψ p.1 p.2) :
    IsGrayFamily fun t => Manifold.pullback 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ t) α := by
  have hbij : ∀ t x, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ t) x) := fun t x =>
    ((ψ t).mfderivToContinuousLinearEquiv (by simp) x).bijective
  refine ⟨fun x₀ => ?_, fun t x => ?_, fun t x (u : E) hu hv => ?_⟩
  · let G : M × ℝ → M := fun q => ψ q.2 q.1
    have hG : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ G :=
      hψ.comp (contMDiff_snd.prodMk contMDiff_fst)
    have h1 := Manifold.contMDiffOn_formInChartB_slice (hα.pullback hG) x₀
    have h2 : ∀ t : ℝ, Manifold.pullback 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) (fun x : M => (x, t))
        (Manifold.pullback (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) G α) =
          Manifold.pullback 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ t) α := by
      intro t
      funext x
      refine ContinuousAlternatingMap.ext fun v => ?_
      refine congrArg (α (ψ t x)) (funext fun i => ?_)
      have h3 := mfderiv_comp_apply x (hG.mdifferentiable (by simp) (x, t))
        ((contMDiff_id.prodMk contMDiff_const : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞
          fun x : M => (x, t)).mdifferentiable (by simp) x) (v i)
      exact h3.symm
    have h4 : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ) ∞
        (fun q : E × ℝ => Manifold.formInChartB 𝓘(ℝ, E) x₀
          (Manifold.pullback 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ q.2) α) q.1)
        ((extChartAt 𝓘(ℝ, E) x₀).target ×ˢ univ) :=
      h1.congr fun q _ => by rw [h2]
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffOn_iff_contDiffOn] at h4
    exact h4.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun p hp => ⟨hp.2, trivial⟩
  · obtain ⟨u, hu⟩ := h0 (ψ t x)
    obtain ⟨(v : E), rfl⟩ := (hbij t x).2 u
    exact ⟨v, fun h => hu ((pullback_apply_one (ψ t) x v).symm.trans h)⟩
  · refine (hbij t x).1 ((hD (ψ t x) _ ((pullback_apply_one (ψ t) x u).symm.trans hu)
      fun v' hv' => ?_).trans (map_zero _).symm)
    obtain ⟨(v : E), rfl⟩ := (hbij t x).2 v'
    have h3 := hv v ((pullback_apply_one (ψ t) x v).trans hv')
    rw [Manifold.extDeriv_pullback hα (ψ t).contMDiff] at h3
    refine Eq.trans ?_ ((Manifold.pullback_apply (ψ t) _ x
      (fun i => (![u, v] i : E))).symm.trans h3)
    exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

/-- **Gray stability for all times.**  A smooth non-degenerate family `A` of one-forms on a closed
manifold has an isotopy `φ` for which `(φ t)^* (A (τ t))` is a positive multiple of `A 0`, where `τ`
runs from `0` to `1`.  The isotopy rests where all forms of the family have one kernel. -/
theorem exists_isotopy_forall_apply_eq_mul (h : IsGrayFamily A) :
    ∃ (φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (τ : ℝ → ℝ),
      Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, E) φ ∧ ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧ τ 1 = 1 ∧
      (∀ t x, ∃ c : ℝ, 0 < c ∧ ∀ v : E,
        A (τ t) (φ t x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v] = c * A 0 x ![v]) ∧
      ∀ x, (∀ t v, A t x ![v] = 0 → ∀ s, A s x ![v] = 0) → ∀ t, φ t x = x := by
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσI : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one
  set B := fun t => A (σ t) with hB
  have hBg : IsGrayFamily B := h.reparam hσ
  have hB0 : B 0 = A 0 := by simp [hB, hσ0]
  obtain ⟨φ, hφ, hφ0, hvel, ψ, hψ, hψe⟩ := exists_flow (contMDiff_field hBg) (by
    intro t ht x
    refine field_eq_zero_of_eventually hBg x ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · filter_upwards [eventually_lt_nhds ht] with s hs
      simp only [hB, σ, Real.smoothTransition.zero_of_nonpos hs.le,
        Real.smoothTransition.zero_of_nonpos ht.le]
    · filter_upwards [eventually_gt_nhds ht] with s hs
      simp only [hB, σ, Real.smoothTransition.one_of_one_le hs.le,
        Real.smoothTransition.one_of_one_le ht.le])
  refine ⟨ψ, fun t => σ (σ t), hψ, hσ.comp hσ, by simp [hσ0], by simp [hσ1], fun t x => ?_,
    fun x hx t => ?_⟩
  · rw [show ⇑(ψ t) = φ (σ t) from funext (hψe t)]
    set m := fun t => multiplier B t (φ t x) with hm
    have hmc : Continuous m := Continuous.comp (f := fun t : ℝ => (t, φ t x))
      (contMDiff_multiplier hBg).continuous (continuous_id.prodMk
        (Continuous.comp (f := fun t : ℝ => (t, x)) hφ.continuous
          (continuous_id.prodMk continuous_const)))
    refine ⟨Real.exp (∫ s in (0 : ℝ)..σ t, m s), Real.exp_pos _, fun v => ?_⟩
    set g := fun t => B t (φ t x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v] with hg
    set G := fun t => g t * Real.exp (-(∫ s in (0 : ℝ)..t, m s)) with hG
    have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt G 0 t := by
      intro t ht
      have h1 := hasDerivAt_value hBg hφ isOpen_Ioo hvel (t₀ := t)
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ x v
      exact (h1.mul ((hmc.integral_hasStrictDerivAt 0 t).hasDerivAt.neg.exp)).congr_deriv
        (by simp only [hm]; ring)
    have hc := constant_of_has_deriv_right_zero
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hder t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (σ t) (hσI t)
    have hg0 : g 0 = A 0 x ![v] := by
      simp only [hg, hB0]
      rw [show φ 0 = id from funext hφ0, mfderiv_id]
      rfl
    simp only [hG, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at hc
    rw [← hg0, ← hc, Real.exp_neg]
    field_simp
    rfl
  · rw [hψe]
    refine Manifold.eqOn_of_velocity (contMDiff_field hBg) (a := -2) (b := 3) (t₀ := 0)
      (by norm_num) (fun s hs => hvel s hs x) (c' := fun _ => x) (fun s _ => ?_) (hφ0 x)
      ⟨by linarith [(hσI t).1], by linarith [(hσI t).2]⟩
    refine (hasMFDerivAt_const x s).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    show (0 : E) = (1 : ℝ) • field B s x
    rw [hBg.field_eq_zero fun v hv r => hx _ v hv _, smul_zero]

end GrayTrick

namespace ContactClass

open Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **Contact isotopies extend.**  Let `F s`, for `s` in the unit interval, be a smooth family of
maps near the compact set `A` of a closed contact manifold which starts at the identity, keeps the
contact structure, is injective on `A` with bijective differentials there, and maps `A` into the
open set `O`.  Then a contact isotopy that is fixed off `O` runs, near `A`, through the maps
`F s`. -/
theorem exists_isContactIsotopy_extending_germ (hα : IsContactForm o α) {F : ℝ × M → M}
    {A O : Set M} (hA : IsCompact A) (hO : IsOpen O)
    (hF : ∀ᶠ p in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ A), ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ F p)
    (hF0 : ∀ᶠ x in 𝓝ˢ A, F (0, x) = x)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun x => F (s, x)) A)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ A,
      Bijective (mfderiv (𝓡 3) (𝓡 3) (fun y => F (s, y)) x))
    (hAO : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, F (s, x) ∈ O)
    (hFα : ∀ᶠ p in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ A), ∃ r : ℝ, r ≠ 0 ∧ ∀ v : TangentSpace (𝓡 3) p.2,
      α (F p) ![mfderiv (𝓡 3) (𝓡 3) (fun y => F (p.1, y)) p.2 v] = r * α p.2 ![v]) :
    ∃ (Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (τ : ℝ → ℝ), IsContactIsotopy α Φ ∧
      (∀ t, ∀ x ∉ O, Φ t x = x) ∧ τ 0 = 0 ∧ τ 1 = 1 ∧ (∀ t, τ t ∈ Icc (0 : ℝ) 1) ∧
      ∀ᶠ x in 𝓝ˢ A, ∀ t, Φ t x = F (τ t, x) := by
  obtain ⟨B, hB, hFB, hBO⟩ := exists_compact_between ((isCompact_Icc.prod hA).image_of_continuousOn
    fun p hp => (hF.self_of_nhdsSet p hp).continuousAt.continuousWithinAt) hO (by
      rintro _ ⟨p, hp, rfl⟩
      exact hAO p.1 hp.1 p.2 hp.2)
  obtain ⟨ψ, τ, hψ, hψO, hτ0, hτ1, hτI, hψF⟩ := Manifold.exists_isotopy_extending_germ hA
    isOpen_interior hF hF0 hinj hd fun s hs x hx => hFB ⟨(s, x), ⟨hs, hx⟩, rfl⟩
  have hψ0 : ∀ x, ψ 0 x = x := fun x => by rw [hψ.2.1]; rfl
  -- the pull-backs of the form
  let P : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ := fun t =>
    Manifold.pullback (𝓡 3) (𝓡 3) (ψ t) α
  have hP : ∀ t x (v : TangentSpace (𝓡 3) x),
      P t x ![v] = α (ψ t x) ![mfderiv (𝓡 3) (𝓡 3) (ψ t) x v] :=
    fun t x (v : EuclideanSpace ℝ (Fin 3)) => GrayTrick.pullback_apply_one (ψ t) x v
  have hrest : ∀ t x, (ψ t : M → M) =ᶠ[𝓝 x] id → ∀ v, P t x ![v] = α x ![v] := fun t x hx v => by
    rw [hP, hx.mfderiv_eq, mfderiv_id]
    exact congrArg (fun y => α y ![(v : EuclideanSpace ℝ (Fin 3))]) hx.eq_of_nhds
  have hP0 : ∀ x v, P 0 x ![v] = α x ![v] := fun x => hrest 0 x (Eventually.of_forall hψ0)
  have hG : GrayTrick.IsGrayFamily (E := EuclideanSpace ℝ (Fin 3)) P :=
    GrayTrick.isGrayFamily_pullback hα.1 (fun x => (nondegenerate_of_isContactForm hα x).1)
      (fun x => (nondegenerate_of_isContactForm hα x).2) hψ.1
  obtain ⟨φ, σ, hφ, hσ, hσ0, hσ1, hφP, hφr⟩ := GrayTrick.exists_isotopy_forall_apply_eq_mul hG
  refine ⟨fun t => (φ t).trans (ψ (σ t)), fun t => τ (σ t), ⟨hψ.1.comp
    ((hσ.contMDiff.comp contMDiff_fst).prodMk hφ.1), fun x => ?_, fun t x => ?_⟩,
    fun t x hx => ?_, by simp [hσ0, hτ0], by simp [hσ1, hτ1], fun t => hτI _, ?_⟩
  · show ψ (σ 0) (φ 0 x) = x
    rw [hσ0, hψ0, hφ.2.1]
    rfl
  · obtain ⟨c, hc, hc'⟩ := hφP t x
    refine ⟨c, hc, fun v => ?_⟩
    refine Eq.trans ?_ ((hP _ _ _).symm.trans ((hc' v).trans (congrArg (c * ·) (hP0 x v))))
    exact congrArg (fun w => α (ψ (σ t) (φ t x)) ![w]) (mfderiv_comp_apply x
      ((ψ (σ t)).contMDiff.mdifferentiable (by simp) _)
      ((φ t).contMDiff.mdifferentiable (by simp) x) v)
  · have h1 : ∀ s, (ψ s : M → M) =ᶠ[𝓝 x] id := fun s => by
      filter_upwards [hB.isClosed.isOpen_compl.mem_nhds fun h => hx (hBO h)] with y hy
      exact hψO s y fun h => hy (interior_subset h)
    show ψ (σ t) (φ t x) = x
    rw [hφr x (fun s v hv r => ((hrest r x (h1 r) v).trans (hrest s x (h1 s) v).symm).trans hv) t]
    exact (h1 _).eq_of_nhds
  · rw [isCompact_Icc.nhdsSet_prod_eq hA] at hFα
    obtain ⟨S₁, hS₁, S₂, hS₂, hS₁₂⟩ := mem_prod_iff.1 hFα
    obtain ⟨U, hU, hAU, hUS⟩ := mem_nhdsSet_iff_exists.1 (inter_mem hS₂ hψF)
    filter_upwards [hU.mem_nhdsSet.2 hAU] with x hx t
    have key : ∀ s, ∃ r : ℝ, r ≠ 0 ∧ ∀ v, P s x ![v] = r * α x ![v] := fun s => by
      obtain ⟨r, hr0, hr⟩ := hS₁₂ (mk_mem_prod (subset_of_mem_nhdsSet hS₁ (hτI s)) (hUS hx).1)
      have h1 : (ψ s : M → M) =ᶠ[𝓝 x] fun y => F (τ s, y) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact (hUS hy).2 s
      refine ⟨r, hr0, fun v => ?_⟩
      rw [← hr, hP, h1.mfderiv_eq]
      exact congrArg (fun y => α y ![(mfderiv (𝓡 3) (𝓡 3) (fun y => F (τ s, y)) x v :
        EuclideanSpace ℝ (Fin 3))]) h1.eq_of_nhds
    show ψ (σ t) (φ t x) = F (τ (σ t), x)
    rw [hφr x (fun s v hv r => ?_) t]
    · exact (hUS hx).2 (σ t)
    · obtain ⟨a, ha, ha'⟩ := key s
      obtain ⟨b, -, hb⟩ := key r
      rw [hb, (mul_eq_zero.1 ((ha' v).symm.trans hv)).resolve_left ha, mul_zero]

end ContactClass
