/-
Framings of the normal operators of immersed curves.
-/
import Canon.Lemmas.FloerApplications.Taubes.Gluing.SectionModel
import Canon.Lemmas.FloerApplications.Taubes.Orientation.Exists
import Canon.Lemmas.FloerApplications.Taubes.Signs.Labels
import Canon.Lemmas.FloerApplications.Taubes.Signs.TranslationSolution
import Canon.Lemmas.FloerApplications.Taubes.Surface.BanachIndex

/-!
# Framings of normal operators

In frames the normal operator of finitely many immersed curves is an operator on functions on a
punctured surface, so it has framings.  If it is onto and has the index one, and translation moves a
curve, then translation spans its kernel, and one equation that is positive on translation frames
it.

## Main results

* `FarFloer.Taubes.exists_isFraming_normalOperator`: framings exist.
* `FarFloer.Taubes.exists_isTranslationBorder`: translation borders exist.
-/

universe u

open EmbeddedContact Filter Manifold3 Set
open SingularInstanton (Border)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

/-- If an operator is onto and has the index one, a form that is positive on an element of its
kernel frames it. -/
theorem exists_isFraming_of_apply_eq_zero {U T : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup T] [Module ℝ T] {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T}
    {Q0 : Set (U → ℝ)} (hD : IsLinearMap ℝ fun v : U0 => D v) (hon : ∀ w ∈ T0, ∃ v ∈ U0, D v = w)
    {f : Border U T} (hf : f.IsFraming D U0 T0 Q0) (h1 : f.n = f.m + 1) {τ : U} (hτ : τ ∈ U0)
    (h0 : D τ = 0) {q : U → ℝ} (hq : q ∈ Q0) (hq' : IsLinearMap ℝ q) (hpos : 0 < q τ) :
    ∃ b : Border U T, b.m = 0 ∧ b.n = 1 ∧ b.IsFraming D U0 T0 Q0 ∧ ∀ i, 0 < b.Q τ i := by
  obtain ⟨hψ, -, hadd, hsmul, hsol⟩ := hf
  choose σ hσ hσ' using fun j => hon _ (hψ j)
  let L : U0 →ₗ[ℝ] T := hD.mk' _
  let Q : U0 →ₗ[ℝ] Fin f.n → ℝ :=
    { toFun := fun v => f.Q v
      map_add' := fun v w => hadd v v.2 w w.2
      map_smul' := fun c v => hsmul c v v.2 }
  let ρ (j : Fin f.m) : U0 := ⟨σ j, hσ j⟩
  let A : L.ker × (Fin f.m → ℝ) →ₗ[ℝ] U0 :=
    L.ker.subtype.coprod (-Fintype.linearCombination ℝ ρ)
  let Φ : L.ker × (Fin f.m → ℝ) →ₗ[ℝ] Fin f.n → ℝ :=
    Q ∘ₗ A + Matrix.toLin' f.M ∘ₗ LinearMap.snd ℝ _ _
  have hLA (x : L.ker × (Fin f.m → ℝ)) : L (A x) + ∑ j, x.2 j • f.ψ j = 0 := by
    have h2 : A x = x.1.1 - ∑ j, x.2 j • ρ j := by
      simp [A, Fintype.linearCombination_apply, sub_eq_add_neg]
    have h3 : L x.1.1 = 0 := x.1.2
    have h4 (j : Fin f.m) : L (ρ j) = f.ψ j := hσ' j
    simp only [h2, map_sub, map_sum, map_smul, h3, h4, zero_sub, neg_add_cancel]
  have hD0 : D 0 = 0 := L.map_zero
  have hQ0 : f.Q 0 = 0 := Q.map_zero
  have hΦ : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun x hx => by
    have h2 := (hsol 0 T0.zero_mem 0).unique (y₁ := ((A x : U), x.2)) (y₂ := ((0 : U0), 0))
      ⟨(A x).2, Prod.ext (hLA x) hx⟩ ⟨U0.zero_mem, Prod.ext ?_ ?_⟩
    · have h3 : x.2 = 0 := congrArg Prod.snd h2
      have h4 : A x = 0 := Subtype.ext (congrArg Prod.fst h2)
      refine Prod.ext (Subtype.ext ?_) h3
      simpa [A, h3] using h4
    · simp [Border.extend, hD0]
    · simp [Border.extend, hQ0]
  have : FiniteDimensional ℝ L.ker := FiniteDimensional.of_injective (Φ ∘ₗ LinearMap.inl ℝ _ _)
    (hΦ.comp LinearMap.inl_injective)
  have h2 : Module.finrank ℝ L.ker ≤ 1 := by
    have h3 := LinearMap.finrank_le_finrank_of_injective hΦ
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, h1] at h3
    omega
  have hτ0 : (⟨⟨τ, hτ⟩, h0⟩ : L.ker) ≠ 0 := fun h => hpos.ne' <| by
    rw [show τ = 0 from congrArg (fun x : L.ker => (x : U)) h]
    exact (hq'.mk' q).map_zero
  have h3 : Module.finrank ℝ L.ker = 1 :=
    h2.antisymm (Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, hτ0⟩)
  have hker {v : U} (hv : v ∈ U0) (h : D v = 0) : ∃ c : ℝ, c • τ = v :=
    (exists_smul_eq_of_finrank_eq_one h3 hτ0 ⟨⟨v, hv⟩, h⟩).imp fun c hc =>
      congrArg (fun x : L.ker => (x : U)) hc
  have hDadd {v w : U} (hv : v ∈ U0) (hw : w ∈ U0) : D (v + w) = D v + D w :=
    hD.map_add ⟨v, hv⟩ ⟨w, hw⟩
  have hDsmul (c : ℝ) {v : U} (hv : v ∈ U0) : D (c • v) = c • D v := hD.map_smul c ⟨v, hv⟩
  refine ⟨⟨0, 1, Fin.elim0, fun v _ => q v, 0⟩, rfl, rfl, ⟨fun j => j.elim0, fun _ => hq,
    fun v _ w _ => funext fun _ => hq'.map_add v w, fun c v _ => funext fun _ => hq'.map_smul c v,
    fun w hw y => ?_⟩, fun _ => hpos⟩
  have hext (x : U × (Fin 0 → ℝ)) : Border.extend D Fin.elim0 (fun v (_ : Fin 1) => q v) 0 x =
      (w, y) ↔ D x.1 = w ∧ q x.1 = y 0 := by
    simp [Border.extend, funext_iff]
  change ∃! x : U × (Fin 0 → ℝ), x.1 ∈ U0 ∧
    Border.extend D Fin.elim0 (fun v (_ : Fin 1) => q v) 0 x = (w, y)
  simp only [hext]
  obtain ⟨v, hv, rfl⟩ := hon w hw
  have hc := U0.smul_mem ((y 0 - q v) / q τ) hτ
  refine ⟨(v + ((y 0 - q v) / q τ) • τ, Fin.elim0), ⟨U0.add_mem hv hc, ?_, ?_⟩, ?_⟩
  · rw [hDadd hv hc, hDsmul _ hτ, h0, smul_zero, add_zero]
  · rw [hq'.map_add, hq'.map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne', add_sub_cancel]
  · rintro ⟨v', p⟩ ⟨hv', h4, h5⟩
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    obtain ⟨c, hc'⟩ := hker (U0.sub_mem hv' hv) (by
      rw [sub_eq_add_neg, ← neg_one_smul ℝ v, hDadd hv' (U0.smul_mem _ hv), hDsmul _ hv, h4,
        neg_one_smul, add_neg_cancel])
    have h6 : v' = v + c • τ := by rw [hc', add_sub_cancel]
    have h7 : c = (y 0 - q v) / q τ := by
      rw [eq_div_iff hpos.ne', ← h5]
      change _ = q v' - q v
      rw [h6, hq'.map_add, hq'.map_smul, smul_eq_mul, add_sub_cancel_left]
    exact h7 ▸ h6

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ι : Type*} {u : ι → Parametrisation M}

/-- **Framings exist**, also when the normal operator is deformed by functions that are constant
near each puncture. -/
theorem exists_isFraming_normalOperator [CompactSpace M] [T2Space M] [Finite ι]
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hu : ∀ k, (u k).IsCurve α J)
    (hi : ∀ k, ∀ z ∈ (u k).interior, Function.Injective (curveDeriv (u k) z))
    {b : (k : ι) → (u k).Domain → ℝ}
    (hb : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (b k) (u k).interior)
    (hbp : ∀ k, ∀ p ∈ (u k).punctures, ∃ c, ∀ᶠ z in 𝓝[≠] p, b k z = c) :
    ∃ f : Border (SectionAlong u) (FormAlong u), f.IsFraming (normalOperator α J u b)
      (normalSections α J u) (normalTargets α J u) (normalForms u) := by
  obtain ⟨d⟩ := nonempty_orientationData hα hn hJ
  obtain ⟨lab, -, -, hl, -⟩ := exists_isOrderedLabelling hα d hu
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨S⟩ := nonempty_sectionModel hα hn hJ hu hi hl e.symm
  have (k : Fin n) : CompactSpace (u (e.symm k)).Domain := (hu _).1
  have (k : Fin n) : T2Space (u (e.symm k)).Domain := (hu _).2.1
  have : CompactSpace (sumCurve e.symm u).Domain :=
    inferInstanceAs (CompactSpace (Σ k, (u (e.symm k)).Domain))
  have : T2Space (sumCurve e.symm u).Domain :=
    inferInstanceAs (T2Space (Σ k, (u (e.symm k)).Domain))
  have := isManifold_sumCurve (e := e.symm) fun k => (hu k).2.2.2.1
  choose! c hc using hbp
  have h1 := S.isSurfacePotential.partlyComplex (b := onSum e.symm b) (c := onSum e.symm c)
    (contMDiffOn_sumCurve.2 fun k => hb _) fun ⟨k, p⟩ hp => by
      change ∀ᶠ z in 𝓝[≠] toSum e.symm u k p, _
      rw [nhdsNE_toSum, eventually_map]
      exact hc _ p (toSum_mem_punctures.1 hp)
  obtain ⟨_, f, hf, -⟩ := exists_hasSurfaceIndex (hX := S.isSurfaceField) h1
  obtain ⟨f', h2, h3⟩ := S.isIdentification.exists_isReading' hf.2.1
  exact ⟨f', h2.isFraming' S.isIdentification
    (fun g hg => S.normalOperator_toSection_and hα hJ hg) h3 hf⟩

/-- **From regularity to signs.**  If the normal operator is onto and has the index one, and
translation moves one of the curves, the operator has a translation border. -/
theorem exists_isTranslationBorder [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hu : ∀ k, (u k).IsCurve α J)
    (hi : ∀ k, ∀ z ∈ (u k).interior, Function.Injective (curveDeriv (u k) z))
    (hs : ∀ f ∈ normalTargets α J u, ∃ η ∈ normalSections α J u, normalOperator α J u 0 η = f)
    {f : Border (SectionAlong u) (FormAlong u)} (hf : f.IsFraming (normalOperator α J u 0)
      (normalSections α J u) (normalTargets α J u) (normalForms u)) (h1 : f.n = f.m + 1)
    (h0 : translationField α J u ≠ 0) : ∃ b, IsTranslationBorder α J u b := by
  obtain ⟨⟨E, hE, hl⟩, F, hF⟩ := isLinearOn_normalOperator hα hn hJ hu hi 0
  obtain ⟨hτ, hD⟩ := translationField_mem_normalSections hα hn hJ hu hi
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h0
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hk
  obtain ⟨w, hw⟩ := SeparatingDual.exists_eq_one (R := ℝ) hz
  rw [← hE] at hf hτ hs
  rw [← hF] at hf hs
  obtain ⟨b, hm, hn, hb, hp⟩ := exists_isFraming_of_apply_eq_zero hl hs hf h1 hτ hD
    (q := fun η => w (η k z)) ⟨k, z, fun h => hz (if_pos h), w, rfl⟩
      ⟨fun _ _ => map_add w _ _, fun _ _ => map_smul w _ _⟩ (zero_lt_one.trans_eq hw.symm)
  rw [hE, hF] at hb
  exact ⟨b, hm, hn, hb, hp⟩

end FarFloer.Taubes
