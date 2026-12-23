/-
The normal operator is linear, and translation is one of its solutions.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.FramedCurves
import Canon.Lemmas.FloerApplications.Taubes.Regularity.FramedFunctions
import Canon.Lemmas.FloerApplications.Taubes.Regularity.TranslationFunction
import Canon.Lemmas.FloerApplications.Taubes.TranslationBorder

/-!
# Translation as a solution of the normal equation

The admitted normal sections and right-hand sides along immersed holomorphic curves are vector
spaces and the normal operator is linear.  Translation of the symplectisation gives a solution of
its equation, so borders that are positive on it give one orientation.

## Main results

* `FarFloer.Taubes.isLinearOn_normalOperator`: the normal operator is linear.
* `FarFloer.Taubes.translationField_mem_normalSections`
* `FarFloer.Taubes.IsTranslationBorder.relSign_eq_one`
-/

universe u

open EmbeddedContact Manifold3 Set
open SingularInstanton (Border IsLinearOn relSign)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ι : Type*} {u : ι → Parametrisation M}

theorem mem_normalSections {η : SectionAlong u} :
    η ∈ normalSections α J u ↔ ∀ k, (fun _ => η k) ∈ normalSections α J fun _ : Unit => u k :=
  ⟨fun h k _ => h k, fun h k => h k ()⟩

theorem mem_normalTargets {f : FormAlong u} :
    f ∈ normalTargets α J u ↔ ∀ k, (fun _ => f k) ∈ normalTargets α J fun _ : Unit => u k :=
  ⟨fun h k _ => h k, fun h k => h k ()⟩

/-- The normal operator of a framed curve, deformed by a function, on functions. -/
theorem IsFramedCurve.exists_linearMap {v : Parametrisation M} {σ : v.Domain → ℤˣ}
    {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
    {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hv : IsFramedCurve α J v σ l e X T A) (b : v.Domain → ℝ) :
    ∃ L : surfaceSpace v σ →ₗ[ℝ] FormAlong fun _ : Unit => v, ∀ f : surfaceSpace v σ,
      normalOperator α J (fun _ : Unit => v) (fun _ => b) (frameSection α J v e f) = L f := by
  have := hv.isCurve.2.1
  obtain ⟨ψ, k, -, he⟩ := hv.exists_isLineFrame
  exact ⟨frameFormMap α J v e X ∘ₗ
    (isLinearMap_surfaceOperator (W := surfaceSpace v σ) fun _ hf => hf.2.1).mk' _,
    fun f => normalOperator_frameSection hα hJ hv.isCurve.2.2.2.2.2.1 he.isSmoothAlong he.ne_zero
      hv.injective_curveDeriv he.apply_eq hv.isSurfaceField.ne_zero b f.2.2.1⟩

variable [CompactSpace M] [T2Space M] (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  (hJ : IsCompatibleStructure α J) (hu : ∀ k, (u k).IsCurve α J)
  (hi : ∀ k, ∀ z ∈ (u k).interior, Function.Injective (curveDeriv (u k) z))
include hα hn hJ hu hi

/-- **The normal operator is linear**, and its sections and right-hand sides are vector spaces. -/
theorem isLinearOn_normalOperator (b : (k : ι) → (u k).Domain → ℝ) :
    IsLinearOn (normalOperator α J u b) (normalSections α J u) (normalTargets α J u) := by
  choose σ l e X T A h using fun k => exists_isFramedCurve hα hn hJ (hu k) (hi k)
  choose L hL using fun k => (h k).exists_linearMap hα hJ (b k)
  let F (k : ι) : ((u k).Domain → ℂ) →ₗ[ℝ] SectionAlong fun _ : Unit => u k :=
    ⟨⟨frameSection α J (u k) (e k), frameSection_add α J (u k) (e k)⟩,
      frameSection_smul α J (u k) (e k)⟩
  let P (k : ι) : SectionAlong u →ₗ[ℝ] SectionAlong fun _ : Unit => u k :=
    LinearMap.pi fun _ => LinearMap.proj k
  let P' (k : ι) : FormAlong u →ₗ[ℝ] FormAlong fun _ : Unit => u k :=
    LinearMap.pi fun _ => LinearMap.proj k
  let E : Submodule ℝ (SectionAlong u) := ⨅ k, ((surfaceSpace (u k) (σ k)).map (F k)).comap (P k)
  have key (η : E) (k : ι) : ∃ f : surfaceSpace (u k) (σ k), F k f = P k η := by
    obtain ⟨f, hf, h⟩ := (Submodule.mem_iInf _).1 η.2 k
    exact ⟨⟨f, hf⟩, h⟩
  have hD (η : SectionAlong u) (k : ι) (f : surfaceSpace (u k) (σ k)) (hf : F k f = P k η) :
      normalOperator α J u b η k = L k f () := by
    rw [← hL, show frameSection α J (u k) (e k) f = P k η from hf]
    rfl
  refine ⟨⟨E, ?_, fun η η' => funext fun k => ?_, fun c η => funext fun k => ?_⟩,
    ⨅ k, ((surfaceSpace (u k) (σ k)).map (frameFormMap α J (u k) (e k) (X k))).comap (P' k), ?_⟩
  · ext η
    rw [SetLike.mem_coe, Submodule.mem_iInf, mem_normalSections]
    exact forall_congr' fun k => by
      rw [← ((h k).bijOn hα hn hJ).1.image_eq]
      rfl
  · obtain ⟨f, hf⟩ := key η k
    obtain ⟨f', hf'⟩ := key η' k
    rw [Pi.add_apply, hD _ k f hf, hD _ k f' hf', hD _ k (f + f'), map_add]
    · rfl
    · rw [Submodule.coe_add, Submodule.coe_add, map_add, map_add, hf, hf']
  · obtain ⟨f, hf⟩ := key η k
    rw [Pi.smul_apply, hD _ k f hf, hD _ k (c • f), map_smul]
    · rfl
    · rw [Submodule.coe_smul, Submodule.coe_smul, map_smul, map_smul, hf]
  · ext g
    rw [SetLike.mem_coe, Submodule.mem_iInf, mem_normalTargets]
    exact forall_congr' fun k => by
      rw [← ((h k).bijOn hα hn hJ).2.1.image_eq]
      rfl

/-- **Translation** is an admitted normal section in the kernel of the normal operator. -/
theorem translationField_mem_normalSections : translationField α J u ∈ normalSections α J u ∧
    normalOperator α J u 0 (translationField α J u) = 0 := by
  have key (k : ι) : (fun _ : Unit => translationField α J u k) ∈
      normalSections α J (fun _ : Unit => u k) ∧
        normalOperator α J (fun _ : Unit => u k) 0 (fun _ => translationField α J u k) = 0 := by
    obtain ⟨σ, l, e, X, T, A, h⟩ := exists_isFramedCurve hα hn hJ (hu k) (hi k)
    obtain ⟨t, ht, ht0, hte⟩ :=
      (h.isTransverseFrame hα hJ).exists_translationFunction (J := ⟨J, hJ⟩) hα hn
    obtain ⟨ψ, j, -, he⟩ := h.exists_isLineFrame
    have h1 : frameSection α J (u k) e t = fun _ => translationField α J u k := by
      refine funext fun _ => funext fun z => ?_
      by_cases hz : z ∈ (u k).punctures
      · exact ((congrArg _ (ht.1 z hz)).trans (map_zero _)).trans (if_pos hz).symm
      · have h0 : curveDeriv (u k) z 1 ≠ 0 := fun h =>
          one_ne_zero (α := ℂ) (hi k z hz (h.trans (map_zero _).symm))
        have hh := (hu k).2.2.2.2.2.1 z hz
        refine Eq.trans ?_ (if_neg hz).symm
        rw [frameSection, hte z ⟨hz, hi k z hz⟩, normalQuotient, he.apply_eq z hz]
        exact complexLine_complexQuotient hα hJ hh h0 (he.ne_zero z hz) (he.apply_eq z hz)
          (normalPart_normalPart hα hJ hh h0 _)
    rw [← h1]
    refine ⟨(h.bijOn hα hn hJ).1.mapsTo ht, ?_⟩
    rw [h.normalOperator_eq t ht.2.1, ht0]
    exact (frameFormMap α J (u k) e X).map_zero
  exact ⟨mem_normalSections.2 fun k => (key k).1, funext fun k => congrFun (key k).2 ()⟩

/-- **Translation borders** give one orientation. -/
theorem IsTranslationBorder.relSign_eq_one {b b' : Border (SectionAlong u) (FormAlong u)}
    (hb : IsTranslationBorder α J u b) (hb' : IsTranslationBorder α J u b') :
    relSign (normalOperator α J u 0) (normalSections α J u) (normalTargets α J u) (normalForms u)
      b b' = 1 :=
  have h := translationField_mem_normalSections hα hn hJ hu hi
  relSign_translationBorder (isLinearOn_normalOperator hα hn hJ hu hi 0) h.1 h.2 hb hb'

end FarFloer.Taubes
