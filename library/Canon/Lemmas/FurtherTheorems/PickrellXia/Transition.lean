/-
Transition maps between local parametrisations of a space of representations.
-/
import Canon.Lemmas.Goldman.Symplectic.Parametrization
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Transition maps between local parametrisations

Two smooth local parametrisations of the representations of a group in a Lie group differ by a
differentiable change of parameters, so they have the same null sets where they meet.

## Main results

* `FurtherTheorems.PickrellXia.differentiableAt_transition`: the change of parameters is
  differentiable.
* `FurtherTheorems.PickrellXia.eq_of_range_inter`: parametrisations that meet have one dimension.
* `FurtherTheorems.PickrellXia.volume_preimage_eq_zero`: null sets of parameters correspond.
-/

open Set Filter Function TopologicalSpace MeasureTheory Goldman
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.PickrellXia

/-- If no non-zero vector is killed by all maps of a family, this holds for a finite subfamily. -/
theorem exists_finset_eq_zero {F E π : Type*} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup E] [Module ℝ E] (L : π → F →ₗ[ℝ] E) (h : ∀ v, (∀ γ, L γ v = 0) → v = 0) :
    ∃ T : Finset π, ∀ v, (∀ γ ∈ T, L γ v = 0) → v = 0 := by
  obtain ⟨t, hts, ht⟩ := CompleteLattice.WellFoundedGT.isSupFiniteCompact (Submodule ℝ F)ᵒᵈ
    (range fun γ => OrderDual.toDual (L γ).ker)
  classical
  obtain ⟨T, -, rfl⟩ := Finset.subset_set_image_iff.1 (image_univ ▸ hts)
  refine ⟨T, fun v hv => h v fun γ => ?_⟩
  have h1 : sSup (range fun γ => OrderDual.toDual (L γ).ker) ≤ OrderDual.toDual (ℝ ∙ v) := by
    rw [ht, Finset.sup_le_iff]
    intro b hb
    obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 hb
    exact (Submodule.span_singleton_le_iff_mem _ _).2 (hv δ hδ)
  exact (Submodule.span_singleton_le_iff_mem _ _).1 ((le_sSup (mem_range_self γ)).trans h1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type*} [Group π] {n m : ℕ} {V : Opens (EuclideanSpace ℝ (Fin n))}
  {W : Opens (EuclideanSpace ℝ (Fin m))} {ψ : V → (π →* G)} {χ : W → (π →* G)}

/-- The values of a parametrisation, in a chart of the group around the value `c`. -/
def coord (ψ : V → (π →* G)) (c : π → G) (z : EuclideanSpace ℝ (Fin n)) (γ : π) : E :=
  extChartAt 𝓘(ℝ, E) (c γ) (extendParam ψ z γ)

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- The coordinates are smooth at a parameter with the values `c`. -/
theorem contDiffAt_coord (hψ : IsLocalParametrization 𝓘(ℝ, E) ψ) (x : V) (γ : π) (c : π → G)
    (hc : ψ x γ = c γ) : ContDiffAt ℝ ∞ (fun z => coord (E := E) ψ c z γ) x := by
  have h := (contMDiffAt_iff_target.1 (hψ.contMDiffAt_extendParam γ x)).2
  rw [extendParam_coe, hc] at h
  exact h.contDiffAt

omit [FiniteDimensional ℝ E] in
/-- The coordinates of all values form an immersion. -/
theorem eq_zero_of_fderiv_coord (hψ : IsLocalParametrization 𝓘(ℝ, E) ψ) (x : V)
    (v : EuclideanSpace ℝ (Fin n))
    (h : ∀ γ, fderiv ℝ (fun z => coord (E := E) ψ (ψ x) z γ) x v = 0) : v = 0 := by
  refine hψ.eq_zero_of_paramVariation x v fun γ => ?_
  refine (LieGroup.ChartCalculus.rightLogDeriv_eq_zero_iff 𝓘(ℝ, E)
    (hψ.contMDiffAt_extendParam γ x) v).2 ?_
  rw [((hψ.contMDiffAt_extendParam γ x).mdifferentiableAt (by simp)).mfderiv]
  have h1 := h γ
  simp only [coord, ← extendParam_coe] at h1
  refine Eq.trans ?_ h1
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, CompTriple.comp_eq, modelWithCornersSelf_coe, range_id, id_eq,
    fderivWithin_univ]
  rfl

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- A parametrisation is continuous at the parameters of its domain. -/
theorem continuousAt_extendParam (hχ : IsLocalParametrization 𝓘(ℝ, E) χ) (y : W) :
    @ContinuousAt _ _ _ (homTopology π G) (extendParam χ) y := by
  let _ := homTopology π G
  have h : ContinuousAt (extendParam χ ∘ Subtype.val) y := by
    have e : extendParam χ ∘ Subtype.val = χ := funext fun z => extendParam_coe χ z
    rw [e]
    exact hχ.isEmbedding.continuous.continuousAt
  exact (W.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff).1 h

/-- **Change of parameters**: near a common representation the parameter in `ψ` is a differentiable
function of the parameter in `χ`. -/
theorem differentiableAt_transition [Nonempty V] (hψ : IsLocalParametrization 𝓘(ℝ, E) ψ)
    (hχ : IsLocalParametrization 𝓘(ℝ, E) χ) (x : V) (y : W) (h : χ y = ψ x) :
    DifferentiableAt ℝ
      (fun z => ((invFun ψ (extendParam χ z) : V) : EuclideanSpace ℝ (Fin n))) y := by
  let _ := homTopology π G
  have hc := continuousAt_extendParam hχ y
  have hy : extendParam χ y = ψ x := (extendParam_coe χ y).trans h
  have hin : ∀ᶠ z in 𝓝 (y : EuclideanSpace ℝ (Fin m)),
      ψ (invFun ψ (extendParam χ z)) = extendParam χ z :=
    mem_of_superset (hc.preimage_mem_nhds (hψ.isOpen_range.mem_nhds ⟨x, hy.symm⟩)) fun z hz =>
      invFun_eq hz
  have hτy : invFun ψ (extendParam χ y) = x :=
    hψ.isEmbedding.injective (hin.self_of_nhds.trans hy)
  have hτc : ContinuousAt (fun z => invFun ψ (extendParam χ z)) (y : EuclideanSpace ℝ (Fin m)) := by
    rw [hψ.isEmbedding.isInducing.continuousAt_iff]
    exact hc.congr (hin.mono fun z hz => hz.symm)
  -- finitely many values form an immersion
  obtain ⟨T, hT⟩ := exists_finset_eq_zero
    (fun γ => (fderiv ℝ (fun z => coord (E := E) ψ (ψ x) z γ) x).toLinearMap)
    (eq_zero_of_fderiv_coord hψ x)
  let F : EuclideanSpace ℝ (Fin n) → T → E := fun z γ => coord (E := E) ψ (ψ x) z γ
  have hF : ContDiffAt ℝ ∞ F x := contDiffAt_pi.2 fun γ => contDiffAt_coord hψ x γ (ψ x) rfl
  have hinj : Injective (fderiv ℝ F x) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => hT v fun γ hγ => ?_
    exact (DFunLike.congr_fun (fderiv_apply (i := (⟨γ, hγ⟩ : T))
      (hF.differentiableAt (by simp))) v).trans (congrFun hv ⟨γ, hγ⟩)
  obtain ⟨Λ₀, hΛ₀⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℝ F x).toLinearMap
    (LinearMap.ker_eq_bot.2 hinj)
  let Λ : (T → E) →L[ℝ] EuclideanSpace ℝ (Fin n) := Λ₀.toContinuousLinearMap
  have hΛF : ContDiffAt ℝ ∞ (fun z => Λ (F z)) x :=
    Λ.contDiff.contDiffAt.comp (x : EuclideanSpace ℝ (Fin n)) hF
  have hderiv : HasFDerivAt (fun z => Λ (F z))
      ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x := by
    refine (Λ.hasFDerivAt.comp (x : EuclideanSpace ℝ (Fin n))
      (hF.differentiableAt (by simp)).hasFDerivAt).congr_fderiv ?_
    ext1 v
    exact DFunLike.congr_fun hΛ₀ v
  let g := hΛF.localInverse hderiv (by simp)
  let K : EuclideanSpace ℝ (Fin m) → T → E := fun z γ => coord (E := E) χ (ψ x) z γ
  have hK : ContDiffAt ℝ ∞ K y :=
    contDiffAt_pi.2 fun γ => contDiffAt_coord hχ y γ (ψ x) (DFunLike.congr_fun h (γ : π))
  have hKF : K y = F x := by
    funext γ
    simp only [K, F, coord, hy, extendParam_coe]
  have hleft : ∀ᶠ z in 𝓝 (y : EuclideanSpace ℝ (Fin m)),
      g (Λ (K z)) = (invFun ψ (extendParam χ z) : V) := by
    have ht : Tendsto (fun z => ((invFun ψ (extendParam χ z) : V) : EuclideanSpace ℝ (Fin n)))
        (𝓝 (y : EuclideanSpace ℝ (Fin m))) (𝓝 (x : EuclideanSpace ℝ (Fin n))) := by
      have h1 := (continuous_subtype_val.continuousAt.comp hτc).tendsto
      rwa [Function.comp_apply, hτy] at h1
    filter_upwards [ht.eventually ((hΛF.toOpenPartialHomeomorph _ hderiv
        (by simp)).eventually_left_inverse
          (hΛF.mem_toOpenPartialHomeomorph_source hderiv (by simp))), hin] with z hz hz'
    refine Eq.trans (congrArg (fun k => g (Λ k)) (funext fun γ => ?_)) hz
    simp only [K, F, coord, extendParam_coe, hz']
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (hleft.mono fun z hz => hz.symm)
  have hg : DifferentiableAt ℝ g (Λ (K y)) := by
    rw [hKF]
    exact (hΛF.to_localInverse hderiv (by simp)).differentiableAt (by simp)
  exact hg.comp (y : EuclideanSpace ℝ (Fin m)) (f := fun z => Λ (K z))
    (Λ.differentiableAt.comp (y : EuclideanSpace ℝ (Fin m)) (hK.differentiableAt (by simp)))

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- The two changes of parameters are inverse to each other. -/
theorem transition_transition [Nonempty V] [Nonempty W] (hχ : IsLocalParametrization 𝓘(ℝ, E) χ)
    (y : W) (h : χ y ∈ range ψ) :
    ((invFun χ (extendParam ψ (invFun ψ (extendParam χ y) : V)) : W) :
      EuclideanSpace ℝ (Fin m)) = y := by
  let _ := homTopology π G
  rw [extendParam_coe, extendParam_coe, invFun_eq h, leftInverse_invFun hχ.isEmbedding.injective]

/-- Parametrisations that meet have the same dimension. -/
theorem eq_of_range_inter (hψ : IsLocalParametrization 𝓘(ℝ, E) ψ)
    (hχ : IsLocalParametrization 𝓘(ℝ, E) χ) (x : V) (y : W) (h : χ y = ψ x) : m = n := by
  have key : ∀ {n m : ℕ} {V : Opens (EuclideanSpace ℝ (Fin n))}
      {W : Opens (EuclideanSpace ℝ (Fin m))} {ψ : V → (π →* G)} {χ : W → (π →* G)},
      IsLocalParametrization 𝓘(ℝ, E) ψ → IsLocalParametrization 𝓘(ℝ, E) χ →
      ∀ (x : V) (y : W), χ y = ψ x → m ≤ n := by
    intro n m V W ψ χ hψ hχ x y h
    have : Nonempty V := ⟨x⟩
    have : Nonempty W := ⟨y⟩
    let _ := homTopology π G
    let τ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) :=
      fun z => (invFun ψ (extendParam χ z) : V)
    let σ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
      fun z => (invFun χ (extendParam ψ z) : W)
    have hτ : HasFDerivAt τ (fderiv ℝ τ y) y := (differentiableAt_transition hψ hχ x y h).hasFDerivAt
    have hτy : τ y = x := by
      simp only [τ, extendParam_coe, h, leftInverse_invFun hψ.isEmbedding.injective x]
    have hσ : HasFDerivAt σ (fderiv ℝ σ (τ y)) (τ y) := by
      rw [hτy]
      exact (differentiableAt_transition hχ hψ y x h.symm).hasFDerivAt
    have hid : σ ∘ τ =ᶠ[𝓝 (y : EuclideanSpace ℝ (Fin m))] id := by
      have hc := continuousAt_extendParam hχ y
      filter_upwards [hc.preimage_mem_nhds (hψ.isOpen_range.mem_nhds
        ⟨x, ((extendParam_coe χ y).trans h).symm⟩), W.isOpen.mem_nhds y.2] with z hz hzW
      refine transition_transition hχ ⟨z, hzW⟩ ?_
      rwa [← extendParam_coe χ ⟨z, hzW⟩]
    have hcomp := (hσ.comp (y : EuclideanSpace ℝ (Fin m)) hτ).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq hid)
    have hinj : Injective (fderiv ℝ τ y) := fun v w hvw => by
      have h1 := DFunLike.congr_fun hcomp v
      have h2 := DFunLike.congr_fun hcomp w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, hvw]
    simpa using LinearMap.finrank_le_finrank_of_injective
      (f := (fderiv ℝ τ y).toLinearMap) hinj
  exact le_antisymm (key hψ hχ x y h) (key hχ hψ y x h.symm)

/-- **Null sets do not depend on the parametrisation**: representations in the range of `ψ` whose
parameters in `ψ` form a null set have a null set of parameters in `χ`. -/
theorem volume_preimage_eq_zero (hψ : IsLocalParametrization 𝓘(ℝ, E) ψ)
    (hχ : IsLocalParametrization 𝓘(ℝ, E) χ) {A : Set (π →* G)} (hA : A ⊆ range ψ)
    (h : volume (Subtype.val '' (ψ ⁻¹' A)) = 0) : volume (Subtype.val '' (χ ⁻¹' A)) = 0 := by
  obtain hemp | ⟨y, hy⟩ := (χ ⁻¹' A).eq_empty_or_nonempty
  · simp [hemp]
  obtain ⟨x, hx⟩ := hA hy
  obtain rfl := eq_of_range_inter hψ hχ x y hx.symm
  have : Nonempty V := ⟨x⟩
  have : Nonempty W := ⟨y⟩
  let _ := homTopology π G
  let σ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun z => (invFun χ (extendParam ψ z) : W)
  have hs : volume (Subtype.val '' (ψ ⁻¹' (A ∩ range χ))) = 0 :=
    measure_mono_null (image_mono (preimage_mono inter_subset_left)) h
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (f := σ) ?_ hs)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw⟩ := hA hz
    refine ⟨w, ⟨w, ⟨hw ▸ hz, hw ▸ mem_range_self z⟩, rfl⟩, ?_⟩
    simp only [σ, extendParam_coe, hw, leftInverse_invFun hχ.isEmbedding.injective z]
  · rintro _ ⟨w, ⟨-, z, hz⟩, rfl⟩
    exact (differentiableAt_transition hχ hψ z w hz.symm).differentiableWithinAt

end FurtherTheorems.PickrellXia
