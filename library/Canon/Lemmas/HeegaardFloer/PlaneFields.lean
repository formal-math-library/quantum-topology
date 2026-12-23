/-
Multiples of the complex structure of the plane in the space of fields of endomorphisms.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.Lemmas.FloerAnalysis.GenericCurves.Variation
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Complete
import Mathlib.Topology.Homotopy.Contractible

/-!
# Multiples of the complex structure of the plane

In the space of fields of endomorphisms of the tangent spaces of the plane the fields `(1 + t) J`
tend to the complex structure `J` when `t` tends to zero, so that `J` alone is not open, and the
value at a point is continuous, so that `J` and its conjugate `-J` together are not connected.

## Main results

* `HeegaardFloer.PlaneFields.not_isOpen_singleton`: the set of `J` alone is not open.
* `HeegaardFloer.PlaneFields.not_contractibleSpace_pair`: the set of `J` and `-J` is not
  contractible.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer.PathCoefficients FloerAnalysis

noncomputable section

namespace HeegaardFloer.PlaneFields

/-- The fields of endomorphisms of the tangent spaces of the plane. -/
abbrev Field : Type := EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)

/-- The field `(1 + t) J`, for the complex structure `J` of the plane: `J` itself for `t = 0`, and
its conjugate `-J` for `t = -2`. -/
def scaled (t : ℝ) : Field :=
  fun x => complexStructure (Fin 1 → ℂ) x + t • complexStructure (Fin 1 → ℂ) x

theorem scaled_zero : scaled 0 = complexStructure (Fin 1 → ℂ) :=
  funext fun _ => (congrArg (_ + ·) (zero_smul ℝ _)).trans (add_zero _)

theorem scaled_apply (t : ℝ) (x v : Fin 1 → ℂ) : scaled t x v = ((1 + t : ℝ) * Complex.I) • v := by
  show Complex.I • v + t • Complex.I • v = _
  rw [← Complex.coe_smul t (Complex.I • v), smul_smul, ← add_smul]
  push_cast
  ring_nf

theorem scaled_injective : Function.Injective scaled := by
  intro s t h
  have h1 := congrFun (ContinuousLinearMap.ext_iff.1 (congrFun h 0) fun _ => (1 : ℂ)) 0
  rw [scaled_apply, scaled_apply] at h1
  simpa using congrArg Complex.im h1

/-- The value of a field at a point depends continuously on the field. -/
theorem continuous_field_apply (x : Fin 1 → ℂ) :
    Continuous fun F : Field => (F x : (Fin 1 → ℂ) →L[ℝ] Fin 1 → ℂ) := by
  refine continuous_iff_continuousAt.2 fun F => ?_
  have h1 : Tendsto (β := PathSpace.Family (Fin 1 → ℂ) (Fin 1 → ℂ)) (fun G : Field => fun _ => G)
      (𝓝 F) (𝓝 fun _ => F) := (continuous_induced_dom (t := smoothPathTopology _)).tendsto F
  have h2 := PathSpace.tendsto_nhds_iff.1 h1 x 0 {((0 : ℝ), extChartAt 𝓘(ℝ, Fin 1 → ℂ) x x)}
    isCompact_singleton (singleton_subset_iff.2 ⟨⟨le_rfl, zero_le_one⟩, mem_extChartAt_target x⟩)
  have h3 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × (Fin 1 → ℂ))
    ((Fin 1 → ℂ) →L[ℝ] Fin 1 → ℂ) 0).continuous.tendsto _).comp (h2.tendsto_at (mem_singleton _))
  simp only [Function.comp_def, ContinuousMultilinearMap.apply_apply,
    iteratedFDerivWithin_zero_apply] at h3
  have h4 : ∀ G : Field, coefficients (fun _ => G) x (0, extChartAt 𝓘(ℝ, Fin 1 → ℂ) x x) = G x :=
    fun G => coefficients_self (fun _ => G) 0 x
  rw [h4 F] at h3
  exact h3.congr h4

/-- The fields `(1 + t) J` tend to `J`, with all derivatives, when `t` tends to zero. -/
theorem tendsto_scaled : Tendsto scaled (𝓝 0) (𝓝 (complexStructure (Fin 1 → ℂ) : Field)) := by
  refine (tendsto_comap_iff.2 ?_).mono_right (nhds_induced (T := smoothPathTopology _) _ _).ge
  refine PathSpace.tendsto_nhds_iff.2 fun x₀ k K hK hKs => ?_
  have hs : UniqueDiffOn ℝ (PathSpace.chartDomain (Fin 1 → ℂ) x₀) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (isOpen_extChartAt_target x₀).uniqueDiffOn
  have hJ := (contDiffOn_coefficients (GenericCurves.isAlmostComplexPath_complexStructurePath
    (d := 1) (X := Fin 1 → ℂ)).2 x₀).of_le (m := k) (by exact_mod_cast le_top)
  refine (tendstoUniformlyOn_add_smul (l := 𝓝 (0 : ℝ)) tendsto_id hs hJ hJ
    (contDiffOn_const (c := 0)) hK hKs).congr (Eventually.of_forall fun t p _ => ?_)
  have hc : coefficients (fun _ => scaled t) x₀ =
      coefficients (complexStructurePath (Fin 1 → ℂ)) x₀ +
        t • coefficients (complexStructurePath (Fin 1 → ℂ)) x₀ :=
    coefficients_add_smul (complexStructurePath (Fin 1 → ℂ)) (complexStructurePath (Fin 1 → ℂ)) t x₀
  show iteratedFDerivWithin ℝ k (_ + t • _ + t ^ 2 • fun _ => 0) _ p =
    iteratedFDerivWithin ℝ k (coefficients (fun _ => scaled t) x₀) _ p
  rw [hc, show (fun _ : ℝ × (Fin 1 → ℂ) => (0 : (Fin 1 → ℂ) →L[ℝ] Fin 1 → ℂ)) = 0 from rfl,
    smul_zero, add_zero]

/-- The complex structure alone is not open in the space of fields of the plane. -/
theorem not_isOpen_singleton : ¬ IsOpen ({complexStructure (Fin 1 → ℂ)} : Set Field) := by
  intro h
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), scaled t ∈ ({complexStructure (Fin 1 → ℂ)} : Set Field) :=
    tendsto_scaled.eventually (h.mem_nhds (mem_singleton _))
  obtain ⟨t, ht, ht0⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), scaled t ∈ ({complexStructure (Fin 1 → ℂ)} : Set Field) ∧
      t ∈ ({0}ᶜ : Set ℝ)).exists
  rw [mem_singleton_iff, ← scaled_zero] at ht
  exact ht0 (scaled_injective ht)

/-- The complex structure of the plane and its conjugate together are not contractible. -/
theorem not_contractibleSpace_pair :
    ¬ ContractibleSpace ↥({scaled 0, scaled (-2)} : Set Field) := by
  intro hc
  have hφ : Continuous fun L : (Fin 1 → ℂ) →L[ℝ] Fin 1 → ℂ => (L (fun _ => 1) 0).im :=
    Complex.continuous_im.comp ((continuous_apply 0).comp
      (ContinuousLinearMap.apply ℝ (Fin 1 → ℂ) fun _ : Fin 1 => (1 : ℂ)).continuous)
  have hv : ∀ t : ℝ, (scaled t 0 (fun _ => 1) 0).im = 1 + t := fun t => by
    rw [scaled_apply]
    simp
  obtain ⟨⟨F, hF⟩, h0⟩ := mem_range_of_exists_le_of_exists_ge
    (hφ.comp ((continuous_field_apply (0 : Fin 1 → ℂ)).comp
      (continuous_subtype_val (p := (· ∈ ({scaled 0, scaled (-2)} : Set Field))))))
    (c := 0) ⟨⟨scaled (-2), Or.inr rfl⟩, (hv (-2)).trans_le (by norm_num)⟩
    ⟨⟨scaled 0, Or.inl rfl⟩, (by norm_num : (0 : ℝ) ≤ 1 + 0).trans_eq (hv 0).symm⟩
  rcases hF with rfl | rfl
  · exact absurd ((hv 0).symm.trans h0) (by norm_num)
  · exact absurd ((hv (-2)).symm.trans h0) (by norm_num)

end HeegaardFloer.PlaneFields
