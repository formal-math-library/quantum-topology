import Canon.Lemmas.LanglandsSatake.Fibre.FormalAssociativity
import Canon.Lemmas.LanglandsSatake.Fibre.TransportImage

/-!
# The decomposition of the classes of a pair

In the family of a pair `A`, `B` the classes of the pair are products of classes of the family of
`A` alone with classes of `B`, and the restrictions to both fibres act on the first factor, up to
the sign `σ` of a class of `B`. At the generic fibre the classes of `H A ⊗ H B` are the products of
the classes `s₁` of `A` with those of `B`, by the invariance of `B` along jets. So the transport
carries them onto the products of the lifts `lA` of `A` at the special fibre, as soon as it
carries `s₁` onto `lA`, and this is the decomposition that the associativity asks.

## Main results

* `LanglandsSatake.map_comap_range_eq_of_comp`: the transport of an image that lifts.
* `LanglandsSatake.lift_conditions_of_unit`: the transport of one factor from that with the unit.
* `LanglandsSatake.map_comap_range_eq_box`: the image of the transport is made of products.
* `LanglandsSatake.pair_decomposition`: injectivity and the image at the special fibre.
-/

noncomputable section

open scoped TensorProduct

namespace LanglandsSatake

variable {K : Type*} [Field K] {Γ P₀ P₁ V₀ V₁ : Type*} [AddCommGroup Γ] [Module K Γ]
  [AddCommGroup P₀] [Module K P₀] [AddCommGroup P₁] [Module K P₁] [AddCommGroup V₀] [Module K V₀]
  [AddCommGroup V₁] [Module K V₁] {R₀ : Γ →ₗ[K] P₀} {R₁ : Γ →ₗ[K] P₁} {j₀ : V₀ →ₗ[K] P₀}
  {j₁ : V₁ →ₗ[K] P₁}

/-- If `j₁` lifts along an injective restriction to the family, the image of its transport is
that of the lift. -/
theorem map_comap_range_eq_of_comp (h₁ : Function.Injective R₁) (σ : V₁ →ₗ[K] Γ)
    (hσ : R₁ ∘ₗ σ = j₁) : (j₁.range.comap R₁).map R₀ = (R₀ ∘ₗ σ).range := by
  rw [← hσ, LinearMap.range_comp, Submodule.comap_map_eq_of_injective h₁, ← LinearMap.range_comp]

variable {ΓA Q₀ Q₁ HA HB : Type*} [AddCommGroup ΓA] [Module K ΓA] [AddCommGroup Q₀] [Module K Q₀]
  [AddCommGroup Q₁] [Module K Q₁] [AddCommGroup HA] [Module K HA] [AddCommGroup HB] [Module K HB]
  {r₀ : ΓA →ₗ[K] Q₀} {r₁ : ΓA →ₗ[K] Q₁} {s₁ : HA →ₗ[K] Q₁} {lA : HA →ₗ[K] Q₀}

/-- **One factor from the pair with the unit.** When the products `iS`, `i₀`, `i₁` with the class
of the unit are injective, the transport of the pair of `A` with the unit is that of `A`. -/
theorem lift_conditions_of_unit (iS : ΓA →ₗ[K] Γ) (i₀ : Q₀ →ₗ[K] P₀) (i₁ : Q₁ →ₗ[K] P₁)
    (hi₀ : Function.Injective i₀) (h₁ : Function.Injective R₁) (hr₁ : Function.Surjective r₁)
    (hR₀ : R₀ ∘ₗ iS = i₀ ∘ₗ r₀) (hR₁ : R₁ ∘ₗ iS = i₁ ∘ₗ r₁) (ρ₀ : V₀ ≃ₗ[K] HA)
    (ρ₁ : V₁ ≃ₗ[K] HA) (hj₀ : j₀ = i₀ ∘ₗ lA ∘ₗ ρ₀.toLinearMap)
    (hj₁ : j₁ = i₁ ∘ₗ s₁ ∘ₗ ρ₁.toLinearMap) (hj₀inj : Function.Injective j₀)
    (himage : (j₁.range.comap R₁).map R₀ = j₀.range) :
    Function.Injective lA ∧ ∃ ξ : HA →ₗ[K] ΓA, r₁ ∘ₗ ξ = s₁ ∧ (r₀ ∘ₗ ξ).range = lA.range := by
  refine ⟨?_, ?_⟩
  · have h : Function.Injective (i₀ ∘ₗ lA) := by
      intro x y hxy
      apply ρ₀.symm.injective
      exact hj₀inj (by simpa [hj₀] using hxy)
    exact Function.Injective.of_comp (f := i₀) h
  · obtain ⟨sec, hsec⟩ := r₁.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hr₁)
    refine ⟨sec ∘ₗ s₁, by rw [← LinearMap.comp_assoc, hsec, LinearMap.id_comp], ?_⟩
    have hσ : R₁ ∘ₗ (iS ∘ₗ sec ∘ₗ s₁ ∘ₗ ρ₁.toLinearMap) = j₁ := by
      refine LinearMap.ext fun v => (LinearMap.congr_fun hR₁ _).trans ?_
      rw [hj₁]
      exact congrArg i₁ (LinearMap.congr_fun hsec _)
    have h := map_comap_range_eq_of_comp (R₀ := R₀) h₁ _ hσ
    rw [himage, hj₀] at h
    refine (Submodule.map_injective_of_injective hi₀ ?_).symm
    calc lA.range.map i₀ = (i₀ ∘ₗ lA ∘ₗ ρ₀.toLinearMap).range := by
          rw [← LinearMap.range_comp, ← LinearMap.comp_assoc,
            LinearMap.range_comp_of_range_eq_top _ ρ₀.range]
      _ = (i₀ ∘ₗ (r₀ ∘ₗ sec ∘ₗ s₁) ∘ₗ ρ₁.toLinearMap).range :=
          h.trans (congrArg LinearMap.range (LinearMap.ext fun v => LinearMap.congr_fun hR₀ _))
      _ = (r₀ ∘ₗ sec ∘ₗ s₁).range.map i₀ := by
          rw [← LinearMap.range_comp, ← LinearMap.comp_assoc,
            LinearMap.range_comp_of_range_eq_top _ ρ₁.range]

variable (boxS : ΓA ⊗[K] HB →ₗ[K] Γ) {box₀ : Q₀ ⊗[K] HB →ₗ[K] P₀} {box₁ : Q₁ ⊗[K] HB →ₗ[K] P₁}
  (σ : HB ≃ₗ[K] HB)

/-- **The image of the transport is made of products.** -/
theorem map_comap_range_eq_box (h₁ : Function.Injective R₁)
    (hR₀ : R₀ ∘ₗ boxS = box₀ ∘ₗ TensorProduct.map r₀ σ.toLinearMap)
    (hR₁ : R₁ ∘ₗ boxS = box₁ ∘ₗ TensorProduct.map r₁ σ.toLinearMap)
    (e : V₁ ≃ₗ[K] HA ⊗[K] HB) (hj₁ : j₁ = box₁ ∘ₗ s₁.rTensor HB ∘ₗ e.toLinearMap)
    (ξ : HA →ₗ[K] ΓA) (hξ₁ : r₁ ∘ₗ ξ = s₁) (hξ₀ : (r₀ ∘ₗ ξ).range = lA.range) :
    (j₁.range.comap R₁).map R₀ = (box₀ ∘ₗ lA.rTensor HB).range := by
  have hm : ∀ (r : ΓA →ₗ[K] Q₀), TensorProduct.map r σ.toLinearMap ∘ₗ
      TensorProduct.map ξ σ.symm.toLinearMap = (r ∘ₗ ξ).rTensor HB := fun r =>
    TensorProduct.ext' fun x y => by simp
  have hσ : R₁ ∘ₗ (boxS ∘ₗ TensorProduct.map ξ σ.symm.toLinearMap ∘ₗ e.toLinearMap) = j₁ := by
    have hm₁ : TensorProduct.map r₁ σ.toLinearMap ∘ₗ TensorProduct.map ξ σ.symm.toLinearMap =
        s₁.rTensor HB := TensorProduct.ext' fun x y => by simp [← hξ₁]
    refine LinearMap.ext fun v => (LinearMap.congr_fun hR₁ _).trans ?_
    rw [hj₁]
    exact congrArg box₁ (LinearMap.congr_fun hm₁ _)
  have h₀ : R₀ ∘ₗ (boxS ∘ₗ TensorProduct.map ξ σ.symm.toLinearMap ∘ₗ e.toLinearMap) =
      (box₀ ∘ₗ (r₀ ∘ₗ ξ).rTensor HB) ∘ₗ e.toLinearMap :=
    LinearMap.ext fun v => (LinearMap.congr_fun hR₀ _).trans
      (congrArg box₀ (LinearMap.congr_fun (hm r₀) _))
  rw [map_comap_range_eq_of_comp h₁ _ hσ, h₀, LinearMap.range_comp_of_range_eq_top _ e.range,
    LinearMap.range_comp, LinearMap.range_comp, LinearMap.rTensor_range, hξ₀,
    ← LinearMap.rTensor_range]

/-- **The decomposition of a pair.** From the conditions of the transport of the pair, the
compatibility of the products with the restrictions and the transport of the first factor: `j₀`
is injective and its image is made of the products of the lifts of `A` with the classes of `B`,
which are injective. -/
theorem pair_decomposition (h₁ : Function.Injective R₁) (hj₀ : Function.Injective j₀)
    (himage : (j₁.range.comap R₁).map R₀ = j₀.range)
    (hR₀ : R₀ ∘ₗ boxS = box₀ ∘ₗ TensorProduct.map r₀ σ.toLinearMap)
    (hR₁ : R₁ ∘ₗ boxS = box₁ ∘ₗ TensorProduct.map r₁ σ.toLinearMap)
    (e : V₁ ≃ₗ[K] HA ⊗[K] HB) (hj₁ : j₁ = box₁ ∘ₗ s₁.rTensor HB ∘ₗ e.toLinearMap)
    (ξ : HA →ₗ[K] ΓA) (hξ₁ : r₁ ∘ₗ ξ = s₁) (hξ₀ : (r₀ ∘ₗ ξ).range = lA.range)
    (hbox : Function.Injective box₀) (hlA : Function.Injective lA) :
    Function.Injective j₀ ∧ Function.Injective (box₀ ∘ₗ lA.rTensor HB) ∧
      (box₀ ∘ₗ lA.rTensor HB).range = j₀.range :=
  ⟨hj₀, hbox.comp (Module.Flat.rTensor_preserves_injective_linearMap lA hlA),
    (map_comap_range_eq_box boxS σ h₁ hR₀ hR₁ e hj₁ ξ hξ₁ hξ₀).symm.trans himage⟩

end LanglandsSatake
