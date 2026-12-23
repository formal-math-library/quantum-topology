import Canon.AlgebraicTopology.Spectrum.LSpectrum.LSpace.SpaceSetting
import Canon.Lemmas.Topology.CompactlyGeneratedLift
import Canon.Lemmas.Topology.CompactlyGeneratedProd

/-!
# Continuous actions among compactly generated spaces

An action `M × X → X` is continuous among compactly generated spaces exactly when it is continuous
along the continuous maps from compact Hausdorff spaces. So an action on a quotient of a compactly
generated space is continuous as soon as it is covered by a continuous map: no condition on the
quotient map is needed, as it is among topological spaces.

## Main results

* `SpaceSetting.continuousSMul_iff`
* `SpaceSetting.continuousSMul_of_isQuotientMap`
* `SpaceSetting.continuous_prod_compHaus`
* `SpaceSetting.continuous_curry_compHaus`
-/

universe u v w

open Topology

namespace AdditionalLemmas

/-- A disjoint union of quotient maps is a quotient map. -/
theorem isQuotientMap_sigmaMap {ι : Type*} {A : ι → Type*} {B : ι → Type*}
    [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)] {f : ∀ i, A i → B i}
    (hf : ∀ i, IsQuotientMap (f i)) : IsQuotientMap (Sigma.map id f) :=
  ⟨.of_isOpen_preimage_iff_isOpen fun s => by
    simp only [isOpen_sigma_iff]
    exact forall_congr' fun i => (hf i).isCoinducing.isOpen_preimage (s := Sigma.mk i ⁻¹' s),
    Function.surjective_id.sigma_map fun i => (hf i).surjective⟩

namespace SpaceSetting

/-- A space of the setting of compactly generated spaces is compactly generated. -/
instance {X : Type w} [TopologicalSpace X] [compactlyGenerated.IsSpace X] :
    UCompactlyGeneratedSpace.{w} X := by
  have h := IsSpace.continuous_id (𝒯 := compactlyGenerated) (X := X)
  exact ⟨continuous_id_iff_le.1 h⟩

/-- An action is continuous among compactly generated spaces exactly when it is continuous along the
continuous maps from compact Hausdorff spaces. -/
theorem continuousSMul_iff {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X]
    [SMul M X] : compactlyGenerated.ContinuousSMul M X ↔
      ∀ (S : CompHaus.{max u v}) (m : S → M) (x : S → X), Continuous m → Continuous x →
        Continuous fun s => m s • x s := by
  refine ⟨fun h S m x hm hx => ?_, fun h => ⟨?_⟩⟩
  · have hp := IsSpace.continuous_rng compactlyGenerated (hm.prodMk hx)
    have hc := h.continuous_smul.comp hp
    exact hc
  · have hc := continuous_of_forall_compHaus (X := M × X) (f := fun p => p.1 • p.2) fun S g =>
      h S _ _ (continuous_fst.comp g.continuous) (continuous_snd.comp g.continuous)
    exact hc

/-- An action on a quotient `q : A → B` of a compactly generated space is continuous among compactly
generated spaces as soon as it is covered by a map `M × A → A` that is continuous along the
continuous maps from compact Hausdorff spaces. -/
theorem continuousSMul_of_isQuotientMap {M : Type u} {A B : Type (max u v)} [TopologicalSpace M]
    [TopologicalSpace A] [TopologicalSpace B] [compactlyGenerated.IsSpace A] [SMul M B] {q : A → B}
    (hq : IsQuotientMap q) {α : M → A → A} (hqα : ∀ m a, q (α m a) = m • q a)
    (hα : ∀ (S : CompHaus.{max u v}) (m : S → M) (a : S → A), Continuous m → Continuous a →
      Continuous fun s => α (m s) (a s)) : compactlyGenerated.ContinuousSMul M B :=
  continuousSMul_iff.2 fun S m x hm hx => hq.continuous_comp_of_lift (k := 1) (fun m b => m • b 0)
    (fun S m a hm ha => by
      simp only [← hqα]
      exact hq.continuous.comp (hα S m (fun s => a s 0) hm ((continuous_apply 0).comp ha)))
    S m (fun s _ => x s) hm (continuous_pi fun _ => hx)

/-- A map out of the product of a compactly generated space and a compact Hausdorff space is
continuous as soon as it is so along the continuous maps from compact Hausdorff spaces. -/
theorem continuous_prod_compHaus {X : Type w} [TopologicalSpace X] [compactlyGenerated.IsSpace X]
    {K : CompHaus.{w}} {Y : Type v} [TopologicalSpace Y] {f : K × X → Y}
    (h : ∀ (S : CompHaus.{w}) (k : S → K) (x : S → X), Continuous k → Continuous x →
      Continuous fun s => f (k s, x s)) : Continuous f := by
  have : CompactlyGeneratedSpace (X × K) := compactlyGeneratedSpace_prod_of_compactSpace
  have hc : Continuous fun p : X × K => f (p.2, p.1) :=
    continuous_from_uCompactlyGeneratedSpace _ fun S g =>
      h S _ _ (continuous_snd.comp g.continuous) (continuous_fst.comp g.continuous)
  exact hc.comp continuous_swap

/-- A map from a compactly generated space `X` to the space of continuous maps `P → Z` out of a
compactly generated space is continuous as soon as its adjoint `X × P → Z` is so along the
continuous maps from compact Hausdorff spaces. -/
theorem continuous_curry_compHaus {X P : Type w} [TopologicalSpace X] [TopologicalSpace P]
    [compactlyGenerated.IsSpace X] [compactlyGenerated.IsSpace P] {Z : Type v} [TopologicalSpace Z]
    {φ : X → C(P, Z)} (h : ∀ (S : CompHaus.{w}) (x : S → X) (p : S → P), Continuous x →
      Continuous p → Continuous fun s => φ (x s) (p s)) : Continuous φ :=
  continuous_from_uCompactlyGeneratedSpace _ fun _ g =>
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_prod_compHaus
      fun T _ _ hk hx => h T _ _ (g.continuous.comp hk) hx)

end SpaceSetting

end AdditionalLemmas
