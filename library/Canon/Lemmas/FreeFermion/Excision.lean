import Canon.Lemmas.FreeFermion.Relative
import Canon.Lemmas.FreeFermion.Table
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Excision

An equivariant map of compact Hausdorff pairs which is a bijection between the complements of the
subspaces gives an isomorphism of relative phases.

## Main results

* `FreeFermion.Relative.excise`: excision.
-/

namespace FreeFermion.Relative

open KTheory Topology

variable {G : Symm} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {τ : G.ι → C(X, X)} {τ' : G.ι → C(X', X')} {Y : Set X} {Y' : Set X'}

/-- The symmetries on a collapsed space. -/
noncomputable def collapseAct (τ : G.ι → C(X, X)) (hτ : ∀ i, Set.MapsTo (τ i) Y Y) :
    G.ι → C(Collapse X Y, Collapse X Y) := fun i =>
  ⟨collapseLift (fun x => collapseIncl Y (τ i x)) (collapsePoint Y)
      fun _ hx => collapseIncl_of_mem (hτ i hx),
    continuous_collapseLift _ _ ((collapseIncl Y).continuous.comp (τ i).continuous)⟩

/-- The map of collapsed spaces of a map of pairs. -/
noncomputable def collapseMap (f : C(X, X')) (hf : Set.MapsTo f Y Y') :
    C(Collapse X Y, Collapse X' Y') :=
  ⟨collapseLift (fun x => collapseIncl Y' (f x)) (collapsePoint Y')
      fun _ hx => collapseIncl_of_mem (hf hx),
    continuous_collapseLift _ _ ((collapseIncl Y').continuous.comp f.continuous)⟩

/-- A bijection between the complements gives a bijection of collapsed spaces. -/
theorem bijective_collapseMap (f : C(X, X')) (hf : Set.MapsTo f Y Y') (hpre : f ⁻¹' Y' ⊆ Y)
    (inj : Set.InjOn f Yᶜ) (surj : Y'ᶜ ⊆ Set.range f) :
    Function.Bijective (collapseMap f hf) := by
  have hx : ∀ x, collapseMap f hf (collapseIncl Y x) = collapsePoint Y' →
      collapseIncl Y x = collapsePoint Y := fun x h => by
    rcases (collapse_mk_eq_iff _ _).1 h with h' | ⟨h', -⟩
    · exact absurd h' Sum.inl_ne_inr
    · exact collapseIncl_of_mem (hpre h')
  refine ⟨fun z w hzw => ?_, fun z => ?_⟩
  · induction z using collapse_cases with
    | hi x =>
      induction w using collapse_cases with
      | hi y =>
        rcases (collapse_mk_eq_iff _ _).1 hzw with h | ⟨h, h'⟩
        · by_cases hY : x ∈ Y
          · have hy : y ∈ Y := hpre (show f y ∈ Y' from Sum.inl_injective h ▸ hf hY)
            rw [collapseIncl_of_mem hY, collapseIncl_of_mem hy]
          · exact congrArg _ (inj hY (fun hy => hY (hpre
              (show f x ∈ Y' from (Sum.inl_injective h).symm ▸ hf hy))) (Sum.inl_injective h))
        · rw [collapseIncl_of_mem (hpre h), collapseIncl_of_mem (hpre h')]
      | hp => exact hx x hzw
    | hp =>
      induction w using collapse_cases with
      | hi y => exact (hx y hzw.symm).symm
      | hp => rfl
  · induction z using collapse_cases with
    | hi x' =>
      by_cases h : x' ∈ Y'
      · exact ⟨collapsePoint Y, (collapseIncl_of_mem h).symm⟩
      · obtain ⟨x, rfl⟩ := surj h
        exact ⟨collapseIncl Y x, rfl⟩
    | hp => exact ⟨collapsePoint Y, rfl⟩

/-- **Excision**: pairs with the same complement have the same phases. -/
noncomputable def excise [CompactSpace X] [T2Space X] [CompactSpace X'] [T2Space X']
    (hY : IsClosed Y) (hY' : IsClosed Y') (hτ : ∀ i, Set.MapsTo (τ i) Y Y)
    (hτ' : ∀ i, Set.MapsTo (τ' i) Y' Y') (f : C(X, X')) (hf : Data.IsMap τ Y τ' Y' f)
    (hpre : f ⁻¹' Y' ⊆ Y) (inj : Set.InjOn f Yᶜ) (surj : Y'ᶜ ⊆ Set.range f) :
    Phases G τ' Y' ≃+ Phases G τ Y :=
  haveI := t2Space_collapse hY'
  let h := (collapseMap f hf.mapsTo).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (bijective_collapseMap f hf.mapsTo hpre inj surj))
  have hcomm : ∀ i z, h (collapseAct τ hτ i z) = collapseAct τ' hτ' i (h z) := fun i z => by
    induction z using collapse_cases with
    | hi x => exact congrArg (collapseIncl Y') (hf.comm i x)
    | hp => rfl
  (collapseEquiv (τ := τ') (τZ := collapseAct τ' hτ') hY' (fun _ _ => rfl) fun _ => rfl).symm.trans
    ((Phases.mapEquiv (τ := collapseAct τ' hτ') (τ' := collapseAct τ hτ)
      ⟨h, h.continuous⟩ ⟨h.symm, h.symm.continuous⟩
      ⟨hcomm, fun _ hz => by cases hz; exact rfl⟩
      ⟨fun i z => h.injective (by
          rw [ContinuousMap.coe_mk, h.apply_symm_apply, hcomm, h.apply_symm_apply]),
        fun _ hz => by cases hz; exact h.injective (by
          rw [ContinuousMap.coe_mk, h.apply_symm_apply]; rfl)⟩
      h.apply_symm_apply h.symm_apply_apply).trans
    (collapseEquiv (τ := τ) (τZ := collapseAct τ hτ) hY (fun _ _ => rfl) fun _ => rfl))

end FreeFermion.Relative
