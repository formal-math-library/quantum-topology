/-
Generic parameters for a family of equations with a gauge group.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.SingularParameters
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.GDelta.Basic

/-!
# Generic parameters for equations with a gauge group

The solutions of an equation with a gauge group, for all values of a parameter, form a space `S`
without a linear structure.  Near each solution which is not regular, every solution is equivalent
to a zero of a Fredholm map whose derivative, with that in the parameter, is onto.  Then for
generic parameters all solutions are regular.

## Main results

* `FurtherProofs.PropertyP.exists_isGδ_of_nhds`: avoiding a countable union of images of small
  sets.
* `FurtherProofs.PropertyP.exists_isGδ_regular_parameters`: the theorem.
-/

open Set Filter Topology Function
open scoped ContDiff

namespace FurtherProofs.PropertyP

variable {S P : Type*} [TopologicalSpace S] [SecondCountableTopology S]

/-- If each point of `C` has a neighbourhood whose part in `C` is mapped into a closed set without
interior, then a dense `G_δ` does not meet the image of `C`. -/
theorem exists_isGδ_of_nhds [TopologicalSpace P] [BaireSpace P] {f : S → P} {C : Set S}
    (h : ∀ a ∈ C, ∃ N ∈ 𝓝 a, ∃ D : Set P, IsClosed D ∧ interior D = ∅ ∧ f '' (N ∩ C) ⊆ D) :
    ∃ G : Set P, IsGδ G ∧ Dense G ∧ ∀ a ∈ C, f a ∉ G := by
  choose! N hN D hD hint hsub using h
  obtain ⟨t, htC, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := N) fun x hx => mem_nhdsWithin_of_mem_nhds (hN x hx)
  refine ⟨⋂ x ∈ t, (D x)ᶜ, .biInter_of_isOpen htc fun x hx => (hD x (htC hx)).isOpen_compl,
    dense_biInter_of_isOpen (fun x hx => (hD x (htC hx)).isOpen_compl) htc fun x hx =>
      interior_eq_empty_iff_dense_compl.1 (hint x (htC hx)), fun a ha haG => ?_⟩
  obtain ⟨x, hx, hax⟩ := mem_iUnion₂.1 (hcov ha)
  exact mem_iInter₂.1 haG x hx (hsub x (htC hx) (mem_image_of_mem f ⟨hax, ha⟩))

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- **Generic parameters.**  The solutions `s` have parameters `π s`, and `C` is the set of those
which are not regular.  At each `s ∈ C` there is a map `F` of class `C^k` with the zero
`(0, π s)`, whose derivative there is onto and in the first variable Fredholm of index less than
`k`, such that every nearby solution in `C` gives a nearby zero of `F` with the same parameter at
which the derivative in the first variable is not onto.  Then for a dense `G_δ` of parameters all
solutions are regular. -/
theorem exists_isGδ_regular_parameters {k : ℕ} (hk : 1 ≤ k) {π : S → P} (hπ : Continuous π)
    {C : Set S}
    (h : ∀ s ∈ C, ∃ (U : Set (X × P)) (F : X × P → Z), IsOpen U ∧ ContDiffOn ℝ k F U ∧
      (0, π s) ∈ U ∧ F (0, π s) = 0 ∧ Surjective (fderiv ℝ F (0, π s)) ∧
      ((fderiv ℝ F (0, π s)).comp (.inl ℝ X P)).IsFredholm ∧
      ((fderiv ℝ F (0, π s)).comp (.inl ℝ X P)).toLinearMap.index < k ∧
      ∀ N ∈ 𝓝 (0 : X), ∀ᶠ s' in 𝓝 s, s' ∈ C → ∃ x ∈ N, F (x, π s') = 0 ∧
        ¬ Surjective ((fderiv ℝ F (x, π s')).comp (.inl ℝ X P))) :
    ∃ G : Set P, IsGδ G ∧ Dense G ∧ ∀ s, π s ∈ G → s ∉ C := by
  obtain ⟨G, hG, hGd, hGC⟩ := exists_isGδ_of_nhds (f := π) (C := C) fun s hs => by
    obtain ⟨U, F, hU, hF, hsU, hF0, hsurj, hfr, hi, hnear⟩ := h s hs
    obtain ⟨N, hN, hcl, hint⟩ := exists_nhds_singular_parameters hk hU hF hsU hF0 hsurj hfr hi
    rw [nhds_prod_eq, mem_prod_iff] at hN
    obtain ⟨N₁, hN₁, N₂, hN₂, hsub⟩ := hN
    refine ⟨_, inter_mem (hπ.continuousAt.preimage_mem_nhds hN₂) (hnear N₁ hN₁), _, hcl, hint, ?_⟩
    rintro _ ⟨s', ⟨⟨hs2, hs'⟩, hsC⟩, rfl⟩
    obtain ⟨x, hx, h0, hns⟩ := hs' hsC
    exact ⟨(x, π s'), ⟨hsub ⟨hx, hs2⟩, h0, hns⟩, rfl⟩
  exact ⟨G, hG, hGd, fun s hs hC => hGC s hC hs⟩

end FurtherProofs.PropertyP
