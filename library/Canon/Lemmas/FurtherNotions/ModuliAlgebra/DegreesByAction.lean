/-
The degrees of the moduli algebra are determined by the action of the quantum group.
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Object

/-!
# The action on the moduli algebra determines its degrees

The moduli algebra with the action of the quantum group underlies an algebra object of `Rep_q(G)`,
whose degrees lie in the root lattice.  The Cartan part of the quantum group separates the root
lattice at every unit `q`, so nothing is lost when the grading is left out.

## Main results

* `QuantumGroup.LusztigRep.apply_mem_weight`: linear maps that commute with the quantum group
  preserve the degrees in the root lattice.
* `FurtherNotions.ModuliAlgebra.exists_iso_moduliRep`: the object is determined by the action.
-/

open CategoryTheory QuantumGroup ChainFactorization

noncomputable section

namespace QuantumGroup.LusztigRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type*} [CommRing k] {q : kˣ}

/-- Between objects with degrees in the root lattice, a linear map that commutes with the quantum
group preserves the degrees. -/
theorem apply_mem_weight {V W : LusztigRep G k q}
    (hV : ∀ x ∉ LinearMap.range (Finsupp.linearCombination ℤ G.root), V.weight x = ⊥)
    (hW : ∀ x ∉ LinearMap.range (Finsupp.linearCombination ℤ G.root), W.weight x = ⊥)
    {f : V.V →ₗ[k] W.V} (hf : ∀ a v, f (V.ρ a v) = W.ρ a (f v)) (x : Λ) (v : V.V)
    (hv : v ∈ V.weight x) : f v ∈ W.weight x := by
  classical
  by_cases hx : x ∈ LinearMap.range (Finsupp.linearCombination ℤ G.root)
  · obtain ⟨ν, rfl⟩ := hx
    obtain ⟨S, hS⟩ : ∃ S : Finset (I →₀ ℤ), ∀ u : RestrictedUq G.latticeDatum k q,
        (∀ w ∈ W.weight (Finsupp.linearCombination ℤ G.root ν), W.ρ u w = w) →
        (∀ ν' ∈ S, ν' ≠ ν → ∀ w ∈ W.weight (Finsupp.linearCombination ℤ G.root ν'),
          W.ρ u w = 0) →
          W.ρ u (f v) ∈ W.weight (Finsupp.linearCombination ℤ G.root ν) := by
      generalize f v = y
      have h : y ∈ ⨆ x, W.weight x := W.iSup_weight ▸ Submodule.mem_top
      induction h using Submodule.iSup_induction' with
      | zero => exact ⟨∅, fun u _ _ => by rw [map_zero]; exact zero_mem _⟩
      | add w w' _ _ h h' =>
        obtain ⟨S, hS⟩ := h
        obtain ⟨S', hS'⟩ := h'
        refine ⟨S ∪ S', fun u hu hu' => ?_⟩
        rw [map_add]
        exact add_mem (hS u hu fun ν' h => hu' ν' (Finset.mem_union_left _ h))
          (hS' u hu fun ν' h => hu' ν' (Finset.mem_union_right _ h))
      | mem x w hw =>
        by_cases hx : x ∈ LinearMap.range (Finsupp.linearCombination ℤ G.root)
        · obtain ⟨ν', rfl⟩ := hx
          refine ⟨{ν'}, fun u hu hu' => ?_⟩
          by_cases h : ν' = ν
          · subst h
            rwa [hu w hw]
          · rw [hu' ν' (Finset.mem_singleton_self _) h w hw]
            exact zero_mem _
        · rw [hW x hx, Submodule.mem_bot] at hw
          exact ⟨∅, fun u _ _ => by rw [hw, map_zero]; exact zero_mem _⟩
    obtain ⟨u, hu⟩ := exists_weightProjector G q S ν
    have h := hS u (hu W).1 (hu W).2
    rwa [← hf, (hu V).1 v hv] at h
  · rw [hV x hx, Submodule.mem_bot] at hv
    rw [hv, map_zero]
    exact zero_mem _

end QuantumGroup.LusztigRep

namespace FurtherNotions.ModuliAlgebra

open FurtherTheory.CharacterVariety

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q) (g : ℕ)

/-- The degrees of the moduli algebra lie in the root lattice. -/
theorem weight_moduliRep_eq_bot (x : Λ)
    (hx : x ∉ LinearMap.range (Finsupp.linearCombination ℤ G.root)) :
    (moduliRep D g).weight x = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  obtain ⟨a, rfl⟩ := (toRep D g).surjective v
  have h : weightVectors (moduliAlgebra.action D g) x = ∅ :=
    Set.eq_empty_of_forall_notMem fun b hb => hx hb.1
  rw [toRep_mem_weight, weightSpan, h, Submodule.span_empty, Submodule.mem_bot] at hv
  rw [hv, map_zero]

/-- **The action determines the moduli algebra as an object of `Rep_q(G)`**: it is the object
`moduliRep D g`, whose degrees lie in the root lattice, and every linear bijection from the moduli
algebra to another such object that commutes with the quantum group is an isomorphism from it. -/
theorem exists_iso_moduliRep :
    (∀ x ∉ LinearMap.range (Finsupp.linearCombination ℤ G.root), (moduliRep D g).weight x = ⊥) ∧
      (∀ h a, toRep D g ((moduliAlgebra.action D g).act h a) =
        (moduliRep D g).ρ h (toRep D g a)) ∧
      ∀ W : LusztigRep G ℂ q,
        (∀ x ∉ LinearMap.range (Finsupp.linearCombination ℤ G.root), W.weight x = ⊥) →
        ∀ e : moduliAlgebra D g ≃ₗ[ℂ] W.V,
          (∀ h a, e ((moduliAlgebra.action D g).act h a) = W.ρ h (e a)) →
            ∃ i : moduliRep D g ≅ W, ∀ a, i.hom.1 (toRep D g a) = e a := by
  refine ⟨weight_moduliRep_eq_bot D g, fun h a => (rho_toRep D g h a).symm, fun W hW e he => ?_⟩
  let f : (moduliRep D g).V ≃ₗ[ℂ] W.V := (toRep D g).symm.trans e
  have hf (a v) : f ((moduliRep D g).ρ a v) = W.ρ a (f v) := by
    obtain ⟨b, rfl⟩ := (toRep D g).surjective v
    rw [rho_toRep]
    simp only [f, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, he]
  have hf' (a w) : f.symm (W.ρ a w) = (moduliRep D g).ρ a (f.symm w) :=
    f.injective (by rw [hf, f.apply_symm_apply, f.apply_symm_apply])
  exact ⟨LusztigRep.isoOfLinearEquiv f (fun a => LinearMap.ext (hf a))
    (LusztigRep.apply_mem_weight (f := f.toLinearMap) (weight_moduliRep_eq_bot D g) hW hf)
    (LusztigRep.apply_mem_weight (f := f.symm.toLinearMap) hW (weight_moduliRep_eq_bot D g) hf'),
    fun a => congrArg e ((toRep D g).symm_apply_apply a)⟩

end FurtherNotions.ModuliAlgebra

end
