/-
Homotopy equivalences of complexes that are not isomorphisms.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.EquivariantHomotopy

/-!
# Homotopy equivalences that are no isomorphisms

The cone of the identity is contractible by a homotopy commuting with the variable, so a complex
is homotopy equivalent to its sum with such a cone, by maps that are no strict inverses, and the
cone to the zero complex.  If the variable of the two-step complex is its differential, the same
zero maps are no equivariant inverses.

## Main results

* `FloerTheory.HomotopyEquivalenceExamples.areHomotopic_id_zero_cone`: contractibility of the cone.
* `FloerTheory.HomotopyEquivalenceExamples.isEquivariantHomotopyInverse_inl_fst`: sums with
  contractible complexes.
* `FloerTheory.HomotopyEquivalenceExamples.isEquivariantHomotopyInverse_zero`: a contractible
  complex and the zero complex.
* `FloerTheory.HomotopyEquivalenceExamples.exists_not_bijective`: an equivalence that is neither
  injective nor surjective with its inverse, on a complex with homology.
-/

namespace FloerTheory.HomotopyEquivalenceExamples

open FloerAnalysis LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {U δ : Module.End R M} {V d : Module.End R N}

/-- The identity of the cone of the identity is equivariantly homotopic to zero. -/
theorem areHomotopic_id_zero_cone (U : Module.End R M) :
    AreEquivariantlyHomotopic (U.prodMap U) (inl R M M ∘ₗ snd R M M) (U.prodMap U)
      (inl R M M ∘ₗ snd R M M) (1 : Module.End R (M × M)) 0 := by
  refine ⟨⟨rfl, rfl⟩, ⟨by simp, by simp⟩, inr R M M ∘ₗ fst R M M, ?_, ?_⟩
  · exact LinearMap.ext fun x => Prod.ext (by simp) (by simp)
  · exact LinearMap.ext fun x => Prod.ext (by simp) (by simp)

/-- A complex is homotopy equivalent to its sum with a contractible one, by the inclusion and the
projection. -/
theorem isEquivariantHomotopyInverse_inl_fst
    (h : AreEquivariantlyHomotopic V d V d (1 : Module.End R N) 0) :
    IsEquivariantHomotopyInverse U δ (U.prodMap V) (δ.prodMap d) (inl R M N) (fst R M N) := by
  obtain ⟨-, -, H, hU, hH⟩ := h
  have hinl : IsEquivariantChainMap U δ (U.prodMap V) (δ.prodMap d) (inl R M N) :=
    ⟨LinearMap.ext fun x => Prod.ext (by simp) (by simp),
      LinearMap.ext fun x => Prod.ext (by simp) (by simp)⟩
  have hfst : IsEquivariantChainMap (U.prodMap V) (δ.prodMap d) U δ (fst R M N) :=
    ⟨LinearMap.ext fun x => by simp, LinearMap.ext fun x => by simp⟩
  refine ⟨hinl, hfst, ?_, hinl.comp hfst, IsEquivariantChainMap.id,
    (0 : Module.End R M).prodMap (-H), ?_, ?_⟩
  · rw [fst_comp_inl]
    exact IsEquivariantChainMap.id.homotopic
  · refine LinearMap.ext fun x => Prod.ext (by simp) ?_
    simpa using LinearMap.congr_fun hU x.2
  · refine LinearMap.ext fun x => Prod.ext (by simp) ?_
    have := LinearMap.congr_fun hH x.2
    simp only [sub_zero, Module.End.one_apply, LinearMap.add_apply, coe_comp,
      Function.comp_apply] at this
    simp only [LinearMap.sub_apply, id_coe, id_eq, coe_comp, Function.comp_apply,
      LinearMap.add_apply, prodMap_apply, LinearMap.neg_apply, map_neg, inl_apply, fst_apply,
      Prod.snd_sub, zero_sub, Prod.snd_add]
    exact (congrArg Neg.neg this).trans (neg_add _ _)

/-- The zero maps between a contractible complex and the zero complex are homotopy inverse. -/
theorem isEquivariantHomotopyInverse_zero
    (h : AreEquivariantlyHomotopic V d V d (1 : Module.End R N) 0) :
    IsEquivariantHomotopyInverse V d (0 : Module.End R PUnit) 0 0 0 := by
  refine ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ?_, ?_⟩
  · rw [comp_zero]
    exact h.symm
  · rw [show (0 : N →ₗ[R] PUnit) ∘ₗ (0 : PUnit →ₗ[R] N) = LinearMap.id from
      LinearMap.ext fun _ => rfl]
    exact IsEquivariantChainMap.id.homotopic

/-- On a complex with homology there is a pair of homotopy inverses that are no strict
inverses: the inclusion is not onto, the projection is not injective. -/
theorem exists_not_bijective :
    ∃ (V d : Module.End (ZMod 2) (ZMod 2 × (ZMod 2 × ZMod 2)))
      (φ : ZMod 2 →ₗ[ZMod 2] ZMod 2 × (ZMod 2 × ZMod 2))
      (ψ : ZMod 2 × (ZMod 2 × ZMod 2) →ₗ[ZMod 2] ZMod 2),
      IsEquivariantHomotopyInverse (1 : Module.End (ZMod 2) (ZMod 2)) 0 V d φ ψ ∧
        ¬ Function.Surjective φ ∧ ¬ Function.Injective ψ ∧ φ ∘ₗ ψ ≠ LinearMap.id := by
  refine ⟨_, _, _, _, isEquivariantHomotopyInverse_inl_fst
    (areHomotopic_id_zero_cone (1 : Module.End (ZMod 2) (ZMod 2))), fun h => ?_, fun h => ?_,
      fun h => ?_⟩
  · obtain ⟨a, ha⟩ := h (0, (1, 0))
    simpa using congrArg (fun p => p.2.1) ha
  · simpa using @h (0, (1, 0)) (0, (0, 0)) rfl
  · simpa using congrArg (fun p => p.2.1) (LinearMap.congr_fun h (0, (1, 0)))

/-- If the variable of the two-step complex is its differential, it is not equivariantly
equivalent to zero. -/
theorem not_isEquivariantHomotopyInverse_zero_of_variable_eq_differential [Nontrivial R] :
    ¬ IsEquivariantHomotopyInverse (inl R R R ∘ₗ snd R R R) (inl R R R ∘ₗ snd R R R)
      (0 : Module.End R PUnit) 0 0 0 := by
  rintro ⟨-, -, ⟨-, -, H, hU, hH⟩, -⟩
  rw [hU] at hH
  simpa using congrArg Prod.snd (LinearMap.congr_fun hH ((0 : R), (1 : R)))

/-- A map homotopic to a homotopy inverse is one. -/
theorem isEquivariantHomotopyInverse_of_homotopic {φ : M →ₗ[R] N} {ψ ψ' : N →ₗ[R] M}
    (h : IsEquivariantHomotopyInverse U δ V d φ ψ)
    (e : AreEquivariantlyHomotopic V d U δ ψ' ψ) :
    IsEquivariantHomotopyInverse U δ V d φ ψ' :=
  ⟨h.1, e.1, (e.comp_right h.1).trans h.2.2.1, (e.comp_left h.1).trans h.2.2.2⟩

end FloerTheory.HomotopyEquivalenceExamples
