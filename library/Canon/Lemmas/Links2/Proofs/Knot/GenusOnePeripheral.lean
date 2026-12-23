/-
The subgroup of the boundary torus of a monodromy of a genus one fibred knot is the peripheral
subgroup of the knot.
-/
import Canon.Lemmas.Knot.GenusOneFibred.Proofs.Classification
import Canon.Lemmas.Links2.Proofs.Knot.ExteriorPeripheral

/-!
# Peripheral subgroups of genus one fibred knots

The group of a knot with a fibre surface of genus one is the group `MappingTorusGroup φ` of an
automorphism `φ` of the free group on two letters.  The subgroup `peripheral φ` that the commutator
of the letters and the stable letter generate is then the peripheral subgroup of the knot, the image
of the group of the boundary torus in the group of an exterior.

## Main results

* `Published2.Links.GenusOneFibred.exists_mulEquiv_peripheralSubgroup`: for every exterior of a knot
  with a fibre surface of genus one the two subgroups agree.
* `Published2.Links.GenusOneFibred.exists_peripheralSubgroup_eq_iff`: the automorphisms for which
  the first is the second for some knot.
-/

open Metric Knot Knot.GenusOneFibred
open scoped Manifold

namespace Published2.Links.GenusOneFibred

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {E F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {φ : MulAut (FreeGroup (Fin 2))}

/-- An isomorphism of the group of a monodromy with the group of a knot that carries `peripheral`
onto the subgroup of a peripheral pair gives one with the group of each exterior. -/
theorem exists_mulEquiv_of_pair (h : IsExterior K.carrier E) (x₀ : TopManifold.boundary 3 ↥E)
    {x : K.complement} {μ ℓ : FundamentalGroup K.complement x} (hp : IsPeripheralPair K μ ℓ)
    (e : MappingTorusGroup φ ≃* FundamentalGroup K.complement x)
    (he : (peripheral φ).map e.toMonoidHom = Subgroup.closure {μ, ℓ}) :
    ∃ e : MappingTorusGroup φ ≃* FundamentalGroup ↥E x₀,
      (peripheral φ).map e.toMonoidHom = peripheralSubgroup h x₀ := by
  obtain ⟨d, hd⟩ := ExteriorPeripheral.exists_mulEquiv_closure_pair h x₀ hp
  refine ⟨e.trans d, ?_⟩
  rw [← hd, ← he, Subgroup.map_map]
  rfl

/-- **The subgroup of the boundary torus of a monodromy is the peripheral subgroup of the knot.**
Let a knot of the 3-sphere have a fibre surface of genus one.  For each exterior `E` of the knot and
each base point `x₀` on its boundary an isomorphism of the group of the trefoil monodromy or of the
figure-eight monodromy with `π₁(E, x₀)` carries `GenusOneFibred.peripheral` onto
`Knot.peripheralSubgroup`, the image of `π₁(∂E, x₀)`. -/
theorem exists_mulEquiv_peripheralSubgroup (hF : IsFibreSurface K F)
    (hg : Surface.IsOfType F 1 1 0) (h : IsExterior K.carrier E)
    (x₀ : TopManifold.boundary 3 ↥E) :
    ∃ φ, (φ = trefoilMonodromy ∨ φ = figureEightMonodromy) ∧
      ∃ e : MappingTorusGroup φ ≃* FundamentalGroup ↥E x₀,
        (peripheral φ).map e.toMonoidHom = peripheralSubgroup h x₀ := by
  obtain ⟨x, μ, ℓ, φ, hp, hφ, e, he⟩ := exists_mulEquiv_of_isFibreSurface hF hg
  exact ⟨φ, hφ, exists_mulEquiv_of_pair h x₀ hp e he⟩

/-- The trefoil monodromy gives the group of a knot with the subgroup of a peripheral pair. -/
theorem exists_mulEquiv_trefoil :
    ∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : K.complement)
      (μ ℓ : FundamentalGroup K.complement x)
      (e : MappingTorusGroup trefoilMonodromy ≃* FundamentalGroup K.complement x),
      IsPeripheralPair K μ ℓ ∧
        (peripheral trefoilMonodromy).map e.toMonoidHom = Subgroup.closure {μ, ℓ} := by
  have h32 : Int.gcd 3 2 = 1 := by decide
  obtain ⟨x, μ, ℓ, ψ, hp, rfl | rfl, e, he⟩ := exists_mulEquiv_of_isFibreSurface
    (TrefoilFibre.isFibreSurface_closedFibre h32 1) (Milnor.isOfType_closedFibre 1)
  · exact ⟨_, x, μ, ℓ, e, hp, he⟩
  · obtain ⟨x₈, μ₈, ℓ₈, e₈, hp₈, he₈⟩ := exists_mulEquiv_figureEight
    refine (not_isotopicB_figureEight_torusKnot h32 ?_).elim
    rcases isotopicB_of_coarseEquivalent figureEight_isotopic_reverse
      (coarseEquivalent_of_monodromy hp hp₈ e he e₈ he₈) with h | h
    · exact h.symm
    · exact (h.trans figureEight_isotopic_mirror.toSphere.symm).symm

/-- **The automorphisms that belong to knots.**  For an automorphism `φ` of the free group on two
letters, some isomorphism of `MappingTorusGroup φ` with the group of an exterior of a knot carries
`GenusOneFibred.peripheral φ` onto `Knot.peripheralSubgroup` exactly when `φ` fixes the commutator
of the letters and no homomorphism to an abelian group but the trivial one is invariant under
`φ`. -/
theorem exists_peripheralSubgroup_eq_iff :
    (∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (h : IsExterior K.carrier E)
      (x₀ : TopManifold.boundary 3 ↥E) (e : MappingTorusGroup φ ≃* FundamentalGroup ↥E x₀),
      (peripheral φ).map e.toMonoidHom = peripheralSubgroup h x₀) ↔
    φ boundaryWord = boundaryWord ∧ ∀ (N : Type) [CommGroup N] (ρ : FreeGroup (Fin 2) →* N),
      (∀ x, ρ (φ x) = ρ x) → ρ = 1 := by
  constructor
  · rintro ⟨K, E, h, x₀, e, he⟩
    refine ⟨?_, fun N _ ρ hρ => MonoidHom.ext fun x => ?_⟩
    · -- the elements of the peripheral subgroup commute
      obtain ⟨J⟩ := h.nonempty_mulEquiv_fundamentalGroup_boundary x₀
      have hc : ∀ p ∈ peripheral φ, ∀ q ∈ peripheral φ, Commute p q := fun p hp q hq => by
        obtain ⟨a, ha⟩ : e p ∈ peripheralSubgroup h x₀ := he ▸ ⟨p, hp, rfl⟩
        obtain ⟨b, hb⟩ : e q ∈ peripheralSubgroup h x₀ := he ▸ ⟨q, hq, rfl⟩
        have hab : Commute a b := J.injective (by rw [map_mul, map_mul, mul_comm])
        exact e.injective (by rw [map_mul, map_mul, ← ha, ← hb]; exact (hab.map _).eq)
      have ht := hc _ stableLetter_mem _
        (Subgroup.subset_closure (Or.inl rfl) : SemidirectProduct.inl boundaryWord ∈ _)
      exact SemidirectProduct.inl_injective
        (by rw [← stableLetter_conj, ht.eq, mul_inv_cancel_right])
    · -- the abelianised group is cyclic
      obtain ⟨y, μ, ℓ, hp⟩ := exists_basePoint_isPeripheralPair K
      obtain ⟨d, -⟩ := ExteriorPeripheral.exists_mulEquiv_closure_pair h x₀ hp
      have := K.isCyclic_abelianization_fundamentalGroup_complement y
      have : IsCyclic (Abelianization (MappingTorusGroup φ)) :=
        isCyclic_of_surjective (d.trans e.symm).abelianizationCongr (MulEquiv.surjective _)
      obtain ⟨Ψ, hΨ, -⟩ := exists_monoidHom (φ := φ) ρ 1 (fun x => by simp [hρ])
      have hx : (SemidirectProduct.inl x : MappingTorusGroup φ) ∈ commutator _ := by
        rw [← MonoidHom.ker_eq_commutator_of_isCyclic_abelianization _
          SemidirectProduct.rightHom_surjective]
        exact SemidirectProduct.rightHom_inl x
      exact (hΨ x).symm.trans (Abelianization.commutator_subset_ker Ψ hx)
  · rintro ⟨hφ, hρ⟩
    have key : ∀ {ψ : MulAut (FreeGroup (Fin 2))}
        {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {x : K.complement}
        {μ ℓ : FundamentalGroup K.complement x}
        (e : MappingTorusGroup ψ ≃* FundamentalGroup K.complement x), IsPeripheralPair K μ ℓ →
        (peripheral ψ).map e.toMonoidHom = Subgroup.closure {μ, ℓ} → SamePair φ ψ →
        ∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
          (E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (h : IsExterior K.carrier E)
          (x₀ : TopManifold.boundary 3 ↥E) (e : MappingTorusGroup φ ≃* FundamentalGroup ↥E x₀),
          (peripheral φ).map e.toMonoidHom = peripheralSubgroup h x₀ := by
      rintro ψ K x μ ℓ e hp he ⟨d, hd⟩
      obtain ⟨T⟩ := Tube.nonempty_sphere K
      exact ⟨K, _, T.isExterior_exterior, T.boundaryTorusHomeomorph 1,
        exists_mulEquiv_of_pair _ _ hp (d.trans e) (by rw [← he, ← hd, Subgroup.map_map]; rfl)⟩
    rcases samePair_trefoil_or_figureEight hφ hρ with h | h
    · obtain ⟨K, x, μ, ℓ, e, hp, he⟩ := exists_mulEquiv_trefoil
      exact key e hp he h
    · obtain ⟨x, μ, ℓ, e, hp, he⟩ := exists_mulEquiv_figureEight
      exact key e hp he h

end Published2.Links.GenusOneFibred
