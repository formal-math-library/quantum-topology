/-
The boundary groups of a circle pattern detect stable sets.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.BoundaryAreas
import Canon.Lemmas.FurtherProofs.UniversalPairing.SquareSummable.Area

/-!
# Detection of stable sets by a circle pattern

A group acts on a circle pattern.  The subgroups that keep the components of its surface are the
images of given groups with two-cycles which generate, for example the peripheral subgroups of the
fundamental group of a three-manifold with the fundamental classes of its boundary components.
Then these two-cycles detect stable sets.

## Main results

* `UniversalPairing.CirclePattern.detectsStableSets`
-/

open Function Canon.ProfiniteBoundary

noncomputable section

namespace UniversalPairing

variable {X : Type*} [Group X] {I : Type*} [Fintype I] {Λ : I → Type*} [∀ i, Group (Λ i)]

/-- Detection of stable sets passes to an isomorphic group. -/
theorem detectsStableSets_comp {Y : Type*} [Group Y] (θ : X ≃* Y) {a : ∀ i, Λ i →* X}
    {c : ∀ i, Λ i × Λ i →₀ ℝ} (h : DetectsStableSets a c) :
    DetectsStableSets (fun i => θ.toMonoidHom.comp (a i)) c := by
  intro T hT h0
  have key := h (fun i => θ ⁻¹' T i) (fun i x g => by
    rw [Set.mem_preimage, Set.mem_preimage, map_mul]
    exact hT i (θ x) g) fun z hz hz2 => ?_
  · exact key.imp
      (fun h i => θ.surjective.preimage_injective ((h i).trans Set.preimage_empty.symm))
      fun h i => θ.surjective.preimage_injective ((h i).trans Set.preimage_univ.symm)
  -- the cocycles on the isomorphic group
  have h1 := h0 (fun l g y => z l (θ.symm g) (θ.symm y)) (fun l g h y => by
    have := hz l (θ.symm g) (θ.symm h) (θ.symm y)
    simpa only [MonoidHom.id_apply, map_mul] using this)
    fun l g => θ.symm.toEquiv.summable_iff.2 (hz2 l (θ.symm g))
  have hval : ∀ R : I → Set Y, (∑ i, Finsupp.linearCombination ℝ (fun g : Λ i × Λ i =>
      ∑' x : θ ⁻¹' R i, z 0 (a i g.1) x * z 1 (a i g.2) (x * a i g.1)) (c i)) =
      ∑ i, Finsupp.linearCombination ℝ (fun g : Λ i × Λ i => ∑' y : R i,
        z 0 (θ.symm (θ (a i g.1))) (θ.symm y) *
          z 1 (θ.symm (θ (a i g.2))) (θ.symm (y * θ (a i g.1)))) (c i) := fun R => by
    refine Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (congrArg _ (funext fun g => ?_)) _
    let e : θ ⁻¹' R i ≃ R i := θ.toEquiv.subtypeEquiv fun _ => Iff.rfl
    rw [← e.tsum_eq]
    refine tsum_congr fun x => ?_
    have h : θ.symm (e x) = x := θ.symm_apply_apply x
    rw [map_mul, h, θ.symm_apply_apply, θ.symm_apply_apply]
  rintro T' (rfl | rfl)
  · exact (hval T).trans (h1 T (Or.inl rfl))
  · exact (hval fun _ => Set.univ).trans (h1 _ (Or.inr rfl))

/-- **The boundary groups of a circle pattern detect stable sets.**  Let the subgroups that keep the
components of the surface correspond to the images of groups on which all two-cycles are multiples
of `c i`.  Then the `c i` detect stable sets. -/
theorem CirclePattern.detectsStableSets {X F : Type} [Group X] [MulAction X F] {D : SimpleGraph F}
    {κ : F → Bool} (C : CirclePattern X D) (hT : IsTriangulation X D κ) {I : Type} [Fintype I]
    {Λ : I → Type*} [∀ i, Group (Λ i)] {Y : Type*} [Group Y] (θ : X ≃* Y) {a : ∀ i, Λ i →* Y}
    (ha : ∀ i, Injective (a i)) {S : I → Set F}
    (hS : IsComponentSystem D κ S fun i => (a i).range.comap θ.toMonoidHom)
    {c : ∀ i, Λ i × Λ i →₀ ℝ} (hc : ∀ i (d : Λ i × Λ i →₀ ℝ), (∀ h : Λ i → ℝ,
        Finsupp.linearCombination ℝ (fun g => h g.1 + h g.2 - h (g.1 * g.2)) d = 0) →
      ∃ t : ℝ, ∀ f : Λ i → Λ i → ℝ, (∀ j k l, f k l + f j (k * l) = f (j * k) l + f j k) →
        Finsupp.linearCombination ℝ (fun g => f g.1 g.2) d =
          t * Finsupp.linearCombination ℝ (fun g => f g.1 g.2) (c i)) :
    DetectsStableSets a c := by
  obtain ⟨d, hd, hA, hW⟩ := C.exists_cycles hT hS
  have h := detectsStableSets_comp θ <| detectsStableSets_of_areas
    (a := fun i => θ.symm.toMonoidHom.comp (a i)) (fun i => θ.symm.injective.comp (ha i)) hc
    (fun i => by
      rw [MonoidHom.range_comp]
      exact (Subgroup.comap_equiv_eq_map_symm θ _).symm) hd hA hW
  have hθ : (fun i => θ.toMonoidHom.comp (θ.symm.toMonoidHom.comp (a i))) = a :=
    funext fun i => MonoidHom.ext fun g => θ.apply_symm_apply (a i g)
  rwa [hθ] at h

end UniversalPairing
