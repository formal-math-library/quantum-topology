import Canon.Lemmas.GroupRing.ConeSeries.CrossingIdentity
import Canon.Lemmas.GroupRing.ConeSeries.Expansion

/-!
# Formal series on a cone of levels

The algebra of the formal uniqueness of monopole series and expanded torsions: series with
finitely many terms below each level of an open cone, their determination by rank one images,
expansions of fractions in a chamber, and the identity which makes values linear in the slope.
-/

namespace GroupRing

variable {L R : Type*} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L] [CommRing R]

/-- A series which is finite below on the chamber of `φ₀` is the expansion of
`x / ∏ (gᵢ - 1)` there as soon as all its rank one images in the chamber are the expansions of
the images of the fraction. -/
theorem seriesAction_prod_eq_of_forall_mapSeries {ι : Type*} (s : Finset ι) {g : ι → L}
    {φ₀ : L →+ ℤ} (hφ₀ : ∀ i ∈ s, φ₀ (g i) ≠ 0) {f : L → R} {x : AddMonoidAlgebra R L}
    (hf : ∀ φ : L →+ ℤ, (∀ i ∈ s, 0 < φ₀ (g i) * φ (g i)) → IsFiniteBelow φ f)
    (h : ∀ φ : L →+ ℤ, (∀ i ∈ s, 0 < φ₀ (g i) * φ (g i)) →
      seriesAction (∏ i ∈ s, (AddMonoidAlgebra.single (φ (g i)) 1 - 1)) (mapSeries φ f) =
        ⇑(AddMonoidAlgebra.mapDomain φ x).coeff) :
    seriesAction (∏ i ∈ s, (AddMonoidAlgebra.single (g i) 1 - 1)) f = ⇑x.coeff := by
  have hU := isOpenCone_setOf_forall_pos (fun i : s => φ₀ (g i) • g i)
  have hmem : ∀ {φ : L →+ ℤ}, φ ∈ {φ : L →+ ℤ | ∀ i : s, 0 < φ (φ₀ (g i) • g i)} →
      ∀ i ∈ s, 0 < φ₀ (g i) * φ (g i) := fun {φ} hφ i hi => by
    simpa [map_zsmul] using hφ ⟨i, hi⟩
  refine eq_of_forall_mapSeries_eq hU ⟨φ₀, fun i => ?_⟩
    (fun φ hφ => (hf φ (hmem hφ)).seriesAction _)
    (fun φ _ => isFiniteBelow_of_finite x.coeff.hasFiniteSupport) fun φ hφ => ?_
  · simpa [map_zsmul] using mul_self_pos.2 (hφ₀ i i.2)
  · rw [mapSeries_seriesAction (ψ := AddMonoidHom.id ℤ) (by simpa using hf φ (hmem hφ)),
      mapSeries_coeff, ← h φ (hmem hφ)]
    congr 2
    simp [← AddMonoidAlgebra.mapDomainRingHom_apply, map_prod, map_sub,
      AddMonoidAlgebra.mapDomainRingHom]

end GroupRing
