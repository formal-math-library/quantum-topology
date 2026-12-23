import Canon.Lemmas.Links3.Proofs.Knot.LinkCobordism

/-!
# Collared cobordisms

Some proofs stack cobordisms that are oriented surfaces in the slab `ℝ³ × [0, 1]` with product
collars at both ends, `Canon.CollaredCobordism`. The official link cobordisms are prolonged by
cylinders beyond the slab and carry a pair of forms, of which only the sign on the surface counts.
Cutting them to the slab gives every collared cobordism, and gives the same one exactly for two
presentations of one oriented surface.

## Main results

* `Published3.Links.LinkCobordism.toCollared_eq_iff`
* `Published3.Links.LinkCobordism.exists_toCollared_eq`
-/

open scoped Manifold

namespace Published3.Links.LinkCobordism

variable {n₀ n₁ : ℕ} {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- Two official cobordisms give the same collared cobordism in the slab exactly when they have the
same points and the same positive parametrizations. -/
theorem toCollared_eq_iff {S S' : Knot.LinkCobordism L₀ L₁} :
    S.toCollared = S'.toCollared ↔ S.carrier = S'.carrier ∧
      ∀ V φ, Knot.IsPositiveChart S.carrier S.coframe V φ ↔
        Knot.IsPositiveChart S'.carrier S'.coframe V φ := by
  constructor
  · intro h
    have hT : S.toSlab = S'.toSlab := congrArg Canon.CollaredCobordism.toLinkCobordism h
    have hf : Knot.LinkCobordism.SameFrames S S' := fun p u v => by rw [hT]
    exact ⟨hf.carrier_eq, fun V φ => ⟨hf.isPositiveChart, hf.symm.isPositiveChart⟩⟩
  · rintro ⟨hc, hch⟩
    have hs : S.surface = S'.surface := by
      ext p
      exact and_congr_left fun _ => by rw [hc]
    have hT : S.toSlab = S'.toSlab := by
      refine Canon.LinkCobordism.eq_of_isPositiveFrame_imp hs fun p u v huv => ?_
      have hp : p ∈ S.surface := Canon.LinkCobordism.mem_carrier_of_isPositiveFrame _ huv
      obtain ⟨V, φ, hφ, q, hq, rfl⟩ := S.exists_chart' p hp.1
      rw [S.isPositiveFrame_toSlab_iff hφ hq hp] at huv
      exact (S'.isPositiveFrame_toSlab_iff ((hch V φ).1 hφ) hq (hs ▸ hp)).2 huv
    show (⟨S.toSlab, _⟩ : Canon.CollaredCobordism _ _) = ⟨S'.toSlab, _⟩
    congr 1

/-- **Collared cobordisms.** Every collared cobordism in the slab is the part in the slab of an
official link cobordism, which is unique up to its presentation: two of them have the same points
and the same positive parametrizations. -/
theorem exists_toCollared_eq (T : Canon.CollaredCobordism L₀.toPeriodOne L₁.toPeriodOne) :
    ∃ S : Knot.LinkCobordism L₀ L₁, S.toCollared = T ∧ ∀ S' : Knot.LinkCobordism L₀ L₁,
      S'.toCollared = T ↔ S'.carrier = S.carrier ∧
        ∀ V φ, Knot.IsPositiveChart S'.carrier S'.coframe V φ ↔
          Knot.IsPositiveChart S.carrier S.coframe V φ := by
  obtain ⟨T, hT⟩ := T
  obtain ⟨S, rfl⟩ := exists_toSlab_eq T hT
  exact ⟨S, rfl, fun S' => toCollared_eq_iff (S' := S)⟩

end Published3.Links.LinkCobordism
