import Canon.Lemmas.Cluster.SemifieldSeed.Transport
import Canon.Published.Cluster.SeedTransport

/-!
# Transport of seeds by maps and by isomorphisms of the ambient fields

A seed of an ambient field is carried to a seed of another ambient field by an algebra map for
`Cluster.SemifieldSeed.Transports`, and by an algebra isomorphism for
`Published.Cluster.Transports`. An algebra map that carries a cluster to a cluster is an
isomorphism, because the cluster and the coefficients generate the ambient field. So the two notions
agree.

## Main results

* `Published.Links.SeedTransport.transports_iff`: the two notions agree for isomorphisms.
* `Published.Links.SeedTransport.transports_iff_exists`: every algebra map that transports a seed is
  an isomorphism that transports it.
-/

open ClusterAlgebra Cluster

namespace Published.Links.SeedTransport

variable {P : Type*} [CoefficientSemifield P] {F F' : Type*} [Field F] [Field F']
  [Algebra (MonoidAlgebra ℤ P) F] [Algebra (MonoidAlgebra ℤ P) F'] {ι ι' : Type*} {e : ι ≃ ι'}
  {S : SemifieldSeed P F ι} {T : SemifieldSeed P F' ι'}

/-- An isomorphism of the ambient fields transports a seed to a seed in the sense of
`Cluster.SemifieldSeed.Transports` exactly if it does so in the sense of
`Published.Cluster.Transports`. -/
theorem transports_iff (φ : F ≃ₐ[MonoidAlgebra ℤ P] F') :
    SemifieldSeed.Transports φ.toAlgHom e S T ↔ Published.Cluster.Transports φ e S T :=
  ⟨fun h => ⟨h.x_eq, fun i => (h.y_eq i).symm, fun i j => by simp [← h.B_eq]⟩,
    fun h => ⟨h.map_x, fun i => (h.y_eq i).symm, Matrix.ext fun i j => by simp [← h.B_eq]⟩⟩

/-- An algebra map that carries a cluster to a cluster is surjective. -/
theorem surjective_of_transports {φ : F →ₐ[MonoidAlgebra ℤ P] F'}
    (h : SemifieldSeed.Transports φ e S T) : Function.Surjective φ := by
  refine (RingHom.fieldRange_eq_top_iff (f := φ.toRingHom)).1 ?_
  rw [eq_top_iff, ← T.generates, Subfield.closure_le]
  rintro z (⟨a, rfl⟩ | ⟨i, rfl⟩)
  · exact ⟨algebraMap _ _ a, φ.commutes a⟩
  · exact ⟨S.x (e.symm i), (h.x_eq _).trans (by rw [e.apply_symm_apply])⟩

/-- **Transport by algebra maps is transport by isomorphisms**: an algebra map of the ambient fields
transports a seed to a seed in the sense of `Cluster.SemifieldSeed.Transports` exactly if it is an
isomorphism that does so in the sense of `Published.Cluster.Transports`. -/
theorem transports_iff_exists (φ : F →ₐ[MonoidAlgebra ℤ P] F') :
    SemifieldSeed.Transports φ e S T ↔
      ∃ ψ : F ≃ₐ[MonoidAlgebra ℤ P] F', ψ.toAlgHom = φ ∧ Published.Cluster.Transports ψ e S T := by
  refine ⟨fun h => ?_, ?_⟩
  · let ψ := AlgEquiv.ofBijective φ ⟨φ.toRingHom.injective, surjective_of_transports h⟩
    exact ⟨ψ, rfl, (transports_iff ψ).1 h⟩
  · rintro ⟨ψ, rfl, h⟩
    exact (transports_iff ψ).2 h

end Published.Links.SeedTransport
