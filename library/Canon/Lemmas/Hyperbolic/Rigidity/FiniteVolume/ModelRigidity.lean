/-
Rigidity of torsion-free lattices of hyperbolic space of dimension at least three.
-/
import Canon.Lemmas.Analysis.QuasisymmetricDifferentiable
import Canon.Lemmas.Hyperbolic.Rigidity.Zoom
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Conical
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Cusps
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.EquivariantMap
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.MovesInfinity
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Peripheral

/-!
# Mostow–Prasad rigidity of lattices

The cusps of two isomorphic lattices correspond, so an equivariant map respecting the horoballs is
coarsely bilipschitz. Its boundary map is differentiable with injective derivative at a conical
point, and zooming in there shows that it is the boundary map of an isometry.

* `Hyperbolic.HalfSpaceModel.exists_conj_isometry_of_lattice`: isomorphic torsion-free lattices in
  dimension at least three are conjugate by an isometry that induces the isomorphism.
-/

open Real Filter Topology

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- **Mostow–Prasad rigidity** of lattices: an isomorphism of two torsion-free lattices of
isometries of hyperbolic space of dimension at least three is conjugation by an isometry. -/
theorem exists_conj_isometry_of_lattice (hn : 2 ≤ n) {G : Type*} [Group G]
    (r r' : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) (hr : Function.Injective r)
    (hr' : Function.Injective r') (hΓ : IsTorsionFreeLattice r.range)
    (hΓ' : IsTorsionFreeLattice r'.range) :
    ∃ Φ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, ∀ g x, Φ (r g x) = r' g (Φ x) := by
  set p₀ : HalfSpaceModel n := mk' 0 1 one_pos
  obtain ⟨k, a, R, hC⟩ := hΓ.exists_cuspSystem (by omega) p₀
  obtain ⟨k', a', R', hC'⟩ := hΓ'.exists_cuspSystem (by omega) p₀
  obtain ⟨e, h, he⟩ := exists_peripheral_equiv hn hr hr' rfl rfl hΓ hΓ' hC hC'
  have hfree : ∀ {q : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}, Function.Injective q →
      IsTorsionFreeLattice q.range → ∀ g p, q g p = p → g = 1 := fun hq hΔ g p hp =>
    hq ((hΔ.free _ ⟨g, rfl⟩ p hp).trans (map_one _).symm)
  have hfin : ∀ {q : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}, Function.Injective q →
      IsTorsionFreeLattice q.range → ∀ M, {g | dist (q g p₀) p₀ ≤ M}.Finite := fun hq hΔ M =>
    ((hΔ.finite_le p₀ M).preimage hq.injOn).subset fun g hg => ⟨⟨g, rfl⟩, hg⟩
  obtain ⟨L, C, F, hL, hC0, hup, hlow, heF, hsurj⟩ :=
    exists_equivariant_coarseBilipschitz_of_cusps r r' (hfree hr hΓ) (hfin hr hΓ) (hfree hr' hΓ')
      (hfin hr' hΓ') hC hC' e h he
  obtain ⟨H, hH⟩ := exists_boundaryData (n := n) L C (zero_lt_one.trans_le hL)
  obtain ⟨T, f, hB⟩ := hH F ⟨hL, hC0, hup, hlow⟩ hsurj
  obtain ⟨u, A, hu, hA, hd⟩ := Quasisymmetric.exists_hasFDerivAt_injective_notMem hn
    hB.continuous hB.bijective hB.one_le hB.quasisymmetric (countable_cuspFeet hΓ.finite_le a)
  obtain ⟨Φ, hΦ⟩ := hB.exists_isometry (by omega) (L := L) (C := C) (zero_le_one.trans hL)
    (fun p q => (T.dist_eq _ _).trans_le (hup p q)) r ((MulAut.conj T).toMonoidHom.comp r')
    (fun g p => by simp [heF]) p₀ hA hd (R := R)
    (fun ε hε => by
      obtain ⟨s, hs, hsε, -, ⟨g, rfl⟩, hgd⟩ := hC.exists_dist_vertical_le hu hε
      exact ⟨s, hs, hsε, g, hgd⟩)
    (fun ξ => by
      obtain ⟨-, ⟨g, rfl⟩, hg⟩ := hC.exists_boundaryMap_ne hn hΓ ξ
      exact ⟨g, hg⟩)
  refine ⟨T⁻¹ * Φ, fun g x => ?_⟩
  have := congrArg (fun ψ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n => T⁻¹ (ψ x)) (hΦ g)
  simpa using this

end Hyperbolic.HalfSpaceModel

end
