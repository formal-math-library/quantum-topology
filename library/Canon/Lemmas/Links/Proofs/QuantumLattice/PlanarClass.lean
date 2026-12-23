/-
Two versions of the index of a planar state with a symmetry.
-/
import Canon.Lemmas.Links.Proofs.QuantumLattice.ConeData
import Canon.Lemmas.Links.Proofs.QuantumLattice.PreparedState
import Canon.Lemmas.Links.QuantumLattice.PlanarIndex

/-!
# The index of a planar state and the class of its cone data

The library has two versions of Ogata's index in `H³(G, U(1))` of a state `ω` of a planar quantum
spin system with a symmetry. In `Published.QuantumLattice.IsPlanarIndex`, as in her paper, a class
is the index when it comes from some choice of the data from which the index is computed. In
`Quantum.Lattice.HasPlanarClass` it comes from every choice of cone data, in every GNS
representation of `ω` and for every cone. The cocycles of the two versions are inverse to each
other.

## Main results

* `Published.Links.PlanarClass.isPlanarIndex_iff`: the two versions agree, up to the sign of the
  class, on all states for which the index is defined.
* `Published.Links.PlanarClass.isPlanarIndex_iff_of_isPreparedState`: among these are the prepared
  states that the symmetry keeps.
-/

open Quantum.Lattice Published.QuantumLattice

universe u

namespace Published.Links.PlanarClass

variable {G : Type} [Group G] {n : ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι} {U : G →* Matrix.unitaryGroup (Fin n) ℂ}
  {ω : A →ₗ[ℂ] ℂ} {βU : G → A ≃⋆ₐ[ℂ] A}
  {x : groupCohomology (Rep.trivial ℤ G (Additive Circle)) 3}

/-- **`Published.QuantumLattice.IsPlanarIndex` and `Quantum.Lattice.HasPlanarClass` agree, up to the
sign of the class.** Let `βU` be the symmetry of the upper half plane. A class `x` is an index of a
functional `ω` exactly if `-x` is the class of all cone data of `ω` and the index of `ω` is defined:
`ω` is `ω₀ ∘ α` for a pure product state `ω₀` and an automorphism `α` of the class `QAut`, and for
some cone, automorphisms `β' g` that keep `ω` are `βU g` up to automorphisms of the two halves of
the cone and inner automorphisms. The sign comes from the cocycles, which are inverse to each
other. -/
theorem isPlanarIndex_iff (hU : hι.IsOnSiteAction U (halfPlane 1 true) βU) :
    IsPlanarIndex hι U ω x ↔
      IsQAutState hι ω ∧
      (∃ θ ∈ Set.Ioo 0 (Real.pi / 2), ∃ β' ηL ηR : G → A ≃⋆ₐ[ℂ] A,
        (∀ g a, ω (β' g a) = ω a) ∧ IsConeFactorization hι U θ βU β' ηL ηR) ∧
      HasPlanarClass hι hU.toMonoidHom ω (-x) := by
  constructor
  · intro h
    refine ⟨h.isQAutState, ?_, ?_⟩
    · obtain ⟨H, _, _, _, π₀, D, -⟩ := h
      rw [(hι.existsUnique_isOnSiteAction U _).unique hU D.isConeFactorization.isOnSiteAction]
      exact ⟨D.θ, D.θ_mem, D.β', D.ηL, D.ηR, D.apply_β', D.isConeFactorization⟩
    · intro H _ _ _ π Ω hπ t ht ηL ηR W u c hD hu hc
      obtain ⟨t', ht', ηL', ηR', W', u', c', hD', hu', hc', hd', h'⟩ := h.exists_isConeData hU hπ
      have hd := groupCohomology.d_circleThree_eq_zero
        ((hD.existsUnique_obstruction (h.isQAutState.isConeFrame hπ ht) hu).2 c hc)
      exact ⟨hd, (h.isQAutState.π_eq_of_isConeData hπ ht' hD' hD hu' hu hc' hc hd' hd).trans h'⟩
  · rintro ⟨hω, ⟨θ, hθ, β', ηL, ηR, hβ', hη⟩, h⟩
    obtain ⟨y, hy⟩ := hω.exists_isPlanarIndex hθ hβ' hη
    obtain ⟨H, _, _, _, π₀, D, -⟩ := id hy
    obtain ⟨Ω₀, hΩ⟩ := D.isGNSTriple
    have hπ : (π₀.comp (D.α : A →⋆ₐ[ℂ] A)).IsGNSTriple ω Ω₀ := by
      convert hΩ.comp_starAlgEquiv D.α using 1
      exact LinearMap.ext D.apply_α
    obtain ⟨t, ht, ηL', ηR', W, u, c, hD, hu, hc, hd, h'⟩ := hy.exists_isConeData hU hπ
    obtain ⟨hd', h''⟩ := h H _ Ω₀ hπ t ht ηL' ηR' W u c hD hu hc
    rwa [← neg_injective (h'.symm.trans h'')]

/-- For a prepared state that the symmetry keeps, the two versions agree up to the sign of the
class, with no further condition. -/
theorem isPlanarIndex_iff_of_isPreparedState (hω : IsPreparedState hι ω)
    {β : G → A ≃⋆ₐ[ℂ] A} (hβ : hι.IsOnSiteAction U Set.univ β) (hinv : ∀ g a, ω (β g a) = ω a)
    (hU : hι.IsOnSiteAction U (halfPlane 1 true) βU) :
    IsPlanarIndex hι U ω x ↔ HasPlanarClass hι hU.toMonoidHom ω (-x) := by
  have hQ := PreparedState.isQAutState hω
  have hn : 1 ≤ n := by
    by_contra! h
    obtain rfl : n = 0 := by omega
    obtain ⟨ξ, _, _, hξ, -⟩ := hQ
    simpa [Subsingleton.elim (ξ 0) 0] using (isPureProductState_iff.1 hξ).1 0
  refine (isPlanarIndex_iff hU).trans ⟨fun h => h.2.2, fun h => ⟨hQ, ?_, h⟩⟩
  obtain ⟨H', _, _, _, π', Ω', -, hΩ'⟩ := hω.isState.exists_gns
  obtain ⟨H, _, _, _, π, Ω, hπ⟩ :=
    StarAlgHom.exists_isGNSTriple_of_vector π' Ω' ω fun a => (hΩ' a).symm
  have hθ : Real.arctan 1 ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.2 one_pos, Real.arctan_lt_pi_div_two 1⟩
  have hup : halfPlane 1 true = upperHalf := by
    ext p
    simp [halfPlane, upperHalf]
  obtain ⟨ηL, ηR, W, hD⟩ := hω.exists_coneData hn hπ hβ (hup ▸ hU) hinv one_pos
  have hcone := ConeData.planarCone_inter_halfPlane (θ := Real.arctan 1)
    ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  rw [Real.tan_arctan] at hcone
  rw [← hcone.1, ← hcone.2] at hD
  obtain ⟨β', hβ', hη⟩ := (ConeData.exists_isConeData_iff hU hQ.isPureState hπ).1 ⟨W, hD⟩
  exact ⟨_, hθ, β', _, _, hβ', hη⟩

end Published.Links.PlanarClass
