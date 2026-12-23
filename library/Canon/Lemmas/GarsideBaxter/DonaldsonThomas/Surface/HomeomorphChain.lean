import Canon.FockGoncharov.HigherTeichmuller.FramedLocalSystem
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.Homeomorph
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.MarkedLift
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.OrientationSign
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.TopManifold.OrientationPreserving

/-!
# Mapping classes as chains of exchanges

A homeomorphism of a marked surface that preserves the orientation and the marked points carries
an ideal triangulation without self-folded faces to one which proper exchanges reach from it, up
to the naming of the edges.

## Main results

* `GarsideBaxter.DonaldsonThomas.exists_exchanges_homeomorph`: the lifts and the chain.
-/

open Filter Topology FareySet FareySet.IdealTriangulation FockGoncharov

namespace GarsideBaxter.DonaldsonThomas

universe u

variable {M : Type u} [TopologicalSpace M] {g b : ℕ}

/-- The marked points removed, a surface is still locally path-connected. -/
theorem locallyPathConnectedSpace_compl (hM : Surface.IsOfType M g b 0) (P : Finset M) :
    LocallyPathConnectedSpace ↥((P : Set M)ᶜ) := by
  have := hM.t2Space
  have := hM.isTopologicalManifold.locallyPathConnectedSpace
  exact P.finite_toSet.isClosed.isOpen_compl.locallyPathConnectedSpace

/-- **A mapping class is reached by exchanges.**  Let `h` preserve the orientation and the marked
points, and let `μ` be without self-folded faces.  Then `μ` and its image under `h` have lifts `T`
and `U` to one Farey set, the second read from the first through the permutation `φ` of the cusps
given by a lift `Ψ` of `h`, and proper exchanges lead from `μ` to a triangulation with the lift
`U` up to renaming of the edges. -/
theorem exists_exchanges_homeomorph (hM : Surface.IsOfType M g b 0) {P : Finset M}
    {o : TopManifold.Orientation 2 M} (h : M ≃ₜ M) (hh : ∀ x, h x ∈ P ↔ x ∈ P)
    (ho : o.PreservesOn o h Set.univ) {n : ℕ} {ι : Type*}
    (μ : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι)
    (hμ : ∀ f, Function.Injective (μ.side f)) :
    ∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C) (E : Type)
      (_ : TopologicalSpace E) (_ : MulAction G E) (_ : SimplyConnectedSpace E)
      (p : E → ↥((P : Set M)ᶜ)) (cusp : C → Filter E)
      (T U : FareySet.IdealTriangulation G p cusp ι) (π π' : C × C × C → Fin n × Fin 3)
      (Ψ : E ≃ₜ E) (φ : C ≃ C) (σ : Equiv.Perm ι)
      (μ' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι),
      IsCornerMap G T.label μ.side π ∧ HasFaceLifts p cusp T.label μ π ∧
      (∀ z, p (Ψ z) = FramedLocalSystem.restrictHomeomorph h hh (p z)) ∧
      (∀ c, map Ψ (cusp c) = cusp (φ c)) ∧ (∀ s, U.label (Sym2.map φ s) = T.label s) ∧
      IsCornerMap G U.label (μ.congr (FramedLocalSystem.restrictHomeomorph h hh)).side
        (fun t => π (φ.symm t.1, φ.symm t.2.1, φ.symm t.2.2)) ∧
      HasFaceLifts p cusp U.label (μ.congr (FramedLocalSystem.restrictHomeomorph h hh))
        (fun t => π (φ.symm t.1, φ.symm t.2.1, φ.symm t.2.2)) ∧
      IsCornerMap G (U.reindex σ).label μ'.side π' ∧
      HasFaceLifts p cusp (U.reindex σ).label μ' π' ∧
      Relation.ReflTransGen IsProperExchange μ μ' := by
  have := locallyPathConnectedSpace_compl hM P
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, T, π, hπ, hL⟩ := exists_markedLift hM μ
  set h₀ := FramedLocalSystem.restrictHomeomorph h hh
  obtain ⟨Ψ, ρ, φ, hΨ, -, hφ, hφρ⟩ := exists_lift_homeomorph T h₀
  have hord := sbtw_map_iff_of_preservesOn hM ho T
    (fun e => (congrArg Subtype.val (hΨ e)).trans rfl) hφ
  obtain ⟨U, σ, μ', π', hU, hUπ, hUL, hπ', hL', hsteps⟩ :=
    exists_exchanges_to_image T hμ hπ hL hΨ hφ hφρ hord
  exact ⟨G, C, _, _, _, E, _, _, _, p, cusp, T, U, π, π', Ψ, φ, σ, μ', hπ, hL, hΨ, hφ, hU, hUπ,
    hUL, hπ', hL', hsteps⟩

end GarsideBaxter.DonaldsonThomas
