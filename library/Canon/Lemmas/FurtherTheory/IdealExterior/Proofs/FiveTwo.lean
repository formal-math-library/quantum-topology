/-
The ideal triangulation of the complement of 5₂ from the H-triangulation of the knot.
-/
import Canon.Knot.CompactComplement
import Canon.Lemmas.FurtherTheory.IdealExterior.FiveTwoPoint
import Canon.Lemmas.FurtherTheory.IdealExterior.Proofs.Truncation
import Canon.Lemmas.FurtherTheory.LocalSign
import Canon.Lemmas.ThreeDIndex.EdgeEnds

/-!
# The complement of `5₂` from the H-triangulation

Collapsing the edge of the knot in the H-triangulation of `5₂` fills the complement of the knot with
the three tetrahedra of the ideal triangulation.  Their truncations are glued to an exterior of the
knot.  One tetrahedron is left as it is by the collapse, so the orientation is the same.

## Main results

* `FurtherTheory.exists_ideal_fiveTwo`
-/

noncomputable section

open Set Topology Canon TuraevViro QuantumTeichmuller SpineCalculus QuantisationTheory.FiveTwo
open FurtherTheory.TriangulationSigns FurtherTheory.IdealExterior FurtherTheory.FiveTwoCollapse
open scoped Manifold

namespace FurtherTheory

variable {K : Knot.Link (𝓡 3) SphereThree 1} {o : Manifold.Orientation (𝓡 3) SphereThree}

/-- **The ideal triangulation of the complement of `5₂`** from the H-triangulation of the knot, with
the same orientation. -/
theorem exists_ideal_fiveTwo (hK : fiveTwoHTriangulation.IsOneVertexHTriangulation o K
      (fiveTwoHTriangulation.edge (0 : Fin 4) ⟨{2, 3}, rfl⟩)) :
    ∃ (S : Set SphereThree) (T : GluedTetrahedra ↥S) (φ : fiveTwoTriangulation.Tet ≃ T.Tet),
      K.IsCompactComplement S ∧ T.IsIdeal ∧ fiveTwoTriangulation.IsTriangulationOf o T φ := by
  obtain ⟨H, ψ, ⟨hg, hs⟩, hi, -, hK⟩ := hK
  have hπ := tableGluing_gluedSpace (p := hPartner) hi ψ (by decide) H.perm_apex
    (fun f => (hg f).1) fun f => (hg f).2
  set π : Fin 4 × stdSimplex ℝ (Fin 4) → GluedSpace H.side H.perm H.ideal :=
    fun x => Quot.mk _ (tetrahedraHomeomorph hi ψ x)
  let f : GluedSpace H.side H.perm H.ideal ≃ₜ SphereThree :=
    H.homeo.trans (Homeomorph.Set.univ _)
  obtain ⟨Φ, hΦ, hr, hid⟩ := exists_isOpenEmbedding hπ tableGluing_fiveTwoPoint f
  -- the edge of the collapse is the knot
  have hk : f '' knotEdge π = K.carrier := by
    rw [← hK, show ⇑f = Subtype.val ∘ H.homeo from rfl, image_comp, image_knotEdge H ψ hi]
    ext p
    constructor
    · rintro ⟨_, ⟨t, s, x, he, hx, rfl⟩, rfl⟩
      exact ⟨t, s, x, he, hx, rfl⟩
    · rintro ⟨t, s, x, he, hx, rfl⟩
      exact ⟨_, ⟨t, s, x, he, hx, rfl⟩, rfl⟩
  -- the truncated tetrahedra fill an exterior of the knot
  obtain ⟨T₀, h, hh⟩ := exists_homeomorph_exterior_of_isTorusCusped isTorusCusped_fiveTwoIdeal
    (fiveTwoCuspEquiv.symm 0) (fun c => by
      rw [Equiv.eq_symm_apply]
      exact Subsingleton.elim _ _)
    (fun t a => eq_apex tableGluing_fiveTwoPoint t a) hΦ (hr.trans (congrArg compl hk))
  let T := mapGlued fiveTwoIdeal h
  refine ⟨T₀.exterior, T, Equiv.refl (Fin 3), ⟨T₀, rfl⟩, ⟨fun _ _ => trivial,
    GluedTetrahedra.IsOrientedIdeal.not_hasReversedEdge (T := fiveTwoIdeal)
      isTorusCusped_fiveTwoIdeal.1⟩, ?_⟩
  -- the signs are decided by one tetrahedron
  refine (isTriangulationOf_or_reverse (T := T) isLinked_fiveTwoTriangulation
    (show HasGluing fiveTwoTriangulation T (Equiv.refl (Fin 3)) from hasGluing_fiveTwoIdeal)
    o).resolve_right fun hrev => ?_
  obtain ⟨g, hg', hs'⟩ := hrev.2 (1 : Fin 3)
  obtain ⟨g₀, hg₀, hs₀⟩ := hs (2 : Fin 4)
  have he : g =ᶠ[𝓝 centre] g₀ := by
    have hU : ∀ᶠ y in 𝓝 centre, ∀ i, Ptolemy.simplexPoint y i < 1 / 2 :=
      Filter.eventually_all.2 fun i => ((continuous_apply i).comp
        Ptolemy.continuous_simplexPoint).continuousAt.eventually_lt_const (by
          show Ptolemy.simplexPoint centre i < 1 / 2
          rw [simplexPoint_centre]
          norm_num)
    filter_upwards [isOpen_coreNhd.mem_nhds centre_mem, hU] with y hy hy'
    have hx : ∀ i : Fin 3, Ptolemy.simplexPoint y i.succ = y i := fun i => by
      simp [Ptolemy.simplexPoint]
    have hv : fiveTwoPoint (1, ⟨Ptolemy.simplexPoint y, (coreNhd_subset T (1 : Fin 3) hy).1⟩) ≠
        apex fiveTwoPoint := fun e => by
      rw [← eq_apex tableGluing_fiveTwoPoint 1 0] at e
      have h1 : Ptolemy.simplexPoint y 1 = (Pi.single 0 1 : Fin 4 → ℝ) 1 :=
        congrArg (fun q : Σ _ : Fin 3, stdSimplex ℝ (Fin 4) => q.2.1 1)
          (TetrahedralGluing.eq_of_mk_eq_of_interior (fun i => (hy i).1.ne') e)
      exact (hy 1).1.ne' (h1.trans (by simp))
    refine (hg' y ⟨_, coreNhd_subset T (1 : Fin 3) hy⟩ hx).trans ?_
    refine (hh (1 : Fin 3) ⟨_, coreNhd_subset T (1 : Fin 3) hy⟩ (fun i => (hy' i).le) hv).trans ?_
    exact (hid _ hv).trans (hg₀ y ⟨_, coreNhd_subset H _ hy⟩ hx).symm
  exact absurd (hasLocalSign_unique (hs'.congr he) hs₀) (by decide)

end FurtherTheory

end
