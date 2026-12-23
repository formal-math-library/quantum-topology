/-
The homology map of a carried loop of a closed braid.
-/
import Canon.Lemmas.FloerLinks.Sweep.LoopValue
import Canon.Lemmas.FloerLinks.Sweep.StrandSlide
import Canon.Lemmas.FloerLinks.TangleMaps.Carried
import Canon.Lemmas.FoamCategories.Lasagna.IdentityEvent

/-!
# Carried loops of closed braids

A loop of the diagram of a closed braid that is carried with all crossings marked and all arcs
tracked, and is root normal, is homotopic to a map equal to the identity.  So it induces the
identity on homology.

* `FloerLinks.Sweep.homologyMap_eq_id_of_isCarried`: its map on homology is the identity.
-/

open GlFoam GlFoam.BraidDrawing FoamCat

noncomputable section

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- **A carried loop is the identity on homology.** -/
theorem homologyMap_eq_id_of_isCarried (hN : 1 ≤ N) (k : Type) [CommRing k] {P : Type*}
    {f : GradedChainMap N (diagram w) (diagram w) 0} {π : P → (diagram w).Piece}
    (hπ : ∀ p, IsArcPiece p → ∃ q, π q = p) (hf : IsCarried f id id π π)
    (hroot : TangleMaps.IsRootNormal 0 f) : f.homologyMap k = LinearMap.id := by
  obtain ⟨g, hg, hmark, hslide⟩ := hf
  have hmono : ∀ c, IsMonotone (crossingDegree (diagram w) c) (crossingDegree (diagram w) c)
      g.component := fun c r r' hlt => LinearMap.ext fun v => RootValue.stateVector_injective
    (funext fun γ => by
      classical
      rw [LinearMap.zero_apply, map_zero, Pi.zero_apply]
      by_cases hγ : ((diagram w).resolution r').IsColouring γ
      · let γ' : {γ // γ ∈ ((diagram w).resolution r').colourings N} :=
          ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩
        rw [stateVector_map _ v γ', Finset.sum_eq_zero fun δ _ => ?_]
        rw [show mapEntries (g.component r r') δ γ' = componentEntries g ⟨r, δ⟩ ⟨r', γ'⟩ from rfl,
          show componentEntries g ⟨r, δ⟩ ⟨r', γ'⟩ = 0 from by_contra fun hne =>
            absurd (hmark.mark _ _ hne c) (not_le.2 hlt), mul_zero]
      · exact eq_zero_of_mem_colourLattice (Monochrome.stateVector_mem _) hγ)
  have hid := toFun_eq_id_braid Function.bijective_id hmono
    (fun p hp => by obtain ⟨q, rfl⟩ := hπ p hp; exact hslide q)
    (TangleMaps.IsRootNormal.of_isHomotopic (colour_diagram w) hg.symm hroot) hN
  rw [FoamKom.homologyMap_eq_of_isHomotopic hg]
  exact homologyMap_eq_id k g hid

end FloerLinks.Sweep
