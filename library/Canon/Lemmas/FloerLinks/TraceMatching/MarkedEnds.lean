/-
Traces of isotopies that agree at the marked points of a diagram have one map.
-/
import Canon.Lemmas.FloerLinks.TraceMatching.Comparison
import Canon.Lemmas.FloerLinks.TraceMatching.Rigidity

/-!
# Isotopies that end alike at marked points

Two isotopies of a diagram may take the ends of its segments and the points of its plain segments
to the same places and differ inside the crossings.  Their traces on the resolutions have one map
of state spaces.  The crossings need not be drawn apart.

## Main results

* `FloerLinks.TraceMatching.foamMap_eq_of_eqOn`: **one map of state spaces**.
-/

open Set GlFoam FoamCat

namespace FloerLinks.TraceMatching

variable {D E : DrawnDiagram} {r : D.State} {r' : E.State} {ψ ψ' : PlaneIsotopy}
  {W W' : FoamBetween (D.resolution r) (E.resolution r')}

/-- The difference of two such isotopies keeps the resolution. -/
theorem keeps_of_eqOn (h : EqOn (ψ.toFun 1) (ψ'.toFun 1) (range D.tail ∪ plainSupport D))
    (hW : IsTraceFoam ψ W) (hW' : IsTraceFoam ψ' W') :
    Keeps D r ((ψ.toFun 1).trans (ψ'.toFun 1).symm) where
  web := image_trans_symm ((image_webSupport hW).trans (image_webSupport hW').symm)
  plain := image_trans_symm (h.mono subset_union_right).image_eq
  corner c z hz := by
    obtain ⟨f, -, hf⟩ := exists_end_of_mem_corners hz
    obtain ⟨f', hf', -⟩ := D.existsUnique_next f
    have hm : z ∈ range D.tail := hf.elim (fun e => ⟨f, e.symm⟩) fun e => ⟨f', hf'.trans e.symm⟩
    exact (ψ'.toFun 1).symm_apply_eq.2 (h (.inl hm))

/-- **One map of state spaces** for the traces of isotopies that agree, at time one, at the ends
of the segments and on the plain segments. -/
theorem foamMap_eq_of_eqOn (N : ℕ) (hu : D.IsUncoloured)
    (h : EqOn (ψ.toFun 1) (ψ'.toFun 1) (range D.tail ∪ plainSupport D))
    (hW : IsTraceFoam ψ W) (hW' : IsTraceFoam ψ' W') :
    StateSpace.foamMap N ℤ W = StateSpace.foamMap N ℤ W' := by
  have hg := keeps_of_eqOn h hW hW'
  have hsymm : ∀ {p p'}, ψ.toFun 1 p = ψ'.toFun 1 p' →
      (ψ.toFun 1).trans (ψ'.toFun 1).symm p = p' := fun e => (ψ'.toFun 1).symm_apply_eq.2 e
  refine foamMap_eq hW hW' (sameEnds_of_colour_eq hW hW'
    (fun p hp => (ψ'.toFun 1).symm_apply_eq.1 (hg.apply_of_isVertex hu hp))
    fun γ hγ p p' e f hp hpp he hf => ?_)
  refine hg.colour_eq hu hγ (fun m hm a b ha hb => ?_) hp he (hsymm hpp ▸ hf)
  rw [hsymm (h (.inr hm))] at hb
  exact colour_eq_of_not_isVertex hγ (not_isVertex_of_mem_plainSupport hu hm) ha hb

end FloerLinks.TraceMatching
