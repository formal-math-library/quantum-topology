/-
The flat structure dual to hypersurfaces, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.LocalGauges.Basic
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.TypeTorsion
import Canon.Published2.LocalGauges.Hypersurfaces

/-!
# Local gauges that count crossings

The proofs count the crossings of a path with a family of co-oriented hypersurfaces by a flat
structure with one integer for every hypersurface.  It is the official flat structure dual to the
hypersurfaces.
-/

namespace Published2.Links.LocalGauges

variable {X T : Type*} [TopologicalSpace X] [DecidableEq T] {U : T → Set X} {f : T → X → ℝ}

/-- **The flat structures dual to hypersurfaces agree**, for every family of hypersurfaces: that of
the proofs is the official one in which a crossing of the hypersurface with the index `t` has the
value `1` at `t` and `0` elsewhere. -/
theorem official_crossingGauges (hU : ∀ t, IsOpen (U t)) (hf : ∀ t, ContinuousOn (f t) (U t))
    (hc : IsClosed (⋃ t, U t ∩ f t ⁻¹' {0}))
    (hd : ∀ t t', ∀ x ∈ U t, x ∈ U t' → f t' x = 0 → t = t') :
    official (Canon.LocalGauges.crossingGauges hU hf hc hd) =
      Published2.LocalGauges.ofHypersurfaces (fun t => Multiplicative.ofAdd (Pi.single t (1 : ℤ)))
        hU hf hc fun t t' x hx => hd t t' x hx.1 hx.2 := by
  show Published2.LocalGauges.mk _ _ _ _ _ = Published2.LocalGauges.mk _ _ _ _ _
  congr 1
  funext i x
  rcases i with _ | t
  · rfl
  · by_cases h : 0 < f t x <;> simp [Canon.LocalGauges.crossingGauges, h]

end Published2.Links.LocalGauges
