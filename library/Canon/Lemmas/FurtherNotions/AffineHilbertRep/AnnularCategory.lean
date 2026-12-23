import Canon.FurtherNotions.AffineHilbertRep

/-!
# The representations in which whole turns act trivially

The annular Temperley–Lieb category identifies the diagrams that differ by whole turns of the
boundary circles.  Its Hilbert representations are the Hilbert representations of the affine
category in which such diagrams act alike.

## Main results

* `FurtherNotions.AffineHilbertRep.exists_shadedRep_iff`: the representations of the annular category.
-/

universe u

namespace FurtherNotions.AffineHilbertRep

open AnnularTL

variable {δ : ℝ}

/-- **The representations of the annular category are those in which whole turns act trivially**: a
Hilbert representation of the affine category is, up to unitary equivalence, one of the annular
category exactly when diagrams that differ by whole turns act alike. -/
theorem exists_shadedRep_iff (V : AffineHilbertRep.{u} δ) :
    (∃ (W : ShadedRep.{u} δ) (U : ∀ x, V.space x ≃ₗᵢ[ℂ] W.space x),
      ∀ (x y : ShadedObj) (D : ShadedDiagram x y) (v : V.space x),
        U y (V.map D v) = W.map D (U x v)) ↔
    ∀ (x y : ShadedObj) (D D' : ShadedDiagram x y), D.1.LooselyEquivalent D'.1 →
      V.map D = V.map D' := by
  refine ⟨fun ⟨W, U, hU⟩ x y D D' h => ContinuousLinearMap.ext fun v => (U y).injective ?_,
    fun h => ⟨{ space := V.space
                map := fun D => V.map D
                map_eq_of_looselyEquivalent := fun D D' => h _ _ D D'
                map_id := fun x _ => V.map_id x
                map_comp := fun E D _ => V.map_comp E D
                inner_map := fun D _ v w => V.inner_map D v w },
      fun x => LinearIsometryEquiv.refl ℂ (V.space x), fun _ _ _ _ => rfl⟩⟩
  rw [hU, hU, W.map_eq_of_looselyEquivalent D D' h]

end FurtherNotions.AffineHilbertRep
