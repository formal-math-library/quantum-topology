import Canon.Lemmas.SkeinStructure.AnnulusBridge.Value

/-!
# Bands in the framed Homfly skein of a plane surface

`Homfly.ClosedSkein.mk` is the element of the framed Homfly skein of a plane surface that a framed
link represents. `SkeinStructure.BandBridge.classValue` is the same for isotopy classes of framed
links, and `SkeinStructure.BandBridge.bandValue` for families of bands: the framed link is that of
the centre lines, with the direction across the bands.

## Main results

* `Published2.Links.BandSkein.classValue_mk`
* `Published2.Links.BandSkein.bandValue_eq_mk`
-/

open Homfly SkeinStructure.BandBridge

namespace Published2.Links.BandSkein

variable {R : Type*} [CommRing R] {F : Set ℂ} (v : Rˣ) (z : R)

/-- The element `SkeinStructure.BandBridge.classValue` of the isotopy class of a framed link is the
element `Homfly.ClosedSkein.mk` of the link, for all framed links over a subset of the plane. -/
theorem classValue_mk (L : ClosedLink F) :
    classValue F v z (Quot.mk _ L) = ClosedSkein.mk 1 v z L :=
  rfl

/-- The element `SkeinStructure.BandBridge.bandValue` of a family of bands is the element
`Homfly.ClosedSkein.mk` of the framed link formed by the centre lines of the bands, with the
derivative across the bands as the field. -/
theorem bandValue_eq_mk {n : ℕ} (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (h : IsBandsIn F b) :
    bandValue F v z b h = ClosedSkein.mk 1 v z
      ⟨⟨0, n, Fin.elim0, fun i => (fun s => b i (s, 0), fun s => fderiv ℝ (b i) (s, 0) (0, 1))⟩,
        (h.isCurvesIn_level abs_zero_le_one).isSurfaceTangle⟩ :=
  rfl

end Published2.Links.BandSkein
