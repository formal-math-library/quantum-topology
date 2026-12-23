import Canon.Lemmas.LanglandsTheory.CurveLine.PointArrows

/-!
# Connectivity is local on the point

The value of a crystal at a point has no homology in negative degrees where this holds at
localisations of the point at elements outside each prime.

## Main results

* `LanglandsTheory.CrystalPoint.isConnectiveAt_of_localisations`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory.CrystalPoint

variable {k : Type u} [Field k] [CharZero k]

/-- **Connectivity is seen at localisations.** -/
theorem isConnectiveAt_of_localisations {Z : ClassicalPrestack k}
    {F : (Prestack.QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌} {z : CrystalPoint Z}
    (h : ∀ p : PrimeSpectrum z.alg, ∃ (g : z.alg) (w : CrystalPoint Z) (f : z ⟶ w),
      g ∉ p.asIdeal ∧ (letI := f.alg.hom.toRingHom.toAlgebra; IsLocalization.Away g w.alg) ∧
        IsConnectiveAt F w) :
    IsConnectiveAt F z :=
  fun a n hn => homologyVanishes_of_localisations (fun p =>
    let ⟨g, w, f, hg, hloc, hw⟩ := h p
    ⟨g, w, f, hg, hloc, fun b => hw b n hn⟩) a

end LanglandsTheory.CrystalPoint

end
