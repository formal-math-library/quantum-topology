/-
The law for necks around surfaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Cross
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckRates

/-!
# The spectrum of a surface

The rates of a neck around a surface of higher genus are sums of rates of necks of genus two.

## Main results

* `FurtherProofs.PropertyP.HasTrades.isSpectrum`
-/

noncomputable section

namespace FurtherProofs.PropertyP

/-- **The law for necks around surfaces**, given the law for necks which are joined crosswise. -/
theorem HasTrades.isSpectrum {n : Counting} (ht : HasTrades n) (hn : IsInvariant n)
    (hv : VanishesOnTori n) (hH : HasHoles n) {B : BandedSurface} {R : ℚ}
    (hB : B.neck.HasRate n R) (hR : R ≠ 0) (h : HasExchange n (topRate R) (rateSums R)) :
    IsSpectrum n (topRate R) (rateSums R) where
  norm_le _ _ hr := norm_le_of_mem_rateSums hr
  bound hk _ _ hu hu1 huk hX hl hlk p :=
    ht.sequenceForm_eq_zero hn hv hB hR hk hu hu1 huk hX hl hlk p
  cross hk hk' _ _ _ _ _ _ hc hc' _ hX hW hl hK hr hr' h0 hkk' hlk hcc' h1 h2 h3 h4 h5 h6 :=
    h.cross hH hn hk hk' hc hc' hX hW hl hK hr hr' h0 hkk' hlk hcc'
      ⟨h1, h2, h3, fun x h => (h5 x h).1, fun x h => (h5 x h).2, (h6 _).1, (h6 _).2⟩ h4

end FurtherProofs.PropertyP
