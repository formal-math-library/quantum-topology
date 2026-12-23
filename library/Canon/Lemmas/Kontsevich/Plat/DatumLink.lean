/-
The Morse link of a plat datum, and the isotopy between the ends of a family of plat data.
-/
import Canon.Lemmas.Kontsevich.Link.PresentsCount
import Canon.Lemmas.Kontsevich.Plat.DatumMorse
import Canon.Lemmas.Kontsevich.Plat.RealizeLink

/-!
# Links of plat data

The picture of a plat datum is the picture of a Morse link, so it is presented by a Morse link,
whose component number `i` has twice as many critical points as the cycle of its base pair has
pairs.  The Morse links presented by the two ends of a smooth family of plat data are isotopic.

## Main statements

* `Kontsevich.Plat.Datum.exists_link`: a Morse link presented by the picture of a plat datum,
  with its numbers of critical points.
* `Kontsevich.Plat.DatumFamily.isotopicB`: the ends of a family of plat data present isotopic
  Morse links.
-/

open scoped ContDiff

namespace Kontsevich

namespace Plat

open LinkInvariance StrandChord.Plat

variable {n k : ℕ}

/-- The picture of a plat datum is presented by a Morse link, and the component number `i` of
such a link has twice as many critical points as the cycle of the base pair `f i` has pairs. -/
theorem Datum.exists_link (D : Datum n) (hD : D.IsPlat) {f : Fin k → Fin n} {g : Fin n → Fin k}
    (hf : IsBase D.τ f g) :
    ∃ L : Link3 k, L.IsMorse ∧ (D.picture f g).Presents L ∧
      ∀ i, numCritical L i = 2 * D.period f i := by
  obtain ⟨L, hP, hM⟩ :=
    (D.isMorseLike_picture hD hf).exists_presents (D.picture_order_ne_nil hD f g)
  exact ⟨L, hM, hP, fun i => (hP.numCritical_eq i).trans (D.length_picture_order hD f g i)⟩

/-- Morse links presented by the pictures of the two ends of a family of plat data are
isotopic, when the data are plats at all times of an open set containing the unit interval and
their configurations, tip heights and strands are smooth in the time there. -/
theorem DatumFamily.isotopicB (F : DatumFamily n) {Λ : Set ℝ} (hΛ : IsOpen Λ)
    (h01 : Set.Icc (0 : ℝ) 1 ⊆ Λ) (hF : ∀ u ∈ Λ, (F.datum u).IsPlat)
    (hx : ∀ j, ContDiffOn ℝ ∞ (F.x j) Λ) (hH : ∀ s, ContDiffOn ℝ ∞ (F.H s) Λ)
    (hZ : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F.Z j p.1 p.2) (Λ ×ˢ Set.univ))
    {f : Fin k → Fin n} {g : Fin n → Fin k} (hf : IsBase F.τ f g) {L L' : Link3 k}
    (hL : ((F.datum 0).picture f g).Presents L) (hL' : ((F.datum 1).picture f g).Presents L')
    (hM : L.IsMorse) (hM' : L'.IsMorse) : L.IsotopicB L' :=
  (F.isMorseLikeOn ⟨0, h01 ⟨le_rfl, zero_le_one⟩⟩ hF hx hH hZ hf).isotopicB hΛ h01
    (edgeOrder_ne_nil (hF 0 (h01 ⟨le_rfl, zero_le_one⟩)).parity f) hL hL' hM hM'

end Plat

end Kontsevich
