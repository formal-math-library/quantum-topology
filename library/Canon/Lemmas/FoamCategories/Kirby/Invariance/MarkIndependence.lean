/-
Agreement of all markings, and invariance under framed isotopy.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.IsotopyInvariance
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkAgree
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkBase
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkRotation
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloExistence

/-!
# Independence of the marks

Markings of one framed tangle differ by turns of marks along single segments, each of which keeps
agreement.  So satellite functors do not depend on the marks, nor on the diagram in its class of
framed isotopy.

## Main results

* `FoamCat.TangleMarking.agree`: any two markings agree.
* `FoamCat.IsSatelliteFunctor.nonempty_iso`: isotopic framed tangles have isomorphic functors.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable (k : Type) [Field k] [CharZero k] {r : ℕ} {u v : List Bool}

namespace TangleMarking

/-- **Any two markings of a framed tangle agree.** -/
theorem agree {T : FramedTangle r u v} (M M' : TangleMarking T) : Agree k M M' :=
  agree_of_forall_markTurn (fun N N' _ hN => hN.agree (N.hasEssentialAnnuli k)
    (fun _ _ ha S S' τ _ hE _ hV => hN.exists_smul_birth ha S S' τ hE hV)
    fun _ _ ha S S' τ _ hE _ hV _ hG => hN.exists_smul_death ha S S' τ hE hV hG) M M'

end TangleMarking

variable {k}

/-- **Satellite functors of isotopic framed tangles are isomorphic.** -/
theorem IsSatelliteFunctor.nonempty_iso {T T' : FramedTangle r u v} (h : T.IsFramedIsotopic T')
    {Φ Φ' : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}
    (hΦ : IsSatelliteFunctor T Φ) (hΦ' : IsSatelliteFunctor T' Φ') : Nonempty (Φ ≅ Φ') :=
  nonempty_iso_of_isFramedIsotopic (fun _ M M' => M.agree k M')
    (fun _ M => M.hasEssentialAnnuli k) h hΦ hΦ'

end FoamCat

end
