/-
Integral lifts of the vectors of 3-manifolds with tangles.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.PlanarDiagrams
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.KilledTurnbacks
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.PictureLift
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingValue

/-!
# Integral lifts

The vector of a 3-manifold with a tangle is the vector of an integral combination of 3-manifolds
with tangles which pairs to zero with all turnbacks: its continuations by flat pictures of matchings
of the strands of each banded point, with the coefficients of the Jones–Wenzl idempotents.

## Main results

* `FurtherTheorems.IntegralForm.exists_integral_lift`
-/

noncomputable section

open BordismB Function WRT
open WRT.PointStateSpace (mkLinear)
open Canon (PlanarMatching)
open GilmerMasbaum FurtherNotions.PointAction
open FurtherTheorems.GraphLikeBasis (reflect_reflect)

namespace FurtherTheorems.IntegralForm

/-- **Integral lifts.**  The vector of a 3-manifold with a tangle is that of an integral combination
which pairs to zero with all turnbacks.  If the 3-manifold is connected, so are those of the
combination. -/
theorem exists_integral_lift {p : ℕ} (hp : p.Prime) (hodd : Odd p) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {S : ExtendedSurface} {P : BandedPoints S}
    (hP : ∀ i, P.colour i + 2 ≤ p) (G : PointFilling P) :
    ∃ x ∈ lifts p A P, mkLinear p A P x = PointStateSpace.mk p A G ∧
      ∀ F ∈ x.support, x F ∈ integralRing p A ∧
        (ConnectedSpace G.2.1.toBordismB.carrier → ConnectedSpace F.2.1.toBordismB.carrier) := by
  obtain ⟨l, rfl⟩ := hodd
  have hl : 1 ≤ l := by
    have := hp.two_le
    omega
  have := Fact.mk hp
  have hδ : -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := by
    simpa using (Canon.BHMVPlanar.qInt_chebyshevS_gramMatrix_ne_zero hl hA
      (neg_add' _ _).symm).2.2.1 1 le_rfl (by omega)
  obtain ⟨θ, hθ, hθτ⟩ := exists_spotLevels
  choose W N M b a hT hW hS _ using fun l => exists_stick (P.colour l)
  obtain ⟨j₁, j₂, hj, -⟩ := G.exists_isGluing_cylinder_self
  obtain ⟨x, hx, hxG, hxs⟩ := exists_lift_of_pictures hθ hS G hj hp ⟨l, rfl⟩ hA hP rfl
    fun T ⟨i, k, k', ρ, hk, hρ, hconn, hU⟩ => ⟨i, fun f hfr hf v =>
      (Fintype.sum_bijective PlanarMatching.reflect (Involutive.bijective reflect_reflect) _ _
        fun D => by rw [hfr]; rfl).symm.trans
      (sum_testValue_pictures_eq_zero (by omega) hA rfl hδ hθ hθτ (fun l v => (hS l v).1) hW hT G hj
        (fun _ => rfl) (fun v => (continued hθ hS G hj v).2.2.2) v hk (fun m h r _ => hf m h r) T hρ
          hconn hU)⟩
  exact ⟨x, hx, hxG, fun F hF => ⟨(hxs F hF).1, fun hG => by
    obtain ⟨v, rfl⟩ := (hxs F hF).2
    exact hG⟩⟩

end FurtherTheorems.IntegralForm

end
