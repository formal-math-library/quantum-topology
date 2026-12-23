import Canon.Lemmas.Manifold3.SurgeryTubeChange
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.GreatCircleTubes
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.SphereCable
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.TubeAmbientSphere
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.TorusKnotSurgery.Bridge
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surgery.UnknotTwistedTube

/-!
# The lens space summands

The oriented surgeries on a link of the 3-sphere along any two zero-framed tubes agree. So the
surgery with coefficient `r / s` on the unknot is the filling of the standard solid torus, which is
homeomorphic to the lens space `L(|r|, s)` and has fundamental group of order `|r|`.

## Main results

* `FurtherProofs.DInvariant.Manifold3.IsOrientedDehnSurgery.of_isZeroFramed_sphere`.
*
  `FurtherProofs.DInvariant.Manifold3.TorusKnotSurgery.nonempty_homeomorph_lensSpace_and_card_of_unknot`.
  -/

open scoped Manifold ContDiff Topology

open Set Metric Filter

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3

open _root_.Manifold3

open FurtherProofs.DInvariant

/-- The zero-framed tubes that preserve orientation give the same oriented surgeries on a link of
the 3-sphere. -/
theorem IsOrientedDehnSurgery.of_isZeroFramed_sphere {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T T' : Knot.Tube L}
    {p q : Fin n → ℤ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M}
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oM)
    (hT : T.IsZeroFramed) (hT' : T'.IsZeroFramed)
    (hT'o : T'.PreservesOrientation (Manifold.sphereOrientation 3)) :
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' p q oM := by
  obtain ⟨Ξ, hΞo, hΞ⟩ := T'.exists_diffeomorph_of_sphereLinkingNumber_eq T hT'o h.2.1 fun i => by
    rw [(T.abelianization_parallel_eq_one_iff i (T.parallelLoop i) fun _ => rfl).1 (hT i),
      (T'.abelianization_parallel_eq_one_iff i (T'.parallelLoop i) fun _ => rfl).1 (hT' i)]
  exact h.of_eqOn_closedBall hT'o Ξ hΞo hΞ

namespace TorusKnotSurgery

open _root_.Knot.SphereTube FurtherProofs.DInvariant.Knot.SphereTube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- **A lens space summand.** The result of oriented surgery with coefficient `r / s`, `r ≠ 0`, on
the unknot along a zero-framed tube is homeomorphic to the lens space `L(|r|, s)`, and its
fundamental group has order `|r|`. -/
theorem nonempty_homeomorph_lensSpace_and_card_of_unknot {U : Knot.Tube Knot.unknot.toSphere}
    {r s : ℤ} (hr : r ≠ 0)
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![r] ![s] oM)
    (hU : U.IsZeroFramed) :
    Nonempty (M ≃ₜ LensSpace r.natAbs s) ∧
      ∀ x : M, Nat.card (FundamentalGroup M x) = r.natAbs := by
  have hd : IsDehnSurgery (tube 0) (fun _ => r) (fun _ => s) M := by
    rw [show (![r] : Fin 1 → ℤ) = fun _ => r from funext fun i => Matrix.cons_val_fin_one r ![] i,
      show (![s] : Fin 1 → ℤ) = fun _ => s from funext fun i => Matrix.cons_val_fin_one s ![] i] at h
    revert U
    rw [← greatCircle_eq_unknot_toSphere]
    intro U h hU
    exact isDehnSurgery_of_isOrientedDehnSurgery
      (h.of_isZeroFramed_sphere hU ((tube_isZeroFramed_iff 0).2 rfl) (preservesOrientation_tube 0))
  refine ⟨?_, fun x => ?_⟩
  · have hrs : IsCoprime r s := hd.isCoprime 0
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg r
    · have h1 := (Surgery.Unknot.isDehnSurgery_tube_iff_isDehnFilling 0 _ s).1 hd
      rw [zero_mul, add_zero] at h1
      obtain ⟨f⟩ := (Surgery.Unknot.isDehnFilling_solidTorus_lensSpace_iff n
        (Nat.pos_of_ne_zero (by simpa using hr)) s hrs).1 h1
      exact ⟨f.symm⟩
    · have hn : 0 < n := Nat.pos_of_ne_zero (by simpa using hr)
      have h1 := (Surgery.Unknot.isDehnSurgery_tube_iff_isDehnFilling 0 (n : ℤ) (-s)).1
        (hd.of_neg fun _ => Or.inr ⟨(neg_neg _).symm, rfl⟩)
      rw [zero_mul, add_zero] at h1
      obtain ⟨f⟩ := (Surgery.Unknot.isDehnFilling_solidTorus_lensSpace_iff n hn (-s)
        (IsCoprime.neg_neg_iff _ _ |>.1 (by simpa using hrs))).1 h1
      obtain ⟨f', -⟩ := ComplexSphere.exists_homeomorph_of_modEq_neg
        (f := LensSpace.mk n (-s)) (g := LensSpace.mk n s)
        isQuotientMap_quotient_mk' isQuotientMap_quotient_mk' (Circle.exp_two_pi_div_pow_self _)
        (fun _ _ => Quotient.eq) (fun _ _ => Quotient.eq) (m := -s) (m' := s) (by rw [neg_neg])
      rw [Int.natAbs_neg, Int.natAbs_natCast]
      exact ⟨f.symm.trans f'⟩
  · obtain ⟨f⟩ := Surgery.Unknot.nonempty_fundamentalGroup_mulEquiv_of_isDehnSurgery_tube hd x
    rw [Nat.card_congr f.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    simp

end TorusKnotSurgery

end FurtherProofs.DInvariant.Manifold3
