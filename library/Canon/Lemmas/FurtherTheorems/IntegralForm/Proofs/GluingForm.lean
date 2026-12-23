/-
The Hermitian form by gluing on the spaces of the SO(3) theory: existence, values and isometries.
-/
import Canon.Lemmas.FurtherTheorems.IntegralForm.ConjClosed
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.IntegralLift
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.Isometry
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.Nonsingular
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.Reversal
import Canon.WRT.IntegralLattice.Proofs.Invariance

/-!
# The form by gluing

The formal combinations of 3-manifolds that pair to zero with all turnbacks, in short the orthogonal
ones, are mapped onto the space of a surface with banded points.  A linear section `s` of this map
transports the pairing of combinations to the form `⟨v, w⟩ = ⟨s v, s w⟩` on the space.  The pairing
of a combination with an orthogonal one depends on their vectors alone.  So the form does not depend
on the section, and it is the only one whose values on 3-manifolds are those of the glued closed
3-manifolds.

The vector of a connected 3-manifold is that of an orthogonal combination of connected ones with
integral coefficients, so `𝒟 ⟨ , ⟩` is integral on the lattice that these vectors span.  A mapping
cylinder changes neither the glued manifolds nor the set of turnbacks, so the extended mapping
classes are isometries.

## Main results

* `FurtherTheorems.IntegralForm.isPairingForm_iff`: the form is given by its values on the orthogonal
  combinations.
* `FurtherTheorems.IntegralForm.existsUnique_gluingForm`: the form exists and is unique.
* `FurtherTheorems.IntegralForm.IsPairingForm.sphereInv_mul_mem_integralRing`: the form `𝒟 ⟨ , ⟩` is
  integral on the lattice.
* `FurtherTheorems.IntegralForm.IsPairingForm.apply_mappingClassOperator`: extended mapping classes are
  isometries.
-/

open scoped Manifold ContDiff
open BordismB WRT WRT.PointStateSpace

namespace FurtherTheorems.IntegralForm

variable {p : ℕ} (hp : p.Prime) (hodd : Odd p) {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
  {S : ExtendedSurface} {P : BandedPoints S} (hP : ∀ i, P.colour i + 2 ≤ p)

include hp hodd in
/-- An odd prime is at least three. -/
theorem three_le_of_odd_prime : 3 ≤ p :=
  hp.two_le.lt_of_ne fun h => absurd (h ▸ hodd) (by decide)

include hp hodd hA

/-- Exchanging two combinations of 3-manifolds conjugates their pairing. -/
theorem conj_pairWith_eq (a b : PointFilling P →₀ ℂ) :
    starRingEnd ℂ (pairWith p A a b) = pairWith p A b a :=
  conj_pairWith (testValue_reversedTest hodd (three_le_of_odd_prime hp hodd) hA) a b

include hP

/-- Every vector is that of a combination of 3-manifolds orthogonal to the turnbacks. -/
theorem exists_orthogonal (v : PointStateSpace p A P) :
    ∃ a ∈ lifts p A P, mkLinear p A P a = v :=
  exists_lift (fun G => (exists_integral_lift hp hodd hA hP G).imp fun _ h => ⟨h.1, h.2.1⟩) v

/-- The pairing of a combination with an orthogonal one depends on their vectors alone. -/
theorem pairWith_congr {a b x y : PointFilling P →₀ ℂ} (ha : a ∈ lifts p A P)
    (hb : b ∈ lifts p A P) (hab : mkLinear p A P a = mkLinear p A P b)
    (hxy : mkLinear p A P x = mkLinear p A P y) : pairWith p A a x = pairWith p A b y := by
  have key : ∀ c ∈ lifts p A P, ∀ u v : PointFilling P →₀ ℂ,
      mkLinear p A P u = mkLinear p A P v → pairWith p A c u = pairWith p A c v := by
    intro c hc u v h
    obtain ⟨Y, hY⟩ := exists_descent hc
    rw [← hY, h, hY]
  obtain ⟨z, hz, hzy⟩ := exists_orthogonal hp hodd hA hP (mkLinear p A P y)
  rw [key a ha x z (hxy.trans hzy.symm), ← conj_pairWith_eq hp hodd hA, key z hz a b hab,
    conj_pairWith_eq hp hodd hA, key b hb z y hzy]

/-- **The values of the form by gluing.**  A form on the space is the Hermitian form `⟨ , ⟩` of the
theory exactly if it pairs the vectors of combinations with those of orthogonal ones as the glued
3-manifolds do. -/
theorem isPairingForm_iff
    {B : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P →ₛₗ[starRingEnd ℂ] ℂ} :
    IsPairingForm p A P B ↔ ∀ a ∈ lifts p A P, ∀ x,
      B (mkLinear p A P x) (mkLinear p A P a) = pairWith p A a x := by
  have hp3 := three_le_of_odd_prime hp hodd
  refine ⟨fun hB a ha x => ?_, fun hB => ?_⟩
  · induction x using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero, LinearMap.zero_apply]
    | add x y hx hy => rw [map_add, map_add, map_add, LinearMap.add_apply, hx, hy]
    | single F c =>
      have h := hB.2.2 a ((mem_lifts_iff hp3 hA).1 ha) F _ ((isPairingValue_iff hp3 hA F a _).2 rfl)
      rw [sum_smul_mk] at h
      rw [mkLinear_single, map_smul, LinearMap.smul_apply, h, ← map_smul, Finsupp.smul_single_one]
  · have hsymm : ∀ v w, starRingEnd ℂ (B v w) = B w v := fun v w => by
      obtain ⟨x, hx, rfl⟩ := exists_orthogonal hp hodd hA hP v
      obtain ⟨a, ha, rfl⟩ := exists_orthogonal hp hodd hA hP w
      rw [hB a ha, hB x hx, conj_pairWith_eq hp hodd hA]
    have hleft : B.SeparatingLeft := fun v hv => by
      obtain ⟨x, rfl⟩ := mkLinear_surjective v
      exact mkLinear_eq_zero_of_pairWith hp3 hA (testValue_reversedTest hodd hp3 hA)
        (fun G => exists_orthogonal hp hodd hA hP _) fun a ha => (hB a ha x).symm.trans (hv _)
    refine ⟨⟨fun v w => hsymm w v⟩, ⟨hleft, fun w hw => hleft w fun v => ?_⟩, fun a ha F z hz => ?_⟩
    · rw [← hsymm, hw, map_zero]
    · rw [sum_smul_mk, (isPairingValue_iff hp3 hA F a z).1 hz, ← hB a ((mem_lifts_iff hp3 hA).2 ha),
        mkLinear_single, one_smul]

/-- **The form by gluing exists and is unique.** -/
theorem existsUnique_gluingForm : ∃! B, IsPairingForm p A P B := by
  obtain ⟨s, hs⟩ := ((mkLinear p A P).domRestrict (lifts p A P)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun v => by
      obtain ⟨a, ha, h⟩ := exists_orthogonal hp hodd hA hP v
      exact ⟨⟨a, ha⟩, h⟩)
  have hs' : ∀ v, mkLinear p A P (s v) = v := LinearMap.congr_fun hs
  refine ⟨LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun v w => pairWith p A (s w) (s v))
    (fun v v' w => by rw [map_add, Submodule.coe_add, map_add])
    (fun c v w => by rw [map_smul, Submodule.coe_smul, map_smul]; rfl)
    (fun v w w' => by rw [map_add, Submodule.coe_add, pairWith_add, LinearMap.add_apply])
    (fun c v w => by rw [map_smul, Submodule.coe_smul, pairWith_smul, LinearMap.smul_apply]),
    (isPairingForm_iff hp hodd hA hP).2 fun a ha x =>
      pairWith_congr hp hodd hA hP (s _).2 ha (hs' _) (hs' _), fun B hB => ?_⟩
  refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
  conv_lhs => rw [← hs' v, ← hs' w]
  exact (isPairingForm_iff hp hodd hA hP).1 hB _ (s w).2 _

/-- **The form `𝒟 ⟨ , ⟩` is integral** on the lattice that the connected 3-manifolds span. -/
theorem IsPairingForm.sphereInv_mul_mem_integralRing [Nonempty S.surface.carrier]
    {B : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P →ₛₗ[starRingEnd ℂ] ℂ}
    (hB : IsPairingForm p A P B) {x y : PointStateSpace p A P}
    (hx : x ∈ connectedLattice p A P) (hy : y ∈ connectedLattice p A P) :
    sphereInv p A * B x y ∈ integralRing p A := by
  have hp3 := three_le_of_odd_prime hp hodd
  have : Fact p.Prime := ⟨hp⟩
  have hη : eta p A ≠ 0 := (eta_ne_zero_and_kappa_ne_zero hodd hp3 A (.inl hA)).1
  -- integrality passes from the connected 3-manifolds to the lattice in the first variable
  have hspan : ∀ w, (∀ F : PointFilling P, ConnectedSpace F.2.1.toBordismB.carrier →
      sphereInv p A * B (mk p A F) w ∈ integralRing p A) →
      ∀ v ∈ connectedLattice p A P, sphereInv p A * B v w ∈ integralRing p A := fun w h v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨F, hF, rfl⟩ := hv
      exact h F hF
    | zero => rw [map_zero, LinearMap.zero_apply, mul_zero]; exact zero_mem _
    | add v v' _ _ h h' => rw [map_add, LinearMap.add_apply, mul_add]; exact add_mem h h'
    | smul c v _ h =>
      rw [show c • v = (c : ℂ) • v from rfl, map_smul, LinearMap.smul_apply, smul_eq_mul,
        mul_left_comm]
      exact mul_mem c.2 h
  refine hspan y (fun F hF => ?_) x hx
  -- and in the second variable, as the form is Hermitian
  suffices h : sphereInv p A * B y (mk p A F) ∈ integralRing p A by
    have h' := conj_mem_integralRing hp.ne_zero hA h
    rwa [map_mul, sphereInv, map_inv₀, conj_eta hp.ne_zero hA, ← LinearMap.flip_apply,
      hB.1.eq] at h'
  refine hspan _ (fun G hG => ?_) y hy
  obtain ⟨a, ha, haF, haO⟩ := exists_integral_lift hp hodd hA hP F
  have h := (isPairingForm_iff hp hodd hA hP).1 hB a ha (Finsupp.single G 1)
  rw [mkLinear_single, one_smul, haF, pairWith_single, one_mul] at h
  rw [h, Finsupp.sum, Finset.mul_sum]
  refine sum_mem fun H hH => ?_
  obtain ⟨o, ho, hGo⟩ := G.exists_testValue_eq_eta_mul (fun h => by omega) hA hG (reversedTest H)
    ((haO H hH).2 hF)
  rw [hGo, mul_left_comm (starRingEnd ℂ _), sphereInv, inv_mul_cancel_left₀ hη]
  exact mul_mem (conj_mem_integralRing hp.ne_zero hA (haO H hH).1) ho

/-- **The extended mapping classes are isometries** of the form by gluing. -/
theorem IsPairingForm.apply_mappingClassOperator
    {B : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P →ₛₗ[starRingEnd ℂ] ℂ}
    (hB : IsPairingForm p A P B) {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {hf : S.surface.orientation.Preserves S.surface.orientation f} {n : ℤ}
    {T : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P}
    (hT : IsMappingClassOperator p A P f hf n T) (v w : PointStateSpace p A P) :
    B (T v) (T w) = B v w := by
  have hp3 := three_le_of_odd_prime hp hodd
  have hB' := (isPairingForm_iff hp hodd hA hP).1 hB
  obtain ⟨g, hg, hgP, hiff⟩ := hT.1.exists_isCarried_operator_iff hf
  -- the operator glues a mapping cylinder to the 3-manifolds
  have hTa : ∀ a, T (mkLinear p A P a) =
      mkLinear p A P (a.mapDomain fun F => F.mapped hg hgP n) := fun a => by
    induction a using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, Finsupp.mapDomain_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb, Finsupp.mapDomain_add, map_add]
    | single F c =>
      obtain ⟨i, j, hX, hset⟩ := F.exists_isGluing_mapped hg hgP n
      rw [Finsupp.mapDomain_single, mkLinear_single, mkLinear_single, map_smul]
      exact congrArg (c • ·) (((hiff _ _ _ _).1 hT).2 F (F.mapped hg hgP n).2.1 _
        (F.mapped hg hgP n).2.2.2 i j hX (hgP.slidStrands_eq.symm ▸ hset))
  obtain ⟨x, rfl⟩ := mkLinear_surjective v
  obtain ⟨a, ha, rfl⟩ := exists_orthogonal hp hodd hA hP w
  -- which keeps the combinations orthogonal to the turnbacks
  have ha' : a.mapDomain (fun F => F.mapped hg hgP n) ∈ lifts p A P := fun U hU => by
    obtain ⟨F, rfl, hF⟩ := exists_mapped_eq hg hgP n U
    rw [← ha F (hF hU), ← pairWith_mapDomain hg hgP n hp3 hA a, Finsupp.mapDomain_single]
  rw [hTa, hTa, hB' _ ha', pairWith_mapDomain hg hgP n hp3 hA, hB' a ha]

end FurtherTheorems.IntegralForm
