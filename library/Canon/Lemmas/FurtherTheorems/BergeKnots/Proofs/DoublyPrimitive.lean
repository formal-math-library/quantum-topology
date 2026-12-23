/-
A doubly primitive knot whose framing by the surface is not zero is a Berge knot.
-/
import Canon.Lemmas.FloerAnalysis.SURG.FramingShift
import Canon.Lemmas.GukovManolescu.TorusPlumbing.SurgeryMoves
import Canon.Lemmas.Manifold3.SurgeryLinkingHomology
import Canon.Lemmas.FurtherTheorems.BergeKnots.Proofs.ClassOnList
import Canon.Lemmas.FurtherTheorems.BergeKnots.Proofs.SurfaceSlope
import Canon.Lemmas.FurtherTheorems.BergeKnots.SurgeryCore
import Canon.Lemmas.FurtherTheorems.BergeKnots.SurgeryReversal
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.SurgerySlope
import Canon.Lemmas.ShortProofs.SurgeryHQFT.SurgeryMapSource

/-!
# Doubly primitive knots and Berge's list

The surgery on a doubly primitive knot with the framing of the surface is a lens space or the
product of a sphere and a circle.  If the framing is not zero it is a lens space, and the class of
the dual knot is on Berge's list, by Greene's theorem.

## Main results

* `isBergeKnot_of_not_isZeroFramed`: a doubly primitive knot whose framing is not zero is a Berge
  knot.
-/

open Metric Set Manifold3 FloerLinks.Greene
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheorems.BergeKnots

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The framing of a tube is not changed by the twist `0`. -/
theorem twist_zero : T.twist 0 = T :=
  Knot.Tube.ext fun i x => (T.twist_apply 0 i x.1 x.2).trans (by simp)

/-- Only the surgery of slope zero can give the product of the sphere and the circle. -/
theorem slope_eq_zero (hT : T.IsZeroFramed) {m : ℤ}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![m] ![1] oM)
    (e : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) : m = 0 := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) (by norm_num)
  let x : M := e.symm (⟨EuclideanSpace.single 0 1, by simp⟩, 1)
  obtain ⟨f⟩ := hM.nonempty_abelianization_mulEquiv_zmod_sphereLinkingNumber x
  rw [(T.abelianization_parallel_eq_one_iff 0 (T.parallelLoop 0) fun _ => rfl).1 (hT 0), mul_zero,
    add_zero, Matrix.cons_val_zero] at f
  let E := FundamentalGroup.homeoCircleProdEquiv (e.trans (Homeomorph.prodComm _ _)) x
  have F := f.symm.trans (E.abelianizationCongr.trans Abelianization.equivOfComm.symm)
  by_contra hm
  have : NeZero m.natAbs := ⟨by omega⟩
  have := Finite.of_equiv _ (F.toEquiv.trans Multiplicative.toAdd)
  exact not_finite ℤ

/-- The class of the dual knot of a surgery of any slope that is a lens space is on Berge's list. -/
theorem exists_isBergeClass_of_lensSpace (hT : T.IsZeroFramed) {m : ℤ}
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T ![m] ![1] oM g)
    {C : Knot.Link (𝓡 3) M 1} (hC : C.carrier = (g '' K.carrierᶜ)ᶜ) {p : ℕ} {r : ℤ} (hp : 0 < p)
    (hr : IsCoprime (p : ℤ) r) (e : M ≃ₜ LensSpace p r) :
    ∃ (C' : Knot.Link (𝓡 3) M 1) (q c : ℤ) (h : M ≃ₜ LensSpace p q),
      C'.carrier = C.carrier ∧ HasCoreClass (fun t => h (C' 0 t)) c ∧ IsBergeClass p q c := by
  obtain ⟨q, hL⟩ := FarFloer.LensSpace.exists_isOrientedLensSpace_of_homeomorph (by omega) hr oM e
  have hm := FurtherProofs.LensSpaceIntegral.natAbs_eq_of_surgery hT hg.isOrientedDehnSurgery hL
    (.refl M)
  obtain rfl | hp2 : p = 1 ∨ 2 ≤ p := by omega
  · have hper : ∀ t, e (C 0 (t + 2 * π)) = e (C 0 t) := fun t => congrArg e (C.periodic 0 t)
    obtain ⟨a, ha⟩ := exists_hasExponent (f := LensSpace.mk 1 r) isQuotientMap_quotient_mk' hp hr
      (LensSpace.mk_eq_mk_iff 1 r) (γ := fun t => e (C 0 t))
      (e.continuous.comp (C.contMDiff 0).continuous) (by simpa using hper 0)
    exact ⟨C, r, 1, e, rfl, hasCoreClass_of_hasExponent hp hper ha (Int.modEq_iff_dvd.2 (by simp)),
      .typeVII one_pos (Int.modEq_iff_dvd.2 (by simp)), by simp⟩
  obtain rfl | rfl : m = p ∨ m = -p := by omega
  · exact exists_isBergeClass hT hp2 hg hC hr e
  · -- the mirror image has the opposite slope
    have h := isSurgeryMap_reversed (hg.mapDiffeo _ Braid.reflectDiffeomorph_reverses)
    rw [Manifold.Orientation.neg_neg, show (fun i => -(![-(p : ℤ)] : Fin 1 → ℤ) i) = ![(p : ℤ)] from
      funext fun i => by fin_cases i; simp] at h
    refine exists_isBergeClass ((Knot.Tube.isZeroFramed_conj_iff _).2
      ((T.isZeroFramed_mapDiffeo_iff _).2 hT)) hp2 h (hC.trans ?_) hr e
    rw [Knot.Link.carrier_mapDiffeo, ← image_compl_eq (f := ⇑Braid.reflectDiffeomorph)
      Braid.reflectDiffeomorph.bijective, image_image]
    simp

/-- A knot that is primitive in both handlebodies of a splitting of genus two, and whose framing by
the surface is not zero, is a Berge knot. -/
theorem isBergeKnot_of_not_isZeroFramed
    {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hs : IsSmoothHeegaardSplitting 2 H₁ H₂)
    (h₁ : IsPrimitiveCurve H₁ K) (h₂ : IsPrimitiveCurve H₂ K)
    (hTo : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hT : IsSurfaceTube H₁ H₂ T)
    (hz : ¬ T.IsZeroFramed) : IsBergeKnot K := by
  have e : ∀ x : ℤ, (fun _ : Fin 1 => x) = ![x] := fun x => funext fun k => by fin_cases k; rfl
  obtain ⟨M, i₁, -, -, i₂, i₃, oM, hM⟩ := FloerAnalysis.Surgery.exists_isOrientedDehnSurgery_int
    hTo 0
  rw [e, e] at hM
  obtain ⟨g, hg⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hM
  have : T2Space M := hM.1
  obtain ⟨C, -, -, hC, -⟩ := exists_dual_surgery hg
  -- the slope of the surface
  obtain ⟨j, hj, -⟩ := T.existsUnique_isZeroFramed_twist_sphere
  have hg' := hg.twist j
  rw [show (fun i => (![0] : Fin 1 → ℤ) i - j i * (![1] : Fin 1 → ℤ) i) = ![-j 0] from
    funext fun i => by fin_cases i; simp] at hg'
  obtain ⟨p, r, hp, hr, ⟨φ⟩⟩ | ⟨⟨φ⟩⟩ := lensSpace_or_product_of_isPrimitiveCurve hs h₁ h₂ hT hM
  · obtain ⟨C', q, c, h, hC', hc, hcl⟩ := exists_isBergeClass_of_lensSpace hj hg' hC hp hr φ
    exact ⟨H₁, H₂, K, T, hs, .refl _, h₁, h₂,
      fun t s => ⟨(hT t s).1.2 (by simp), (hT t s).2.2 (by simp)⟩, M, i₁, i₂, i₃, C', p, q, c, h,
      ⟨oM, g, hg, hC'.trans hC⟩, hc, hcl⟩
  · have h0 := slope_eq_zero hj hg'.isOrientedDehnSurgery φ
    have hj0 : j = 0 := funext fun i => by fin_cases i; simpa using h0
    refine absurd ?_ hz
    rwa [hj0, twist_zero] at hj

end FurtherTheorems.BergeKnots
