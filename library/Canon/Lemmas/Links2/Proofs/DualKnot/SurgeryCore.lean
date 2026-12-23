import Canon.Lemmas.GukovManolescu.TorusPlumbing.SurgeryMoves
import Canon.Lemmas.Knot.CarrierRange
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.FurtherProofs.TorsionIdentity.Proofs.MarkedCore
import Canon.FurtherTheorems.BergeKnots

/-!
# Dual knots

In the proofs the dual knot of a surgery on a knot of the 3-sphere is given by a tube that is glued
to the tube of the old knot; only a homeomorphism of the complements is asked for.  It is the
official dual knot, with a prescribed parametrisation: at the parameter `t` the new core is the
limit of the points of a meridian of the new solid torus.

## Main results

* `Published2.Links.DualKnot.isSurgeryCore_iff`: the dual knots of the proofs are the official dual
  knots for the same surgery, with this parametrisation.
* `Published2.Links.DualKnot.exists_isDualKnot_of_isSurgeryCore`: the dual knots of the proofs are
  official dual knots.
* `Published2.Links.DualKnot.isDualKnot_iff`: every official dual knot has the same points as a dual
  knot of the proofs.
-/

open Filter FloerLinks.Greene Knot Manifold3 Metric Set Topology
open scoped Manifold ContDiff

namespace Published2.Links.DualKnot

open FurtherTheorems.BergeKnots (IsDualKnot)

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K} {n : ℤ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} {C : Link (𝓡 3) M 1}

/-- What a surgery map leaves out is a dual knot of the proofs, and the meridians of the new solid
torus shrink to it. -/
theorem exists_isSurgeryCore {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T ![n] ![1] oM g) :
    ∃ C : Link (𝓡 3) M 1, IsSurgeryCore T n oM C ∧ C.carrier = (g '' K.carrierᶜ)ᶜ ∧
      ∀ φ t : ℝ, Tendsto
        (fun ε : ℝ => g (T 0 (φ, ε * Complex.exp (((n * φ - t : ℝ) : ℂ) * Complex.I))))
        (𝓝[>] 0) (𝓝 (C 0 t)) := by
  obtain ⟨hT2, -, h, r, s, he, -, -, hhs, hho, hcov, hdet, hglue, -, -⟩ := id hg
  obtain ⟨C, U, hU⟩ := SurgeryData.exists_tube he.isEmbedding hhs
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hdet hglue
  have hr := SurgeryData.range_eq_complement he.isInducing
    (fun i => (hhs i).continuous) hcov hglue fun i t => by rw [← U.core, hU]
  have hrs : s 0 * n - r 0 = 1 := by simpa using hdet 0
  have hy (y : K.complement) (t u θ : ℝ)
      (h' : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T 0 (θ + (s 0 : ℝ) * t,
        Complex.exp ((u : ℂ) + (((n : ℝ) * θ + (r 0 : ℝ) * t : ℝ) : ℂ) * Complex.I))) :
      g y = h 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) :=
    hglue 0 y t u θ (by simpa using h')
  refine ⟨C, ⟨U, r 0, s 0, SurgeryData.complementHomeomorph he.isEmbedding hr, fun i => ?_, hrs,
    fun y t u θ h' => ?_⟩, ?_, fun φ t => ?_⟩
  · rw [show U i = h i from funext (hU i)]
    exact hho i
  · rw [hU]
    exact hy y t u θ h'
  · rw [image_eq_range, ← compl_compl C.carrier]
    exact congrArg compl hr.symm
  · rw [← U.core, hU]
    exact FurtherProofs.TorsionIdentity.tendsto_meridian hrs (hhs 0).continuous hy φ t

/-- **The two notions of a dual knot agree for a given tube.**  A knot is the core, in the sense of
the proofs, of the `n`-surgery along `T` exactly when some surgery map `g` for `T` leaves out its
points, as for the official dual knot, and the meridians of the new solid torus shrink to it: the
condition on the limits prescribes the parametrisation. -/
theorem isSurgeryCore_iff :
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM ∧ IsSurgeryCore T n oM C ↔
      ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
        IsSurgeryMap (Manifold.sphereOrientation 3) T ![n] ![1] oM g ∧
        C.carrier = (g '' K.carrierᶜ)ᶜ ∧ ∀ φ t : ℝ, Tendsto
          (fun ε : ℝ => g (T 0 (φ, ε * Complex.exp (((n * φ - t : ℝ) : ℂ) * Complex.I))))
          (𝓝[>] 0) (𝓝 (C 0 t)) := by
  constructor
  · rintro ⟨hM, hC⟩
    have := hM.pathConnectedSpace_of_sphere
    have : CompactSpace M := by
      obtain ⟨hT2, -, e, h', r, s, he, -, -, hhs, hho, hcov, hdet, hglue⟩ := id hM
      exact SurgeryData.compactSpace he.isEmbedding hhs
        (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue
    obtain ⟨g, hg, hgC, hlim⟩ :=
      FurtherProofs.TorsionIdentity.exists_isSurgeryMap_of_isSurgeryCore hM hC
    exact ⟨g, hg, C.carrier_eq_range.trans hgC.symm, hlim⟩
  · rintro ⟨g, hg, -, hlim⟩
    obtain ⟨C', hC', -, hlim'⟩ := exists_isSurgeryCore hg
    have : T2Space M := hg.1
    obtain rfl : C' = C := Link.ext fun i t => by
      rw [Subsingleton.elim i 0]
      exact tendsto_nhds_unique (hlim' 0 t) (hlim 0 t)
    exact ⟨hg.isOrientedDehnSurgery, hC'⟩

/-- **Dual knots of the proofs are official dual knots.**  For the `n`-surgery along a zero-framed
tube, a core in the sense of the proofs is the official dual knot for a tube with framing `n`. -/
theorem exists_isDualKnot_of_isSurgeryCore (hT : T.IsZeroFramed)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM)
    (hC : IsSurgeryCore T n oM C) : ∃ T' : Tube K, T'.HasFraming 0 n ∧ IsDualKnot T' C := by
  obtain ⟨g, hg, h, -⟩ := isSurgeryCore_iff.1 ⟨hM, hC⟩
  refine ⟨T.twist fun _ => n, ?_, oM, g, ?_, h⟩
  · simpa using (T.hasFraming_twist_iff (fun _ => n) 0 0).2
      (T.isZeroFramed_iff_forall_hasFraming_zero.1 hT 0)
  · convert hg.twist fun _ => n using 1
    exact funext fun i => by fin_cases i; simp

/-- **Dual knots.**  A knot is the official dual knot for a tube of `K` with framing `n` exactly
when it has the same points as a core, in the sense of the proofs, of the `n`-surgery along some
zero-framed tube of `K`. -/
theorem isDualKnot_iff : (∃ T : Tube K, T.HasFraming 0 n ∧ IsDualKnot T C) ↔
    ∃ (T : Tube K) (oM : Manifold.Orientation (𝓡 3) M) (C' : Link (𝓡 3) M 1),
      T.IsZeroFramed ∧ IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM ∧
        IsSurgeryCore T n oM C' ∧ C'.carrier = C.carrier := by
  constructor
  · rintro ⟨T, hT, oM, g, hg', hC⟩
    have hg : IsSurgeryMap (Manifold.sphereOrientation 3) (T.twist fun _ => -n) ![n] ![1] oM g := by
      convert hg'.twist fun _ => -n using 1
      exact funext fun i => by fin_cases i; simp
    obtain ⟨C', hC', h, -⟩ := exists_isSurgeryCore hg
    refine ⟨_, oM, C', (Tube.isZeroFramed_iff_forall_hasFraming_zero _).2 fun i => ?_,
      hg.isOrientedDehnSurgery, hC', h.trans hC.symm⟩
    obtain rfl := Subsingleton.elim i 0
    simpa using (T.hasFraming_twist_iff (fun _ => -n) 0 n).2 hT
  · rintro ⟨T, oM, C', hT, hM, hC', hC⟩
    obtain ⟨T', hT', oM', g, hg, h⟩ := exists_isDualKnot_of_isSurgeryCore hT hM hC'
    exact ⟨T', hT', oM', g, hg, hC.symm.trans h⟩

end Published2.Links.DualKnot
