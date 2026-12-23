import Canon.Lemmas.FloerApplications.ContactIndependence.StripSignUnique
import Canon.Lemmas.FloerApplications.Signs.MemberSign
import Canon.Lemmas.FloerAnalysis.Transverse.RegularClass

/-!
# The sign of a strip of a family of structures

The proofs of the signed continuation maps give a sign to every strip that is holomorphic for a
tamed joining of two paths of structures, by scaling the joining to the complex structure.  The
official sign of a strip of a family, `FarFloer.ContactIndependence.HasStripSign`, carries the
orientation of the path at the incoming end along the families that are cut off at later and later
times.  Both are the orientation of the linearised operator, so they agree on every strip with an
invertible linearisation.

## Main results

* `Published3.Links.StripSigns.exists_transportSign_cutPath`: the cuts of a tamed joining transport
  every border.
* `Published3.Links.StripSigns.hasStripSign_iff`: the two signs agree.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation
open FarFloer.ContactIndependence (HasStripSign cutPath cutFamily cutClock sweepTime emptyBorder)

noncomputable section

namespace Published3.Links.StripSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}
  {F : FramedTori (d := d) Tα Tβ} {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
  {r : StripRep d X}

/-- The families cut off at successive times are, along any representative over a class, a
continuous path of Fredholm operators, so they transport every border. -/
theorem exists_transportSign_cutPath (hF : F.ExtendsLocally)
    (hK : IsTamedJoining Tα Tβ K (|T| + 1)) (hr : r.IsOver φ) (f b : StripBorder d) :
    ∃ σ : ℤ, TransportSign (fun τ => familyOperator r (cutPath (fun s t => K t s) T τ))
      (stripSections d) (stripTargets d) (stripForms d) f b σ := by
  let L : ℝ → ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X := fun τ t => K (cutClock (sweepTime T τ) t)
  have hL : ∀ τ, IsTamedJoining Tα Tβ (L τ) (|(|T| + 1)| + |sweepTime T τ| + 1) := fun τ =>
    FarFloer.ContactIndependence.isTamedJoining_cutClock hK _
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let A : ℝ × ℝ → StripW d →L[ℝ] StripE d := fun z =>
    TR.linOperator (familyLead r fun t => Scaling.scaledPath (fun _ _ => z.2) (L z.1 t))
      r.potential
  have hA : ContinuousOn A S := by
    have hB := (hasUniformDerivBounds_coefficients hr (hK.tamed 0).1).2
    refine continuousOn_linOperator_of_isSupContinuous
      (fun z hz => (((hL z.1).scaled hz.2).hasBoundedDeriv_lead hr).1.continuousOn)
      (fun _ _ => (hB.1 ()).continuousOn) (fun z hz => ?_)
      (FarFloer.ContactIndependence.isSupContinuous_cut hK hr)
      (isSupContinuous_potential (r := fun _ => r) (g := fun _ => (0 : ℝ)) continuousOn_const
        (fun _ _ => left_mem_Icc.2 zero_le_one) (isContinuousFamily_const hr))
    obtain ⟨C, -, hC⟩ := (((hL z.1).scaled hz.2).hasBoundedDeriv_lead hr).uniform.exists_norm_le
    obtain ⟨C', -, hC'⟩ := hB.exists_norm_le
    exact ⟨max C C', fun q hq => ⟨(hC () q hq).trans (le_max_left _ _),
      (hC' () q hq).trans (le_max_right _ _)⟩⟩
  have hc : ContinuousOn (fun τ => A (τ, 1)) (Icc (0 : ℝ) 1) :=
    hA.comp (f := fun τ : ℝ => (τ, (1 : ℝ))) (continuous_id.prodMk continuous_const).continuousOn
      fun τ hτ => ⟨hτ, right_mem_Icc.2 zero_le_one⟩
  obtain ⟨σ, hσ⟩ := (realisation d).exists_transportSign
    (Dt := fun τ => familyScaling r (L τ) 1) (Lt := fun τ => A (τ, 1))
    (fun τ _ => ((hL τ).scaled (right_mem_Icc.2 zero_le_one)).realises two_lt_four four_ne_top hF
      hr)
    (fun τ _ => ((hL τ).scaled (right_mem_Icc.2 zero_le_one)).isFredholm two_lt_four four_ne_top hF
      hr) hc f b
  refine ⟨σ, transportSign_congr (fun τ _ v _ => ?_) hσ⟩
  rw [(hL τ).familyScaling_one, ← familyOperator_eq_fieldOperator]
  rfl

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {u : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- **The signs agree**: let `K` be a tamed joining that starts with the path `J`, and let `u` be a
strip that is holomorphic for `K` and has an invertible linearisation.  Then the sign of `u` as a
member of the joining is its one official sign. -/
theorem hasStripSign_iff (hI : complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
    (hK : IsTamedJoining Tα Tβ K (|T| + 1)) (hbot : ∀ t ≤ -(|T| + 1), K t = J)
    (hs : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) J ∈ 𝒥) (hJ : J ∈ 𝒥)
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) (fun s t => K t s) Tα Tβ (x : X) y φ)
    (h : FarFloer.Signs.IsMemberRep K φ u 0 r)
    (hb : (emptyBorder d).IsFraming (familyOperator r fun s t => K t s) (stripSections d)
      (stripTargets d) (stripForms d)) (ε : ℤ) :
    HasStripSign o J (fun s t => K t s) T φ u ε ↔ ε = FarFloer.Signs.memberSign o K φ u := by
  have key : ∀ ε, HasStripSign o J (fun s t => K t s) T φ u ε →
      ε = FarFloer.Signs.memberSign o K φ u := by
    rintro _ ⟨-, -, q, f, σ, hq, hm, hl, hb, hf, hσ, rfl⟩
    have hqr : FarFloer.Signs.IsMemberRep K φ u 0 q :=
      ⟨hq, fun p hp => by rw [add_zero, hm p hp, Transverse.diskExtension_stripPoint],
        by simpa only [add_zero] using hl⟩
    rw [familyOperator_eq_fieldOperator] at hb
    rw [FarFloer.Signs.memberSign_eq hI hF hK hqr (by simp only [add_zero]; exact hb)]
    simp only [add_zero]
    exact (FarFloer.ContactIndependence.familySign_eq_mul_of_cutPath hI hF hK hbot hJ hs hq hf hb
      hσ).symm
  refine ⟨key ε, ?_⟩
  rintro rfl
  have hJt : IsTamedPath Tα Tβ J := hbot (-(|T| + 1)) le_rfl ▸ hK.tamed _
  obtain ⟨f, hf⟩ := hJt.exists_framing hF h.isOver
  obtain ⟨σ, hσ⟩ := exists_transportSign_cutPath hF hK h.isOver f (emptyBorder d)
  have hu' : HasStripSign o J (fun s t => K t s) T φ u (σ * o.sign φ J r f) :=
    ⟨hJ, hu, r, f, σ, h.isOver,
      fun p hp => by rw [h.map_eq p hp, add_zero, Transverse.diskExtension_stripPoint],
      by simpa only [add_zero] using h.linearization, hb, hf, hσ, rfl⟩
  exact key _ hu' ▸ hu'

end Published3.Links.StripSigns
