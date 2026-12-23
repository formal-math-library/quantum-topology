/-
A wider form of the formula for the framed Kontsevich integral, without the source's conditions,
fails for framings that are not horizontal at the critical points of the height.
-/
import Canon.Knot.SelfLinking
import Canon.FurtherNotions.FramedIntegral
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.FurtherNotions.FramedIntegral.ConcentricFunctional

/-!
# A counterexample to a wider claim about the framed Kontsevich integral

A wider claim, without the source's conditions, is that for every framed knot `K` in Morse
position, the copy `K_ε` at a small distance `ε` along the framing being in Morse position too and
having no critical level in common with `K`, the integrals `Z(K, K_ε)` tend to
`Z(K) exp (w Θ / 2)`. It is false.

The witness is the round circle `s ↦ (cos s, 0, sin s)` framed by its position vectors. Its copies
are the concentric circles of radius `1 + ε`. The unframed integral of the round circle is the unit,
so the claimed limit is a series in the diagram `Θ` alone. But near the highest point of the circles
two short chords at heights that differ by less than `ε` may cross each other. The form of every
pair of points at the height `t` is `t / (√(1 - t²) √((1 + ε)² - t²)) dt`, and the integral of the
product of two such forms over the crossing pairs does not tend to zero: the picture near the
highest point is the same for every `ε` up to scale. So the diagram of two crossing chords keeps a
negative coefficient.

* `ComparisonTheorems.FramedIntegral.not_isFramedIntegral_radialRound`: the limit is not the one in
  the wider claim.
* `ComparisonTheorems.FramedIntegral.not_isFramedIntegral_framedIntegral`: Lean contradicts
  our formal reading of the wider claim.
-/

open scoped Manifold

open Filter Topology

noncomputable section

namespace ComparisonTheorems.FramedIntegral

open Kontsevich ChordDiagram FurtherNotions.Concentric

/-- For the round unknot with the radial framing the preliminary integrals `Z(K, K_ε)` do not tend
to `Z(K) exp (w Θ / 2)`, whatever the number `w` is. -/
theorem not_isFramedIntegral_radialRound (w : Fin 1 → ℤ) :
    ¬ IsFramedIntegral radialRound (framedIntegral radialRound.toLink w) := by
  intro h
  obtain ⟨φ, h1, h2⟩ := exists_functional
  let _ : TopologicalSpace (Space.degree ℂ 1 2) := moduleTopology ℂ (Space.degree ℂ 1 2)
  have : IsModuleTopology ℂ (Space.degree ℂ 1 2) := ⟨rfl⟩
  have hφ : Continuous (φ ∘ₗ (Space.degree ℂ 1 2).subtype) :=
    IsModuleTopology.continuous_of_linearMap _
  have h3 := (Complex.continuous_re.comp hφ).continuousAt.tendsto.comp (h 2)
  have h4 : (Complex.re ∘ (φ ∘ₗ (Space.degree ℂ 1 2).subtype))
      (framedIntegral radialRound.toLink w 2) = 0 := by
    change (φ (framedIntegral roundUnknot w 2)).re = 0
    rw [h2 w, Complex.zero_re]
  rw [h4] at h3
  have h5 : (0 : ℝ) ≤ -(1 / (6400 * Real.pi ^ 2)) := by
    refine le_of_tendsto h3 ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
    exact h1 ε hε.1 hε.2
  have h6 : 0 < 1 / (6400 * Real.pi ^ 2) := by
    have := Real.pi_pos
    positivity
  linarith

/-- Every framed knot has a self-linking number. -/
theorem exists_isSelfLinkingNumber (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ w : ℤ, K.IsSelfLinkingNumber w := by
  obtain ⟨k, ε₀, hε₀, h⟩ := K.exists_int_forall_linkingIntegral_pushoff
  exact ⟨k 0, K.exists_pos_forall_link_pushoff 0 hε₀ fun ε h0 h1 => (h ε h0 h1 0).1⟩

/-- The concentric circle of radius `1 + ε`, as a knot. -/
def concentricKnot {ε : ℝ} (hε : 0 < ε) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ s => (1 + ε) • roundCurve s)
    (fun _ => contDiff_roundCurve.const_smul _)
    (fun _ s => congrArg _ (periodic_roundCurve s))
    (fun _ s => by
      have h : HasDerivAt (fun u => (1 + ε) • roundCurve u) ((1 + ε) • deriv roundCurve s) s :=
        (hasDerivAt_roundCurve s).differentiableAt.hasDerivAt.const_smul (1 + ε)
      rw [h.deriv]
      exact smul_ne_zero (by positivity) (deriv_roundCurve_ne_zero s))
    (fun i j _ _ h => ⟨Subsingleton.elim i j,
      roundCurve_injective (smul_right_injective _ (by positivity : (1 + ε : ℝ) ≠ 0) h)⟩)

/-- The height on the concentric circle. -/
theorem height_concentricKnot {ε : ℝ} (hε : 0 < ε) :
    (concentricKnot hε).height 0 = fun s => (1 + ε) * Real.sin s := rfl

/-- The concentric circle is the push-off of the round unknot with the radial framing. -/
theorem isPushoff_concentricKnot {ε : ℝ} (hε : 0 < ε) :
    radialRound.IsPushoff ε (concentricKnot hε) := by
  have hshift : ∀ a s, radialRound.shiftPoint a s = (1 + a) • roundCurve s :=
    fun a s => congrFun (copy_radialRound a) s
  refine ⟨hε, fun t => (hshift ε t).symm, fun a ha b hb s t h => ?_⟩
  rw [hshift, hshift] at h
  have ha0 : 0 < 1 + a := by linarith [ha.1]
  have hb0 : 0 < 1 + b := by linarith [hb.1]
  have hab : a = b := by
    have h' := congrArg norm h
    rw [norm_smul, norm_smul, norm_roundCurve, norm_roundCurve, mul_one, mul_one,
      Real.norm_of_nonneg ha0.le, Real.norm_of_nonneg hb0.le] at h'
    linarith
  subst hab
  exact ⟨rfl, roundCurve_injective (smul_right_injective _ ha0.ne' h)⟩

/-- The concentric circle is a Morse knot, and none of its critical levels is one of the round
unknot. -/
theorem isMorse_concentricKnot {ε : ℝ} (hε : 0 < ε) :
    (concentricKnot hε).IsMorse ∧ ∀ s t, deriv (roundUnknot.height 0) s = 0 →
      deriv ((concentricKnot hε).height 0) t = 0 →
        roundUnknot.height 0 s ≠ (concentricKnot hε).height 0 t := by
  have hR : (1 + ε : ℝ) ≠ 0 := by positivity
  have hd : deriv ((concentricKnot hε).height 0) = fun s => (1 + ε) * Real.cos s := by
    funext s
    rw [height_concentricKnot]
    exact ((Real.hasDerivAt_sin s).const_mul _).deriv
  have hsq : ∀ s : ℝ, Real.cos s = 0 → Real.sin s ^ 2 = 1 := fun s hs => by
    have h := Real.sin_sq_add_cos_sq s
    rw [hs] at h
    linarith
  constructor
  · intro i s h h'
    rw [Subsingleton.elim i 0] at h h'
    rw [hd] at h h'
    have hc : Real.cos s = 0 := (mul_eq_zero.1 h).resolve_left hR
    rw [((Real.hasDerivAt_cos s).const_mul (1 + ε)).deriv] at h'
    have hs : Real.sin s = 0 := neg_eq_zero.1 ((mul_eq_zero.1 h').resolve_left hR)
    have h1 := hsq s hc
    rw [hs] at h1
    norm_num at h1
  · intro s t hs ht h
    rw [deriv_height_roundUnknot] at hs
    rw [hd] at ht
    have h1 := hsq s hs
    have h2 := hsq t ((mul_eq_zero.1 ht).resolve_left hR)
    have h3 : Real.sin s = (1 + ε) * Real.sin t := h
    rw [h3, mul_pow, h2] at h1
    nlinarith

/-- **A wider claim on the framed Kontsevich integral, without the source's conditions, is false.**
It is not true that for every framed knot `K` in Morse position with framing number `w`, whose
copies `K_ε` at all small distances are Morse knots that have no critical level in common with `K`,
the integrals `Z(K, K_ε)` tend to `Z(K) exp (w Θ / 2)`. The round unknot with the radial framing
is a counterexample. -/
theorem not_isFramedIntegral_framedIntegral :
    ¬ ∀ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (w : ℤ), K.toLink.IsMorse →
      (∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
          K.IsPushoff ε K' ∧ K'.IsMorse ∧ ∀ s t, deriv (K.toLink.height 0) s = 0 →
            deriv (K'.height 0) t = 0 → K.toLink.height 0 s ≠ K'.height 0 t) →
      K.IsSelfLinkingNumber w →
        IsFramedIntegral K (framedIntegral K.toLink fun _ => w) := by
  intro h
  obtain ⟨w, hw⟩ := exists_isSelfLinkingNumber radialRound
  refine not_isFramedIntegral_radialRound (fun _ => w) (h radialRound w isMorse_roundUnknot ?_ hw)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact ⟨concentricKnot hε, isPushoff_concentricKnot hε, isMorse_concentricKnot hε⟩

end ComparisonTheorems.FramedIntegral

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
