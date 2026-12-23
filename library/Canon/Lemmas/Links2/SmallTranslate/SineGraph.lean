/-
The sine graph in a band is a small isotopic and Hamiltonian translate of the core.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandModel
import Canon.Lemmas.FloerAnalysis.ISO.BandOrientation
import Canon.Lemmas.FloerAnalysis.SURG.BandVelocity
import Canon.Lemmas.FloerAnalysis.SURG.TriangleCircles
import Canon.Lemmas.Links2.DehnTwist.Strip
import Canon.Published2.HamiltonianTranslate
import Canon.Published2.SmallTranslate

/-!
# Sine graphs in bands

The proofs about Heegaard diagrams move a circle to the graph of a small multiple of the sine in the
coordinates of a band about it.  This is an official small isotopic translate of the circle, and an
official Hamiltonian translate, since the sine is the derivative of a function on the circle.

## Main results

* `Published2.Links.SmallTranslate.isSmallTranslate_mul_sine`,
  `Published2.Links.SmallTranslate.isHamiltonianTranslate_mul_sine`: the sine graphs.
-/

open Set FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.Surgery HeegaardFloer
open scoped Manifold ContDiff Real

namespace Published2.Links.SmallTranslate

attribute [local instance] SmoothEmbedding.isManifold_real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {G : ℝ × ℝ → S}
  (hG : IsBand G)

include hG

/-- The graph of a small multiple of the sine is a smoothly embedded circle. -/
theorem isSmoothEmbedding_mul_sine {c : ℝ} (hc : |c| < 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle G fun t => c * Real.sin t) :=
  hG.isSmoothEmbedding_graph (contDiff_const.mul Real.contDiff_sin)
    (fun s => by simp [Real.sin_add_two_pi]) fun s => by
      rw [abs_mul]
      nlinarith [Real.abs_sin_le_one s, abs_nonneg c, abs_nonneg (Real.sin s)]

/-- The velocity of the graph of a multiple of the sine where it meets the core. -/
theorem velocity_mul_sine {c : ℝ} (hc : |c| < 1) {s : ℝ} (hs : Real.sin s = 0) :
    velocity (graphCircle G fun t => c * Real.sin t) (Circle.exp s) =
      bandDeriv G (s, 0) (1, c * Real.cos s) := by
  have h := hG.velocity_eq (q := fun t => (t, c * Real.sin t))
    (((isSmoothEmbedding_mul_sine hG hc).contMDiff.comp contMDiff_circleExp).of_le (by simp))
    ((hasDerivAt_id s).prodMk ((Real.hasDerivAt_sin s).const_mul c))
    (Filter.Eventually.of_forall fun r => Manifold.circleDescent_exp
      (hG.periodic_graph fun s => by simp [Real.sin_add_two_pi]) r)
  simpa [hs] using h

/-- The crossing sign of the core and the graph at an angle where they meet. -/
theorem crossingSign_mul_sine {c : ℝ} (hc : |c| < 1) {s : ℝ} (hs : Real.sin s = 0) :
    crossingSign (graphCircle G 0) (graphCircle G fun t => c * Real.sin t) (Circle.exp s)
      (Circle.exp s) = SignType.sign (c * Real.cos s * HS.bandArea G (G (s, 0)) (s, 0)) := by
  have e : bandDeriv G (s, 0) = fderiv ℝ (fun r => chartAt ℂ (G (s, 0)) (G r)) (s, 0) :=
    (hG.hasFDerivAt_bandDeriv (s, 0)).fderiv.symm
  have h := signedArea_map (bandDeriv G (s, 0)) (1, 0 * Real.cos s) (1, c * Real.cos s)
  rw [show (0 : ℝ → ℝ) = fun t => 0 * Real.sin t from funext fun t => (zero_mul _).symm,
    crossingSign, velocity_mul_sine hG (by simp) hs, velocity_mul_sine hG hc hs, HS.bandArea, ← e]
  refine congrArg (fun x : ℝ => ((SignType.sign x : SignType) : ℤ)) (Eq.trans ?_ (h.trans ?_))
  · simp [signedArea, Complex.mul_im, sub_eq_add_neg]
  · ring

/-- **The sine graphs are small translates.**  In a band that misses a set the graph of a small
positive multiple of the sine is an official small isotopic translate of the core, off this set. -/
theorem isSmallTranslate_mul_sine {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {K : Set S}
    (hK : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ∉ K) :
    IsSmallTranslate K (graphCircle G 0) (graphCircle G fun t => c * Real.sin t) := by
  have hca : |c| < 1 := by rwa [abs_of_pos hc]
  have h0 : (0 : ℝ → ℝ) = fun t => 0 * Real.sin t := funext fun t => (zero_mul _).symm
  have hper : ∀ c : ℝ, Function.Periodic (fun t => c * Real.sin t) (2 * π) := fun c s => by
    simp [Real.sin_add_two_pi]
  refine ⟨⟨h0 ▸ isSmoothEmbedding_mul_sine hG (by simp), isSmoothEmbedding_mul_sine hG hca⟩, ?_, ?_⟩
  · have hF : IsBandFamily K fun _ : Fin 1 => G :=
      ⟨fun _ => hG, fun i j _ _ _ _ _ => Subsingleton.elim i j, fun _ => hK⟩
    have h := hF.isSmoothCircleIsotopy_bandCurve (v := 0) (v' := (c, 0)) (by simp) (by simpa)
    have hw : ∀ c : ℝ, (bandCurve (fun _ : Fin 1 => G) (c, 0)) =
        fun _ => graphCircle G fun t => c * Real.sin t := fun c => funext fun i =>
      congrArg Manifold.circleDescent (funext fun t => by simp [waveGraph, wave])
    rw [h0, ← hw c, ← hw 0]
    exact h
  · have hexp : ∀ (h : ℝ → ℝ), Function.Periodic h (2 * π) → ∀ s,
        graphCircle G h (Circle.exp s) = G (s, h s) := fun h hh s =>
      Manifold.circleDescent_exp (hG.periodic_graph hh) s
    have hset : {r : Circle × Circle | graphCircle G 0 r.1 =
        graphCircle G (fun t => c * Real.sin t) r.2} =
          {(Circle.exp 0, Circle.exp 0), (Circle.exp π, Circle.exp π)} := by
      ext ⟨u, v⟩
      constructor
      · intro h
        obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        obtain ⟨t, rfl⟩ := Circle.exp_surjective v
        rw [mem_ofPred_eq, hexp _ (hper c), hexp 0 fun _ => rfl] at h
        have ht : |c * Real.sin t| < 1 := by
          rw [abs_mul]
          nlinarith [Real.abs_sin_le_one t, abs_nonneg c, abs_nonneg (Real.sin t)]
        obtain ⟨h1, k, hk⟩ := hG.injective _ _ (by simp) ht h
        obtain ⟨n, rfl⟩ := Real.sin_eq_zero_iff.1 ((mul_eq_zero.1 h1.symm).resolve_left hc.ne')
        rw [show Circle.exp s = Circle.exp (n * π) from Circle.exp_eq_exp.2 ⟨k, by linarith⟩]
        obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
        · rw [show Circle.exp (((2 * m : ℤ) : ℝ) * π) = Circle.exp 0 from
            Circle.exp_eq_exp.2 ⟨m, by push_cast; ring⟩]
          exact Or.inl rfl
        · rw [show Circle.exp (((2 * m + 1 : ℤ) : ℝ) * π) = Circle.exp π from
            Circle.exp_eq_exp.2 ⟨m, by push_cast; ring⟩]
          exact Or.inr rfl
      · rintro (h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;>
          rw [mem_ofPred_eq, hexp _ (hper c), hexp 0 fun _ => rfl] <;> simp
    have hA : ∀ s : ℝ, HS.bandArea G (G (s, 0)) (s, 0) ≠ 0 := fun s => by
      rw [HS.bandArea, show fderiv ℝ (fun r => chartAt ℂ (G (s, 0)) (G r)) (s, 0) =
        bandDeriv G (s, 0) from (hG.hasFDerivAt_bandDeriv (s, 0)).fderiv]
      exact signedArea_unit_ne_zero (hG.bandDeriv_injective (by simp))
    have hs0 := crossingSign_mul_sine hG hca Real.sin_zero
    have hsπ := crossingSign_mul_sine hG hca Real.sin_pi
    rw [Real.cos_zero, mul_one] at hs0
    rw [Real.cos_pi, mul_neg_one, neg_mul] at hsπ
    have h0π := (hG.bandArea_pos_iff (p := (0, 0)) (by simp)).trans
      (hG.bandArea_pos_iff (p := (π, 0)) (by simp)).symm
    rcases (hA 0).lt_or_gt with h | h
    · have h' := (hA π).lt_of_le (not_lt.1 fun h' => h.not_gt (h0π.2 h'))
      refine ⟨_, _, hset.trans (pair_comm _ _), ?_, ?_⟩
      · rw [hsπ, sign_pos (neg_pos.2 (mul_neg_of_pos_of_neg hc h')), SignType.coe_one]
      · rw [hs0, sign_neg (mul_neg_of_pos_of_neg hc h), SignType.coe_neg_one]
    · refine ⟨_, _, hset, ?_, ?_⟩
      · rw [hs0, sign_pos (mul_pos hc h), SignType.coe_one]
      · rw [hsπ, sign_neg (neg_lt_zero.2 (mul_pos hc (h0π.1 h))), SignType.coe_neg_one]

/-- **The sine graphs are Hamiltonian translates.**  In a band that misses a set the graph of a
small positive multiple of the sine is an official Hamiltonian translate of the core, off this
set. -/
theorem isHamiltonianTranslate_mul_sine {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {K : Set S}
    (hK : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ∉ K) :
    IsHamiltonianTranslate K (graphCircle G 0) (graphCircle G fun t => c * Real.sin t) := by
  have hexp : ∀ (h : ℝ → ℝ), Function.Periodic h (2 * π) → ∀ s,
      graphCircle G h (Circle.exp s) = G (s, h s) := fun h hh s =>
    Manifold.circleDescent_exp (hG.periodic_graph hh) s
  have hp : Function.Periodic (fun θ => -(1 / 2 * Real.cos θ)) (2 * π) := fun θ => by simp
  have he : Manifold.circleDescent (fun θ => -(1 / 2 * Real.cos θ)) ∘ Circle.exp =
      fun θ => -(1 / 2 * Real.cos θ) := funext (Manifold.circleDescent_exp hp)
  have hd (θ : ℝ) : deriv (Manifold.circleDescent (fun θ => -(1 / 2 * Real.cos θ)) ∘ Circle.exp) θ =
      1 / 2 * Real.sin θ := by
    rw [he]
    simp
  refine ⟨DehnTwist.partOfBand hG hc hc1, Manifold.circleDescent fun θ => -(1 / 2 * Real.cos θ),
    fun θ => ?_, disjoint_left.2 ?_, congrArg range (funext fun z => ?_),
    Manifold.contMDiff_circleDescent (contDiff_const.mul Real.contDiff_cos).neg.contMDiff hp, ?_⟩
  · rw [hd]
    constructor <;> linarith [Real.neg_one_le_sin θ, Real.sin_le_one θ]
  · rintro _ ⟨⟨z, t⟩, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    rw [DehnTwist.partOfBand_exp]
    refine hK _ (abs_lt.2 ?_)
    constructor <;> nlinarith [t.2.1, t.2.2]
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    rw [hexp 0 fun _ => rfl, Published2.DehnTwist.AnnularBand.core, DehnTwist.partOfBand_exp]
    norm_num
  · rw [← Circle.exp_surjective.range_comp]
    refine congrArg range (funext fun θ => ?_)
    rw [Function.comp_apply, hexp _ fun s => by simp [Real.sin_add_two_pi],
      DehnTwist.partOfBand_exp]
    refine congrArg G (Prod.ext rfl ?_)
    simp only [hd]
    ring

end Published2.Links.SmallTranslate
