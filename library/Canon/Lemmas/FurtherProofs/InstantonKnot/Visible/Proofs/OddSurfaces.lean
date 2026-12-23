/-
Fibres of maps to the circle on which a closed curve is odd.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Laws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.CrossingParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.GenericLevel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.CurvePieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.StraightCurve
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CollarMaps
import Canon.Lemmas.Surface.DiscType

/-!
# Odd surfaces

A fibre of a map to the circle with a collar is a surface on which a closed curve is odd if the
curve is transverse to it, or straight in the collar.

## Main results

* `FurtherProofs.InstantonKnot.isOddSurface_of_collar`
* `FurtherProofs.InstantonKnot.IsCircles.isOddSurface`
* `FurtherProofs.InstantonKnot.IsOdd.exists_isOddSurface`: most fibres next to a given one.
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP InstantonFloer.Admissible

/-- The number of crossings of a curve with a fibre. -/
theorem ncard_inter_eq {X S : Type*} {u : S → X} {θ : X → ℂ} {w : Set X} {F : Set S}
    (hi : Injective u) (h1 : ∀ y, θ y = 1 ↔ ∃ s, u s = y) (hw : ∀ s, u s ∈ w ↔ s ∈ F) :
    (w ∩ {y | θ y = 1}).ncard = F.ncard := by
  rw [← ncard_image_of_injective F hi]
  refine congrArg ncard (Set.ext fun y => ⟨fun h => ?_, ?_⟩)
  · obtain ⟨s, rfl⟩ := (h1 y).1 h.2
    exact ⟨s, (hw s).1 h.1, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨(hw s).2 hs, (h1 _).2 ⟨s, rfl⟩⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {E θ : N → ℂ}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {J : S × ℝ → N}
  {ρ : ℝ}

/-- **Even powers and homotopies do not change the parity** of a map along a closed curve. -/
theorem IsOdd.of_mul {w : Set N} {F : N → ℂ} {f : N → ℝ} (hE : IsCircleMap E) (hF : IsCircleMap F)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (h : IsOdd w fun x => E x * (F x ^ 2 * exp (f x * I))) : IsOdd w E := by
  obtain ⟨n, c, m, hc, hm, hodd⟩ := h
  choose a ha using fun k => exists_hasDegree_circle hE (c k)
  choose b hb using fun k => exists_hasDegree_circle hF (c k)
  have h1 : ∀ k, m k = a k + (b k + b k + 0) := fun k => by
    have h2 : HasDegree (fun x => exp (f x * I)) (fun t => c k (Circle.exp (2 * Real.pi * t))) 0 :=
      ⟨fun t => f (c k (Circle.exp (2 * Real.pi * t))) / (2 * Real.pi),
        (hf.continuous.comp (continuous_circle (c k))).div_const _, fun t => by
          simp only [show c k (Circle.exp (2 * Real.pi * (t + 1))) = _ from periodic_circle (c k) t,
            Int.cast_zero, add_zero], fun t => by
          push_cast
          field_simp⟩
    refine (hm k).unique ?_
    simpa only [pow_two] using (ha k).mul (((hb k).mul (hb k)).mul h2)
  refine ⟨n, c, a, hc, ha, ?_⟩
  have h2 : ∑ k, m k = ∑ k, a k + 2 * ∑ k, b k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [h1]; ring
  rw [h2, Int.odd_add] at hodd
  exact hodd.2 (even_two_mul _)

/-- The fibre of a collar. -/
theorem _root_.FurtherProofs.PropertyP.IsCollar.eq_one_iff (hJ : IsCollar E J ρ) (y : N) :
    E y = 1 ↔ ∃ s, J (s, 0) = y := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 : arg (E y) = 0 := by rw [h, arg_one]
    obtain ⟨s, hs⟩ := hJ.exists_eq y (by rw [h1, abs_zero]; exact hJ.pos)
    exact ⟨s, by rwa [h1] at hs⟩
  · rintro ⟨s, rfl⟩
    simp [hJ.apply_eq s 0 ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩]

variable {w : Set N} {n : ℕ} {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯}

/-- **Straight curves are transverse.** -/
theorem IsCircles.isTransverseCurve_of_isCollar [IsManifold (𝓡 3) ∞ N] [T1Space S]
    (hc : IsCircles w c) (hE : IsCircleMap E) (hJ : IsCollar E J ρ) {F : Set S} (hF : F.Finite)
    {δ : ℝ} (hδ : 0 < δ) (hw : ∀ t, |t| < δ → ∀ s, J (s, t) ∈ w ↔ s ∈ F) :
    IsTransverseCurve (𝓡 3) E w ∧ (w ∩ {y | E y = 1}).ncard = F.ncard := by
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩
  have h1 : |(0 : ℝ)| < δ := by rwa [abs_zero]
  refine ⟨hc.isTransverseCurve (u := J) (m := id) hE (fun s => hJ.isLocalDiffeomorphAt s 0 h0)
    (fun y => (hJ.eq_one_iff y).1) hF (fun s => ?_) (hasDerivAt_id _) one_ne_zero fun s => ?_,
    ncard_inter_eq (fun s s' h => congrArg Prod.fst (hJ.injOn ⟨mem_univ _, h0⟩ ⟨mem_univ _, h0⟩ h))
      hJ.eq_one_iff (hw 0 h1)⟩
  · filter_upwards [continuous_snd.abs.continuousAt.eventually_lt continuousAt_const h1] with p hp
    exact hw p.2 hp p.1
  · filter_upwards [continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds h0)] with p hp
    exact hJ.apply_eq p.1 p.2 hp

variable [T2Space N] [CompactSpace S] {u : S × ℝ → N} {m : ℝ → ℝ} {m' : ℝ} {g : ℕ}

/-- A fibre with a collar and a transverse curve that crosses it an odd number of times. -/
theorem isOddSurface_of_collar (hθ : IsCircleMap θ) {a : ℝ}
    (hu : ∀ s, ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u (s, a))
    (hi : Injective fun s => u (s, a)) (h1 : ∀ y, θ y = 1 ↔ ∃ s, u (s, a) = y)
    (hm : HasDerivAt m m' a) (hm' : m' ≠ 0)
    (hθu : ∀ s, ∀ᶠ p in 𝓝 (s, a), θ (u p) = exp (m p.2 * I)) (hg : Surface.IsOfType S g 0 0)
    (hw : IsTransverseCurve (𝓡 3) θ w) (hodd : Odd (w ∩ {y | θ y = 1}).ncard) :
    IsOddSurface w θ g := by
  have hc : Continuous fun s => u (s, a) := continuous_iff_continuousAt.2 fun s =>
    (hu s).continuousAt.comp (f := fun s => (s, a))
      (continuous_id.prodMk continuous_const).continuousAt
  refine ⟨hθ, fun y hy h0 => ?_, hg.of_homeomorph ?_, hw, hodd⟩
  · obtain ⟨s, rfl⟩ := (h1 y).1 hy
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => u (s, t)) a :=
      ((hu s).comp a (contMDiff_const.prodMk contMDiff_id).contMDiffAt).mdifferentiableAt (by simp)
    have h3 : exp (m a * I) = 1 := (hθu s).self_of_nhds.symm.trans hy
    refine angularForm_ne_zero_of_hasDerivAt hm' h2 (hθ.contMDiff.mdifferentiableAt (by simp)) hy ?_
      ?_
    · have h4 := ((hm.ofReal_comp.mul_const I).cexp).congr_of_eventuallyEq
        ((continuous_const.prodMk continuous_id).continuousAt.eventually (hθu s) : ∀ᶠ t in 𝓝 a, _)
      rwa [h3, one_mul] at h4
    · let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (u (s, a))
      have hL : ∀ v, (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ (u (s, a))) * L v).im = 0 := fun v => by
        rw [show L = 0 from h0, zero_apply, mul_zero, zero_im, mul_zero]
      exact hL _
  · exact (hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (Set.ext fun y => (h1 y).symm))

/-- **A fibre in whose collar the curve consists of an odd number of straight lines.** -/
theorem IsCircles.isOddSurface [IsManifold (𝓡 3) ∞ N] [T1Space S] (hc : IsCircles w c)
    (hθ : IsCircleMap θ) (hu : ∀ s, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u (s, 0))
    (hi : Injective fun s => u (s, 0)) (h1 : ∀ y, θ y = 1 ↔ ∃ s, u (s, 0) = y)
    (hm : HasDerivAt m m' 0) (hm' : m' ≠ 0)
    (hθu : ∀ s, ∀ᶠ p in 𝓝 (s, (0 : ℝ)), θ (u p) = exp (m p.2 * I)) (hg : Surface.IsOfType S g 0 0)
    {F : Set S} (hF : F.Finite) (hodd : Odd F.ncard)
    (hw : ∀ s, ∀ᶠ p in 𝓝 (s, (0 : ℝ)), u p ∈ w ↔ p.1 ∈ F) : IsOddSurface w θ g := by
  refine isOddSurface_of_collar hθ (fun s => (hu s).contMDiffAt) hi h1 hm hm' hθu hg
    (hc.isTransverseCurve hθ hu (fun y hy => (h1 y).1 hy) hF hw hm hm' hθu) ?_
  rwa [ncard_inter_eq hi h1 fun s => (hw s).self_of_nhds]

/-- **Odd surfaces next to a fibre.** -/
theorem IsOdd.exists_isOddSurface (h : IsOdd w E) (hE : IsCircleMap E) (hJ : IsCollar E J ρ)
    (hρ : ρ < Real.pi) (hg : Surface.IsOfType S g 0 0) :
    ∃ α : ℝ, IsOddSurface w (fun y => exp (-α * I) * E y) g := by
  obtain ⟨n, c, d, hc, hd, hodd⟩ := h
  obtain ⟨α, hα, hw⟩ := hc.exists_isTransverseCurve hE hJ.pos
  have hθ : IsCircleMap fun y => exp (-α * I) * E y := by
    simpa using (IsCircleMap.exp (N := N) (f := fun _ => -α) contMDiff_const).mul hE
  have hα' : α ∈ Ioo (-ρ) ρ := ⟨by linarith [hα.1, hJ.pos], hα.2⟩
  have harg : ∀ y, exp (-α * I) * E y = 1 ↔ arg (E y) = α := fun y => by
    have h1 := norm_mul_exp_arg_mul_I (E y)
    rw [hE.norm_eq_one, ofReal_one, one_mul] at h1
    refine ⟨fun h => ?_, fun h => by rw [← h1, h, ← exp_add]; simp⟩
    rw [neg_mul, exp_neg, inv_mul_eq_one₀ (exp_ne_zero _)] at h
    rw [← h, arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
    exact ⟨by linarith [hα'.1], by linarith [hα'.2]⟩
  refine ⟨α, isOddSurface_of_collar (a := α) (u := J) (m := fun t => t - α) (m' := 1) hθ
    (fun s => (hJ.isLocalDiffeomorphAt s α hα').contMDiffAt) (fun s s' h => ?_) (fun y => ?_)
    ((hasDerivAt_id α).sub_const α) one_ne_zero (fun s => ?_) hg hw
    ((hc.odd_ncard_iff hθ hw fun k => ?_).2 hodd)⟩
  · exact congrArg Prod.fst (hJ.injOn ⟨mem_univ _, hα'⟩ ⟨mem_univ _, hα'⟩ h)
  · rw [harg]
    refine ⟨fun h => ?_, ?_⟩
    · have h1 := hJ.exists_eq y (by rw [h]; exact abs_lt.2 hα')
      rwa [h] at h1
    · rintro ⟨s, rfl⟩
      exact hJ.arg_apply hρ.le s hα'
  · filter_upwards [continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds hα')] with p hp
    rw [← Prod.mk.eta (p := p), hJ.apply_eq p.1 p.2 hp, ← exp_add]
    push_cast
    ring_nf
  · have h1 : HasDegree (fun _ => exp (-α * I)) (fun t => c k (Circle.exp (2 * Real.pi * t))) 0 :=
      ⟨fun _ => -α / (2 * Real.pi), continuous_const, by simp, fun t => by
        push_cast
        field_simp⟩
    simpa using h1.mul (hd k)

end FurtherProofs.InstantonKnot

end
