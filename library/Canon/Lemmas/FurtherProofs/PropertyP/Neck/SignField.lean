/-
Gauge transformations up to sign between the critical points on a neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.TrivialField
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.MovedLevel

/-!
# Symmetries between critical points

Each critical point on the neck of genus two is the transform of the trivial connection by a gauge
transformation which is defined up to sign.  So these transformations carry one critical point to
another one.  The loops of the two families have the signs of the critical points as holonomies, so
that the derivatives of two terms correspond to each other if their weights with these signs are
equal.

## Main result

* `FurtherProofs.PropertyP.IsFramedNeck.exists_isSignedField`
-/

open scoped ContDiff Manifold Quaternion
open Set Manifold
open FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame matForm)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MulAction (Fin 2 → ℤˣ) N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N} {e f : OrientedFrame o}
  {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N} {κ κ' : Fin 2 → ℝ → ℝ → ℝ} {s s' : Fin 3 → ℤˣ}
  {g g' h h' : ℝ × ℂ → ℍ[ℝ]} {A A' : Form N}

/-- **Gauge transformations up to sign** carry one critical point to another one, and the derivative
of the term along. -/
theorem IsFramedNeck.exists_isSignedField (hN : IsFramedNeck (𝓡 3) e.toFun pairTwist d d' up low)
    (ht : IsTwist f.toFun pairTwist) (hκ : IsLoopProfile κ) (hκ' : IsLoopProfile κ')
    (hA : IsConnection (𝓡 3) pairTwist A) (hA' : IsConnection (𝓡 3) pairTwist A')
    (hs : IsNeckFrame f.isFrame pairTwist d d' up low A s g g')
    (hs' : IsNeckFrame f.isFrame pairTwist d d' up low A' s' h h')
    (hκκ' : ∀ k t r, loopSign s k * κ k t r = loopSign s' k * κ' k t r) :
    ∃ w, IsSignedField (𝓡 3) pairTwist univ w ∧ signedTransform f.toFun w A = A' ∧
      ∀ a, IsConnection (𝓡 3) pairTwist a → ∀ i y,
        ((hN.term e.isFrame hκ').moved hN.isTwist ht).deriv A' (fun i y => (w y)⁻¹ * a i y * w y)
            i y =
          (w y)⁻¹ * ((hN.term e.isFrame hκ).moved hN.isTwist ht).deriv A a i y * w y := by
  have hB : ∀ {A : Form N}, IsConnection (𝓡 3) pairTwist A →
      IsConnection (𝓡 3) pairTwist (matForm (f.transition e) A) := fun hA =>
    hA.matForm (contMDiff_transition f e) (ht.transition_smul hN.isTwist)
  have h1 : ∀ {A : Form N} {s g g'} {κ : Fin 2 → ℝ → ℝ → ℝ} (hκ : IsLoopProfile κ),
      IsConnection (𝓡 3) pairTwist A → IsNeckFrame f.isFrame pairTwist d d' up low A s g g' →
      ∃ w, IsSignedField (𝓡 3) pairTwist univ w ∧ signedTransform f.toFun w 0 = A ∧
        ∀ a, IsConnection (𝓡 3) pairTwist a → ∀ i y,
          w y * (hN.term e.isFrame hκ).deriv (matForm (f.transition e) A) a i y * (w y)⁻¹ =
            (hN.term e.isFrame (hκ.const_mul (loopSign s))).deriv 0
              (fun i y => w y * a i y * (w y)⁻¹) i y := fun {A s g g' κ} hκ hA hs => by
    obtain ⟨T, hT, -, -⟩ := (hs.matForm e).exists_isTrivialisation hN.toIsGenusTwoNeck hN.isTwist
      (hB hA)
    have h1 := hT.matForm f
    rw [matForm_transition_symm] at h1
    obtain ⟨w, hw, hTw, hwA⟩ := h1.exists_isSignedField hN.isTwist.norm_eq_one
      fun i x => (hA i).2.1 x
    refine ⟨w, hw, hwA, fun a ha i y => ?_⟩
    have h2 := hN.apply_term_deriv (hκ := hκ) (hB hA) (hs.matForm e) hT ha i y
    simpa only [hTw] using h2
  obtain ⟨u, hu, huA, hud⟩ := h1 hκ hA hs
  obtain ⟨u', hu', huA', hud'⟩ := h1 hκ' hA' hs'
  have hw := hu.inv.mul hN.isTwist.ne_zero hu'
  refine ⟨(fun y => (u y)⁻¹) * u', hw, ?_, fun a ha i y => ?_⟩
  · rw [hu.inv.signedTransform_mul hu', ← huA, hu.signedTransform_inv, huA']
  have hm : ∀ (v : N → ℍ[ℝ]) (R : N → Matrix (Fin 3) (Fin 3) ℝ) (a : Form N),
      matForm R (fun i y => (v y)⁻¹ * a i y * v y) = fun i y => (v y)⁻¹ * matForm R a i y * v y :=
    fun v R a => funext₂ fun i y => by
      simp only [matForm, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  rw [SliceTerm.moved_deriv, SliceTerm.moved_deriv, hm]
  refine congrFun₂ (Eq.trans (congrArg _ (funext₂ fun i y => ?_)) (hm _ _ _)) i y
  set b := matForm (f.transition e) a
  have hb : IsConnection (𝓡 3) pairTwist b := hB ha
  have hb' : IsConnection (𝓡 3) pairTwist fun i y =>
      (((fun y => (u y)⁻¹) * u') y)⁻¹ * b i y * ((fun y => (u y)⁻¹) * u') y := by
    have h2 := (hw.isConnection ht f.isFrame hb).sub (hw.isConnection ht f.isFrame
      (isConnection_zero _))
    convert h2 using 3 with i y
    exact (by simp : _ = _ * (b i y - (0 : Form N) i y) * _).trans
      (signedTransform_sub _ _ _ i y).symm
  have h2 : (fun i y => u' y * ((((fun y => (u y)⁻¹) * u') y)⁻¹ * b i y *
      ((fun y => (u y)⁻¹) * u') y) * (u' y)⁻¹) = fun i y => u y * b i y * (u y)⁻¹ :=
    funext₂ fun i y => by simp [mul_assoc, hu'.ne_zero y]
  have h3 : ∀ {κ₁ κ₂ : Fin 2 → ℝ → ℝ → ℝ} (h₁ : IsLoopProfile κ₁) (h₂ : IsLoopProfile κ₂) a,
      κ₁ = κ₂ → (hN.term e.isFrame h₁).deriv 0 a = (hN.term e.isFrame h₂).deriv 0 a := by
    rintro _ _ _ _ _ rfl
    rfl
  have h4 := hud' _ hb' i y
  rw [h2, ← h3 (hκ.const_mul (loopSign s)) (hκ'.const_mul (loopSign s')) _ (funext fun k =>
    funext₂ fun t r => hκκ' k t r), ← hud _ hb i y] at h4
  have h5 := congrArg (fun x => (u' y)⁻¹ * x * u' y) h4
  simpa [mul_assoc, hu'.ne_zero y] using h5

end FurtherProofs.PropertyP
