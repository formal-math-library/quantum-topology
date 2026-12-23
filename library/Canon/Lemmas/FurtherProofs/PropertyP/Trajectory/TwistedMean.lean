/-
Averages of functions over the group of a twist, on a closed framed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.BoundedJets

/-!
# Translates and means of functions

The group of a twist acts on the functions with values in the quaternions, and the twisted functions
are those which it fixes.  The mean over the group is a projection to them.  The action preserves
the jet norms.

## Main definitions

* `FurtherProofs.PropertyP.translate q g f`: the action.
* `FurtherProofs.PropertyP.twistedMean q f`: the mean.

## Main results

* `FurtherProofs.PropertyP.IsTwist.jetNorm_translate`: the action preserves the jet norms.
* `FurtherProofs.PropertyP.IsTwist.isTwisted_twistedMean`: means are twisted.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Module FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.PropertyP

section Algebra

variable {M G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- The translate of the function `f` by the element `g`. -/
def translate (q : G → ℍ[ℝ]) (g : G) (f : M → ℍ[ℝ]) (x : M) : ℍ[ℝ] :=
  (q g)⁻¹ * f (g • x) * q g

/-- The mean of the translates of the function `f`. -/
def twistedMean [Fintype G] (q : G → ℍ[ℝ]) (f : M → ℍ[ℝ]) (x : M) : ℍ[ℝ] :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g : G, translate q g f x

variable {f h : M → ℍ[ℝ]}

/-- Twisted functions are fixed by the action. -/
theorem IsTwisted.translate_eq (hq : ∀ g, q g ≠ 0) (hf : IsTwisted q f) (g : G) :
    translate q g f = f := funext fun x => by
  rw [translate, hf g x, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hq g), one_mul, mul_assoc,
    inv_mul_cancel₀ (hq g), mul_one]

/-- The translate of a product. -/
theorem translate_mul (hq : ∀ g, q g ≠ 0) (g : G) (x : M) :
    translate q g (fun y => f y * h y) x = translate q g f x * translate q g h x := by
  simp only [translate, mul_assoc, mul_inv_cancel_left₀ (hq g)]

/-- The values of a translate have the same norm. -/
theorem norm_translate (hq : ∀ g, q g ≠ 0) (g : G) (x : M) :
    ‖translate q g f x‖ = ‖f (g • x)‖ := by
  rw [translate, norm_mul, norm_mul, norm_inv, mul_comm, mul_inv_cancel_left₀ (by simpa using hq g)]

/-- Twisted functions are their own mean. -/
theorem IsTwisted.twistedMean_eq [Fintype G] (hq : ∀ g, q g ≠ 0) (hf : IsTwisted q f) :
    twistedMean q f = f := funext fun x => by
  have hc : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [twistedMean, hf.translate_eq hq, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hc, one_smul]

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {f : M → ℍ[ℝ]}

namespace IsTwist

/-- **Means are twisted.** -/
theorem isTwisted_twistedMean [Fintype G] (ht : IsTwist e q) (f : M → ℍ[ℝ]) :
    IsTwisted q (twistedMean q f) := fun h x => by
  simp only [twistedMean, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
  have h1 : ∀ (a b v : ℍ[ℝ]), a ≠ 0 → b ≠ 0 →
      a⁻¹ * v * a = b * ((a * b)⁻¹ * v * (a * b)) * b⁻¹ := fun a b v ha hb => by
    rw [mul_inv_rev]
    simp only [mul_assoc, mul_inv_cancel₀ hb, mul_one, mul_inv_cancel_left₀ hb]
  simp only [translate, Equiv.coe_mulRight, mul_smul]
  rw [h1 _ (q h) _ (ht.ne_zero g) (ht.ne_zero h)]
  rcases ht.mul g h with h2 | h2 <;> simp [h2]

/-- Translates of smooth functions are smooth. -/
theorem contMDiff_translate (ht : IsTwist e q) (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) (g : G) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (translate q g f) :=
  (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (q g)⁻¹ (q g)).contMDiff.comp
    (hf.comp (ht.contMDiff_smul g))

/-- Means of smooth functions are smooth. -/
theorem contMDiff_twistedMean [Fintype G] (ht : IsTwist e q) (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (twistedMean q f) :=
  ((Fintype.card G : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contDiff.comp_contMDiff
    (contMDiff_finsetSum fun g _ => ht.contMDiff_translate hf g)

/-- The derivative of a translate is the translate of the derivative. -/
theorem frameDeriv_translate (ht : IsTwist e q) (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) (g : G) (i : ι) :
    frameDeriv e i (translate q g f) = translate q g (frameDeriv e i f) := funext fun x => by
  have h1 := (ht.isFrameIdentification g).frameDeriv_comp (x := x) (mem_univ x) i (f := f)
    (hf.mdifferentiableAt (by simp))
  refine (frameDeriv_clm_apply e i (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (q g)⁻¹ (q g))
    ((hf.comp (ht.contMDiff_smul g)).mdifferentiableAt (by simp))).trans ?_
  exact congrArg (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (q g)⁻¹ (q g)) h1

/-- The translate of the transform of a twisted form. -/
theorem translate_gaugeTransform (ht : IsTwist e q) (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f)
    {A : ι → M → ℍ[ℝ]} {i : ι} (hA : IsTwisted q (A i)) (g : G) :
    translate q g (gaugeTransform e f A i) = gaugeTransform e (translate q g f) A i :=
  funext fun x => by
    rw [gaugeTransform, ht.frameDeriv_translate hf]
    simp only [translate, gaugeTransform, hA g x, mul_inv_rev, inv_inv, mul_assoc,
      mul_inv_cancel_left₀ (ht.ne_zero g), mul_add, add_mul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [Fintype ι] [CompactSpace M]

/-- **The action preserves the jet norms.** -/
theorem jetNorm_translate (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ) (g : G) (k : ℕ)
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) : jetNorm e k (translate q g f) = jetNorm e k f := by
  have h0 : ∀ {f : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      meanNorm e (translate q g f) = meanNorm e f := fun {f} hf => by
    have h1 : eLpNorm (translate q g f) 2 (frameVolume e) =
        eLpNorm (f ∘ fun x => g • x) 2 (frameVolume e) :=
      eLpNorm_congr_norm_ae (.of_forall fun x => norm_translate ht.ne_zero g x)
    rw [meanNorm, meanNorm, h1, eLpNorm_comp_measurePreserving hf.continuous.aestronglyMeasurable
      (ht.measurePreserving g)]
  induction k generalizing f with
  | zero => exact h0 hf
  | succ k ih =>
    simp only [jetNorm, h0 hf, ht.frameDeriv_translate hf, ih (contMDiff_frameDeriv' he _ hf)]

/-- Translates of bounded families are bounded. -/
theorem isJetBounded_translate {α : Type*} {f : α → M → ℍ[ℝ]} (ht : IsTwist e q)
    (he : IsLocalFrameOn I E ∞ e univ) (hf : IsJetBounded e f) (g : G) :
    IsJetBounded e fun a => translate q g (f a) :=
  ⟨fun a => ht.contMDiff_translate (hf.contMDiff a) g, fun k => (hf.exists_le k).imp fun _ h a =>
    (ht.jetNorm_translate he g k (hf.contMDiff a)).trans_le (h a)⟩

/-- The mean is bounded by the function. -/
theorem jetNorm_twistedMean_le [Fintype G] (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    (k : ℕ) (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) :
    jetNorm e k (twistedMean q f) ≤ jetNorm e k f := by
  have hc : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have h1 := jetNorm_clm_le he ((Fintype.card G : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]) k
    (u := ∑ g : G, translate q g f) (by
      rw [Finset.sum_fn]
      exact contMDiff_finsetSum fun g _ => ht.contMDiff_translate hf g)
  have h2 := jetNorm_sum_le he k Finset.univ fun g : G => ht.contMDiff_translate hf g
  simp only [ht.jetNorm_translate he _ k hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  have h3 : ‖(Fintype.card G : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]‖ ≤ (Fintype.card G : ℝ)⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by simp [norm_smul]
  have h4 : twistedMean q f = fun x => ((Fintype.card G : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ])
      ((∑ g : G, translate q g f) x) := funext fun x => by
    rw [Finset.sum_apply]
    rfl
  rw [h4]
  refine h1.trans ((mul_le_mul h3 h2 (jetNorm_nonneg _ _) (by positivity)).trans_eq ?_)
  rw [inv_mul_cancel_left₀ hc.ne']

end IsTwist

end FurtherProofs.PropertyP
