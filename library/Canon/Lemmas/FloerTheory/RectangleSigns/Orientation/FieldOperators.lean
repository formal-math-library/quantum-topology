/-
Multiplications by fields on the strip of a rectangle and their continuity in the fields.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.FieldMap

/-!
# Multiplications by fields

A bounded field of linear maps on the interior of the strip multiplies the right-hand sides and
the derivatives of sections.  Fields that depend on a parameter continuously, uniformly in the
point, give operators that depend norm continuously on it; sums and products keep this.

## Main definitions

* `FloerTheory.RectangleSigns.IsFieldContinuous`: continuity uniform in the point.
* `FloerTheory.RectangleSigns.multiplier`, `FloerTheory.RectangleSigns.derivativePart`: the operators.

## Main results

* `FloerTheory.RectangleSigns.IsFieldContinuous.continuousOn_multiplier`,
  `FloerTheory.RectangleSigns.IsFieldContinuous.continuousOn_derivativePart`: norm continuity.
-/

open Set Filter MeasureTheory HeegaardFloer FloerAnalysis FloerAnalysis.Punctured
open scoped Topology ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

/-- The fields `F z` on the interior of the strip depend continuously on `z`, uniformly in the
point. -/
def IsFieldContinuous {Z V : Type*} [TopologicalSpace Z] [NormedAddCommGroup V]
    (F : Z → ℝ × ℝ → V) (K : Set Z) : Prop :=
  ∀ z₀ ∈ K, ∀ ε > 0, ∀ᶠ z in 𝓝[K] z₀, ∀ x ∈ interior strip, ‖F z x - F z₀ x‖ ≤ ε

namespace IsFieldContinuous

variable {Z Z' V : Type*} [TopologicalSpace Z] [TopologicalSpace Z'] {K : Set Z}

section Add

variable [NormedAddCommGroup V] {F G : Z → ℝ × ℝ → V}

/-- A field without parameter. -/
theorem const (f : ℝ × ℝ → V) : IsFieldContinuous (fun _ : Z => f) K :=
  fun _ _ ε hε => Eventually.of_forall fun _ x _ => by simp [hε.le]

/-- Only the values in the interior matter. -/
theorem congr (hF : IsFieldContinuous F K)
    (h : ∀ z ∈ K, ∀ x ∈ interior strip, G z x = F z x) : IsFieldContinuous G K :=
  fun z₀ hz₀ ε hε => (hF z₀ hz₀ ε hε).mp (eventually_mem_nhdsWithin.mono fun z hz hle x hx => by
    rw [h z hz x hx, h z₀ hz₀ x hx]
    exact hle x hx)

/-- Sums. -/
theorem add (hF : IsFieldContinuous F K) (hG : IsFieldContinuous G K) :
    IsFieldContinuous (fun z x => F z x + G z x) K := fun z₀ hz₀ ε hε => by
  filter_upwards [hF z₀ hz₀ (ε / 2) (half_pos hε), hG z₀ hz₀ (ε / 2) (half_pos hε)]
    with z h₁ h₂ x hx
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add (h₁ x hx) (h₂ x hx)).trans_eq (add_halves ε))

/-- Differences. -/
theorem sub (hF : IsFieldContinuous F K) (hG : IsFieldContinuous G K) :
    IsFieldContinuous (fun z x => F z x - G z x) K := fun z₀ hz₀ ε hε => by
  filter_upwards [hF z₀ hz₀ (ε / 2) (half_pos hε), hG z₀ hz₀ (ε / 2) (half_pos hε)]
    with z h₁ h₂ x hx
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add (h₁ x hx) (h₂ x hx)).trans_eq (add_halves ε))

/-- Reparametrisation. -/
theorem comp {K' : Set Z'} {φ : Z' → Z} (hF : IsFieldContinuous F K)
    (hφ : ContinuousOn φ K') (hm : MapsTo φ K' K) : IsFieldContinuous (fun z => F (φ z)) K' :=
  fun z₀ hz₀ ε hε => ((hφ z₀ hz₀).tendsto_nhdsWithin hm).eventually (hF _ (hm hz₀) ε hε)

variable [NormedSpace ℝ V]

/-- Multiples by bounded weights of the point. -/
theorem smul {θ : ℝ × ℝ → ℝ} {L : ℝ} (hθ : ∀ x ∈ interior strip, |θ x| ≤ L)
    (hF : IsFieldContinuous F K) : IsFieldContinuous (fun z x => θ x • F z x) K :=
  fun z₀ hz₀ ε hε => by
    filter_upwards [hF z₀ hz₀ (ε / (|L| + 1)) (by positivity)] with z h x hx
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul ((hθ x hx).trans (le_abs_self L)) (h x hx) (norm_nonneg _)
      (abs_nonneg _)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith

end Add

/-- Products of fields bounded at each parameter. -/
theorem mul {A : Type*} [NormedRing A] {F G : Z → ℝ × ℝ → A} (hF : IsFieldContinuous F K)
    (hG : IsFieldContinuous G K) (hFb : ∀ z ∈ K, ∃ B, ∀ x ∈ interior strip, ‖F z x‖ ≤ B)
    (hGb : ∀ z ∈ K, ∃ B, ∀ x ∈ interior strip, ‖G z x‖ ≤ B) :
    IsFieldContinuous (fun z x => F z x * G z x) K := fun z₀ hz₀ ε hε => by
  obtain ⟨B, hB⟩ := hFb z₀ hz₀
  obtain ⟨B', hB'⟩ := hGb z₀ hz₀
  set η := ε / (2 * (|B| + |B'| + ε + 1))
  have hd : 0 < 2 * (|B| + |B'| + ε + 1) := by positivity
  filter_upwards [hF z₀ hz₀ η (by positivity), hG z₀ hz₀ η (by positivity),
    hG z₀ hz₀ ε hε] with z h₁ h₂ h₃ x hx
  have hGz : ‖G z x‖ ≤ |B'| + ε :=
    (norm_le_norm_add_norm_sub' _ (G z₀ x)).trans
      (add_le_add ((hB' x hx).trans (le_abs_self _)) (h₃ x hx))
  have e : F z x * G z x - F z₀ x * G z₀ x =
      (F z x - F z₀ x) * G z x + F z₀ x * (G z x - G z₀ x) := by noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul (h₁ x hx) hGz (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul ((hB x hx).trans (le_abs_self _)) (h₂ x hx)
      (norm_nonneg _) (abs_nonneg _)))).trans ?_)
  have hη : η * (|B'| + ε + |B|) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    nlinarith [abs_nonneg B, abs_nonneg B']
  linarith

end IsFieldContinuous

variable {d : ℕ} {h : ℝ}

open Classical in
/-- The multiplication of the right-hand sides by a field, zero unless it is a bounded term. -/
def multiplier (h : ℝ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    RectangleE d h →L[ℝ] RectangleE d h :=
  if hS : IsPuncturedTerm S then zeroPart hS else 0

/-- Its values. -/
theorem coeFn_multiplier {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsPuncturedTerm S)
    (f : RectangleE d h) :
    multiplier h S f =ᵐ[puncturedMeasure ({0, h} : Finset ℝ)] fun x => S x (f x) := by
  rw [multiplier, dif_pos hS]
  exact coeFn_zeroPart hS f

/-- Close fields have close multiplications. -/
theorem norm_multiplier_sub_le {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : IsPuncturedTerm S) (hS' : IsPuncturedTerm S') {ε : ℝ} (hε : 0 ≤ ε)
    (hle : ∀ x ∈ interior strip, ‖S x - S' x‖ ≤ ε) :
    ‖multiplier h S - multiplier h S'‖ ≤ ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun f => ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul (g := f) ?_
  rw [sub_apply]
  filter_upwards [Lp.coeFn_sub (multiplier h S f) (multiplier h S' f), coeFn_multiplier hS f,
    coeFn_multiplier hS' f, ae_mem_interior ({0, h} : Finset ℝ)] with x h₁ h₂ h₃ hx
  rw [h₁, Pi.sub_apply, h₂, h₃, ← sub_apply]
  exact ((S x - S' x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hle x hx) (norm_nonneg _))

/-- The operator `ξ ↦ a ∂_s ξ + b ∂_t ξ` against the scale, in the stored jets. -/
def derivativePart (hh : 1 / 5 ≤ h) (a b : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    RectangleW d hh →L[ℝ] RectangleE d h :=
  multiplier h a ∘L
      (((ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
          (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).compLpL 4
        (puncturedMeasure ({0, h} : Finset ℝ))) ∘L
      (PuncturedSections d (isSpaced_pair hh) 4).subtypeL +
    multiplier h b ∘L
      (((ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
          (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).compLpL 4
        (puncturedMeasure ({0, h} : Finset ℝ))) ∘L
      (PuncturedSections d (isSpaced_pair hh) 4).subtypeL

/-- Its values. -/
theorem coeFn_derivativePart {hh : 1 / 5 ≤ h}
    {a b : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (ha : IsPuncturedTerm a)
    (hb : IsPuncturedTerm b) (ξ : RectangleW d hh) :
    derivativePart hh a b ξ =ᵐ[puncturedMeasure ({0, h} : Finset ℝ)] fun x =>
      a x ((ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) x).2.1 +
        b x ((ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) x).2.2 := by
  set g₁ := (ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))
  set g₂ := (ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))
  set η := (ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ)))
  show (multiplier h a (g₁.compLpL 4 _ η) + multiplier h b (g₂.compLpL 4 _ η) : RectangleE d h)
    =ᵐ[_] _
  filter_upwards [Lp.coeFn_add (multiplier h a (g₁.compLpL 4 _ η))
      (multiplier h b (g₂.compLpL 4 _ η)), coeFn_multiplier ha (g₁.compLpL 4 _ η),
    coeFn_multiplier hb (g₂.compLpL 4 _ η), g₁.coeFn_compLpL η, g₂.coeFn_compLpL η]
    with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, Pi.add_apply, h₂, h₃, h₄, h₅]
  rfl

namespace IsFieldContinuous

variable {Z : Type*} [TopologicalSpace Z] {K : Set Z}
  {A B : Z → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **Multiplications by continuous fields are norm continuous.** -/
theorem continuousOn_multiplier (hA : IsFieldContinuous A K)
    (hAt : ∀ z ∈ K, IsPuncturedTerm (A z)) : ContinuousOn (fun z => multiplier h (A z)) K := by
  intro z₀ hz₀
  refine (Metric.tendsto_nhds (α := RectangleE d h →L[ℝ] RectangleE d h)).2 fun ε hε => ?_
  filter_upwards [self_mem_nhdsWithin, hA z₀ hz₀ (ε / 2) (half_pos hε)] with z hz hle
  exact lt_of_le_of_lt ((dist_eq_norm (multiplier h (A z)) (multiplier h (A z₀))).trans_le
    (norm_multiplier_sub_le (hAt z hz) (hAt z₀ hz₀) (by positivity) hle)) (half_lt_self hε)

/-- **Derivative parts of continuous fields are norm continuous.** -/
theorem continuousOn_derivativePart (hh : 1 / 5 ≤ h) (hA : IsFieldContinuous A K)
    (hB : IsFieldContinuous B K) (hAt : ∀ z ∈ K, IsPuncturedTerm (A z))
    (hBt : ∀ z ∈ K, IsPuncturedTerm (B z)) :
    ContinuousOn (fun z => derivativePart hh (A z) (B z)) K :=
  ((hA.continuousOn_multiplier hAt).clm_comp continuousOn_const).add
    ((hB.continuousOn_multiplier hBt).clm_comp continuousOn_const)

end IsFieldContinuous

end FloerTheory.RectangleSigns

end
