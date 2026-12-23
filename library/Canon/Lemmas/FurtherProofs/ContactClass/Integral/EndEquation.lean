/-
Lemmas only: the lower corners of a gauge and the equation they solve at the ends.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.StripLogarithm
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.FieldSegment
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.TriangularFields

/-!
# Corners of gauges at the ends

A gauge brings the complex structure and the potential of a representative to normal form.  If the
coefficients of its operator are block diagonal, the lower corner of the limit of the gauge at an
end solves a linear equation that has the lower blocks as coefficients.

## Main definitions

* `FurtherProofs.ContactClass.lowerCorner`: the lower corner of a map between two splittings.

## Main results

* `FurtherProofs.ContactClass.lowerCorner_equation`: the equation at an end.
-/

open scoped ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs
open FarFloer.ContactIndependence (tendsto_of_endLimit)

noncomputable section

namespace FurtherProofs.ContactClass

section Corner

variable {d n m : ℕ} (f e : FibreSplitting d n m)

/-- The lower corner of a map between two splittings. -/
def lowerCorner : ((Fin m → ℂ) →L[ℝ] (Fin m → ℂ)) →L[ℝ] ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) :=
  (ContinuousLinearMap.compL ℝ (Fin n → ℂ) (Fin m → ℂ) (Fin n → ℂ) f.snd).comp
    ((ContinuousLinearMap.compL ℝ (Fin n → ℂ) (Fin m → ℂ) (Fin m → ℂ)).flip e.inr)

/-- The upper corner of a map between two splittings. -/
def upperCorner : ((Fin m → ℂ) →L[ℝ] (Fin m → ℂ)) →L[ℝ] ((Fin n → ℂ) →L[ℝ] (Fin d → ℂ)) :=
  (ContinuousLinearMap.compL ℝ (Fin n → ℂ) (Fin m → ℂ) (Fin d → ℂ) f.fst).comp
    ((ContinuousLinearMap.compL ℝ (Fin n → ℂ) (Fin m → ℂ) (Fin m → ℂ)).flip e.inr)

variable {f e}

/-- A map that carries the first summand to the first summand is triangular. -/
theorem eq_triMap {M : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)} {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : ∀ v, M (e.inl v) = f.inl (A v)) :
    triMap f e A (upperCorner f e M) (lowerCorner f e M) = M := by
  refine ContinuousLinearMap.ext fun z => ?_
  have h1 : f.inl (f.fst (M (e.inr (e.snd z)))) + f.inr (f.snd (M (e.inr (e.snd z)))) =
      M (e.inr (e.snd z)) := f.inl_add_inr _
  conv_rhs => rw [← e.inl_add_inr z, map_add, h, ← h1]
  show f.inl (A (e.fst z) + f.fst (M (e.inr (e.snd z)))) + f.inr (f.snd (M (e.inr (e.snd z)))) = _
  rw [map_add, add_assoc]

/-- The lower corner of an invertible triangular map is invertible. -/
theorem isUnit_lowerCorner {M : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)} {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hM : IsUnit M) (hA : IsUnit A) (h : ∀ v, M (e.inl v) = f.inl (A v)) :
    IsUnit (lowerCorner f e M) := by
  have hinj : Function.Injective (lowerCorner f e M) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h1 : f.inl (f.fst (M (e.inr w))) = M (e.inr w) := by
      conv_rhs => rw [← f.inl_add_inr (M (e.inr w)), show f.snd (M (e.inr w)) = 0 from hw,
        map_zero, add_zero]
    obtain ⟨v, hv⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 hA).2 (f.fst (M (e.inr w)))
    have h2 : e.inl v = e.inr w := (ContinuousLinearMap.isUnit_iff_bijective.1 hM).1 (by
      rw [h, hv, h1])
    rw [← e.snd_inr w, ← h2, e.snd_inl]
  exact ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (lowerCorner f e M).toLinearMap)).1 hinj⟩

/-- The lower corner after a map that acts on the second summand. -/
theorem lowerCorner_mul_left {γ : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
    {C K : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)}
    (h : ∀ z, f.snd (C z) = γ (f.snd z)) : lowerCorner f e (C * K) = γ * lowerCorner f e K :=
  ContinuousLinearMap.ext fun _ => h _

/-- The lower corner before a map that keeps the second summand. -/
theorem lowerCorner_mul_right {γ : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
    {C K : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)}
    (h : ∀ w, C (e.inr w) = e.inr (γ w)) : lowerCorner f e (K * C) = lowerCorner f e K * γ :=
  ContinuousLinearMap.ext fun w => congrArg (fun u => f.snd (K u)) (h w)

/-- **The equation at an end.** The lower corner of the limit of a gauge solves the equation of the
lower blocks of the coefficients. -/
theorem lowerCorner_equation {G A B : ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)}
    {M : ℝ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)} {σ : ℤˣ} {D : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)}
    {δ : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)} {c β : ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
    (hu : ∀ p ∈ strip, IsUnit (G p)) (hA : ∀ p ∈ strip, A p * G p = G p * Gauge.mulI m)
    (hM : EndLimit G M σ) (hS : EndLimit (gaugedPotential G B) (fun _ => D) σ)
    (hD : ∀ w, D (e.inr w) = e.inr (δ w))
    (hc : ∀ p ∈ strip, ∀ z, f.snd (A p z) = c p.1 (f.snd z))
    (hβ : ∀ p ∈ strip, ∀ z, f.snd (B p z) = β p.1 (f.snd z)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    c s * lowerCorner f e (M s) = lowerCorner f e (M s) * Gauge.mulI n ∧
      derivWithin (fun s => lowerCorner f e (M s)) (Icc 0 1) s + β s * lowerCorner f e (M s) =
        lowerCorner f e (M s) * δ := by
  have hin : ∀ t : ℝ, ((s, ((σ : ℤ) : ℝ) * t) : ℝ × ℝ) ∈ strip := fun t => ⟨hs, mem_univ _⟩
  have hlim : ∀ {K : ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)}
      {l : ℝ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)}, EndLimit K l σ →
      Tendsto (fun t : ℝ => lowerCorner f e (K (s, ((σ : ℤ) : ℝ) * t))) atTop
        (𝓝 (lowerCorner f e (l s))) :=
    fun h => ((lowerCorner f e).continuous.tendsto _).comp (tendsto_of_endLimit h hs)
  have hGM := hlim hM
  constructor
  · refine tendsto_nhds_unique (hGM.const_mul (c s)) ((hGM.mul_const (Gauge.mulI n)).congr
      fun t => ?_)
    rw [← lowerCorner_mul_right (γ := Gauge.mulI n) (C := Gauge.mulI m) fun w =>
      (e.inr_smul_I w).symm, ← hA _ (hin t), lowerCorner_mul_left (hc _ (hin t))]
  · have h2 := hlim ((hM.fderivWithin_apply (1, 0)).congr_limit (m := derivWithin M (Icc 0 1))
      fun u _ => ContinuousLinearMap.ext fun v => (one_smul ℝ (derivWithin M (Icc 0 1) u v)).symm)
    have h3 := hlim ((hM.fderivWithin_apply (0, 1)).congr_limit (m := fun _ => 0)
      fun u _ => ContinuousLinearMap.ext fun v => (zero_smul ℝ (derivWithin M (Icc 0 1) u v)).symm)
    have h4 := (h2.add (h3.const_mul (c s))).add (hGM.const_mul (β s))
    have h5 := tendsto_nhds_unique h4 ((hlim (hM.mul hS)).congr fun t => by
      rw [← lowerCorner_mul_left (hc _ (hin t)), ← lowerCorner_mul_left (hβ _ (hin t)), ← map_add,
        ← map_add, gaugedPotential, Ring.mul_inverse_cancel_left _ _ (hu _ (hin t)),
        gaugedLead_eq_of_intertwines (hu _ (hin t)) (hA _ (hin t))])
    have h6 : derivWithin (fun s => lowerCorner f e (M s)) (Icc 0 1) s =
        lowerCorner f e (derivWithin M (Icc 0 1) s) :=
      ((lowerCorner f e).hasFDerivAt.comp_hasDerivWithinAt s
        ((hM.contDiffOn_limit.differentiableOn (by simp)) s hs).hasDerivWithinAt).derivWithin
          (uniqueDiffOn_Icc zero_lt_one s hs)
    rwa [lowerCorner_mul_right hD, map_zero, mul_zero, add_zero, ← h6] at h5

end Corner

end FurtherProofs.ContactClass
end
