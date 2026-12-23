/-
The hat differential does not lower the action, for one-forms that have primitives along the circles
up to a small error.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Action

/-!
# Actions up to a small error

A one-form with small periods along the circles of a diagram becomes exact along the circles when
multiples of fixed forms, one for each circle, are taken off.  So the hat differential does not
lower the action, up to a small error, also when the primitives along the circles are only known up
to a small error.

## Main definitions

* `FurtherProofs.TautFoliation.IsNearPrimitiveAlong c η A e`: along the curves `c` the form `η` is
  the differential of `A` up to the error `e`.
* `FurtherProofs.TautFoliation.IsDualForm g i ν`: a form that is non-negative along the curve
  `g i` with integral one, and zero along the other curves.

## Main results

* `FurtherProofs.TautFoliation.exists_isPrimitiveAlong`: a form without periods has a primitive
  along the curves.
* `FurtherProofs.TautFoliation.tupleSum_lt_add_of_hatDifferential`
-/

open MeasureTheory Set Filter Topology Manifold FloerAnalysis HeegaardFloer
  HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.TautFoliation

section Family

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}


/-- Along every arc of the curves `c` of at most one turn the integral of `η` is the difference of
`A` at the ends, up to the error `e`. -/
def IsNearPrimitiveAlong (c : Fin d → Circle → S)
    (η : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ) (A : S → ℝ) (e : ℝ) : Prop :=
  ∀ k s t, s ≤ t → t ≤ s + 2 * π →
    |arcIntegral (c k) η s t - (A (c k (Circle.exp t)) - A (c k (Circle.exp s)))| ≤ e

/-- The integral over one turn does not depend on the first angle. -/
theorem arcIntegral_add_two_pi (c : Circle → S)
    (η : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ) (s : ℝ) :
    arcIntegral c η s (s + 2 * π) = arcIntegral c η 0 (2 * π) := by
  have := (periodic_velocity c η).intervalIntegral_add_eq s 0
  rwa [zero_add] at this

variable [RiemannSurface S]

/-- The smooth one-form `ν` is non-negative along the curve `g i`, with integral one, and zero along
the other curves. -/
structure IsDualForm {ι : Type*} (g : ι → Circle → S) (i : ι)
    (ν : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop where
  /-- The form is smooth. -/
  isSmoothForm : IsSmoothForm 𝓘(ℝ, ℂ) ν
  /-- It is non-negative along the curve. -/
  nonneg : ∀ s, 0 ≤ ν (g i s) fun _ => velocity (g i) s
  /-- Its integral along the curve is one. -/
  arcIntegral_eq_one : arcIntegral (g i) ν 0 (2 * π) = 1
  /-- It is zero along the other curves. -/
  eq_zero : ∀ j ≠ i, ∀ s, (ν (g j s) fun _ => velocity (g j) s) = 0

variable {η : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **A smooth one-form without periods has a primitive along the curves.** -/
theorem exists_isPrimitiveAlong {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    (hη : IsSmoothForm 𝓘(ℝ, ℂ) η) (h0 : ∀ k, arcIntegral (c k) η 0 (2 * π) = 0) :
    ∃ A : S → ℝ, IsPrimitiveAlong c η A := by
  classical
  have hV : ∀ k, Continuous fun θ : ℝ => η (c k (Circle.exp θ)) fun _ => velocity (c k)
    (Circle.exp θ) := fun k => continuous_velocity (hc.contMDiff k) hη
  set A : S → ℝ := fun p => if h : ∃ q : Fin d × ℝ, c q.1 (Circle.exp q.2) = p then
    arcIntegral (c h.choose.1) η 0 h.choose.2 else 0 with hA
  have hAc : ∀ k θ, A (c k (Circle.exp θ)) = arcIntegral (c k) η 0 θ := by
    intro k θ
    have h : ∃ q : Fin d × ℝ, c q.1 (Circle.exp q.2) = c k (Circle.exp θ) := ⟨(k, θ), rfl⟩
    have h1 := h.choose_spec
    simp only [hA, dif_pos h]
    set q := h.choose
    have hk : q.1 = k := by
      by_contra hne
      exact disjoint_left.1 (hc.disjoint hne) ⟨_, rfl⟩ ⟨_, h1.symm⟩
    rw [hk] at h1 ⊢
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hc.injective k h1)
    have h2 := (periodic_velocity (c k) η).intervalIntegral_add_zsmul_eq m θ
      fun s t => (hV k).intervalIntegrable s t
    rw [show ∫ x in θ..θ + 2 * π, (η (c k (Circle.exp x)) fun _ => velocity (c k) (Circle.exp x)) =
      0 from (arcIntegral_add_two_pi (c k) η θ).trans (h0 k), smul_zero, zsmul_eq_mul, ← hm] at h2
    unfold arcIntegral
    rw [← intervalIntegral.integral_add_adjacent_intervals ((hV k).intervalIntegrable 0 θ)
      ((hV k).intervalIntegrable θ q.2), h2, add_zero]
  refine ⟨A, fun k θ => ?_⟩
  simp only [hAc]
  exact (hV k).integral_hasStrictDerivAt 0 θ |>.hasDerivAt

/-- A primitive and a near primitive have almost the same differences. -/
theorem IsNearPrimitiveAlong.abs_sub_le {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    (hη : IsSmoothForm 𝓘(ℝ, ℂ) η) {A A' : S → ℝ} {e : ℝ} (hA : IsNearPrimitiveAlong c η A e)
    (hA' : IsPrimitiveAlong c η A') {x y : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ c))
    (hy : y ∈ torus (range ∘ c)) :
    |tupleSum A' y - tupleSum A' x - (tupleSum A y - tupleSum A x)| ≤ d * e := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  have hs : ∀ k, ∃ s : ℝ, c k (Circle.exp s) = p k := fun k => by
    obtain ⟨z, hz⟩ := hp k
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    exact ⟨s, hz⟩
  choose s hs using hs
  have ht : ∀ k, ∃ t : ℝ, s k ≤ t ∧ t ≤ s k + 2 * π ∧ c k (Circle.exp t) = q k := fun k => by
    obtain ⟨z, hz⟩ := hq k
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have h := toIcoMod_mem_Ico Real.two_pi_pos (s k) t
    refine ⟨toIcoMod Real.two_pi_pos (s k) t, h.1, h.2.le, ?_⟩
    rw [← hz, Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos (s k) t, ?_⟩]
    have := self_sub_toIcoDiv_zsmul Real.two_pi_pos (s k) t
    rw [zsmul_eq_mul] at this
    push_cast
    linarith
  choose t hst hts ht using ht
  obtain rfl : (fun k => c k (Circle.exp (s k))) = p := funext hs
  obtain rfl : (fun k => c k (Circle.exp (t k))) = q := funext ht
  rw [← hA'.sum_arcIntegral hc hη s t, tupleSum_mk, tupleSum_mk, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ e fun k _ =>
    hA k (s k) (t k) (hst k) (hts k)).trans ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- A form that is dual to one of the curves has integral at most one along its arcs. -/
theorem IsDualForm.arcIntegral_mem {ι : Type*} {g : ι → Circle → S} {i : ι}
    {ν : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ} (hν : IsDualForm g i ν)
    (hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => g i (Circle.exp θ)) {s t : ℝ} (hst : s ≤ t)
    (hts : t ≤ s + 2 * π) : arcIntegral (g i) ν s t ∈ Icc (0 : ℝ) 1 := by
  have hV := continuous_velocity hg hν.isSmoothForm
  have h1 : ∀ u v : ℝ, u ≤ v → 0 ≤ arcIntegral (g i) ν u v := fun u v h =>
    intervalIntegral.integral_nonneg h fun θ _ => hν.nonneg _
  refine ⟨h1 s t hst, ?_⟩
  rw [← hν.arcIntegral_eq_one, ← arcIntegral_add_two_pi (g i) ν s]
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hV.intervalIntegrable s t) (hV.intervalIntegrable t (s + 2 * π))
  have h3 := h1 t _ hts
  unfold arcIntegral at *
  linarith

/-- The form `η` less the multiples of dual forms that take off its periods. -/
def correctedForm {ι : Type*} [Fintype ι] (g : ι → Circle → S)
    (η : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ)
    (ν : ι → (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ) :
    (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ :=
  η - ∑ i, arcIntegral (g i) η 0 (2 * π) • ν i

section Corrected

variable {ι : Type*} [Fintype ι] {g : ι → Circle → S}
  {ν : ι → (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ} (hν : ∀ i, IsDualForm g i (ν i))

include hν

/-- The corrected form is smooth. -/
theorem isSmoothForm_correctedForm (hη : IsSmoothForm 𝓘(ℝ, ℂ) η) :
    IsSmoothForm 𝓘(ℝ, ℂ) (correctedForm g η ν) :=
  hη.sub (CechDeRham.isSmoothForm_sum _ fun i _ => (hν i).isSmoothForm.const_smul _)

/-- The exterior derivative of the corrected form. -/
theorem extDeriv_correctedForm (hη : IsSmoothForm 𝓘(ℝ, ℂ) η) (x : S) (v : Fin 2 → ℂ) :
    extDeriv 𝓘(ℝ, ℂ) (correctedForm g η ν) x v = extDeriv 𝓘(ℝ, ℂ) η x v -
      ∑ i, arcIntegral (g i) η 0 (2 * π) * extDeriv 𝓘(ℝ, ℂ) (ν i) x v := by
  have h1 : ∀ i ∈ Finset.univ, IsSmoothForm 𝓘(ℝ, ℂ) (arcIntegral (g i) η 0 (2 * π) • ν i) :=
    fun i _ => (hν i).isSmoothForm.const_smul _
  have h2 : correctedForm g η ν =
      η + (-1 : ℝ) • ∑ i, arcIntegral (g i) η 0 (2 * π) • ν i :=
    (sub_eq_add_neg _ _).trans (congrArg _ (neg_one_smul ℝ _).symm)
  rw [h2, extDeriv_add hη ((CechDeRham.isSmoothForm_sum _ h1).const_smul _), Manifold.extDeriv_smul,
    CechDeRham.extDeriv_sum _ h1, neg_one_smul ℝ, ← sub_eq_add_neg, Pi.sub_apply, Finset.sum_apply]
  simp only [Manifold.extDeriv_smul]
  refine (ContinuousAlternatingMap.sub_apply _ _ _).trans (congrArg _ ?_)
  exact (ContinuousAlternatingMap.sum_apply _ _).trans rfl

/-- The integral of the corrected form along an arc. -/
theorem arcIntegral_correctedForm (hη : IsSmoothForm 𝓘(ℝ, ℂ) η) (i : ι)
    (hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => g i (Circle.exp θ)) (s t : ℝ) :
    arcIntegral (g i) (correctedForm g η ν) s t =
      arcIntegral (g i) η s t - arcIntegral (g i) η 0 (2 * π) * arcIntegral (g i) (ν i) s t := by
  have h1 : ∀ z, (correctedForm g η ν (g i z) fun _ => velocity (g i) z) =
      (η (g i z) fun _ => velocity (g i) z) -
        arcIntegral (g i) η 0 (2 * π) * (ν i (g i z) fun _ => velocity (g i) z) := fun z => by
    have h2 : ∑ j, arcIntegral (g j) η 0 (2 * π) * (ν j (g i z) fun _ => velocity (g i) z) =
        arcIntegral (g i) η 0 (2 * π) * (ν i (g i z) fun _ => velocity (g i) z) :=
      Finset.sum_eq_single i (fun j _ hj => by rw [(hν j).eq_zero i hj.symm, mul_zero])
        fun h => absurd (Finset.mem_univ i) h
    rw [← h2, correctedForm, Pi.sub_apply, Finset.sum_apply]
    refine (ContinuousAlternatingMap.sub_apply _ _ _).trans (congrArg _ ?_)
    exact (ContinuousAlternatingMap.sum_apply _ _).trans rfl
  unfold arcIntegral at h1 ⊢
  simp only [h1]
  rw [intervalIntegral.integral_sub ((continuous_velocity hg hη).intervalIntegrable s t)
    (((continuous_velocity hg (hν i).isSmoothForm).intervalIntegrable s t).const_mul _),
    intervalIntegral.integral_const_mul]

end Corrected

end Family

variable {D : PointedDiagram} {η : (x : D.Surface) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The hat differential does not lower the action, up to the error of the primitives.**  The
inequality is not strict, since `IsAreaNonneg` allows regions of area zero. -/
theorem tupleSum_lt_add_of_hatDifferential (hη : IsSmoothForm 𝓘(ℝ, ℂ) η) (hD : IsAreaNonneg D η)
    {A B : D.Surface → ℝ} {e : ℝ} (hA : IsNearPrimitiveAlong D.lower η A e)
    (hB : IsNearPrimitiveAlong D.upper η B e)
    {ν : Fin D.d ⊕ Fin D.d → (x : D.Surface) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hν : ∀ i, IsDualForm (Sum.elim D.lower D.upper) i (ν i)) {M : ℝ}
    (hM : ∀ i, ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      (∀ m, D.w m ∉ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p) →
        |extDeriv 𝓘(ℝ, ℂ) (ν i) p ![(1 : ℂ), Complex.I]| ≤
          M * extDeriv 𝓘(ℝ, ℂ) η p ![(1 : ℂ), Complex.I])
    (he : 2 * D.d * e * M < 1) (data : NearlySymmetricData D)
    {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hJ : data.IsPath J) {x y : D.Generator}
    (hne : D.hatDifferential J (Finsupp.single x 1) y ≠ 0) :
    tupleSum A x.1 - tupleSum B x.1 ≤ tupleSum A y.1 - tupleSum B y.1 + 4 * D.d * e := by
  set g := Sum.elim D.lower D.upper
  set η' := correctedForm g η ν
  have hη' : IsSmoothForm 𝓘(ℝ, ℂ) η' := isSmoothForm_correctedForm hν hη
  have hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => g i (Circle.exp θ) := by
    rintro (k | k)
    exacts [D.isCurveFamily_lower.contMDiff k, D.isCurveFamily_upper.contMDiff k]
  have hturn : ∀ {c : Fin D.d → Circle → D.Surface} {A : D.Surface → ℝ},
      IsNearPrimitiveAlong c η A e → ∀ k, |arcIntegral (c k) η 0 (2 * π)| ≤ e := fun h k => by
    have := h k 0 (2 * π) Real.two_pi_pos.le (by rw [zero_add])
    rwa [Circle.exp_two_pi, Circle.exp_zero, sub_self, sub_zero] at this
  have hc : ∀ i, |arcIntegral (g i) η 0 (2 * π)| ≤ e := by
    rintro (k | k)
    exacts [hturn hA k, hturn hB k]
  have h0 : ∀ i, arcIntegral (g i) η' 0 (2 * π) = 0 := fun i => by
    rw [arcIntegral_correctedForm hν hη i (hg i), (hν i).arcIntegral_eq_one, mul_one, sub_self]
  obtain ⟨A', hA'⟩ := exists_isPrimitiveAlong D.isCurveFamily_lower hη' fun k => h0 (Sum.inl k)
  obtain ⟨B', hB'⟩ := exists_isPrimitiveAlong D.isCurveFamily_upper hη' fun k => h0 (Sum.inr k)
  have hnear : ∀ i s t, s ≤ t → t ≤ s + 2 * π →
      |arcIntegral (g i) η' s t - arcIntegral (g i) η s t| ≤ e := fun i s t hst hts => by
    rw [arcIntegral_correctedForm hν hη i (hg i), sub_sub_cancel_left, abs_neg, abs_mul]
    have h1 := (hν i).arcIntegral_mem (hg i) hst hts
    rw [abs_of_nonneg h1.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) h1.2).trans (hc i)
  have hA2 : IsNearPrimitiveAlong D.lower η' A (2 * e) := fun k s t hst hts => by
    have h1 := abs_add_le (arcIntegral (D.lower k) η' s t - arcIntegral (D.lower k) η s t)
      (arcIntegral (D.lower k) η s t -
        (A (D.lower k (Circle.exp t)) - A (D.lower k (Circle.exp s))))
    rw [sub_add_sub_cancel] at h1
    have h2 : |arcIntegral (D.lower k) η' s t - arcIntegral (D.lower k) η s t| ≤ e :=
      hnear (Sum.inl k) s t hst hts
    linarith [hA k s t hst hts]
  have hB2 : IsNearPrimitiveAlong D.upper η' B (2 * e) := fun k s t hst hts => by
    have h1 := abs_add_le (arcIntegral (D.upper k) η' s t - arcIntegral (D.upper k) η s t)
      (arcIntegral (D.upper k) η s t -
        (B (D.upper k (Circle.exp t)) - B (D.upper k (Circle.exp s))))
    rw [sub_add_sub_cancel] at h1
    have h2 : |arcIntegral (D.upper k) η' s t - arcIntegral (D.upper k) η s t| ≤ e :=
      hnear (Sum.inr k) s t hst hts
    linarith [hB k s t hst hts]
  have hle : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      (∀ m, D.w m ∉ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p) →
        (1 - 2 * D.d * e * M) * extDeriv 𝓘(ℝ, ℂ) η p ![(1 : ℂ), Complex.I] ≤
          extDeriv 𝓘(ℝ, ℂ) η' p ![(1 : ℂ), Complex.I] := fun p hp hw => by
    have h1 : ∑ i, arcIntegral (g i) η 0 (2 * π) * extDeriv 𝓘(ℝ, ℂ) (ν i) p ![(1 : ℂ), Complex.I] ≤
        ∑ _i : Fin D.d ⊕ Fin D.d, e * (M * extDeriv 𝓘(ℝ, ℂ) η p ![(1 : ℂ), Complex.I]) :=
      Finset.sum_le_sum fun i _ => (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul (hc i) (hM i p hp hw) (abs_nonneg _) ((abs_nonneg _).trans (hc i))))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : ∀ E σ : ℝ, σ ≤ ((D.d + D.d : ℕ) : ℝ) * (e * (M * E)) →
        (1 - 2 * D.d * e * M) * E ≤ E - σ := fun E σ h => by
      push_cast at h
      linarith
    exact (h2 _ _ h1).trans_eq (extDeriv_correctedForm hν hη p ![(1 : ℂ), Complex.I]).symm
  have hD' : IsAreaNonneg D η' := fun p hp hw =>
    (mul_nonneg (by linarith) (hD p hp hw)).trans (hle p hp hw)
  have h1 := tupleSum_le_of_hatDifferential data hJ hne hη' hA' hB' hD'
  have h2 := abs_le.1 (hA2.abs_sub_le D.isCurveFamily_lower hη' hA' x.2.1 y.2.1)
  have h3 := abs_le.1 (hB2.abs_sub_le D.isCurveFamily_upper hη' hB' x.2.2 y.2.2)
  linarith [h2.2, h3.1]

end FurtherProofs.TautFoliation
