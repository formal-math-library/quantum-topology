/-
Perturbations which are given near each point of a framed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symmetry
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfPerturbation

/-!
# Perturbations from their germs

The estimates of a perturbation concern one point at a time.  So terms which agree near each point
with a perturbation are a perturbation, if the constants are the same at all points.

## Main results

* `FurtherProofs.PropertyP.IsPerturbationAt.congr`: the estimates only depend on the germs.
* `FurtherProofs.PropertyP.exists_perturbation_of_isPerturbationAt`: the perturbation.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The derivatives of functions which agree near a point. -/
theorem frameDeriv_congr_of_eventuallyEq {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : M → V} {x : M} (h : f =ᶠ[𝓝 x] g)
    (i : ι) : frameDeriv e i f =ᶠ[𝓝 x] frameDeriv e i g :=
  h.eventuallyEq_nhds.mono fun y hy => by
    unfold frameDeriv
    rw [hy.mfderiv_eq]
    rfl

/-- The sizes of the derivatives of forms which agree near a point. -/
theorem orderSize_congr {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → (x : M) → TangentSpace I x}
    (m : ℕ) {a b : κ → M → ℍ[ℝ]} {x : M} (h : ∀ i, a i =ᶠ[𝓝 x] b i) :
    orderSize e m a x = orderSize e m b x := by
  induction m generalizing a b with
  | zero => exact Finset.sum_congr rfl fun i _ => by rw [(h i).eq_of_nhds]
  | succ m ih =>
    exact congrArg₂ (· + ·) (ih h) (Finset.sum_congr rfl fun k _ =>
      ih fun i => frameDeriv_congr_of_eventuallyEq (h i) k)

variable {G : Type*} [Group G] [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {q : G → ℍ[ℝ]} {F F' : (Fin 4 → M → ℍ[ℝ]) → Fin 3 → M → ℍ[ℝ]}
  {D D' : (Fin 4 → M → ℍ[ℝ]) → (Fin 4 → M → ℍ[ℝ]) → Fin 3 → M → ℍ[ℝ]}
  {J J' : (M → ℝ≥0∞) → M → ℝ≥0∞} {b b' : ℝ≥0} {c c' : ℕ → ℝ≥0} {x : M}

/-- **The estimates only depend on the germs of the terms.** -/
theorem IsPerturbationAt.congr (h : IsPerturbationAt e q F D J b c x)
    (hF : ∀ A, IsConnection I q A → ∀ i, F' A i =ᶠ[𝓝 x] F A i)
    (hD : ∀ A a, IsConnection I q A → IsConnection I q a → ∀ i, D' A a i =ᶠ[𝓝 x] D A a i)
    (hJ : ∀ f, J' f x = J f x) : IsPerturbationAt e q F' D' J' b c x where
  formSize_mul_sub_le {A B f} hA hB hf hfG := by
    rw [hJ]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      (h.formSize_mul_sub_le hA hB hf hfG)
    beta_reduce
    rw [(hF A hA i).eq_of_nhds, (hF B hB i).eq_of_nhds]
  formSize_le {A} hA := (orderSize_congr (e := e) 0 (hF A hA)).trans_le (h.formSize_le hA)
  jetSize_le {A} hA := by
    rw [hJ]
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => orderSize_congr (e := e) 0 fun i =>
      frameDeriv_congr_of_eventuallyEq (hF A hA i) k)) (h.jetSize_le hA)
  formSize_deriv_le {A a} hA ha := by
    rw [hJ]
    exact (orderSize_congr (e := e) 0 (hD A a hA ha)).trans_le (h.formSize_deriv_le hA ha)
  formSize_sub_le {A a} hA ha := by
    rw [hJ]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (h.formSize_sub_le hA ha)
    simp only [Pi.sub_apply, (hF _ (hA.add ha) i).eq_of_nhds, (hF A hA i).eq_of_nhds,
      (hD A a hA ha i).eq_of_nhds]
  formSize_deriv_sub_le {A a b} hA ha hb := by
    rw [hJ, hJ]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      (h.formSize_deriv_sub_le hA ha hb)
    simp only [Pi.sub_apply, (hD _ a (hA.add hb) ha i).eq_of_nhds, (hD A a hA ha i).eq_of_nhds]
  jetSize_deriv_le {A a} hA ha := by
    rw [hJ, hJ, hJ]
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => orderSize_congr (e := e) 0 fun i =>
      frameDeriv_congr_of_eventuallyEq (hD A a hA ha i) k)) (h.jetSize_deriv_le hA ha)
  formSize_secondDifference_le {A a b c} hA ha hb hc := by
    rw [hJ, hJ, hJ]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      (h.formSize_secondDifference_le hA ha hb hc)
    simp only [Pi.sub_apply, Pi.add_apply, (hD _ a ((hA.add hb).add hc) ha i).eq_of_nhds,
      (hD _ a (hA.add hb) ha i).eq_of_nhds, (hD _ a (hA.add hc) ha i).eq_of_nhds,
      (hD A a hA ha i).eq_of_nhds]
  orderSize_le m {A R} hA hR hi := (orderSize_congr m (hF A hA)).trans_le
    (h.orderSize_le m hA hR fun i h1 h2 => (hJ _).symm.trans_le (hi i h1 h2))
  orderSize_deriv_le m {A a R B} hA ha hR hi hi' := (orderSize_congr m (hD A a hA ha)).trans_le
    (h.orderSize_deriv_le m hA ha hR (fun i h1 h2 => (hJ _).symm.trans_le (hi i h1 h2))
      fun i h1 => (hJ _).symm.trans_le (hi' i h1))

/-- The estimates hold with larger constants. -/
theorem IsPerturbationAt.mono (h : IsPerturbationAt e q F D J b c x) (hb : b ≤ b')
    (hc : ∀ m, c m ≤ c' m) : IsPerturbationAt e q F D J b' c' x where
  __ := h
  formSize_le hA := (h.formSize_le hA).trans (mod_cast hb)
  jetSize_le hA := (h.jetSize_le hA).trans (add_le_add_left (mod_cast hb) _)
  orderSize_le m _ _ hA hR hi := (h.orderSize_le m hA hR hi).trans
    (mul_le_mul_left (mod_cast hc m) _)
  orderSize_deriv_le m _ _ _ _ hA ha hR hi hi' := (h.orderSize_deriv_le m hA ha hR hi hi').trans
    (mul_le_mul_left (mul_le_mul_left (mod_cast hc m) _) _)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- The estimates of a perturbation at all points. -/
theorem Perturbation.exists_isPerturbationAt (P : Perturbation (I := I) e q)
    (he : IsLocalFrameOn I E ∞ e univ) : ∃ c : ℕ → ℝ≥0, ∀ x,
      IsPerturbationAt e q P.toFun P.deriv P.majorant.toFun P.bound c x := by
  choose c₁ h₁ using fun m => P.orderSize_le m he
  choose c₂ h₂ using fun m => P.orderSize_deriv_le m he
  refine ⟨fun m => c₁ m + c₂ m, fun x => ⟨P.formSize_mul_sub_le x, P.formSize_le x, P.jetSize_le x,
    P.formSize_deriv_le x, P.formSize_sub_le x, P.formSize_deriv_sub_le x, P.jetSize_deriv_le x,
    P.formSize_secondDifference_le x, fun m A R hA hR hi => (h₁ m A x R hA hR hi).trans ?_,
    fun m A a R B hA ha hR hi hi' => (h₂ m A a x R B hA ha hR hi hi').trans ?_⟩⟩
  · exact mul_le_mul_left (mod_cast le_self_add) _
  · exact mul_le_mul_left (mul_le_mul_left (mod_cast le_add_self) _) _

/-- **A perturbation from its estimates at all points.** -/
theorem exists_perturbation_of_isPerturbationAt [BoundarylessManifold I M] (ht : IsTwist e q)
    (he : IsLocalFrameOn I E ∞ e univ) (J : Majorant (frameVolume e))
    (h : ∀ x, IsPerturbationAt e q F D J.toFun b c x)
    (hF : ∀ A, IsConnection I q A → IsConnection I q (F A))
    (hD : ∀ A a, IsConnection I q A → IsConnection I q a → ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (D A a i))
    (hDa : ∀ A a b, IsConnection I q A → IsConnection I q a → IsConnection I q b →
      D A (a + b) = D A a + D A b)
    (hDs : ∀ (t : ℝ) A a, IsConnection I q A → IsConnection I q a → D A (t • a) = t • D A a)
    (hJ : ∀ K : Set M, IsCompact K → ∃ L : Set M, IsCompact L ∧
      ∀ f g : M → ℝ≥0∞, EqOn f g L → EqOn (J.toFun f) (J.toFun g) K)
    (h6 : ∀ a, IsConnection I q a →
      eLpNorm (J.toFun (formSize a)) 6 (frameVolume e) ≤
        b * eLpNorm (jetSize e a) 2 (frameVolume e))
    {S : Set M} (hS : ∀ A i, ∀ x ∉ S, F A i x = 0) :
    ∃ P : Perturbation (I := I) e q, P.toFun = F ∧ P.deriv = D ∧ P.majorant = J ∧ P.bound = b ∧
      P.support = S := by
  refine ⟨{
    toFun := F
    deriv := D
    majorant := J
    bound := b
    support := S
    contMDiff := fun i hA => (hF _ hA i).1
    re_eq_zero := fun i x hA => (hF _ hA i).2.1 x
    isTwisted := fun i hA => (hF _ hA i).2.2
    eq_zero := fun i _ hx => hS _ i _ hx
    gaugeTransform := fun {A u} i x hA hu => ?_
    formSize_mul_sub_le := fun x => (h x).formSize_mul_sub_le
    formSize_le := fun x => (h x).formSize_le
    jetSize_le := fun x => (h x).jetSize_le
    contMDiff_deriv := fun i hA ha => hD _ _ hA ha i
    deriv_add := hDa _ _ _
    deriv_smul := fun t => hDs t _ _
    formSize_deriv_le := fun x => (h x).formSize_deriv_le
    formSize_sub_le := fun x => (h x).formSize_sub_le
    formSize_deriv_sub_le := fun x => (h x).formSize_deriv_sub_le
    jetSize_deriv_le := fun x => (h x).jetSize_deriv_le
    formSize_secondDifference_le := fun x => (h x).formSize_secondDifference_le
    exists_isCompact := hJ _
    eLpNorm_six_le := h6 _
    orderSize_le := fun m _ => ⟨c m, fun _ x _ => (h x).orderSize_le m⟩
    orderSize_deriv_le := fun m _ => ⟨c m, fun _ _ x _ _ => (h x).orderSize_deriv_le m⟩ },
    rfl, rfl, rfl, rfl, rfl⟩
  have hu0 : ∀ z, u z ≠ 0 := fun z => norm_ne_zero_iff.1 (by simp [hu.2.1 z])
  have h1 := (h x).formSize_mul_sub_le hA (hA.gaugeTransform ht he hu) hu.1
    (isTwisted_of_mem_gaugeGroup ht hu)
  have h2 : (fun i z => frameDeriv e i u z + A i z * u z - u z * gaugeTransform e u A i z) = 0 :=
    funext fun i => funext fun z => by
      rw [gaugeTransform, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hu0 z),
        one_mul, one_mul, add_comm, sub_self]
      rfl
  have h3 : J.toFun (formSize (0 : Fin 4 → M → ℍ[ℝ])) = 0 := by
    rw [show formSize (0 : Fin 4 → M → ℍ[ℝ]) = 0 from funext fun z => by simp [formSize],
      J.toFun_zero]
  rw [h2, h3, Pi.zero_apply, nonpos_iff_eq_zero, formSize, Finset.sum_eq_zero_iff] at h1
  have h4 := h1 i (Finset.mem_univ i)
  rw [enorm_eq_zero, sub_eq_zero] at h4
  rw [mul_assoc, ← h4, ← mul_assoc, inv_mul_cancel₀ (hu0 x), one_mul]

end FurtherProofs.PropertyP
