/-
Perturbations on a half of a manifold with a long neck, as perturbations near points of the
manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfForms
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Perturbation

/-!
# Perturbations on a half

A perturbation on the manifold of which a half of a long neck is a part satisfies its estimates on
the manifold with the neck, at every point of the half: on the neck it depends on the slices only,
so that it does not see where a form is cut off.

## Main definitions

* `FurtherProofs.PropertyP.IsPerturbationAt`: the estimates of a perturbation at one point.

## Main results

* `FurtherProofs.PropertyP.IsNeckHalf.isPerturbationAt`: they hold on a half.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M]

/-- The estimates of a perturbation, its derivative `D` and its majorant `J` at the point `x`. -/
structure IsPerturbationAt (e : Fin 4 → (x : M) → TangentSpace I x) (q : G → ℍ[ℝ])
    (F : (Fin 4 → M → ℍ[ℝ]) → Fin 3 → M → ℍ[ℝ])
    (D : (Fin 4 → M → ℍ[ℝ]) → (Fin 4 → M → ℍ[ℝ]) → Fin 3 → M → ℍ[ℝ])
    (J : (M → ℝ≥0∞) → M → ℝ≥0∞) (b : ℝ≥0) (c : ℕ → ℝ≥0) (x : M) : Prop where
  formSize_mul_sub_le {A B : Fin 4 → M → ℍ[ℝ]} {f : M → ℍ[ℝ]} :
    IsConnection I q A → IsConnection I q B → ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f → IsTwisted q f →
      formSize (fun i y => f y * F B i y - F A i y * f y) x ≤
        J (formSize fun i y => frameDeriv e i f y + A i y * f y - f y * B i y) x
  formSize_le {A : Fin 4 → M → ℍ[ℝ]} : IsConnection I q A → formSize (F A) x ≤ b
  jetSize_le {A : Fin 4 → M → ℍ[ℝ]} : IsConnection I q A →
    ∑ k, formSize (fun i => frameDeriv e k (F A i)) x ≤ b + J (jetSize e A) x
  formSize_deriv_le {A a : Fin 4 → M → ℍ[ℝ]} : IsConnection I q A → IsConnection I q a →
    formSize (D A a) x ≤ J (formSize a) x
  formSize_sub_le {A a : Fin 4 → M → ℍ[ℝ]} : IsConnection I q A → IsConnection I q a →
    formSize (F (A + a) - F A - D A a) x ≤ J (formSize a) x ^ 2
  formSize_deriv_sub_le {A a b : Fin 4 → M → ℍ[ℝ]} : IsConnection I q A → IsConnection I q a →
    IsConnection I q b → formSize (D (A + b) a - D A a) x ≤ J (formSize b) x * J (formSize a) x
  jetSize_deriv_le {A a : Fin 4 → M → ℍ[ℝ]} : IsConnection I q A → IsConnection I q a →
    ∑ k, formSize (fun i => frameDeriv e k (D A a i)) x ≤
      J (jetSize e a) x + J (jetSize e A) x * J (formSize a) x
  formSize_secondDifference_le {A a b c : Fin 4 → M → ℍ[ℝ]} : IsConnection I q A →
    IsConnection I q a → IsConnection I q b → IsConnection I q c →
      formSize (D (A + b + c) a - D (A + b) a - D (A + c) a + D A a) x ≤
        J (formSize b) x * J (formSize c) x * J (formSize a) x
  orderSize_le (m : ℕ) {A : Fin 4 → M → ℍ[ℝ]} {R : ℝ≥0} : IsConnection I q A → 1 ≤ R →
    (∀ i, 1 ≤ i → i ≤ m → J (orderSize e i A) x ≤ R ^ i) → orderSize e m (F A) x ≤ c m * R ^ m
  orderSize_deriv_le (m : ℕ) {A a : Fin 4 → M → ℍ[ℝ]} {R B : ℝ≥0} : IsConnection I q A →
    IsConnection I q a → 1 ≤ R → (∀ i, 1 ≤ i → i ≤ m → J (orderSize e i A) x ≤ R ^ i) →
    (∀ i ≤ m, J (orderSize e i a) x ≤ B * R ^ i) → orderSize e m (D A a) x ≤ c m * B * R ^ m

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] [MeasurableSpace L]
  [BorelSpace L] [MulAction G L]
  {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : L) → TangentSpace I x}
  {q : G → ℍ[ℝ]} {j : OpenPartialHomeomorph L M} {s : L → ℝ} {σ : M → ℝ} {T : ℝ}
  {Q : Perturbation (I := I) e' q}

omit [ChartedSpace H M] [MulAction G M] [IsManifold I ∞ M] in
/-- The majorant of a function only depends on its values before the place of the cut-off. -/
theorem Perturbation.IsLocalOver.majorant_indicator (hQ : Q.IsLocalOver fun x => max 0 (s x))
    (hT : 0 ≤ T) {f : M → ℝ≥0∞} {g : L → ℝ≥0∞} (hfg : ∀ z, s z < T + 1 → g z = f (j z)) {x : L}
    (hx : s x < T + 1) :
    Q.majorant.toFun ({z | s z < T + 1}.indicator (f ∘ j)) x = Q.majorant.toFun g x :=
  hQ _ _ x fun z hz => by
    have h1 : s z < T + 1 := (le_max_right 0 _).trans_lt
      ((show max 0 (s z) = max 0 (s x) from hz).trans_lt (max_lt (by linarith) hx))
    rw [indicator_of_mem (by exact h1)]
    exact (hfg z h1).symm

/-- **The estimates of a perturbation on a half** hold on the manifold with the neck. -/
theorem IsNeckHalf.isPerturbationAt (h : IsNeckHalf G e' e j s σ T)
    (hs : IsNeckTimeFunction G e' s) (hσ : Continuous σ) (hT : 2 ≤ T)
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hQ : Q.IsLocalOver fun x => max 0 (s x))
    {F : (Fin 4 → M → ℍ[ℝ]) → Fin 3 → M → ℍ[ℝ]}
    {D : (Fin 4 → M → ℍ[ℝ]) → (Fin 4 → M → ℍ[ℝ]) → Fin 3 → M → ℍ[ℝ]}
    {J : (M → ℝ≥0∞) → M → ℝ≥0∞} {b : ℝ≥0} {c : ℕ → ℝ≥0} {y : M} (hy : σ y < 1)
    (hF : ∀ A, IsConnection I q A → ∀ i z, σ z < 1 →
      F A i z = Q.toFun (fun k => toHalf j s T (A k)) i (j.symm z))
    (hD : ∀ A a, IsConnection I q A → IsConnection I q a → ∀ i z, σ z < 1 →
      D A a i z = Q.deriv (fun k => toHalf j s T (A k)) (fun k => toHalf j s T (a k)) i (j.symm z))
    (hJ : ∀ f, J f y = Q.majorant.toFun ({x | s x < T + 1}.indicator (f ∘ j)) (j.symm y))
    (hb : Q.bound ≤ b)
    (hc : ∀ (m : ℕ) (A : Fin 4 → L → ℍ[ℝ]) (x : L) (R : ℝ≥0), IsConnection I q A → 1 ≤ R →
      (∀ i, 1 ≤ i → i ≤ m → Q.majorant.toFun (orderSize e' i A) x ≤ R ^ i) →
        orderSize e' m (Q.toFun A) x ≤ c m * R ^ m)
    (hc' : ∀ (m : ℕ) (A a : Fin 4 → L → ℍ[ℝ]) (x : L) (R B : ℝ≥0), IsConnection I q A →
      IsConnection I q a → 1 ≤ R →
      (∀ i, 1 ≤ i → i ≤ m → Q.majorant.toFun (orderSize e' i A) x ≤ R ^ i) →
      (∀ i ≤ m, Q.majorant.toFun (orderSize e' i a) x ≤ B * R ^ i) →
        orderSize e' m (Q.deriv A a) x ≤ c m * B * R ^ m) :
    IsPerturbationAt e q F D J b c y := by
  set r : (Fin 4 → M → ℍ[ℝ]) → Fin 4 → L → ℍ[ℝ] := fun A k => toHalf j s T (A k)
  have hr : ∀ {A}, IsConnection I q A → IsConnection I q (r A) := fun hA =>
    h.isConnection_toHalf hs hT hA
  have hy' : y ∈ j.target := by
    rw [h.target_eq]
    show σ y < T
    linarith
  have hU : IsOpen {z | s z < T + 1} := isOpen_lt hs.contMDiff.continuous continuous_const
  have hUj : {z | s z < T + 1} ⊆ j.source := fun z hz => by
    have hz' : s z < T + 1 := hz
    rw [h.source_eq]
    show s z < 2 * T
    linarith
  have hV : IsOpen {z | σ z < 1} := isOpen_lt hσ continuous_const
  have hVj : {z | σ z < 1} ⊆ j.symm.source := fun z hz => by
    have hz' : σ z < 1 := hz
    rw [j.symm_source, h.target_eq]
    show σ z < T
    linarith
  set x := j.symm y
  have hx : s x < T + 1 := by
    have h1 : s x < 2 * T := by simpa [h.source_eq] using j.map_target hy'
    have h2 := h.apply_eq x h1
    rw [j.right_inv hy'] at h2
    linarith
  -- the terms of first order and their majorants
  have hJ' : ∀ {f : M → ℝ≥0∞} {g : L → ℝ≥0∞}, (∀ z, s z < T + 1 → g z = f (j z)) →
      J f y = Q.majorant.toFun g x := fun hfg => (hJ _).trans
    (hQ.majorant_indicator (by linarith) hfg hx)
  have hJo : ∀ {a}, IsConnection I q a → ∀ m, J (orderSize e m a) y =
      Q.majorant.toFun (orderSize e' m (r a)) x := fun ha m => hJ' fun z hz =>
    orderSize_eq_of_identification h.identification he hU hUj m (fun i => (ha i).1)
      (fun i w hw => toHalf_eq (le_of_lt hw)) hz
  have hJ0 : ∀ {a}, IsConnection I q a → J (formSize a) y = Q.majorant.toFun (formSize (r a)) x :=
    fun ha => hJo ha 0
  have hJ1 : ∀ {a}, IsConnection I q a → J (jetSize e a) y =
      Q.majorant.toFun (jetSize e' (r a)) x := fun ha => hJo ha 1
  have hFo : ∀ {a : Fin 3 → M → ℍ[ℝ]} {g : Fin 3 → L → ℍ[ℝ]},
      (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (g i)) → (∀ i z, σ z < 1 → a i z = g i (j.symm z)) → ∀ m,
      orderSize e m a y = orderSize e' m g x := fun hg hag m =>
    orderSize_eq_of_identification h.identification.symm he' hV hVj m hg (fun i z hz => hag i z hz)
      hy
  have hF0 : ∀ {a : Fin 3 → M → ℍ[ℝ]} {g : Fin 3 → L → ℍ[ℝ]}, (∀ i, a i y = g i x) →
      formSize a y = formSize g x := fun hag => Finset.sum_congr rfl fun i _ => congrArg _ (hag i)
  have hF1 : ∀ {a : Fin 3 → M → ℍ[ℝ]} {g : Fin 3 → L → ℍ[ℝ]},
      (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (g i)) → (∀ i z, σ z < 1 → a i z = g i (j.symm z)) →
      ∑ k, formSize (fun i => frameDeriv e k (a i)) y =
        ∑ k, formSize (fun i => frameDeriv e' k (g i)) x := fun hg hag =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => congrArg _
      (frameDeriv_eq_of_identification h.identification.symm hV hVj (hg i)
        (fun z hz => hag i z hz) hy k)
  have hadd : ∀ A a, r (A + a) = r A + r a := fun A a =>
    funext fun k => funext fun z => smul_add _ _ _
  have hb' : (Q.bound : ℝ≥0∞) ≤ b := ENNReal.coe_le_coe.2 hb
  refine ⟨fun {A B f} hA hB hf hfG => ?_, fun {A} hA => ?_, fun {A} hA => ?_, fun {A a} hA ha => ?_,
    fun {A a} hA ha => ?_, fun {A a b} hA ha hb => ?_, fun {A a} hA ha => ?_,
    fun {A a b c} hA ha hb hc => ?_, fun m {A R} hA hR hi => ?_,
    fun m {A a R B} hA ha hR hi hi' => ?_⟩
  · have h1 := Q.formSize_mul_sub_le x (hr hA) (hr hB) (h.contMDiff_toHalf hs hT hf)
      (h.isTwisted_toHalf hs hT hfG)
    refine (hF0 fun i => ?_).trans_le (h1.trans_eq (hJ' fun z hz => ?_).symm)
    · rw [hF B hB i y hy, hF A hA i y hy, toHalf_eq hx.le, j.right_inv hy']
    · refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
      have h2 : ∀ g : M → ℍ[ℝ], toHalf j s T g z = g (j z) := fun g => toHalf_eq hz.le
      show _ + toHalf j s T (A i) z * _ - _ * toHalf j s T (B i) z = _
      rw [h2, h2, h2, frameDeriv_eq_of_identification h.identification hU hUj hf
        (fun w hw => toHalf_eq (le_of_lt hw)) hz i]
  · exact (hF0 fun i => hF A hA i y hy).trans_le ((Q.formSize_le x (hr hA)).trans hb')
  · exact (hF1 (fun i => Q.contMDiff i (hr hA)) (hF A hA)).trans_le
      ((Q.jetSize_le x (hr hA)).trans (add_le_add hb' (hJ1 hA).ge))
  · exact (hF0 fun i => hD A a hA ha i y hy).trans_le
      ((Q.formSize_deriv_le x (hr hA) (hr ha)).trans_eq (hJ0 ha).symm)
  · rw [hJ0 ha]
    refine (hF0 fun i => ?_).trans_le (Q.formSize_sub_le x (hr hA) (hr ha))
    rw [← hadd]
    exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (hF _ (hA.add ha) i y hy) (hF A hA i y hy))
      (hD A a hA ha i y hy)
  · rw [hJ0 ha, hJ0 hb]
    refine (hF0 fun i => ?_).trans_le (Q.formSize_deriv_sub_le x (hr hA) (hr ha) (hr hb))
    rw [← hadd]
    exact congrArg₂ (· - ·) (hD _ a (hA.add hb) ha i y hy) (hD A a hA ha i y hy)
  · rw [hJ0 ha, hJ1 ha, hJ1 hA]
    exact (hF1 (fun i => Q.contMDiff_deriv i (hr hA) (hr ha)) (hD A a hA ha)).trans_le
      (Q.jetSize_deriv_le x (hr hA) (hr ha))
  · rw [hJ0 ha, hJ0 hb, hJ0 hc]
    refine (hF0 fun i => ?_).trans_le
      (Q.formSize_secondDifference_le x (hr hA) (hr ha) (hr hb) (hr hc))
    rw [← hadd, ← hadd, ← hadd]
    exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·)
      (hD _ a ((hA.add hb).add hc) ha i y hy) (hD _ a (hA.add hb) ha i y hy))
      (hD _ a (hA.add hc) ha i y hy)) (hD A a hA ha i y hy)
  · exact (hFo (fun i => Q.contMDiff i (hr hA)) (hF A hA) m).trans_le
      (hc m _ x R (hr hA) hR fun i h1 h2 => (hJo hA i).symm.trans_le (hi i h1 h2))
  · exact (hFo (fun i => Q.contMDiff_deriv i (hr hA) (hr ha)) (hD A a hA ha) m).trans_le
      (hc' m _ _ x R B (hr hA) (hr ha) hR (fun i h1 h2 => (hJo hA i).symm.trans_le (hi i h1 h2))
        fun i h1 => (hJo ha i).symm.trans_le (hi' i h1))

end FurtherProofs.PropertyP
