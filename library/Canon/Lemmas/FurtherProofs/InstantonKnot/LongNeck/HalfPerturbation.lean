/-
Perturbations on a half of a manifold with a long neck, as perturbations near points of the
manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.HalfForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Perturbation

/-!
# Perturbations on a half

A perturbation on the manifold of which a half of a long neck is a part satisfies its estimates on
the manifold with the neck, at every point of the half: on the neck it depends on the slices only,
so that it does not see where a form is cut off.

## Main definitions

* `FurtherProofs.InstantonKnot.IsPerturbationAt`: the estimates of a perturbation at one point.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsNeckHalf.isPerturbationAt`: they hold on a half.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP (FormSpace toHalf toHalf_eq)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- The estimates of a perturbation, its derivative `D` and its majorant `J` at the point `x`. -/
structure IsPerturbationAt (F : QuaternionBundle T) (P : (M → FormSpace) → M → FormSpace)
    (D : (M → FormSpace) → (M → FormSpace) → M → FormSpace) (J : (M → ℝ≥0∞) → M → ℝ≥0∞)
    (b : ℝ≥0) (c : ℕ → ℝ≥0) (x : M) : Prop where
  enorm_mul_sub_le {A B : M → FormSpace} {f : M → ℍ[ℝ]} : F.IsConnection A → F.IsConnection B →
    F.IsSmooth f → ‖WithLp.toLp 2 fun i => f x * P B x i - P A x i * f x‖ₑ ≤
      J (fun y => ‖WithLp.toLp 2 fun i => F.deriv i f y + A y i * f y - f y * B y i‖ₑ) x
  enorm_le {A : M → FormSpace} : F.IsConnection A → ‖P A x‖ₑ ≤ b
  enorm_gradient_le {A : M → FormSpace} : F.IsConnection A →
    ‖F.values.gradient (P A) x‖ₑ ≤ b + J (F.forms.orderSize 1 A) x
  enorm_deriv_le {A a : M → FormSpace} : F.IsConnection A → F.IsConnection a →
    ‖D A a x‖ₑ ≤ J (fun y => ‖a y‖ₑ) x
  enorm_sub_le {A a : M → FormSpace} : F.IsConnection A → F.IsConnection a →
    ‖P (A + a) x - P A x - D A a x‖ₑ ≤ J (fun y => ‖a y‖ₑ) x ^ 2
  enorm_deriv_sub_le {A a b : M → FormSpace} : F.IsConnection A → F.IsConnection a →
    F.IsConnection b →
      ‖D (A + b) a x - D A a x‖ₑ ≤ J (fun y => ‖b y‖ₑ) x * J (fun y => ‖a y‖ₑ) x
  enorm_gradient_deriv_le {A a : M → FormSpace} : F.IsConnection A → F.IsConnection a →
    ‖F.values.gradient (D A a) x‖ₑ ≤ J (F.forms.orderSize 1 a) x +
      J (F.forms.orderSize 1 A) x * J (fun y => ‖a y‖ₑ) x
  enorm_secondDifference_le {A a b c : M → FormSpace} : F.IsConnection A → F.IsConnection a →
    F.IsConnection b → F.IsConnection c →
      ‖D (A + b + c) a x - D (A + b) a x - D (A + c) a x + D A a x‖ₑ ≤
        J (fun y => ‖b y‖ₑ) x * J (fun y => ‖c y‖ₑ) x * J (fun y => ‖a y‖ₑ) x
  orderSize_le (m : ℕ) {A : M → FormSpace} {R : ℝ≥0} : F.IsConnection A → 1 ≤ R →
    (∀ i, 1 ≤ i → i ≤ m → J (F.forms.orderSize i A) x ≤ R ^ i) →
      F.values.orderSize m (P A) x ≤ c m * R ^ m
  orderSize_deriv_le (m : ℕ) {A a : M → FormSpace} {R B : ℝ≥0} : F.IsConnection A →
    F.IsConnection a → 1 ≤ R → (∀ i, 1 ≤ i → i ≤ m → J (F.forms.orderSize i A) x ≤ R ^ i) →
    (∀ i ≤ m, J (F.forms.orderSize i a) x ≤ B * R ^ i) →
      F.values.orderSize m (D A a) x ≤ c m * B * R ^ m

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*}
  [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L]
  {T' : MetricFrame I' L 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph L M} {s : L → ℝ} {σ : M → ℝ} {r : ℝ} {Q : Perturbation F'}

omit [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The majorant of a function only depends on its values before the place of the cut-off. -/
theorem Perturbation.IsLocalOver.majorant_indicator (hQ : Q.IsLocalOver fun x => max 0 (s x))
    (hr : 0 ≤ r) {f : M → ℝ≥0∞} {g : L → ℝ≥0∞} (hfg : ∀ z, s z < r + 1 → g z = f (j z)) {x : L}
    (hx : s x < r + 1) :
    Q.majorant.toFun ({z | s z < r + 1}.indicator (f ∘ j)) x = Q.majorant.toFun g x :=
  hQ _ _ x fun z hz => by
    have h1 : s z < r + 1 := (le_max_right 0 _).trans_lt
      ((show max 0 (s z) = max 0 (s x) from hz).trans_lt (max_lt (by linarith) hx))
    rw [indicator_of_mem (by exact h1)]
    exact (hfg z h1).symm

/-- **The estimates of a perturbation on a half** hold on the manifold with the neck. -/
theorem MetricFrame.IsNeckHalf.isPerturbationAt (h : T'.IsNeckHalf T j s σ r)
    (hF : F'.toMetricBundle.IsIdentification F.toMetricBundle j) (hs : T'.IsNeckTime s)
    (hσ : Continuous σ) (hr : 2 ≤ r) (hQ : Q.IsLocalOver fun x => max 0 (s x))
    {P : (M → FormSpace) → M → FormSpace}
    {D : (M → FormSpace) → (M → FormSpace) → M → FormSpace}
    {J : (M → ℝ≥0∞) → M → ℝ≥0∞} {b : ℝ≥0} {c : ℕ → ℝ≥0} {y : M} (hy : σ y < 1)
    (hP : ∀ A, F.IsConnection A → ∀ z, σ z < 1 → P A z = Q.toFun (toHalf j s r A) (j.symm z))
    (hD : ∀ A a, F.IsConnection A → F.IsConnection a → ∀ z, σ z < 1 →
      D A a z = Q.deriv (toHalf j s r A) (toHalf j s r a) (j.symm z))
    (hJ : ∀ f, J f y = Q.majorant.toFun ({x | s x < r + 1}.indicator (f ∘ j)) (j.symm y))
    (hb : Q.bound ≤ b)
    (hc : ∀ (m : ℕ) (A : L → FormSpace) (x : L) (R : ℝ≥0), F'.IsConnection A → 1 ≤ R →
      (∀ i, 1 ≤ i → i ≤ m → Q.majorant.toFun (F'.forms.orderSize i A) x ≤ R ^ i) →
        F'.values.orderSize m (Q.toFun A) x ≤ c m * R ^ m)
    (hc' : ∀ (m : ℕ) (A a : L → FormSpace) (x : L) (R B : ℝ≥0), F'.IsConnection A →
      F'.IsConnection a → 1 ≤ R →
      (∀ i, 1 ≤ i → i ≤ m → Q.majorant.toFun (F'.forms.orderSize i A) x ≤ R ^ i) →
      (∀ i ≤ m, Q.majorant.toFun (F'.forms.orderSize i a) x ≤ B * R ^ i) →
        F'.values.orderSize m (Q.deriv A a) x ≤ c m * B * R ^ m) :
    IsPerturbationAt F P D J b c y := by
  set t : (M → FormSpace) → L → FormSpace := fun A => toHalf j s r A
  have ht : ∀ {A}, F.IsConnection A → F'.IsConnection (t A) := fun hA =>
    h.isConnection_toHalf hF hs hr hA
  have hy' : y ∈ j.target := by
    rw [h.target_eq]
    show σ y < r
    linarith
  set x := j.symm y
  have hx : s x < r + 1 := by
    have h1 : s x < 2 * r := by simpa [h.source_eq] using j.map_target hy'
    have h2 := h.apply_eq x h1
    rw [j.right_inv hy'] at h2
    linarith
  have hσy : ∀ᶠ z in 𝓝 y, σ z < 1 := (isOpen_lt hσ continuous_const).mem_nhds hy
  -- the terms of first order and their majorants
  have hJ' : ∀ {f : M → ℝ≥0∞} {g : L → ℝ≥0∞}, (∀ z, s z < r + 1 → g z = f (j z)) →
      J f y = Q.majorant.toFun g x := fun hfg => (hJ _).trans
    (hQ.majorant_indicator (by linarith) hfg hx)
  have hJo : ∀ {a}, F.IsConnection a → ∀ m, J (F.forms.orderSize m a) y =
      Q.majorant.toFun (F'.forms.orderSize m (t a)) x := fun ha m => hJ' fun z hz =>
    h.orderSize_toHalf hF.forms hs (by linarith) m ha.1 hz
  have hJ0 : ∀ {a}, F.IsConnection a → J (fun y => ‖a y‖ₑ) y =
      Q.majorant.toFun (fun x => ‖t a x‖ₑ) x := fun ha => hJo ha 0
  -- the values
  have hyv : y ∈ j.symm.source := hy'
  have hG : ∀ {a : M → FormSpace} {g : L → FormSpace}, F'.values.IsSmooth g →
      (∀ z, σ z < 1 → a z = g (j.symm z)) →
      F.values.gradient a y = F'.values.gradient g x := fun {a g} hg hag => by
    have h1 : a =ᶠ[𝓝 y] g ∘ j.symm := hσy.mono fun z hz => hag z hz
    rw [← hF.values.symm.gradient_comp hyv (hg.isDiffAt _)]
    exact PiLp.ext fun i => MetricBundle.deriv_congr_of_eventuallyEq h1 i
  have hO : ∀ {a : M → FormSpace} {g : L → FormSpace}, F'.values.IsSmooth g →
      (∀ z, σ z < 1 → a z = g (j.symm z)) → ∀ m,
      F.values.orderSize m a y = F'.values.orderSize m g x := fun {a g} hg hag m => by
    have h1 : a =ᶠ[𝓝 y] g ∘ j.symm := hσy.mono fun z hz => hag z hz
    rw [MetricBundle.orderSize_congr_of_eventuallyEq m h1,
      hF.values.symm.orderSize_comp m hyv (hg.isSmoothAt _)]
  have hadd : ∀ A a, t (A + a) = t A + t a := fun A a => funext fun z => smul_add _ _ _
  have hb' : (Q.bound : ℝ≥0∞) ≤ b := ENNReal.coe_le_coe.2 hb
  refine ⟨fun {A B f} hA hB hf => ?_, fun {A} hA => ?_, fun {A} hA => ?_, fun {A a} hA ha => ?_,
    fun {A a} hA ha => ?_, fun {A a b} hA ha hb => ?_, fun {A a} hA ha => ?_,
    fun {A a b c} hA ha hb hc => ?_, fun m {A R} hA hR hi => ?_,
    fun m {A a R B} hA ha hR hi hi' => ?_⟩
  · have h1 := Q.enorm_mul_sub_le x (ht hA) (ht hB) (h.isSmooth_toHalf hF hs hr hf)
    have h2 : toHalf j s r f x = f y := by rw [toHalf_eq hx.le, j.right_inv hy']
    rw [hP B hB y hy, hP A hA y hy]
    rw [h2] at h1
    refine h1.trans_eq (hJ' fun z hz => ?_).symm
    have hzj : z ∈ j.source := by
      rw [h.source_eq]
      show s z < 2 * r
      linarith
    have h3 (i : Fin 4) : F'.deriv i (toHalf j s r f) z = F.deriv i f (j z) := by
      rw [MetricBundle.deriv_congr_of_eventuallyEq (hs.toHalf_eventuallyEq hz) i,
        hF.deriv_comp hzj (hf.isDiffAt _)]
    simp only [h3, t, toHalf_eq hz.le]
  · rw [hP A hA y hy]
    exact (Q.enorm_le x (ht hA)).trans hb'
  · rw [hG (Q.isSmooth (ht hA)) (hP A hA), hJo hA]
    exact (Q.enorm_gradient_le x (ht hA)).trans (add_le_add hb' le_rfl)
  · rw [hD A a hA ha y hy, hJ0 ha]
    exact Q.enorm_deriv_le x (ht hA) (ht ha)
  · rw [hD A a hA ha y hy, hJ0 ha, hP A hA y hy, hP _ (hA.add ha) y hy]
    have h1 := Q.enorm_sub_le x (ht hA) (ht ha)
    rwa [← hadd] at h1
  · rw [hD A a hA ha y hy, hD _ a (hA.add hb) ha y hy, hJ0 ha, hJ0 hb]
    have h1 := Q.enorm_deriv_sub_le x (ht hA) (ht ha) (ht hb)
    rwa [← hadd] at h1
  · rw [hG (Q.isSmooth_deriv (ht hA) (ht ha)) (hD A a hA ha), hJ0 ha, hJo ha, hJo hA]
    exact Q.enorm_gradient_deriv_le x (ht hA) (ht ha)
  · rw [hD A a hA ha y hy, hD _ a (hA.add hb) ha y hy, hD _ a (hA.add hc) ha y hy,
      hD _ a ((hA.add hb).add hc) ha y hy, hJ0 ha, hJ0 hb, hJ0 hc]
    have h1 := Q.enorm_secondDifference_le x (ht hA) (ht ha) (ht hb) (ht hc)
    rwa [← hadd, ← hadd, ← hadd] at h1
  · rw [hO (Q.isSmooth (ht hA)) (hP A hA)]
    exact hc m _ x R (ht hA) hR fun i h1 h2 => (hJo hA i).symm.trans_le (hi i h1 h2)
  · rw [hO (Q.isSmooth_deriv (ht hA) (ht ha)) (hD A a hA ha)]
    exact hc' m _ _ x R B (ht hA) (ht ha) hR
      (fun i h1 h2 => (hJo hA i).symm.trans_le (hi i h1 h2))
      fun i h1 => (hJo ha i).symm.trans_le (hi' i h1)

end FurtherProofs.InstantonKnot
