/-
Heights of an interval bundle of the proofs that agree up to sign.
-/
import Canon.Lemmas.Links2.Proofs.IntervalBundle.FibreInverse
import Canon.Other.Proofs.Lemmas.Manifold.IntervalBundle.Sides
import Mathlib.Analysis.Convex.Combination
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Heights that agree up to sign

The heights above the zero section in two trivialisations of an interval bundle of the proofs differ
by any smooth change of the open interval.  Averaged with a partition of unity they differ only by a
sign.

## Main results

* `Published2.Links.IntervalBundle.exists_isStraight`: trivialisations whose heights agree up to
  sign.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.IntervalBundle

open Canon (FibreChart)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {p : M → F} {s : F → M}

/-- Whether two trivialisations agree on the side of positive heights over `y`: `1` if they do and
`-1` if not. -/
def side (C D : FibreChart I J p s) (y : F) : ℝ := Real.sign (C.transition D y (1 / 4))

section Side

variable {C D K : FibreChart I J p s} (hps : ∀ x, p (s x) = x)
include hps

/-- Up to the sign `side`, the change of heights is increasing and keeps the sides. -/
theorem side_spec {y : F} (hC : y ∈ C.dom) (hD : y ∈ D.dom) :
    (side C D y = 1 ∨ side C D y = -1) ∧
      (∀ a ∈ heights, 0 < side C D y * deriv (C.transition D y) a) ∧
      ∀ a ∈ heights, a ≠ 0 → 0 < side C D y * (C.transition D y a * a) := by
  obtain ⟨ε, h1, h2⟩ := C.exists_transition_sign D hC hD hps
  have h3 := h2 (1 / 4) (by norm_num) (by norm_num)
  have h0 : C.transition D y (1 / 4) ≠ 0 := fun h => by
    rw [h, zero_mul, mul_zero] at h3
    exact h3.false
  rcases h0.lt_or_gt with h | h
  · have hε : ε < 0 := neg_of_mul_pos_left h3 (by linarith)
    rw [side, Real.sign_of_neg h]
    refine ⟨.inr rfl, fun a ha => ?_, fun a ha h0 => ?_⟩
    · have := neg_of_mul_pos_right (h1 a ha) hε.le
      linarith
    · have := neg_of_mul_pos_right (h2 a ha h0) hε.le
      linarith
  · have hε : 0 < ε := pos_of_mul_pos_left h3 (by linarith)
    rw [side, Real.sign_of_pos h]
    refine ⟨.inl rfl, fun a ha => ?_, fun a ha h0 => ?_⟩
    · have := pos_of_mul_pos_right (h1 a ha) hε.le
      linarith
    · have := pos_of_mul_pos_right (h2 a ha h0) hε.le
      linarith

/-- The change of heights at a quarter is not zero. -/
theorem transition_ne_zero {y : F} (hC : y ∈ C.dom) (hD : y ∈ D.dom) :
    C.transition D y (1 / 4) ≠ 0 := fun h => by
  have h1 := (side_spec hps hC hD).2.2 (1 / 4) (by norm_num) (by norm_num)
  rw [h, zero_mul, mul_zero] at h1
  exact h1.false

/-- The signs of three trivialisations. -/
theorem side_mul_side {y : F} (hC : y ∈ C.dom) (hD : y ∈ D.dom) (hK : y ∈ K.dom) :
    side C D y * side D K y = side C K y := by
  have ha : (1 / 4 : ℝ) ∈ heights := by norm_num
  have hp : p (C.point (y, 1 / 4)) = y := C.proj_point y hC _ ha
  have hb : C.transition D y (1 / 4) ∈ heights := D.height_mem _ (by rw [hp]; exact hD)
  have hne := transition_ne_zero hps hC hD
  have h1 : D.transition K y (C.transition D y (1 / 4)) = C.transition K y (1 / 4) := by
    have h := D.point_height (C.point (y, 1 / 4)) (by rw [hp]; exact hD)
    rw [hp] at h
    exact congrArg K.height h
  have h2 := (side_spec hps hD hK).2.2 _ hb hne
  rw [h1] at h2
  rcases (side_spec hps hD hK).1 with h | h <;> rw [h] at h2 ⊢ <;>
    rcases hne.lt_or_gt with h' | h'
  · have h3 : C.transition K y (1 / 4) < 0 := neg_of_mul_pos_left (by linarith) h'.le
    rw [side, side, Real.sign_of_neg h', Real.sign_of_neg h3]
    norm_num
  · have h3 : 0 < C.transition K y (1 / 4) := pos_of_mul_pos_left (by linarith) h'.le
    rw [side, side, Real.sign_of_pos h', Real.sign_of_pos h3]
    norm_num
  · have h3 : 0 < C.transition K y (1 / 4) := by
      by_contra! hn
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hn h'.le]
    rw [side, side, Real.sign_of_neg h', Real.sign_of_pos h3]
    norm_num
  · have h3 : C.transition K y (1 / 4) < 0 := by
      by_contra! hn
      nlinarith [mul_nonneg hn h'.le]
    rw [side, side, Real.sign_of_pos h', Real.sign_of_neg h3]
    norm_num

/-- The signs are locally constant. -/
theorem eventually_side_eq {y : F} (hC : y ∈ C.dom) (hD : y ∈ D.dom) :
    ∀ᶠ x in 𝓝 y, side C D x = side C D y := by
  have ha : (1 / 4 : ℝ) ∈ heights := by norm_num
  have hc : ContinuousAt (fun x => C.transition D x (1 / 4)) y :=
    ContinuousAt.comp (g := D.height) (f := fun x => C.point (x, 1 / 4))
      (D.contMDiffAt_height _ (by rw [C.proj_point y hC _ ha]; exact hD)).continuousAt
      (ContinuousAt.comp (g := C.point) (f := fun x : F => (x, (1 / 4 : ℝ)))
        (C.contMDiffAt_point y hC _ ha).continuousAt (by fun_prop))
  rcases (transition_ne_zero hps hC hD).lt_or_gt with h | h
  · filter_upwards [hc.eventually_lt_const h] with x hx
    rw [side, side, Real.sign_of_neg hx, Real.sign_of_neg h]
  · filter_upwards [hc.eventually_const_lt h] with x hx
    rw [side, side, Real.sign_of_pos hx, Real.sign_of_pos h]

end Side

section Average

/-- The average of the heights in the trivialisations `A i` with the weights `ρ i`, as a change of
the heights in the trivialisation `C`. -/
def average (A : F → FibreChart I J p s) (ρ : SmoothPartitionOfUnity F I F)
    (C : FibreChart I J p s) (w : F × ℝ) : ℝ :=
  ∑ᶠ i, ρ i w.1 • (side C (A i) w.1 * C.transition (A i) w.1 w.2)

variable {A : F → FibreChart I J p s} {ρ : SmoothPartitionOfUnity F I F}
  (hps : ∀ x, p (s x) = x) (hρ : ρ.IsSubordinate fun i => ((A i).dom : Set F))
  {C : FibreChart I J p s}

/-- The average is a finite sum over each point. -/
theorem average_eq_sum (y : F) (a : ℝ) : average A ρ C (y, a) =
    ∑ i ∈ ρ.finsupport y, ρ i y * (side C (A i) y * C.transition (A i) y a) :=
  finsum_eq_sum_of_support_subset _ fun i hi => by
    rw [ρ.coe_finsupport]
    exact fun h => hi (by simp [h])

/-- Some weight is not zero. -/
theorem nonempty_finsupport (y : F) : (ρ.finsupport y).Nonempty := by
  obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ y)
  exact ⟨i, (ρ.mem_finsupport y).2 hi.ne'⟩

include hρ in
/-- A trivialisation with nonzero weight is defined. -/
theorem mem_dom_of_mem_finsupport {y : F} {i : F} (hi : i ∈ ρ.finsupport y) : y ∈ (A i).dom :=
  hρ i (subset_tsupport _ ((ρ.mem_finsupport y).1 hi))

include hps in
/-- Up to sign the change of heights is strictly increasing. -/
theorem strictMonoOn_side_transition {D : FibreChart I J p s} {y : F} (hC : y ∈ C.dom)
    (hD : y ∈ D.dom) : StrictMonoOn (fun a => side C D y * C.transition D y a) heights := by
  have hd := C.contDiffOn_transition D hC hD
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (continuousOn_const.mul hd.continuousOn)
    fun a ha => ?_
  rw [deriv_const_mul_field]
  exact (side_spec hps hC hD).2.1 a (interior_subset ha)

include hps in
/-- Up to sign the change of heights preserves the interval of heights. -/
theorem side_mul_mem {D : FibreChart I J p s} {y : F} (hC : y ∈ C.dom) (hD : y ∈ D.dom) {c : ℝ}
    (hc : c ∈ heights) : side C D y * c ∈ heights := by
  obtain ⟨h1, h2⟩ : -(1 / 2) < c ∧ c < 1 / 2 := hc
  rcases (side_spec hps hC hD).1 with h | h <;> rw [h] <;> constructor <;> linarith

include hps hρ in
/-- The averages of the heights form a smooth family of increasing bijections. -/
theorem isHeightFamily_average : IsHeightFamily I C.dom (average A ρ C) := by
  have hmem : ∀ y ∈ C.dom, ∀ a ∈ heights, ∀ i, y ∈ (A i).dom → C.transition (A i) y a ∈ heights :=
    fun y hy a ha i hi => (A i).height_mem _ (by rw [C.proj_point y hy a ha]; exact hi)
  have hdiff : ∀ y ∈ C.dom, ∀ a ∈ heights, HasDerivAt (fun a => average A ρ C (y, a))
      (∑ i ∈ ρ.finsupport y, ρ i y * (side C (A i) y * deriv (C.transition (A i) y) a)) a := by
    intro y hy a ha
    simp only [average_eq_sum]
    refine HasDerivAt.fun_sum fun i hi => HasDerivAt.const_mul _ (HasDerivAt.const_mul _ ?_)
    exact ((C.contDiffOn_transition (A i) hy (mem_dom_of_mem_finsupport hρ hi)).contDiffAt
      (isOpen_Ioo.mem_nhds ha)).differentiableAt (by simp) |>.hasDerivAt
  refine ⟨fun y hy a ha => ?_, fun y hy a ha => ?_, fun y hy c hc => ?_, fun y hy a ha => ?_⟩
  · refine contMDiffAt_finsum ?_ fun i => ?_
    · refine (ρ.locallyFinite.preimage_continuous
        (continuous_fst : Continuous (Prod.fst : F × ℝ → F))).subset fun i w hw => ?_
      exact fun h => hw (by simp only [h, zero_smul])
    · by_cases hi : y ∈ tsupport (ρ i)
      · have hA : y ∈ (A i).dom := hρ i hi
        have h1 : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
            (fun w : F × ℝ => ρ i w.1 * (side C (A i) y * (A i).height (C.point w))) (y, a) :=
          ((ρ i).contMDiff.contMDiffAt.comp (y, a) contMDiffAt_fst).mul (contMDiffAt_const.mul
            (((A i).contMDiffAt_height _ (by rw [C.proj_point y hy a ha]; exact hA)).comp (y, a)
              (C.contMDiffAt_point y hy a ha)))
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [continuous_fst.continuousAt.eventually (eventually_side_eq hps hy hA)]
          with w hw
        exact congrArg (fun r => ρ i w.1 * (r * (A i).height (C.point w))) hw
      · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [((isClosed_tsupport (ρ i)).isOpen_compl.preimage
          continuous_fst).mem_nhds (show (y, a).1 ∈ (tsupport (ρ i))ᶜ from hi)] with w hw
        rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]
  · refine (convex_Ioo _ _).finsum_mem (fun i => ρ.nonneg i y) (ρ.sum_eq_one (mem_univ y))
      fun i hi => ?_
    have hA := mem_dom_of_mem_finsupport hρ ((ρ.mem_finsupport y).2 hi)
    exact side_mul_mem hps hy hA (hmem y hy a ha i hA)
  · let b : F → ℝ := fun i => (A i).transition C y (side C (A i) y * c)
    have hb : ∀ i ∈ ρ.finsupport y, b i ∈ heights ∧
        side C (A i) y * C.transition (A i) y (b i) = c := fun i hi => by
      have hA := mem_dom_of_mem_finsupport hρ hi
      have hm := side_mul_mem hps hy hA hc
      refine ⟨C.height_mem _ (by rw [(A i).proj_point y hA _ hm]; exact hy), ?_⟩
      rw [(A i).transition_transition C hA hy hm]
      rcases (side_spec hps hy hA).1 with h | h <;> rw [h] <;> ring
    have hsum : ∑ i ∈ ρ.finsupport y, ρ i y * c = c := by
      rw [← Finset.sum_mul, ρ.sum_finsupport y (mem_univ y), one_mul]
    obtain ⟨i₀, hi₀, h0⟩ := (ρ.finsupport y).exists_min_image b (nonempty_finsupport y)
    obtain ⟨i₁, hi₁, h1⟩ := (ρ.finsupport y).exists_max_image b (nonempty_finsupport y)
    have hsub : Icc (b i₀) (b i₁) ⊆ heights := fun a ha =>
      ⟨(hb i₀ hi₀).1.1.trans_le ha.1, ha.2.trans_lt (hb i₁ hi₁).1.2⟩
    have hlo : average A ρ C (y, b i₀) ≤ c := by
      rw [average_eq_sum, ← hsum]
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (ρ.nonneg i y)
      rw [← (hb i hi).2]
      exact (strictMonoOn_side_transition hps hy (mem_dom_of_mem_finsupport hρ hi)).monotoneOn
        (hb i₀ hi₀).1 (hb i hi).1 (h0 i hi)
    have hhi : c ≤ average A ρ C (y, b i₁) := by
      rw [average_eq_sum, ← hsum]
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (ρ.nonneg i y)
      rw [← (hb i hi).2]
      exact (strictMonoOn_side_transition hps hy (mem_dom_of_mem_finsupport hρ hi)).monotoneOn
        (hb i hi).1 (hb i₁ hi₁).1 (h1 i hi)
    obtain ⟨a, ha, hac⟩ := intermediate_value_Icc (h0 i₁ hi₁)
      (fun a ha => (hdiff y hy a (hsub ha)).continuousAt.continuousWithinAt) ⟨hlo, hhi⟩
    exact ⟨a, hsub ha, hac⟩
  · rw [(hdiff y hy a ha).deriv]
    refine Finset.sum_pos (fun i hi => mul_pos ?_ ?_) (nonempty_finsupport y)
    · exact (ρ.nonneg i y).lt_of_ne' ((ρ.mem_finsupport y).1 hi)
    · exact (side_spec hps hy (mem_dom_of_mem_finsupport hρ hi)).2.1 a ha

include hps hρ in
/-- The trivialisation `C` with its heights replaced by the averages. -/
theorem exists_average_fibreChart [FiniteDimensional ℝ E] [IsManifold I ∞ F]
    (hp : ContMDiff J I ∞ p) (C : FibreChart I J p s) :
    ∃ C' : FibreChart I J p s, C'.dom = C.dom ∧
      ∀ m, C'.height m = average A ρ C (p m, C.height m) := by
  have hg := isHeightFamily_average hps hρ (C := C)
  obtain ⟨k, hk⟩ := exists_fibrewise_inverse hg
  refine ⟨⟨C.dom, fun m => average A ρ C (p m, C.height m), fun w => C.point (w.1, k w),
    fun m hm => ?_, fun m hm => hg.mapsTo _ hm _ (C.height_mem m hm), fun y hy => ?_,
    fun y hy a ha => ?_, fun y hy a ha => C.proj_point y hy _ (hk y hy a ha).2.1,
    fun y hy a ha => ?_, fun m hm => ?_⟩, rfl, fun m => rfl⟩
  · exact ContMDiffAt.comp m (g := average A ρ C) (hg.contMDiffAt _ hm _ (C.height_mem m hm))
      (hp.contMDiffAt.prodMk (C.contMDiffAt_height m hm))
  · show average A ρ C (p (s y), C.height (s y)) = 0
    rw [hps, C.height_section y hy, average_eq_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [FibreChart.transition, C.point_zero hy hps,
      (A i).height_section y (mem_dom_of_mem_finsupport hρ hi), mul_zero, mul_zero]
  · exact ContMDiffAt.comp (y, a) (g := C.point) (C.contMDiffAt_point y hy _ (hk y hy a ha).2.1)
      (contMDiffAt_fst.prodMk (hk y hy a ha).1)
  · show average A ρ C (p (C.point (y, k (y, a))), C.height (C.point (y, k (y, a)))) = a
    rw [C.proj_point y hy _ (hk y hy a ha).2.1, C.height_point y hy _ (hk y hy a ha).2.1]
    exact (hk y hy a ha).2.2.1
  · show C.point (p m, k (p m, average A ρ C (p m, C.height m))) = m
    rw [(hk _ hm _ (C.height_mem m hm)).2.2.2, C.point_height m hm]

include hps hρ in
/-- The averages seen from two trivialisations agree up to sign. -/
theorem average_height_eq {C D : FibreChart I J p s} {m : M} (hC : p m ∈ C.dom)
    (hD : p m ∈ D.dom) : average A ρ D (p m, D.height m) =
      side D C (p m) * average A ρ C (p m, C.height m) := by
  rw [average_eq_sum, average_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [FibreChart.transition, FibreChart.transition, D.point_height m hD, C.point_height m hC,
    ← side_mul_side hps hD hC (mem_dom_of_mem_finsupport hρ hi)]
  ring

end Average

/-- Trivialisations around all points whose heights above the zero section agree up to sign. -/
structure IsStraight (B : F → FibreChart I J p s) : Prop where
  /-- The trivialisation `B y` is defined around `y`. -/
  mem_dom : ∀ y, y ∈ (B y).dom
  /-- Over every point two heights agree up to sign. -/
  exists_sign : ∀ i j y, y ∈ (B i).dom → y ∈ (B j).dom →
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ m, p m = y → (B j).height m = σ * (B i).height m

/-- An interval bundle of the proofs over a finite-dimensional manifold that is Hausdorff and
`σ`-compact has trivialisations whose heights above the zero section agree up to sign. -/
theorem exists_isStraight [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F]
    [SigmaCompactSpace F] (h : Canon.IsIntervalBundleWithZeroSection I J p s) :
    ∃ B : F → FibreChart I J p s, IsStraight B := by
  have hps : ∀ x, p (s x) = x := h.2.2.1
  choose A hA using h.exists_fibreChart
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun i => ((A i).dom : Set F)) (fun i => (A i).dom.isOpen)
    fun y _ => mem_iUnion.2 ⟨y, hA y⟩
  choose B hB hheight using fun i => exists_average_fibreChart hps hρ h.1 (A i)
  refine ⟨B, fun y => hB y ▸ hA y, fun i j y hi hj => ?_⟩
  rw [hB] at hi hj
  refine ⟨side (A j) (A i) y, (side_spec hps hj hi).1, fun m hm => ?_⟩
  subst hm
  rw [hheight, hheight, average_height_eq hps hρ hi hj]

end Published2.Links.IntervalBundle

end
