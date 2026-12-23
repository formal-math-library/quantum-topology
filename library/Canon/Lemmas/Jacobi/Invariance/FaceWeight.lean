/-
The weight of the cyclic order of the legs and its values on the faces.
-/
import Canon.Lemmas.Jacobi.Invariance.ChartStokes
import Canon.Lemmas.Jacobi.Invariance.FaceSmooth
import Canon.Lemmas.Jacobi.Invariance.InsertBlock
import Canon.Lemmas.Jacobi.Invariance.STUDiagram
import Canon.Jacobi.KnotCompactification
import Mathlib.MeasureTheory.Function.Floor

/-!
# The weight of the cyclic order of the legs

The configurations of a diagram on a knot are the configurations with the legs in any order that
have the given cyclic order.  The indicator of this order has on each face a limit at small scales,
which vanishes unless the colliding legs follow one another in the cyclic order.

## Main definitions

* `Jacobi.Invariance.IsCyclicOrder`, `Jacobi.Invariance.cyclicWeight`
* `Jacobi.Invariance.Face.cyclicFaceWeight`

## Main results

* `Jacobi.Invariance.isSectorWeight_cyclicWeight`
* `Jacobi.Invariance.setIntegral_knotConfigurationDomain`
* `Jacobi.Invariance.Face.hasWeight_cyclicFaceWeight`
* `Jacobi.Invariance.Face.exists_block_of_cyclicFaceWeight_ne_zero`
* `Jacobi.Invariance.Face.cyclicFaceWeight_block`
* `Jacobi.Invariance.Face.cyclicFaceWeight_legPair`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence renaming Space → Vec
open Convergence (Config)

variable {t s : ℕ}

/-- The parameter of a leg counted forward from another. -/
def offset (θ : Fin s → ℝ) (z a : Fin s) : ℝ := toIcoMod Real.two_pi_pos 0 (θ a - θ z)

/-- The legs follow one another on the circle in their order. -/
def IsCyclicOrder (θ : Fin s → ℝ) : Prop :=
  ∀ z a b : Fin s, (z : ℕ) = 0 → a < b → offset θ z a < offset θ z b

/-- The indicator of the cyclic order of the legs. -/
def cyclicWeight (s : ℕ) (θ : Fin s → ℝ) : ℝ := if IsCyclicOrder θ then 1 else 0

theorem cyclicWeight_congr {s' : ℕ} {θ : Fin s → ℝ} {θ' : Fin s' → ℝ}
    (h : IsCyclicOrder θ ↔ IsCyclicOrder θ') : cyclicWeight s θ = cyclicWeight s' θ' := by
  unfold cyclicWeight
  exact if_congr h rfl rfl

theorem offset_nonneg (θ : Fin s → ℝ) (z a : Fin s) : 0 ≤ offset θ z a :=
  (toIcoMod_mem_Ico _ _ _).1

theorem offset_lt (θ : Fin s → ℝ) (z a : Fin s) : offset θ z a < 2 * Real.pi := by
  simpa [offset] using (toIcoMod_mem_Ico Real.two_pi_pos 0 (θ a - θ z)).2

theorem offset_self (θ : Fin s → ℝ) (z : Fin s) : offset θ z z = 0 := by
  simp [offset, toIcoMod_apply_left]

theorem offset_eq_of_mem {θ : Fin s → ℝ} {z a : Fin s}
    (h : θ a - θ z ∈ Ico 0 (2 * Real.pi)) : offset θ z a = θ a - θ z := by
  rw [offset, toIcoMod_eq_iff]
  exact ⟨by simpa using h, 0, by simp⟩

theorem exists_eq_offset_add (θ : Fin s → ℝ) (z a : Fin s) :
    ∃ k : ℤ, θ a - θ z = offset θ z a + k * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := ((toIcoMod_eq_iff (hp := Real.two_pi_pos)).1
    (rfl : toIcoMod Real.two_pi_pos 0 (θ a - θ z) = _)).2
  exact ⟨k, by rw [hk, zsmul_eq_mul]; rfl⟩

/-- Counting forward from another leg. -/
theorem offset_change (θ : Fin s → ℝ) (z w a : Fin s) :
    offset θ w a = offset θ z a - offset θ z w +
      if offset θ z w ≤ offset θ z a then 0 else 2 * Real.pi := by
  obtain ⟨k, hk⟩ := exists_eq_offset_add θ z a
  obtain ⟨k', hk'⟩ := exists_eq_offset_add θ z w
  have h0 := offset_nonneg θ z a
  have h1 := offset_lt θ z a
  have h2 := offset_nonneg θ z w
  have h3 := offset_lt θ z w
  rw [offset, toIcoMod_eq_iff]
  simp only [zsmul_eq_mul, zero_add]
  split_ifs with h
  · refine ⟨⟨by linarith, by linarith⟩, k - k', ?_⟩
    push_cast
    linarith
  · refine ⟨⟨by linarith, by linarith⟩, k - k' - 1, ?_⟩
    push_cast
    linarith

theorem IsCyclicOrder.rotate [NeZero s] {θ : Fin s → ℝ} (h : IsCyclicOrder θ) (j : Fin s) :
    IsCyclicOrder fun i => θ (i + j) := by
  intro z i k hz hik
  obtain rfl : z = 0 := Fin.ext (by simpa using hz)
  show offset θ (0 + j) (i + j) < offset θ (0 + j) (k + j)
  rw [zero_add, offset_change θ 0 j (i + j), offset_change θ 0 j (k + j)]
  have hmono : ∀ a b : Fin s, a < b → offset θ 0 a < offset θ 0 b := fun a b => h 0 a b (by simp)
  have hle : ∀ a b : Fin s, offset θ 0 a ≤ offset θ 0 b ↔ a ≤ b := fun a b =>
    (StrictMono.le_iff_le hmono)
  have hik' : (i : ℕ) < k := hik
  simp only [hle]
  have hi := Fin.val_add_eq_ite i j
  have hk := Fin.val_add_eq_ite k j
  have hbi := offset_lt θ 0 (i + j)
  have hbk := offset_nonneg θ 0 (k + j)
  rcases lt_trichotomy (i + j) (k + j) with hlt | heq | hgt
  · have := hmono _ _ hlt
    have hlt' : ((i + j : Fin s) : ℕ) < (k + j : Fin s) := hlt
    split_ifs with c1 c2
    · linarith
    · linarith [Real.two_pi_pos]
    · exfalso
      rw [Fin.le_def] at *
      split_ifs at hi hk <;> omega
    · linarith
  · exact absurd (add_right_cancel heq) hik.ne
  · have := hmono _ _ hgt
    have hgt' : ((k + j : Fin s) : ℕ) < (i + j : Fin s) := hgt
    have c1 : j ≤ i + j := by
      rw [Fin.le_def]
      split_ifs at hi hk <;> omega
    have c2 : ¬j ≤ k + j := by
      rw [Fin.le_def]
      split_ifs at hi hk <;> omega
    rw [if_pos c1, if_neg c2]
    linarith

/-- The cyclic order does not depend on the first leg. -/
theorem isCyclicOrder_rotate [NeZero s] (θ : Fin s → ℝ) (j : Fin s) :
    IsCyclicOrder (fun i => θ (i + j)) ↔ IsCyclicOrder θ :=
  ⟨fun h => by simpa using h.rotate (-j), fun h => h.rotate j⟩

/-- The cyclic order read from any leg. -/
theorem isCyclicOrder_iff_strictMono [NeZero s] (θ : Fin s → ℝ) (j : Fin s) :
    IsCyclicOrder θ ↔ StrictMono fun i => offset θ j (i + j) := by
  rw [← isCyclicOrder_rotate θ j]
  refine ⟨fun h a b hab => ?_, fun h z a b hz hab => ?_⟩
  · simpa [offset] using h 0 a b (by simp) hab
  · obtain rfl : z = 0 := Fin.ext (by simpa using hz)
    simpa [offset] using h hab

/-- Parameters less than a period apart are in cyclic order when some rotation is increasing. -/
theorem isCyclicOrder_iff_exists_strictMono [NeZero s] {x : Fin s → ℝ}
    (hx : ∀ a b, x a - x b < 2 * Real.pi) :
    IsCyclicOrder x ↔ ∃ j, StrictMono fun i => x (i + j) := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Finite.exists_min x
    refine ⟨j, fun a b hab => ?_⟩
    have h' := (isCyclicOrder_iff_strictMono x j).1 h hab
    simp only at h'
    rw [offset_eq_of_mem ⟨by linarith [hj (a + j)], hx _ _⟩,
      offset_eq_of_mem ⟨by linarith [hj (b + j)], hx _ _⟩] at h'
    show x (a + j) < x (b + j)
    linarith
  · rintro ⟨j, hj⟩
    have hmin : ∀ a, 0 ≤ x (a + j) - x j := fun a => by
      have := hj.monotone (Fin.zero_le a)
      simp only [zero_add] at this
      linarith
    rw [isCyclicOrder_iff_strictMono x j]
    intro a b hab
    show offset x j (a + j) < offset x j (b + j)
    rw [offset_eq_of_mem ⟨hmin a, hx _ _⟩, offset_eq_of_mem ⟨hmin b, hx _ _⟩]
    linarith [hj hab]

/-- Parameters in one period are in cyclic order when they are increasing along a rotation of the
list of legs. -/
theorem isCyclicOrder_iff_isRotated {x : Fin s → ℝ} (hx : ∀ l, x l ∈ Ico 0 (2 * Real.pi)) :
    IsCyclicOrder x ↔
      ∃ r : List (Fin s), r.IsRotated (List.finRange s) ∧ r.Pairwise fun a b => x a < x b := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨fun _ => ⟨[], by simp, List.Pairwise.nil⟩, fun _ z => z.elim0⟩
  have : NeZero s := NeZero.of_pos hs
  rw [isCyclicOrder_iff_exists_strictMono fun a b => by linarith [(hx a).2, (hx b).1]]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨(List.finRange s).map (finCycle j), isRotated_map_finCycle j, ?_⟩
    rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange s).imp fun h => by simpa using hj h
  · rintro ⟨r, hr, hp⟩
    obtain ⟨n, rfl⟩ := hr.symm
    refine ⟨Fin.ofNat s n, fun a b hab => ?_⟩
    have h := List.pairwise_iff_getElem.1 hp a b (by simp) (by simp) hab
    simp only [List.getElem_rotate, List.getElem_finRange] at h
    simpa [Fin.add_def, Fin.ofNat, List.length_finRange] using h

theorem measurable_offset {α : Type*} [MeasurableSpace α] {θ : α → Fin s → ℝ}
    (hθ : Measurable θ) (z a : Fin s) : Measurable fun x => offset (θ x) z a := by
  have he : (fun x => offset (θ x) z a) =
      fun x => Int.fract ((θ x a - θ x z) / (2 * Real.pi)) * (2 * Real.pi) :=
    funext fun x => toIcoMod_eq_fract_mul _ _
  rw [he]
  exact (measurable_fract.comp ((((measurable_pi_apply a).comp hθ).sub
    ((measurable_pi_apply z).comp hθ)).div_const _)).mul_const _

theorem measurableSet_isCyclicOrder :
    MeasurableSet {c : Config t s | IsCyclicOrder c.1} := by
  have he : {c : Config t s | IsCyclicOrder c.1} = ⋂ (z : Fin s) (a : Fin s) (b : Fin s)
      (_ : (z : ℕ) = 0) (_ : a < b), {c : Config t s | offset c.1 z a < offset c.1 z b} := by
    ext
    simp [IsCyclicOrder]
  rw [he]
  exact MeasurableSet.iInter fun z => MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_offset measurable_fst z a) (measurable_offset measurable_fst z b)

/-- The configurations of a diagram are those of the legs in any order with the cyclic order. -/
theorem knotConfigurationDomain_eq (D : Diagram (Fin t) (Fin s)) (γ : ℝ → Vec) :
    D.knotConfigurationDomain γ = knotTupleDomain γ ∩ {c | IsCyclicOrder c.1} := by
  ext c
  exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, (isCyclicOrder_iff_isRotated h.1).2 h.2.1⟩,
    fun h => ⟨h.1.1, (isCyclicOrder_iff_isRotated h.1.1).1 h.2, h.1.2⟩⟩

/-- An integral over the configurations of a diagram with the weight of the cyclic order. -/
theorem setIntegral_knotConfigurationDomain (D : Diagram (Fin t) (Fin s)) (γ : ℝ → Vec)
    (f : Config t s → ℝ) :
    ∫ c in D.knotConfigurationDomain γ, f c =
      ∫ c in knotTupleDomain γ, cyclicWeight s c.1 * f c := by
  rw [knotConfigurationDomain_eq, ← setIntegral_indicator measurableSet_isCyclicOrder]
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  by_cases h : IsCyclicOrder c.1 <;> simp [Set.indicator, cyclicWeight, h]

variable {Γ : CurveFamily} {u₀ : ℝ}

theorem offset_ne_of_injective {c : Config t s}
    (hc : Function.Injective (Diagram.knotPosition (Γ.curve u₀) c)) (z : Fin s) {a b : Fin s}
    (h : a ≠ b) : offset c.1 z a ≠ offset c.1 z b := by
  intro he
  obtain ⟨k, hk⟩ := exists_eq_offset_add c.1 z a
  obtain ⟨k', hk'⟩ := exists_eq_offset_add c.1 z b
  refine h (Sum.inr_injective (hc (?_ : _ = Diagram.knotPosition (Γ.curve u₀) c (Sum.inr b))))
  have hab : c.1 a = c.1 b + ((k - k' : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    linarith
  show Γ.curve u₀ (c.1 a) = Γ.curve u₀ (c.1 b)
  rw [hab]
  exact ((Γ.periodic u₀).int_mul (k - k')) (c.1 b)

/-- **The cyclic order is a weight of sectors.** -/
theorem isSectorWeight_cyclicWeight (Γ : CurveFamily) (u₀ : ℝ) (t s : ℕ) :
    IsSectorWeight Γ u₀ t s (cyclicWeight s) where
  periodic θ k := by
    refine cyclicWeight_congr (forall₃_congr fun z a b => ?_)
    have : ∀ x, offset (fun l => θ l + k l * (2 * Real.pi)) z x = offset θ z x := fun x => by
      have e : θ x + k x * (2 * Real.pi) - (θ z + k z * (2 * Real.pi)) =
          θ x - θ z + (k x - k z) • (2 * Real.pi) := by
        rw [zsmul_eq_mul]
        push_cast
        ring
      rw [offset, e, toIcoMod_add_zsmul]
      rfl
    simp only [this]
  locallyConstant c hc := by
    have hcont : ∀ z a : Fin s, ContinuousAt (fun c' : Config t s => offset c'.1 z a) c := by
      intro z a
      rcases eq_or_ne a z with rfl | h
      · simp only [offset_self]
        exact continuousAt_const
      refine ContinuousAt.comp (g := toIcoMod Real.two_pi_pos 0)
        (continuousAt_toIcoMod _ _ fun hm => ?_) (((continuous_apply a).comp continuous_fst).sub
          ((continuous_apply z).comp continuous_fst)).continuousAt
      refine offset_ne_of_injective hc z h ?_
      rw [offset_self, offset, toIcoMod_eq_iff]
      obtain ⟨k, hk⟩ := AddCommGroup.modEq_iff_eq_add_zsmul.1 hm.symm
      exact ⟨⟨le_rfl, by simpa using Real.two_pi_pos⟩, k, hk⟩
    have hev : ∀ z a b : Fin s, ∀ᶠ c' in 𝓝 c,
        (offset c'.1 z a < offset c'.1 z b ↔ offset c.1 z a < offset c.1 z b) := by
      intro z a b
      rcases lt_trichotomy (offset c.1 z a) (offset c.1 z b) with h | h | h
      · exact (ContinuousAt.eventually_lt (hcont z a) (hcont z b) h).mono
          fun c' h' => iff_of_true h' h
      · obtain rfl : a = b := by_contra fun hne => offset_ne_of_injective hc z hne h
        exact Eventually.of_forall fun c' => by simp
      · exact (ContinuousAt.eventually_lt (hcont z b) (hcont z a) h).mono
          fun c' h' => iff_of_false h'.asymm h.asymm
    refine (eventually_all.2 fun z => eventually_all.2 fun a => eventually_all.2 (hev z a)).mono
      fun c' h' => cyclicWeight_congr ?_
    simp only [IsCyclicOrder, h']

/-- At small scales a parameter moved along the screen stays in one period. -/
theorem eventually_toIcoMod_add_mul (D Δ : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), toIcoMod Real.two_pi_pos 0 (D + r * Δ) =
      (if Δ < 0 then toIocMod Real.two_pi_pos 0 D else toIcoMod Real.two_pi_pos 0 D) + r * Δ := by
  have hlim : Tendsto (fun r : ℝ => r * Δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const Δ)
  split_ifs with hΔ
  · obtain ⟨⟨h1, h2⟩, k, hk⟩ := (toIocMod_eq_iff (hp := Real.two_pi_pos)).1
      (rfl : toIocMod Real.two_pi_pos 0 D = _)
    filter_upwards [hlim.eventually (eventually_gt_nhds
      (show -toIocMod Real.two_pi_pos 0 D < 0 by linarith)), self_mem_nhdsWithin] with r hr hr0
    rw [toIcoMod_eq_iff]
    exact ⟨⟨by linarith, by linarith [mul_neg_of_pos_of_neg (mem_Ioi.1 hr0) hΔ]⟩, k, by linarith⟩
  · obtain ⟨⟨h1, h2⟩, k, hk⟩ := (toIcoMod_eq_iff (hp := Real.two_pi_pos)).1
      (rfl : toIcoMod Real.two_pi_pos 0 D = _)
    filter_upwards [hlim.eventually (eventually_lt_nhds
      (show (0 : ℝ) < 2 * Real.pi - toIcoMod Real.two_pi_pos 0 D by linarith)),
      self_mem_nhdsWithin] with r hr hr0
    rw [toIcoMod_eq_iff]
    exact ⟨⟨by linarith [mul_nonneg (mem_Ioi.1 hr0).le (not_lt.1 hΔ)], by linarith⟩, k,
      by linarith⟩

namespace Face

variable (F : Face t s)

/-- The offset of a leg on the screen. -/
def legOffset (c : Config t s) (l : Fin s) : ℝ := if Sum.inr l ∈ F.moving then c.1 l else 0

/-- The parameter of a leg at the scale zero. -/
def legParam (c : Config t s) (l : Fin s) : ℝ :=
  if Sum.inr l ∈ F.moving then F.baseParam c else c.1 l

theorem config_fst (γ : ℝ → Vec) (r : ℝ) (c : Config t s) (l : Fin s) :
    (F.config γ r c).1 l = F.legParam c l + r * F.legOffset c l := by
  by_cases h : Sum.inr l ∈ F.moving <;> simp [config, legParam, legOffset, h]

/-- The first term of the offset of a leg at small scales. -/
def offsetStart (c : Config t s) (z a : Fin s) : ℝ :=
  if F.legOffset c a - F.legOffset c z < 0 then
    toIocMod Real.two_pi_pos 0 (F.legParam c a - F.legParam c z)
  else toIcoMod Real.two_pi_pos 0 (F.legParam c a - F.legParam c z)

/-- The limit at small scales of the indicator of the cyclic order: the offsets are compared
first at the scale zero and then along the screen. -/
def cyclicFaceWeight (c : Config t s) : ℝ :=
  if ∀ z a b : Fin s, (z : ℕ) = 0 → a < b →
      F.offsetStart c z a < F.offsetStart c z b ∨ F.offsetStart c z a = F.offsetStart c z b ∧
        F.legOffset c a < F.legOffset c b then 1 else 0

theorem cyclicFaceWeight_congr {c c' : Config t s} (h : c.1 = c'.1) :
    F.cyclicFaceWeight c = F.cyclicFaceWeight c' := by
  have hb : F.baseParam c = F.baseParam c' := by simp [baseParam, h]
  have ho : F.legOffset c = F.legOffset c' := funext fun l => by simp only [legOffset, h]
  have hp : F.legParam c = F.legParam c' := funext fun l => by simp only [legParam, hb, h]
  unfold cyclicFaceWeight
  exact if_congr (forall₃_congr fun z a b => by simp only [offsetStart, ho, hp]) rfl rfl

theorem eventually_offset (γ : ℝ → Vec) (c : Config t s) (z a : Fin s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), offset (F.config γ r c).1 z a =
      F.offsetStart c z a + r * (F.legOffset c a - F.legOffset c z) :=
  (eventually_toIcoMod_add_mul (F.legParam c a - F.legParam c z)
    (F.legOffset c a - F.legOffset c z)).mono fun r hr => by
      rw [offset, config_fst, config_fst, offsetStart]
      rw [← hr]
      congr 1
      ring

/-- **The weight of the cyclic order on a face.** -/
theorem hasWeight_cyclicFaceWeight (γ : ℝ → Vec) :
    F.HasWeight γ (cyclicWeight s) F.cyclicFaceWeight := by
  intro c _
  have hcmp : ∀ z a b : Fin s, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (offset (F.config γ r c).1 z a < offset (F.config γ r c).1 z b ↔
        (F.offsetStart c z a < F.offsetStart c z b ∨ F.offsetStart c z a = F.offsetStart c z b ∧
          F.legOffset c a < F.legOffset c b)) := by
    intro z a b
    have hlim : Tendsto (fun r : ℝ => r * (F.legOffset c b - F.legOffset c a)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const _)
    rcases lt_trichotomy (F.offsetStart c z a) (F.offsetStart c z b) with h | h | h
    · filter_upwards [F.eventually_offset γ c z a, F.eventually_offset γ c z b,
        hlim.eventually (eventually_gt_nhds (sub_neg.2 h))] with r ha hb hr
      refine iff_of_true ?_ (Or.inl h)
      rw [ha, hb]
      linarith
    · filter_upwards [F.eventually_offset γ c z a, F.eventually_offset γ c z b,
        self_mem_nhdsWithin] with r ha hb hr
      rw [ha, hb, h, add_lt_add_iff_left, mul_lt_mul_iff_right₀ (mem_Ioi.1 hr),
        sub_lt_sub_iff_right]
      simp
    · filter_upwards [F.eventually_offset γ c z a, F.eventually_offset γ c z b,
        hlim.eventually (eventually_lt_nhds (sub_pos.2 h))] with r ha hb hr
      refine iff_of_false ?_ (by rintro (h' | ⟨h', -⟩) <;> linarith)
      rw [ha, hb]
      linarith
  filter_upwards [eventually_all.2 fun z => eventually_all.2 fun a => eventually_all.2 (hcmp z a)]
    with r hr
  unfold cyclicWeight cyclicFaceWeight
  exact if_congr (forall₃_congr fun z a b => by simp only [hr]) rfl rfl

variable {F} {c : Config t s} (hc : c ∈ F.domain (Γ.curve u₀))
include hc

/-- The value of the weight is the value at small scales. -/
theorem cyclicFaceWeight_eq {v : ℝ}
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), cyclicWeight s (F.config (Γ.curve u₀) r c).1 = v) :
    F.cyclicFaceWeight c = v := by
  obtain ⟨r, h1, h2⟩ := (h.and (F.hasWeight_cyclicFaceWeight (Γ.curve u₀) c hc)).exists
  exact h2.symm.trans h1

/-- Without two colliding legs the weight is the one of the parameters. -/
theorem cyclicFaceWeight_eq_of_legs_subsingleton
    (h : ∀ l l' : Fin s, Sum.inr l ∈ F.A → Sum.inr l' ∈ F.A → l = l') :
    F.cyclicFaceWeight c = cyclicWeight s c.1 := by
  refine cyclicFaceWeight_eq hc (Eventually.of_forall fun r => ?_)
  congr 1
  funext l
  have hl : Sum.inr l ∉ F.moving := fun hm => by
    obtain ⟨hA, hne⟩ := F.mem_moving.1 hm
    obtain ⟨l', hl'⟩ := F.anchor_leg l hA
    exact hne (hl' ▸ congrArg Sum.inr (h l l' hA (hl' ▸ F.a_mem)))
  simp [config, hl]

variable {j : Fin s} (ha : F.a = Sum.inr j)
include ha

omit hc in
theorem moving_leg_iff (l : Fin s) : Sum.inr l ∈ F.moving ↔ Sum.inr l ∈ F.A ∧ l ≠ j := by
  simp [mem_moving, ha]

omit ha in
theorem legOffset_ne_zero {l : Fin s} (hl : Sum.inr l ∈ F.moving) : c.1 l ≠ 0 := fun h0 => by
  obtain ⟨hA, hne⟩ := F.mem_moving.1 hl
  refine hne (hc.1 hA F.a_mem ?_)
  simp [screen, hl, h0, F.anchor_not_moving]

theorem offset_ne_zero_of_notMem {l : Fin s} (hl : Sum.inr l ∉ F.A) : offset c.1 j l ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := exists_eq_offset_add c.1 j l
  rw [h0, zero_add, sub_eq_iff_eq_add'] at hk
  have hpos : F.collapsed (Γ.curve u₀) c (Sum.inr l) = F.collapsed (Γ.curve u₀) c F.a := by
    simp only [collapsed, if_neg hl, if_pos F.a_mem]
    simp only [basePoint, ha, Diagram.knotPosition, Sum.elim_inr, hk]
    exact ((Γ.periodic u₀).int_mul k) (c.1 j)
  rcases hc.2 _ _ hpos with h | ⟨h, -⟩
  · exact hl (h ▸ F.a_mem)
  · exact hl h

/-- At small scales the legs come in three bands counted from the anchor. -/
theorem eventually_bands : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ ∀ l : Fin s,
    (Sum.inr l ∈ F.moving → 0 < c.1 l →
      offset (F.config (Γ.curve u₀) r c).1 j l = r * c.1 l ∧
      ∀ l', Sum.inr l' ∉ F.A → r * c.1 l < offset c.1 j l') ∧
    (Sum.inr l ∈ F.moving → c.1 l < 0 →
      offset (F.config (Γ.curve u₀) r c).1 j l = 2 * Real.pi + r * c.1 l ∧
      ∀ l', Sum.inr l' ∉ F.A → offset c.1 j l' < 2 * Real.pi + r * c.1 l) ∧
    (Sum.inr l ∉ F.moving → offset (F.config (Γ.curve u₀) r c).1 j l = offset c.1 j l) := by
  have hj : Sum.inr j ∉ F.moving := ha ▸ F.anchor_not_moving
  refine Eventually.and self_mem_nhdsWithin (eventually_all.2 fun l => ?_)
  by_cases hl : Sum.inr l ∈ F.moving
  · have hlim : Tendsto (fun r : ℝ => r * c.1 l) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (c.1 l))
    have h' : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ l', Sum.inr l' ∉ F.A →
        r * c.1 l < offset c.1 j l' ∧ offset c.1 j l' < 2 * Real.pi + r * c.1 l := by
      refine eventually_all.2 fun l' => ?_
      by_cases hl' : Sum.inr l' ∈ F.A
      · exact Eventually.of_forall fun r h => absurd hl' h
      filter_upwards [hlim.eventually (eventually_lt_nhds (lt_of_le_of_ne (offset_nonneg c.1 j l')
          (offset_ne_zero_of_notMem hc ha hl').symm)),
        hlim.eventually (eventually_gt_nhds (sub_neg.2 (offset_lt c.1 j l')))] with r h1 h2 _
      exact ⟨h1, by linarith⟩
    filter_upwards [F.eventually_offset (Γ.curve u₀) c j l, h', self_mem_nhdsWithin] with r hr hr'
      hr0
    have hP : F.legParam c l - F.legParam c j = 0 := by
      simp [legParam, hl, hj, baseParam, ha]
    have hΔ : F.legOffset c l - F.legOffset c j = c.1 l := by simp [legOffset, hl, hj]
    rw [offsetStart, hP, hΔ] at hr
    refine ⟨fun _ hpos => ⟨?_, fun l' hl' => (hr' l' hl').1⟩,
      fun _ hneg => ⟨?_, fun l' hl' => (hr' l' hl').2⟩, fun h => absurd hl h⟩
    · rw [hr, if_neg hpos.not_gt, toIcoMod_apply_left, zero_add]
    · rw [hr, if_pos hneg, toIocMod_apply_left, zero_add]
  · refine Eventually.of_forall fun r => ⟨fun h => absurd h hl, fun h => absurd h hl, fun _ => ?_⟩
    simp [offset, config, hl, hj]

/-- **The weight vanishes unless the colliding legs follow one another.** -/
theorem exists_block_of_cyclicFaceWeight_ne_zero (hw : F.cyclicFaceWeight c ≠ 0) :
    ∃ (j₀ : Fin s) (k : ℕ), k ≤ s ∧ ∀ l, Sum.inr l ∈ F.A ↔ ((l - j₀ : Fin s) : ℕ) < k := by
  have : NeZero s := NeZero.of_pos j.pos
  obtain ⟨r, ⟨hr0, hr⟩, hr'⟩ :=
    ((eventually_bands hc ha).and (F.hasWeight_cyclicFaceWeight (Γ.curve u₀) c hc)).exists
  have hord : IsCyclicOrder (F.config (Γ.curve u₀) r c).1 := by
    by_contra h
    rw [cyclicWeight, if_neg h] at hr'
    exact hw hr'.symm
  have hmono := (isCyclicOrder_iff_strictMono _ j).1 hord
  set out := Finset.univ.filter fun i : Fin s => Sum.inr (i + j) ∉ F.A
  rcases out.eq_empty_or_nonempty with hout | hne
  · refine ⟨j, s, le_rfl, fun l => iff_of_true ?_ (l - j).isLt⟩
    by_contra h
    have : l - j ∈ out := by simp [out, h]
    simp [hout] at this
  set a := out.min' hne
  set b := out.max' hne
  have hmem : ∀ i, i ∈ out ↔ Sum.inr (i + j) ∉ F.A := fun i => by simp [out]
  have hab : a ≤ b := Finset.min'_le_max' _ hne
  have hconv : ∀ i, Sum.inr (i + j) ∉ F.A ↔ a ≤ i ∧ i ≤ b := by
    refine fun i => ⟨fun h => ⟨out.min'_le i ((hmem i).2 h), out.le_max' i ((hmem i).2 h)⟩,
      fun h hA => ?_⟩
    have haA := (hmem a).1 (out.min'_mem hne)
    have hbA := (hmem b).1 (out.max'_mem hne)
    have hai : a < i := lt_of_le_of_ne h.1 fun e => haA (e ▸ hA)
    have hib : i < b := lt_of_le_of_ne h.2 fun e => hbA (e ▸ hA)
    have hm : Sum.inr (i + j) ∈ F.moving := (moving_leg_iff ha _).2 ⟨hA, fun e => by
      rw [add_eq_right] at e
      exact absurd (e ▸ hai) (not_lt.2 (Fin.zero_le a))⟩
    have hout : ∀ x : Fin s, Sum.inr (x + j) ∉ F.A →
        offset (F.config (Γ.curve u₀) r c).1 j (x + j) = offset c.1 j (x + j) := fun x hx =>
      (hr _).2.2 fun hmx => hx (F.mem_moving.1 hmx).1
    rcases lt_or_gt_of_ne (legOffset_ne_zero hc hm) with hneg | hpos
    · obtain ⟨e, hlt⟩ := (hr _).2.1 hm hneg
      have h1 := hmono hib
      simp only [e, hout b hbA] at h1
      linarith [hlt _ hbA]
    · obtain ⟨e, hlt⟩ := (hr _).1 hm hpos
      have h1 := hmono hai
      simp only [e, hout a haA] at h1
      linarith [hlt _ haA]
  refine ⟨b + 1 + j, s - (b - a + 1 : ℕ), by omega, fun l => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, i + j = l := ⟨l - j, sub_add_cancel l j⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' j.pos
  rw [← not_iff_not, hconv i, show i + j - (b + 1 + j) = i - (b + 1) by abel, not_lt,
    Fin.le_def, Fin.le_def, Fin.val_sub, Fin.val_add_one]
  have hab' : (a : ℕ) ≤ b := hab
  have := i.isLt
  have := b.isLt
  split_ifs with hlast
  · have hb : (b : ℕ) = n := by rw [hlast, Fin.val_last]
    rw [tsub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
    omega
  · rcases Nat.lt_or_ge (n + 1 - ((b : ℕ) + 1) + i) (n + 1) with h | h
    · rw [Nat.mod_eq_of_lt h]
      omega
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega

/-- All the legs collide: a sector for each leg that comes first. -/
theorem cyclicFaceWeight_univ (hall : ∀ l : Fin s, Sum.inr l ∈ F.A) :
    F.cyclicFaceWeight c =
      if ∃ g, StrictMono fun i : Fin s => F.legOffset c (i + g) then 1 else 0 := by
  have : NeZero s := NeZero.of_pos j.pos
  have hlim : ∀ a b, Tendsto (fun r : ℝ => r * (F.legOffset c a - F.legOffset c b)) (𝓝[>] 0)
      (𝓝 0) := fun a b =>
    tendsto_nhdsWithin_of_tendsto_nhds (by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const _)
  refine cyclicFaceWeight_eq hc ?_
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun a => eventually_all.2 fun b =>
    (hlim a b).eventually (eventually_lt_nhds Real.two_pi_pos)] with r hr0 hr
  have hparam : ∀ l, F.legParam c l = c.1 j := fun l => by
    by_cases hl : Sum.inr l ∈ F.moving
    · simp [legParam, hl, baseParam, ha]
    · rw [moving_leg_iff ha] at hl
      obtain rfl : l = j := by_contra fun hne => hl ⟨hall l, hne⟩
      simp [legParam, ← ha, F.anchor_not_moving]
  rw [cyclicWeight]
  refine if_congr ?_ rfl rfl
  rw [isCyclicOrder_iff_exists_strictMono fun a b => by
    simp only [config_fst, hparam, add_sub_add_left_eq_sub, ← mul_sub]
    exact hr a b]
  refine exists_congr fun g => forall₂_congr fun a b => imp_congr_right fun _ => ?_
  simp only [config_fst, hparam]
  rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ (mem_Ioi.1 hr0)]

/-- The colliding legs are a block from the anchor on, and some leg is outside. -/
theorem cyclicFaceWeight_block {k s₂ : ℕ} (hk : k + s₂ = s) (hs₂ : 0 < s₂)
    (hA : ∀ l, Sum.inr l ∈ F.A ↔ ((l - j : Fin s) : ℕ) < k) :
    F.cyclicFaceWeight c =
      (if StrictMono fun i : Fin k => F.legOffset c (blockEquiv j hk (Sum.inl i)) then 1 else 0) *
        cyclicWeight (s₂ + 1)
          (Fin.cons (c.1 j) fun i => c.1 (blockEquiv j hk (Sum.inr i))) := by
  have : NeZero s := NeZero.of_pos j.pos
  refine cyclicFaceWeight_eq hc ((eventually_bands hc ha).mono fun r hr => ?_)
  obtain ⟨hr0, hr⟩ := hr
  set θ := (F.config (Γ.curve u₀) r c).1
  set θ' : Fin (s₂ + 1) → ℝ := Fin.cons (c.1 j) fun i => c.1 (blockEquiv j hk (Sum.inr i))
  have hk0 : 0 < k := by simpa using (hA j).1 (by rw [← ha]; exact F.a_mem)
  have hl : ∀ i : Fin k, blockEquiv j hk (Sum.inl i) = Fin.castLE (by omega) i + j := fun i => by
    simp [blockEquiv, finCycle, Fin.castLE, Fin.castAdd, Fin.cast]
  have hrr : ∀ i : Fin s₂, blockEquiv j hk (Sum.inr i) = ⟨k + i, by omega⟩ + j := fun i => by
    simp [blockEquiv, finCycle, Fin.natAdd, Fin.cast]
  have hin : ∀ i : Fin s, (Sum.inr (i + j) ∈ F.A ↔ (i : ℕ) < k) := fun i => by
    rw [hA, add_sub_cancel_right]
  have hout : ∀ i : Fin s, k ≤ (i : ℕ) → offset θ j (i + j) = offset c.1 j (i + j) := fun i hi =>
    (hr _).2.2 fun hm => absurd ((hin i).1 (F.mem_moving.1 hm).1) (not_lt.2 hi)
  have hjm : Sum.inr j ∉ F.moving := ha ▸ F.anchor_not_moving
  have hθ0 : offset θ j j = 0 := offset_self θ j
  have hrest : IsCyclicOrder θ' ↔
      ∀ a b : Fin s, k ≤ (a : ℕ) → a < b → offset c.1 j (a + j) < offset c.1 j (b + j) := by
    have h0 : ∀ i, offset θ' 0 (Fin.succ i) = offset c.1 j (⟨k + i, by omega⟩ + j) := fun i => by
      rw [← hrr]
      simp [θ', offset]
    constructor
    · intro h a b ha' hab
      have hb' : (a : ℕ) < b := hab
      have := h 0 (Fin.succ ⟨a - k, by omega⟩) (Fin.succ ⟨b - k, by omega⟩) rfl
        (Fin.succ_lt_succ_iff.2 (Fin.mk_lt_mk.2 (by omega)))
      rw [h0, h0] at this
      simpa [Nat.add_sub_cancel' ha', Nat.add_sub_cancel' (ha'.trans hb'.le)] using this
    · intro h z a b hz hab
      obtain rfl : z = 0 := Fin.ext (by simpa using hz)
      obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hab)
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩
      · rw [offset_self, h0]
        refine lt_of_le_of_ne (offset_nonneg _ _ _) (offset_ne_zero_of_notMem hc ha ?_).symm
        simp [hin]
      · rw [h0, h0]
        exact h _ _ (by simp) (Fin.mk_lt_mk.2 (by
          have := Fin.succ_lt_succ_iff.1 hab
          simpa using this))
  have hiff : IsCyclicOrder θ ↔
      StrictMono (fun i : Fin k => F.legOffset c (blockEquiv j hk (Sum.inl i))) ∧
        IsCyclicOrder θ' := by
    rw [isCyclicOrder_iff_strictMono θ j, hrest]
    have hoff : ∀ i : Fin s, (i : ℕ) < k → i ≠ 0 → Sum.inr (i + j) ∈ F.moving := fun i hi hi0 =>
      (moving_leg_iff ha _).2 ⟨(hin i).2 hi, fun e => hi0 (add_eq_right.1 e)⟩
    constructor
    · intro h
      have hpos : ∀ i : Fin s, (i : ℕ) < k → i ≠ 0 → 0 < c.1 (i + j) ∧
          offset θ j (i + j) = r * c.1 (i + j) := by
        intro i hi hi0
        rcases lt_or_gt_of_ne (legOffset_ne_zero hc (hoff i hi hi0)) with hneg | hpos
        · have h1 := h (show i < ⟨k, by omega⟩ from hi)
          simp only [((hr _).2.1 (hoff i hi hi0) hneg).1, hout ⟨k, _⟩ le_rfl] at h1
          have hkA : Sum.inr (⟨k, by omega⟩ + j : Fin s) ∉ F.A := by simp [hin]
          linarith [((hr _).2.1 (hoff i hi hi0) hneg).2 _ hkA]
        · exact ⟨hpos, ((hr _).1 (hoff i hi hi0) hpos).1⟩
      have hval : ∀ i : Fin k, offset θ j (Fin.castLE (by omega) i + j) =
          r * F.legOffset c (blockEquiv j hk (Sum.inl i)) := fun i => by
        rw [hl]
        rcases eq_or_ne (Fin.castLE (show k ≤ s by omega) i) 0 with h0 | h0
        · rw [h0, zero_add, hθ0]
          simp [legOffset, hjm]
        · rw [(hpos _ i.isLt h0).2, legOffset, if_pos (hoff _ i.isLt h0)]
      refine ⟨fun a b hab => ?_, fun a b ha' hab => ?_⟩
      · have h1 := h (show Fin.castLE (show k ≤ s by omega) a < Fin.castLE (by omega) b from hab)
        simp only [hval] at h1
        exact (mul_lt_mul_iff_right₀ hr0).1 h1
      · have := h hab
        simp only [hout a ha', hout b (ha'.trans hab.le)] at this
        exact this
    · rintro ⟨hτ, hd⟩ a b hab
      have hab' : (a : ℕ) < b := hab
      have hval : ∀ i : Fin s, (hi : (i : ℕ) < k) →
          offset θ j (i + j) = r * F.legOffset c (blockEquiv j hk (Sum.inl ⟨i, hi⟩)) ∧
            ∀ x : Fin s, k ≤ (x : ℕ) → r * F.legOffset c (blockEquiv j hk (Sum.inl ⟨i, hi⟩)) <
              offset c.1 j (x + j) := by
        intro i hi
        rw [hl, show Fin.castLE (show k ≤ s by omega) ⟨i, hi⟩ = i from rfl]
        rcases eq_or_ne i 0 with rfl | h0
        · simp only [zero_add, hθ0, legOffset, if_neg hjm, mul_zero, true_and]
          exact fun x hx => lt_of_le_of_ne (offset_nonneg _ _ _)
            (offset_ne_zero_of_notMem hc ha (by simpa [hin] using hx)).symm
        have hm := hoff i hi h0
        have hpos : 0 < c.1 (i + j) := by
          have := hτ (show (⟨0, hk0⟩ : Fin k) < ⟨i, hi⟩ from
            Nat.pos_of_ne_zero fun e => h0 (Fin.ext e))
          simp only [hl, show Fin.castLE (show k ≤ s by omega) ⟨i, hi⟩ = i from rfl,
            show Fin.castLE (show k ≤ s by omega) ⟨0, hk0⟩ = 0 from rfl, zero_add, legOffset,
            if_neg hjm, if_pos hm] at this
          exact this
        simp only [legOffset, if_pos hm]
        exact ⟨((hr _).1 hm hpos).1, fun x hx => ((hr _).1 hm hpos).2 _ (by simpa [hin] using hx)⟩
      show offset θ j (a + j) < offset θ j (b + j)
      rcases lt_or_ge (a : ℕ) k with ha' | ha' <;> rcases lt_or_ge (b : ℕ) k with hb' | hb'
      · rw [(hval a ha').1, (hval b hb').1]
        exact mul_lt_mul_of_pos_left (hτ hab') hr0
      · rw [(hval a ha').1, hout b hb']
        exact (hval a ha').2 b hb'
      · omega
      · rw [hout a ha', hout b hb']
        exact hd a b ha' hab
  rw [cyclicWeight, cyclicWeight]
  by_cases h1 : StrictMono fun i : Fin k => F.legOffset c (blockEquiv j hk (Sum.inl i)) <;>
    by_cases h2 : IsCyclicOrder θ' <;> simp [hiff, h1, h2]

omit hc ha

/-- Two neighbouring legs that run together, among at least three. -/
theorem cyclicFaceWeight_legPair {m : ℕ} (hm : 1 ≤ m) {F : Face t (m + 2)} {q : Fin (m + 2)}
    (hA : ∀ l, Sum.inr l ∈ F.A ↔ l = q - 1 ∨ l = q) (ha : F.a = Sum.inr (q - 1))
    {c : Config t (m + 2)} (hc : c ∈ F.domain (Γ.curve u₀)) (l : Fin (m + 1)) :
    F.cyclicFaceWeight c = if 0 < c.1 q then
      cyclicWeight (m + 1) (fun i => c.1 ((legShift q l).symm i)) else 0 := by
  have hblock : ∀ a, Sum.inr a ∈ F.A ↔ ((a - (q - 1) : Fin (m + 2)) : ℕ) < 2 := fun a => by
    rw [hA, show a - (q - 1) = a - q + 1 by abel]
    obtain ⟨x, rfl⟩ : ∃ x, a = x + q - 1 := ⟨a - q + 1, by abel⟩
    rw [show x + q - 1 - q + 1 = x by abel, sub_left_inj, add_eq_right, sub_eq_iff_eq_add,
      add_comm q 1, add_left_inj]
    rcases eq_or_ne x 0 with rfl | h0
    · simp
    rcases eq_or_ne x 1 with rfl | h1
    · simp
    simp only [h0, h1, or_self, false_iff, not_lt]
    by_contra h
    have : (x : ℕ) = 0 ∨ (x : ℕ) = 1 := by omega
    rcases this with e | e
    · exact h0 (Fin.ext e)
    · exact h1 (Fin.ext (e.trans (by simp)))
  rw [cyclicFaceWeight_block hc ha (k := 2) (by omega) hm hblock]
  have hq : q - 1 ≠ q := sub_one_ne q
  have hmq : Sum.inr q ∈ F.moving := (moving_leg_iff ha _).2 ⟨(hA q).2 (Or.inr rfl), hq.symm⟩
  have hmq' : Sum.inr (q - 1) ∉ F.moving := ha ▸ F.anchor_not_moving
  have hstrict : StrictMono (fun i : Fin 2 =>
      F.legOffset c (blockEquiv (q - 1) (show 2 + m = m + 2 by omega) (Sum.inl i))) ↔
      0 < c.1 q := by
    rw [Fin.strictMono_iff_lt_succ, Fin.forall_fin_one]
    simp [blockEquiv, finCycle, legOffset, Fin.castAdd, Fin.castLE, Fin.cast, hmq, hmq']
  rw [ite_mul, one_mul, zero_mul]
  refine if_congr hstrict ?_ rfl
  refine cyclicWeight_congr ?_
  rw [← isCyclicOrder_rotate (fun i => c.1 ((legShift q l).symm i).1) l]
  refine Iff.of_eq (congrArg IsCyclicOrder (funext fun i => ?_))
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · show c.1 (q - 1) = c.1 ((legShift q l).symm (0 + l)).1
    rw [zero_add, (Equiv.symm_apply_eq _).2 (legShift_prev q l).symm]
  · simp only [Fin.cons_succ]
    refine congrArg c.1 ?_
    show _ = q + 1 + (Fin.succ i + l - (l + 1)).castSucc
    rw [show Fin.succ i + l - (l + 1) = Fin.castSucc i from
      sub_eq_iff_eq_add.2 (by rw [← Fin.coeSucc_eq_succ]; abel)]
    have h2 : blockEquiv (q - 1) (show 2 + m = m + 2 by omega) (Sum.inr i) =
        i.succ.succ + (q - 1) := by
      show finCycle (q - 1) _ = _
      rw [finCycle_apply]
      refine congrArg (· + (q - 1)) (Fin.ext ?_)
      simp
    rw [h2, show i.succ.succ = i.castSucc.castSucc + 1 + 1 by
      rw [Fin.coeSucc_eq_succ, Fin.succ_castSucc, Fin.coeSucc_eq_succ]]
    abel

end Face

end Jacobi.Invariance
