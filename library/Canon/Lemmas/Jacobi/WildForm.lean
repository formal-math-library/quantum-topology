/-
A function on the Hantzsche–Wendt manifold that is measurable on no open set.
-/
import Canon.Lemmas.Manifold.HantzscheWendt
import Canon.Manifold.ChartFrame
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# A form of top degree without an integral

The lines `t + ℤ / 2 + ℤ √2` and their reflections split the real line into classes; choosing a
representative in each class and the parity of the multiple of `√2` splits the line into a set
`half` and, up to a countable set, its translate by `√2`.  This set is measurable on no interval.
As it is invariant under `t ↦ -t` and `t ↦ t + 1/2`, its indicator, taken as a sign, is a function
of the first coordinate that descends to the Hantzsche–Wendt manifold, and gives there a form of
top degree on the configurations of one point whose coefficient is measurable on no open set.
-/

open MeasureTheory Set Module
open scoped Manifold ENNReal

noncomputable section

namespace Jacobi.WildForm

/-- Translates by halves of integers and multiples of `√2`. -/
def Translate (s t : ℝ) : Prop := ∃ p q : ℤ, t = s + p / 2 + q * √2

/-- The classes: translates of a point and of its negative. -/
def classes : Setoid ℝ where
  r s t := Translate s t ∨ Translate (-s) t
  iseqv := {
    refl := fun s => Or.inl ⟨0, 0, by simp⟩
    symm := by
      rintro s t (⟨p, q, h⟩ | ⟨p, q, h⟩)
      · exact Or.inl ⟨-p, -q, by push_cast; linarith⟩
      · exact Or.inr ⟨p, q, by linarith⟩
    trans := by
      rintro r s t (⟨p, q, h⟩ | ⟨p, q, h⟩) (⟨p', q', h'⟩ | ⟨p', q', h'⟩)
      · exact Or.inl ⟨p + p', q + q', by push_cast; linarith⟩
      · exact Or.inr ⟨p' - p, q' - q, by push_cast; linarith⟩
      · exact Or.inr ⟨p + p', q + q', by push_cast; linarith⟩
      · exact Or.inl ⟨p' - p, q' - q, by push_cast; linarith⟩ }

/-- The representative of a class. -/
def rep (t : ℝ) : ℝ := (Quotient.mk classes t).out

/-- A point is a translate of its representative or of the negative of the latter. -/
theorem exists_rep (t : ℝ) : Translate (rep t) t ∨ Translate (-rep t) t :=
  Quotient.exact (Quotient.out_eq (Quotient.mk classes t))

/-- Points of one class have one representative. -/
theorem rep_eq {s t : ℝ} (h : Translate s t ∨ Translate (-s) t) : rep t = rep s :=
  congrArg Quotient.out (Quotient.sound (s := classes) h).symm

/-- The points with an even multiple of `√2` over their representative or its negative. -/
def half : Set ℝ :=
  {t | ∃ p q : ℤ, Even q ∧ (t = rep t + p / 2 + q * √2 ∨ t = -rep t + p / 2 + q * √2)}

/-- The set is invariant under translation by halves of integers and even multiples of `√2`. -/
theorem add_mem_half {t : ℝ} (ht : t ∈ half) (a : ℤ) {b : ℤ} (hb : Even b) :
    t + a / 2 + b * √2 ∈ half := by
  obtain ⟨p, q, hq, h⟩ := ht
  have hr : rep (t + a / 2 + b * √2) = rep t := rep_eq (Or.inl ⟨a, b, rfl⟩)
  refine ⟨p + a, q + b, hq.add hb, ?_⟩
  rw [hr]
  push_cast
  rcases h with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The invariance as an equivalence. -/
theorem add_mem_half_iff (t : ℝ) (a : ℤ) {b : ℤ} (hb : Even b) :
    t + a / 2 + b * √2 ∈ half ↔ t ∈ half := by
  refine ⟨fun h => ?_, fun h => add_mem_half h a hb⟩
  have := add_mem_half h (-a) hb.neg
  push_cast at this
  convert this using 1
  ring

/-- The set is symmetric. -/
theorem neg_mem_half_iff (t : ℝ) : -t ∈ half ↔ t ∈ half := by
  suffices ∀ s, s ∈ half → -s ∈ half from ⟨fun h => by simpa using this _ h, this t⟩
  rintro s ⟨p, q, hq, h⟩
  have hr : rep (-s) = rep s := rep_eq (Or.inr ⟨0, 0, by simp⟩)
  refine ⟨-p, -q, hq.neg, ?_⟩
  rw [hr]
  push_cast
  rcases h with h | h
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

/-- A point or its translate by `√2` lies in the set. -/
theorem mem_half_or (t : ℝ) : t ∈ half ∨ t + √2 ∈ half := by
  have hr : rep (t + √2) = rep t := rep_eq (Or.inl ⟨0, 1, by simp⟩)
  rcases exists_rep t with ⟨p, q, h⟩ | ⟨p, q, h⟩ <;> rcases Int.even_or_odd q with hq | hq
  · exact Or.inl ⟨p, q, hq, Or.inl h⟩
  · exact Or.inr ⟨p, q + 1, hq.add_one, Or.inl (by rw [hr]; push_cast; linarith)⟩
  · exact Or.inl ⟨p, q, hq, Or.inr h⟩
  · exact Or.inr ⟨p, q + 1, hq.add_one, Or.inr (by rw [hr]; push_cast; linarith)⟩

/-- Only countably many points lie in the set with their translates by `√2`. -/
theorem countable_overlap : {t | t ∈ half ∧ t + √2 ∈ half}.Countable := by
  refine (countable_range fun a : ℤ × ℤ => (a.1 / 2 + a.2 * √2 : ℝ) / 2).mono ?_
  rintro t ⟨⟨p, q, hq, h⟩, p', q', hq', h'⟩
  rw [rep_eq (s := t) (Or.inl ⟨0, 1, by simp⟩)] at h'
  have key : ∀ P Q : ℤ, Odd Q → (P : ℝ) / 2 + Q * √2 ≠ 0 := fun P Q hQ h0 => by
    have hQ0 : Q ≠ 0 := fun e => by simp [e] at hQ
    have hQ' : (Q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hQ0
    refine irrational_sqrt_two ⟨-P / (2 * Q), ?_⟩
    push_cast
    field_simp
    linarith
  have hodd : Odd (q' - 1 - q) := by
    obtain ⟨a, rfl⟩ := hq
    obtain ⟨b, rfl⟩ := hq'
    exact ⟨b - a - 1, by ring⟩
  rcases h with h | h <;> rcases h' with h' | h'
  · exact absurd (by push_cast; linarith) (key (p' - p) _ hodd)
  · exact ⟨(p + p', q + q' - 1), by push_cast; linarith⟩
  · exact ⟨(p + p', q + q' - 1), by push_cast; linarith⟩
  · exact absurd (by push_cast; linarith) (key (p' - p) _ hodd)

/-- The translations of the invariance are dense. -/
theorem exists_shift_near (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℤ, Even b ∧ |s - (a / 2 + b * √2)| < ε := by
  have hd : Dense (AddSubgroup.closure {(1 / 2 : ℝ), 2 * √2} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.2
      (by
        rw [show (1 / 2 : ℝ) / (2 * √2) = (√2 * ((4 : ℚ) : ℝ))⁻¹ by push_cast; field_simp; ring]
        exact (irrational_sqrt_two.mul_ratCast (by norm_num)).inv)
  obtain ⟨d, hd1, hd2⟩ := hd.exists_dist_lt s hε
  obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.1 hd1
  refine ⟨m, 2 * n, even_two_mul n, ?_⟩
  rw [Real.dist_eq] at hd2
  convert hd2 using 2
  simp only [zsmul_eq_mul]
  push_cast
  ring

/-- A translation by an invariance preserves the measure of the part of the set in an interval. -/
theorem volume_half_shift (a b : ℝ) (p : ℤ) {q : ℤ} (hq : Even q) :
    volume (half ∩ Ioo (a + (p / 2 + q * √2)) (b + (p / 2 + q * √2))) =
      volume (half ∩ Ioo a b) := by
  set d : ℝ := p / 2 + q * √2
  rw [← measure_preimage_add_right volume d (half ∩ Ioo (a + d) (b + d))]
  congr 1
  ext t
  simp only [mem_inter_iff, mem_preimage, mem_Ioo, add_lt_add_iff_right]
  rw [show t + d = t + p / 2 + q * √2 from (add_assoc _ _ _).symm, add_mem_half_iff t p hq]

/-- The measure of the part of the set in an interval does not depend on its position. -/
theorem volume_half_translate_le (a b s : ℝ) :
    volume (half ∩ Ioo (a + s) (b + s)) ≤ volume (half ∩ Ioo a b) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨p, q, hq, hd⟩ := exists_shift_near s (ε := (ε : ℝ) / 4) (by positivity)
  rw [abs_lt] at hd
  set e : ℝ := (ε : ℝ) / 4
  have hsub : half ∩ Ioo (a + s) (b + s) ⊆
      half ∩ Ioo (a - e + (p / 2 + q * √2)) (b + e + (p / 2 + q * √2)) := by
    rintro t ⟨ht, h1, h2⟩
    exact ⟨ht, by linarith, by linarith⟩
  refine (measure_mono hsub).trans ((volume_half_shift _ _ p hq).le.trans ?_)
  have hcover : half ∩ Ioo (a - e) (b + e) ⊆
      half ∩ Ioo a b ∪ (Icc (a - e) a ∪ Icc b (b + e)) := by
    rintro t ⟨ht, h1, h2⟩
    rcases lt_or_ge a t with h | h
    · rcases lt_or_ge t b with h' | h'
      · exact Or.inl ⟨ht, h, h'⟩
      · exact Or.inr (Or.inr ⟨h', h2.le⟩)
    · exact Or.inr (Or.inl ⟨h1.le, h⟩)
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  refine (measure_union_le _ _).trans ?_
  rw [Real.volume_Icc, Real.volume_Icc, show a - (a - e) = e by ring, add_sub_cancel_left,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by simp only [e]; linarith [ε.coe_nonneg])

/-- The same with equality. -/
theorem volume_half_translate (a b s : ℝ) :
    volume (half ∩ Ioo (a + s) (b + s)) = volume (half ∩ Ioo a b) :=
  le_antisymm (volume_half_translate_le a b s)
    (by simpa using volume_half_translate_le (a + s) (b + s) (-s))

/-- The set is measurable on no interval. -/
theorem not_nullMeasurableSet_half {a b : ℝ} (hab : a < b) :
    ¬ NullMeasurableSet (half ∩ Ioo a b) := by
  intro h
  have hA : NullMeasurableSet half := by
    have heq : half = ⋃ (p : ℤ) (q : ℤ),
        (fun t : ℝ => t + ((p / 2 : ℝ) + ((2 * q : ℤ) : ℝ) * √2)) ⁻¹' (half ∩ Ioo a b) := by
      ext t
      simp only [mem_iUnion, mem_preimage, mem_inter_iff, mem_Ioo, ← add_assoc,
        add_mem_half_iff _ _ (even_two_mul _)]
      refine ⟨fun ht => ?_, fun ⟨_, _, ht, _⟩ => ht⟩
      obtain ⟨p, q, ⟨k, hk⟩, hd⟩ := exists_shift_near ((a + b) / 2 - t) (half_pos (sub_pos.2 hab))
      rw [abs_lt] at hd
      refine ⟨p, k, ht, ?_, ?_⟩ <;> rw [show 2 * k = q by omega] <;> linarith
    rw [heq]
    exact NullMeasurableSet.iUnion fun p => NullMeasurableSet.iUnion fun q =>
      h.preimage (measurePreserving_add_right volume _).quasiMeasurePreserving
  have hae : ((fun t : ℝ => t + √2) ⁻¹' half : Set ℝ) =ᵐ[volume] (halfᶜ : Set ℝ) := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [countable_overlap.ae_notMem volume] with t ht
    exact ⟨fun h1 h2 => ht ⟨h2, h1⟩, fun h1 => (mem_half_or t).resolve_left h1⟩
  have hval : ∀ x y : ℝ, volume (half ∩ Ioo x y) + volume (half ∩ Ioo x y) =
      ENNReal.ofReal (y - x) := fun x y => by
    have h2 : volume (halfᶜ ∩ Ioo x y) = volume (half ∩ Ioo x y) := by
      rw [← volume_half_translate x y √2,
        ← measure_preimage_add_right volume √2 (half ∩ Ioo (x + √2) (y + √2))]
      refine measure_congr ((hae.symm.inter (Filter.EventuallyEq.refl _ _)).trans ?_)
      refine Filter.EventuallyEq.of_eq ?_
      ext t
      simp
    rw [← Real.volume_Ioo, ← measure_inter_add_sdiff₀ (Ioo x y) hA, inter_comm (Ioo x y),
      sdiff_eq, inter_comm (Ioo x y), h2]
  have hμ : (volume.restrict half) + (volume.restrict half) = (volume : Measure ℝ) := by
    refine (Real.measure_ext_Ioo_rat (μ := (volume : Measure ℝ)) fun x y => ?_).symm
    rw [Measure.add_apply, Measure.restrict_apply measurableSet_Ioo, inter_comm, hval,
      Real.volume_Ioo]
  obtain ⟨S, -, hSm, hS⟩ := (hA.inter (measurableSet_Ioo (a := (0 : ℝ))
    (b := 1)).nullMeasurableSet).exists_measurable_superset_ae_eq
  have h1 := congrArg (fun μ : Measure ℝ => μ S) hμ
  rw [Measure.add_apply, Measure.restrict_apply hSm,
    measure_congr (hS.inter (Filter.EventuallyEq.refl _ half)), measure_congr hS,
    inter_right_comm, inter_self] at h1
  have h0 : volume (half ∩ Ioo (0 : ℝ) 1) = 0 := by
    rcases eq_or_ne (volume (half ∩ Ioo (0 : ℝ) 1)) ⊤ with hT | hT
    · exact absurd hT (measure_ne_top_of_subset inter_subset_right (by simp))
    · exact (ENNReal.add_left_inj hT).1 (h1.trans (zero_add _).symm)
  have h3 := hval 0 1
  simp [h0] at h3

/-- The sign that is `1` on the set and `-1` off it. -/
def sign (t : ℝ) : ℝ := open Classical in if t ∈ half then 1 else -1

/-- The space of configurations of one point in coordinates. -/
abbrev Coordinates : Type := Fin 1 → EuclideanSpace ℝ (Fin 3)

/-- A configuration of one point from its first coordinate and the two others. -/
def split : ℝ × (Fin 2 → ℝ) → Coordinates :=
  fun z _ => WithLp.toLp 2 (Fin.insertNth 0 z.1 z.2)

/-- The splitting of the coordinates preserves the volume. -/
theorem measurePreserving_split : MeasurePreserving split := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have h2 := PiLp.volume_preserving_toLp (Fin 3)
  have h3 := (volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin 3))).symm
  exact h3.comp (h2.comp h1)

/-- The splitting is onto and continuous. -/
theorem continuous_split : Continuous split :=
  continuous_pi fun _ => (PiLp.continuous_toLp 2 _).comp
    (Continuous.finInsertNth (A := fun _ : Fin 3 => ℝ) 0 continuous_fst continuous_snd)

/-- The splitting has every configuration as a value. -/
theorem split_surjective : Function.Surjective split := fun y =>
  ⟨(y 0 0, fun i => y 0 i.succ), funext fun v => by
    obtain rfl : v = 0 := Subsingleton.elim _ _
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [split, Fin.insertNth_zero']⟩

/-- The sign of the first coordinate, times a continuous function, is measurable on no non-empty
open set where that function does not vanish. -/
theorem not_aestronglyMeasurable {U : Set Coordinates} (hU : IsOpen U) (hne : U.Nonempty)
    {w : Coordinates → ℝ} (hw : ContinuousOn w U) (hw0 : ∀ y ∈ U, w y ≠ 0) :
    ¬ AEStronglyMeasurable (fun y => w y * sign (y 0 0)) (volume.restrict U) := by
  intro h
  have h1 : AEMeasurable (fun y : Coordinates => sign (y 0 0)) (volume.restrict U) := by
    refine (((hw.inv₀ hw0).aestronglyMeasurable hU.measurableSet).mul h).aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    exact inv_mul_cancel_left₀ (hw0 y hy) _
  have h2 : NullMeasurableSet ({y : Coordinates | y 0 0 ∈ half} ∩ U) := by
    have h3 : NullMeasurableSet ({y : Coordinates | y 0 0 ∈ half}) (volume.restrict U) := by
      convert h1.nullMeasurableSet_preimage (measurableSet_singleton (1 : ℝ)) using 1
      ext y
      by_cases hy : y 0 0 ∈ half <;> norm_num [sign, hy]
    exact (nullMeasurableSet_restrict hU.measurableSet.nullMeasurableSet).1 h3
  obtain ⟨y, hy⟩ := hne
  obtain ⟨z, rfl⟩ := split_surjective y
  obtain ⟨I, hI, J, hJ, hIJ⟩ := mem_nhds_prod_iff.1
    ((hU.preimage continuous_split).mem_nhds hy)
  obtain ⟨a, b, hab, hI'⟩ := mem_nhds_iff_exists_Ioo_subset.1 hI
  obtain ⟨O, hO', hOo, hzO⟩ := mem_nhds_iff.1 hJ
  have h4 : NullMeasurableSet ((half ∩ Ioo a b) ×ˢ O) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    convert (h2.preimage measurePreserving_split.quasiMeasurePreserving).inter
      (measurableSet_Ioo.prod hOo.measurableSet).nullMeasurableSet using 1
    ext ⟨t, u⟩
    simp only [mem_prod, mem_inter_iff, mem_preimage, mem_ofPred_eq, split, Fin.insertNth_zero']
    constructor
    · rintro ⟨⟨ht, htI⟩, hu⟩
      exact ⟨⟨by simpa using ht, hIJ (mk_mem_prod (hI' htI) (hO' hu))⟩, htI, hu⟩
    · rintro ⟨⟨ht, -⟩, htI, hu⟩
      exact ⟨⟨by simpa using ht, htI⟩, hu⟩
  exact not_nullMeasurableSet_half (hab.1.trans hab.2)
    (h4.left_of_prod (hOo.measure_pos volume ⟨_, hzO⟩).ne')

open _root_.Manifold

/-- The coefficient on the Hantzsche–Wendt manifold. -/
def coefficient (Q : HantzscheWendt) : ℝ := sign (HantzscheWendt.lift Q 0)

/-- The coefficient is the sign of the first coordinate. -/
theorem coefficient_proj (y : EuclideanSpace ℝ (Fin 3)) :
    coefficient (HantzscheWendt.proj y) = sign (y 0) := by
  set z := HantzscheWendt.lift (HantzscheWendt.proj y)
  have hn : ∀ s : ℝ, ∀ n : ℤ, sign (s + n / 2) = sign s := fun s n => by
    have := add_mem_half_iff s n (b := 0) Even.zero
    simp only [Int.cast_zero, zero_mul, add_zero] at this
    classical
    simp only [sign, this]
  have hneg : ∀ s : ℝ, sign (-s) = sign s := fun s => by
    classical
    simp only [sign, neg_mem_half_iff]
  change sign (z 0) = _
  rcases HantzscheWendt.proj_eq_proj_iff_exists.1
    (HantzscheWendt.proj_lift (HantzscheWendt.proj y)).symm with
    h | ⟨⟨n, h⟩, -⟩ | ⟨⟨n, h⟩, -⟩ | ⟨⟨n, h⟩, -⟩
  · obtain ⟨n, h⟩ := h 0
    rw [show z 0 = y 0 + ((2 * n : ℤ) : ℝ) / 2 by push_cast; linarith, hn]
  · rw [show z 0 = y 0 + ((2 * n + 1 : ℤ) : ℝ) / 2 by push_cast; linarith, hn]
  · rw [show z 0 = -y 0 + ((2 * n : ℤ) : ℝ) / 2 by push_cast; linarith, hn, hneg]
  · rw [show z 0 = -y 0 + ((2 * n + 1 : ℤ) : ℝ) / 2 by push_cast; linarith, hn, hneg]

/-- The form of top degree on the configurations of one point: its value on a frame is the
coefficient times the sign of the frame. -/
def form (x : Fin 1 → HantzscheWendt) (u : Fin 1 × Fin 3 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  coefficient (x 0) * Manifold.frameSign (HantzscheWendt.orientation.toFun (x 0))
    fun i => u (0, Fin.cast finrank_euclideanSpace_fin i)

end Jacobi.WildForm

end
