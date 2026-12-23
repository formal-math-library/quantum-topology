import Canon.Published2.BridgePresentation
import Mathlib.Topology.TietzeExtension

/-!
# The link of a bridge presentation is unique

Two links presented by the same bridge presentation differ by a homeomorphism of space that moves
every point along a vertical line.
-/

open unitInterval Set

namespace Published2.BridgePresentation

private noncomputable def stretch (a b y : ℝ) : ℝ := max (y - a) 0 + b * (min y a / a)

private theorem stretch_zero {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : stretch a b 0 = 0 := by
  simp [stretch, ha]

private theorem stretch_self {a b : ℝ} (h : a = 0 ↔ b = 0) : stretch a b a = b := by
  by_cases ha : a = 0
  · simp [stretch, ha, h.1 ha]
  · simp [stretch, div_self ha]

private theorem stretch_nonneg {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y) :
    0 ≤ stretch a b y :=
  add_nonneg (le_max_right _ _) (mul_nonneg hb (div_nonneg (le_min hy ha) ha))

private theorem stretch_stretch {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a = 0 ↔ b = 0)
    (hy : 0 ≤ y) : stretch b a (stretch a b y) = y := by
  by_cases h0 : a = 0
  · have hb0 := h.1 h0
    subst h0 hb0
    simp [stretch, hy]
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
  have hb' : 0 < b := lt_of_le_of_ne hb fun e => h0 (h.2 e.symm)
  rcases le_total y a with hya | hya
  · have e : stretch a b y = b * (y / a) := by
      rw [stretch, max_eq_right (sub_nonpos.2 hya), zero_add, min_eq_left hya]
    have hle : b * (y / a) ≤ b := mul_le_of_le_one_right hb ((div_le_one ha').2 hya)
    rw [e, stretch, max_eq_right (sub_nonpos.2 hle), zero_add, min_eq_left hle]
    field_simp
  · have e : stretch a b y = y - a + b := by
      rw [stretch, max_eq_left (sub_nonneg.2 hya), min_eq_right hya, div_self h0, mul_one]
    have hle : b ≤ y - a + b := by linarith
    rw [e, stretch, max_eq_left (sub_nonneg.2 hle), min_eq_right hle, div_self hb'.ne', mul_one]
    ring

private theorem continuous_stretch {X : Type*} [TopologicalSpace X] {a b y : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hy : Continuous y) (ha0 : ∀ x, 0 ≤ a x)
    (hb0 : ∀ x, 0 ≤ b x) (hy0 : ∀ x, 0 ≤ y x) (h : ∀ x, a x = 0 → b x = 0) :
    Continuous fun x => stretch (a x) (b x) (y x) := by
  refine ((hy.sub ha).max continuous_const).add (continuous_iff_continuousAt.2 fun x => ?_)
  by_cases hx : a x = 0
  · have hbx := h x hx
    have e : b x * (min (y x) (a x) / a x) = 0 := by rw [hbx, zero_mul]
    rw [ContinuousAt, e]
    refine squeeze_zero (fun z => ?_) (fun z => ?_) (hbx ▸ hb.continuousAt.tendsto)
    · exact mul_nonneg (hb0 z) (div_nonneg (le_min (hy0 z) (ha0 z)) (ha0 z))
    · exact mul_le_of_le_one_right (hb0 z) (div_le_one_of_le₀ (min_le_right _ _) (ha0 z))
  · exact hb.continuousAt.mul ((hy.min ha).continuousAt.div ha.continuousAt hx)

private noncomputable def shift (a b c d : ℂ → ℝ) (z : ℂ) (y : ℝ) : ℝ :=
  stretch (a z) (b z) (max y 0) - stretch (c z) (d z) (max (-y) 0)

private theorem shift_shift {a b c d : ℂ → ℝ} (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z)
    (hc : ∀ z, 0 ≤ c z) (hd : ∀ z, 0 ≤ d z) (hab : ∀ z, a z = 0 ↔ b z = 0)
    (hcd : ∀ z, c z = 0 ↔ d z = 0) (z : ℂ) (y : ℝ) :
    shift b a d c z (shift a b c d z y) = y := by
  rcases le_total 0 y with hy | hy
  · have e : shift a b c d z y = stretch (a z) (b z) y := by
      rw [shift, max_eq_left hy, max_eq_right (neg_nonpos.2 hy), stretch_zero (hc z), sub_zero]
    have h0 := stretch_nonneg (ha z) (hb z) hy
    rw [e, shift, max_eq_left h0, max_eq_right (neg_nonpos.2 h0), stretch_zero (hd z), sub_zero,
      stretch_stretch (ha z) (hb z) (hab z) hy]
  · have hy' := neg_nonneg.2 hy
    have e : shift a b c d z y = -stretch (c z) (d z) (-y) := by
      rw [shift, max_eq_right hy, max_eq_left hy', stretch_zero (ha z), zero_sub]
    have h0 := stretch_nonneg (hc z) (hd z) hy'
    rw [e, shift, max_eq_right (neg_nonpos.2 h0), neg_neg, max_eq_left h0, stretch_zero (hb z),
      zero_sub, stretch_stretch (hc z) (hd z) (hcd z) hy', neg_neg]

/-- Positive functions on arcs of the plane that vanish at most at the ends extend to the plane. -/
private theorem exists_extension {n : ℕ} [NeZero n] {f : Fin n → I → ℂ}
    (hf : ∀ i, Continuous (f i)) (hinj : Function.Injective fun p : Fin n × I => f p.1 p.2)
    {h : Fin n → I → ℝ} (hh : ∀ i, Continuous (h i)) (h0 : ∀ i t, 0 ≤ h i t) :
    ∃ a : ℂ → ℝ, Continuous a ∧ (∀ z, 0 ≤ a z) ∧ (∀ i t, a (f i t) = h i t) ∧
      ∀ z, a z = 0 → ∃ i t, z = f i t ∧ h i t = 0 := by
  have hc : Continuous fun p : Fin n × I => f p.1 p.2 := continuous_prod_of_discrete_left.2 hf
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension (hc.isClosedEmbedding hinj)
    ⟨fun p : Fin n × I => h p.1 p.2, continuous_prod_of_discrete_left.2 hh⟩
  have hg' (i : Fin n) (t : I) : g (f i t) = h i t := DFunLike.congr_fun hg (i, t)
  have hcl : IsClosed (range fun p : Fin n × I => f p.1 p.2) :=
    (hc.isClosedEmbedding hinj).isClosed_range
  refine ⟨fun z => |g z| + Metric.infDist z (range fun p : Fin n × I => f p.1 p.2),
    (g.continuous.abs).add (Metric.continuous_infDist_pt _),
    fun z => add_nonneg (abs_nonneg _) Metric.infDist_nonneg, fun i t => ?_, fun z hz => ?_⟩
  · beta_reduce
    have hm : f i t ∈ range fun p : Fin n × I => f p.1 p.2 := ⟨(i, t), rfl⟩
    rw [hg', abs_of_nonneg (h0 i t), Metric.infDist_zero_of_mem hm, add_zero]
  · obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) Metric.infDist_nonneg).1 hz
    obtain ⟨⟨i, t⟩, rfl⟩ := (hcl.mem_iff_infDist_zero (range_nonempty _)).2 h2
    exact ⟨i, t, rfl, (hg' i t).symm.trans (abs_eq_zero.1 h1)⟩

private theorem eq_zero_of_ends {h h' : I → ℝ} (h0 : h' 0 = 0) (h1 : h' 1 = 0)
    (hpos : ∀ t ∈ Ioo 0 1, 0 < h t) {t : I} (ht : h t = 0) : h' t = 0 := by
  rcases (unitInterval.nonneg' (t := t)).eq_or_lt with rfl | e
  · exact h0
  rcases (unitInterval.le_one' (t := t)).eq_or_lt with rfl | e'
  · exact h1
  · exact absurd ht (hpos t ⟨e, e'⟩).ne'

private theorem nonneg_of_ends {h : I → ℝ} (h0 : h 0 = 0) (h1 : h 1 = 0)
    (hpos : ∀ t ∈ Ioo 0 1, 0 < h t) (t : I) : 0 ≤ h t := by
  rcases (unitInterval.nonneg' (t := t)).eq_or_lt with rfl | e
  · exact h0.ge
  rcases (unitInterval.le_one' (t := t)).eq_or_lt with rfl | e'
  · exact h1.ge
  · exact (hpos t ⟨e, e'⟩).le

/-- Two links presented by the same bridge presentation differ by a homeomorphism of space that
moves every point along a vertical line. -/
theorem Presents.exists_homeomorph {n : ℕ} {D : BridgePresentation n}
    {L L' : Set (EuclideanSpace ℝ (Fin 3))} (hL : D.Presents L) (hL' : D.Presents L') :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      (∀ p, Φ p 0 = p 0 ∧ Φ p 1 = p 1) ∧ Φ '' L = L' := by
  obtain ⟨h, g, hc, he, hp, rfl⟩ := hL
  obtain ⟨h', g', hc', he', hp', rfl⟩ := hL'
  rcases n with - | n
  · exact ⟨Homeomorph.refl _, fun p => ⟨rfl, rfl⟩, by simp⟩
  have hh := fun i => nonneg_of_ends (he i).1 (he i).2.1 fun t ht => (hp i t ht).1
  have hh' := fun i => nonneg_of_ends (he' i).1 (he' i).2.1 fun t ht => (hp' i t ht).1
  have hg := fun i => nonneg_of_ends (h := fun t => -g i t) (neg_eq_zero.2 (he i).2.2.1)
    (neg_eq_zero.2 (he i).2.2.2) fun t ht => neg_pos.2 (hp i t ht).2
  have hg' := fun i => nonneg_of_ends (h := fun t => -g' i t) (neg_eq_zero.2 (he' i).2.2.1)
    (neg_eq_zero.2 (he' i).2.2.2) fun t ht => neg_pos.2 (hp' i t ht).2
  obtain ⟨a, ha, ha0, hah, haz⟩ := exists_extension D.continuous_over D.injective_over
    (fun i => (hc i).1) hh
  obtain ⟨b, hb, hb0, hbh, hbz⟩ := exists_extension D.continuous_over D.injective_over
    (fun i => (hc' i).1) hh'
  obtain ⟨c, hcc, hc0, hcg, hcz⟩ := exists_extension (h := fun i t => -g i t)
    D.continuous_under D.injective_under (fun i => (hc i).2.neg) hg
  obtain ⟨d, hd, hd0, hdg, hdz⟩ := exists_extension (h := fun i t => -g' i t)
    D.continuous_under D.injective_under (fun i => (hc' i).2.neg) hg'
  have hab (z : ℂ) : a z = 0 ↔ b z = 0 := by
    constructor <;> intro hz
    · obtain ⟨i, t, rfl, ht⟩ := haz z hz
      rw [hbh]
      exact eq_zero_of_ends (he' i).1 (he' i).2.1 (fun t ht => (hp i t ht).1) ht
    · obtain ⟨i, t, rfl, ht⟩ := hbz z hz
      rw [hah]
      exact eq_zero_of_ends (he i).1 (he i).2.1 (fun t ht => (hp' i t ht).1) ht
  have hcd (z : ℂ) : c z = 0 ↔ d z = 0 := by
    constructor <;> intro hz
    · obtain ⟨i, t, rfl, ht⟩ := hcz z hz
      rw [hdg]
      exact eq_zero_of_ends (h' := fun t => -g' i t) (neg_eq_zero.2 (he' i).2.2.1)
        (neg_eq_zero.2 (he' i).2.2.2) (fun t ht => neg_pos.2 (hp i t ht).2) ht
    · obtain ⟨i, t, rfl, ht⟩ := hdz z hz
      rw [hcg]
      exact eq_zero_of_ends (h' := fun t => -g i t) (neg_eq_zero.2 (he i).2.2.1)
        (neg_eq_zero.2 (he i).2.2.2) (fun t ht => neg_pos.2 (hp' i t ht).2) ht
  have hcont {a b c d : ℂ → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
      (hd : Continuous d) (ha0 : ∀ z, 0 ≤ a z) (hb0 : ∀ z, 0 ≤ b z) (hc0 : ∀ z, 0 ≤ c z)
      (hd0 : ∀ z, 0 ≤ d z) (hab : ∀ z, a z = 0 ↔ b z = 0) (hcd : ∀ z, c z = 0 ↔ d z = 0) :
      Continuous fun p : EuclideanSpace ℝ (Fin 3) =>
        !₂[p 0, p 1, shift a b c d ⟨p 0, p 1⟩ (p 2)] := by
    have hp (i : Fin 3) : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p i :=
      PiLp.continuous_apply 2 _ i
    have hz : Continuous fun p : EuclideanSpace ℝ (Fin 3) => (⟨p 0, p 1⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp ((hp 0).prodMk (hp 1))
    have hs := (continuous_stretch (ha.comp hz) (hb.comp hz) ((hp 2).max continuous_const)
      (fun _ => ha0 _) (fun _ => hb0 _) (fun _ => le_max_right _ _) fun _ => (hab _).1).sub
      (continuous_stretch (hc.comp hz) (hd.comp hz) ((hp 2).neg.max continuous_const)
      (fun _ => hc0 _) (fun _ => hd0 _) (fun _ => le_max_right _ _) fun _ => (hcd _).1)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    exacts [hp 0, hp 1, hs]
  let Φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun p => !₂[p 0, p 1, shift a b c d ⟨p 0, p 1⟩ (p 2)]
      invFun := fun p => !₂[p 0, p 1, shift b a d c ⟨p 0, p 1⟩ (p 2)]
      left_inv := fun p => by
        change !₂[p 0, p 1, shift b a d c ⟨p 0, p 1⟩ (shift a b c d ⟨p 0, p 1⟩ (p 2))] = p
        rw [shift_shift ha0 hb0 hc0 hd0 hab hcd]
        ext i
        fin_cases i <;> rfl
      right_inv := fun p => by
        change !₂[p 0, p 1, shift a b c d ⟨p 0, p 1⟩ (shift b a d c ⟨p 0, p 1⟩ (p 2))] = p
        rw [shift_shift hb0 ha0 hd0 hc0 (fun z => (hab z).symm) fun z => (hcd z).symm]
        ext i
        fin_cases i <;> rfl
      continuous_toFun := hcont ha hb hcc hd ha0 hb0 hc0 hd0 hab hcd
      continuous_invFun := hcont hb ha hd hcc hb0 ha0 hd0 hc0 (fun z => (hab z).symm)
        fun z => (hcd z).symm }
  have key1 (i : Fin (n + 1)) (t : I) : Φ !₂[(D.over i t).re, (D.over i t).im, h i t] =
      !₂[(D.over i t).re, (D.over i t).im, h' i t] := by
    change !₂[(D.over i t).re, (D.over i t).im, shift a b c d (D.over i t) (h i t)] = _
    rw [shift, max_eq_left (hh i t), max_eq_right (neg_nonpos.2 (hh i t)), stretch_zero (hc0 _),
      sub_zero, ← hah, stretch_self (hab _), hbh]
  have key2 (i : Fin (n + 1)) (t : I) : Φ !₂[(D.under i t).re, (D.under i t).im, g i t] =
      !₂[(D.under i t).re, (D.under i t).im, g' i t] := by
    change !₂[(D.under i t).re, (D.under i t).im, shift a b c d (D.under i t) (g i t)] = _
    rw [shift, max_eq_right (neg_nonneg.1 (hg i t)), max_eq_left (hg i t), stretch_zero (ha0 _),
      zero_sub, ← hcg, stretch_self (hcd _), hdg]
    simp
  refine ⟨Φ, fun p => ⟨rfl, rfl⟩, ?_⟩
  ext q
  constructor
  · rintro ⟨_, ⟨i, t, rfl | rfl⟩, rfl⟩
    · exact ⟨i, t, .inl (key1 i t)⟩
    · exact ⟨i, t, .inr (key2 i t)⟩
  · rintro ⟨i, t, rfl | rfl⟩
    · exact ⟨_, ⟨i, t, .inl rfl⟩, key1 i t⟩
    · exact ⟨_, ⟨i, t, .inr rfl⟩, key2 i t⟩

end Published2.BridgePresentation
