/-
One random line between two lines: the change of its density times a function with rates.
-/
import Canon.Lemmas.Jacobi.Strands.Sweep.Plane

/-!
# One line between two lines

While a line lies strictly between the lines `l` and `c`, its density is multiplied by a function
`H` with given rates.  For almost every line the product changes by the crossings of `l` and of
`c`, by the jumps of the density inside, and by the rates of `H`.

## Main definitions

* `Jacobi.Strands.Sweep.Field.inside`: the indicator of lying between the lines.
* `Jacobi.Strands.Sweep.Field.IsGeneric`: a line without the exceptional coincidences.

## Main results

* `Jacobi.Strands.Sweep.Field.IsFlat.ae_isGeneric`
* `Jacobi.Strands.Sweep.Field.IsFlat.ae_crossWeight_eq_zero`
* `Jacobi.Strands.Sweep.Field.IsGeneric.sub_eq`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set


noncomputable section

namespace Jacobi.Strands.Sweep

theorem lineAt_sub (l l' : ℝ × ℝ) (t : ℝ) : lineAt (l - l') t = lineAt l t - lineAt l' t := by
  simp only [lineAt, Prod.fst_sub, Prod.snd_sub]
  ring

/-- An affine function that is not negative on an interval and not zero at both ends of it is
positive inside. -/
theorem lineAt_lt_of_le {l c : ℝ × ℝ} {x y : ℝ}
    (hle : ∀ t ∈ Icc x y, lineAt l t ≤ lineAt c t)
    (hne : lineAt l x < lineAt c x ∨ lineAt l y < lineAt c y) {t : ℝ} (ht : t ∈ Ioo x y) :
    lineAt l t < lineAt c t := by
  have h1 := hle x (left_mem_Icc.2 (ht.1.trans ht.2).le)
  have h2 := hle y (right_mem_Icc.2 (ht.1.trans ht.2).le)
  have a1 : 0 < t - x := sub_pos.2 ht.1
  have a2 : 0 < y - t := sub_pos.2 ht.2
  simp only [lineAt] at h1 h2 hne ⊢
  rcases hne with h | h
  · nlinarith [mul_lt_mul_of_pos_left h a2, mul_le_mul_of_nonneg_left h2 a1.le]
  · nlinarith [mul_le_mul_of_nonneg_left h1 a2.le, mul_lt_mul_of_pos_left h a1]

/-- An affine function between two values at the ends of an interval is between them inside. -/
theorem lineAt_le_of_le {l c : ℝ × ℝ} {z w : ℝ} (h1 : lineAt l z ≤ lineAt c z)
    (h2 : lineAt l w ≤ lineAt c w) {t : ℝ} (ht : t ∈ Icc z w) : lineAt l t ≤ lineAt c t := by
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with e | e
  · have : t = z := le_antisymm (ht.2.trans e.ge) ht.1
    rwa [this]
  · simp only [lineAt] at h1 h2 ⊢
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht.2),
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 ht.1)]

theorem StepOn.sub_eq {ι : Type*} {T : Set ℝ} {g : ℝ → ℝ} {s : Finset ι} {e d : ι → ℝ}
    (h : StepOn T g s e d) {x y : ℝ} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≤ y) :
    g y - g x = ∑ j ∈ s, if e j ∈ Ioc x y then d j else 0 := by
  obtain ⟨c, h⟩ := h
  rw [h x hx, h y hy, stepSum, stepSum, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : e j ≤ x
  · simp [h1, h1.trans hxy, not_lt.2 h1]
  · simp [h1, lt_of_not_ge h1, mem_Ioc]

namespace Field

variable {ι A : Type*} {X : ι → Type*} {F : Field ι X A}

/-- Whether the line is strictly between `l` and `c`. -/
def inside (F : Field ι X A) (l c : ℝ × ℝ) (i : ι) (u : X i) (t : ℝ) : ℝ :=
  if F.param i t u ∈ Ioo (lineAt l t) (lineAt c t) then 1 else 0

theorem param_mem_of_inside_ne_zero {l c : ℝ × ℝ} {i : ι} {u : X i} {t : ℝ}
    (h : F.inside l c i u t ≠ 0) : F.param i t u ∈ Ioo (lineAt l t) (lineAt c t) :=
  by_contra fun h' => h (if_neg h')

/-- A line with a step density that has no jump at the ends and on the two lines, and vanishes
where it meets one of the lines at an end. -/
structure IsGeneric (F : Field ι X A) (U : Set (ℝ × ℝ)) (l c : ℝ × ℝ) (x y : ℝ) (i : ι)
    (u : X i) : Prop where
  step : StepOn {t | F.point i t u ∈ U ∧ ∀ j, F.size i u j ≠ 0 → F.time i u j ≠ t}
    (fun t => F.density i t u) Finset.univ (F.time i u) (F.size i u)
  endpoint : ∀ t, t = x ∨ t = y → F.param i t u = lineAt l t ∨ F.param i t u = lineAt c t →
    F.density i t u = 0
  jump : ∀ j, F.size i u j ≠ 0 → F.point i (F.time i u j) u ∈ U →
    F.time i u j ≠ x ∧ F.time i u j ≠ y ∧
      F.param i (F.time i u j) u ≠ lineAt l (F.time i u j) ∧
      F.param i (F.time i u j) u ≠ lineAt c (F.time i u j)

variable [∀ i, MeasureSpace (X i)] [Ring A] [Algebra ℝ A] [Fintype ι] {U : Set (ℝ × ℝ)} {D : ℕ}

theorem IsFlat.ae_isGeneric (h : F.IsFlat U D) (l c : ℝ × ℝ) (x y : ℝ) (i : ι) :
    ∀ᵐ u, F.IsGeneric U l c x y i u := by
  filter_upwards [h.step i, h.level i x (lineAt l x), h.level i x (lineAt c x),
    h.level i y (lineAt l y), h.level i y (lineAt c y), h.jump_line i 0 1 (-x) (by simp),
    h.jump_line i 0 1 (-y) (by simp), h.jump_line i 1 (-l.2) (-l.1) (by simp),
    h.jump_line i 1 (-c.2) (-c.1) (by simp)] with u hs a1 a2 a3 a4 b1 b2 b3 b4
  refine ⟨hs, ?_, fun j hj hU => ?_⟩
  · rintro t (rfl | rfl) (e | e)
    exacts [a1 e, a2 e, a3 e, a4 e]
  · have c1 := b1 j hj hU
    have c2 := b2 j hj hU
    have c3 := b3 j hj hU
    have c4 := b4 j hj hU
    refine ⟨fun e => c1 (by rw [e]; ring), fun e => c2 (by rw [e]; ring),
      fun e => c3 (by rw [e]; simp only [lineAt]; ring),
      fun e => c4 (by rw [e]; simp only [lineAt]; ring)⟩

/-- The density where a line is crossed at a given level is almost always zero. -/
theorem IsFlat.ae_crossWeight_eq_zero (h : F.IsFlat U D) (l : ℝ × ℝ) (k : ι) (b : ℝ) :
    ∀ᵐ u, F.crossTime l k u = b → F.crossWeight l k u = 0 := by
  filter_upwards [h.level k b (lineAt l b)] with u hu e
  by_cases hp : (F.line k u).2 = l.2
  · simp [crossWeight, hp]
  · have := F.lineAt_crossTime l k u hp
    rw [e] at this
    rw [crossWeight, e, hu this, mul_zero]

variable {l c : ℝ × ℝ} {x y : ℝ} {i : ι} {u : X i}

omit [∀ i, MeasureSpace (X i)] [Ring A] [Algebra ℝ A] [Fintype ι] in
/-- **The change of the product along one line.** -/
theorem IsGeneric.sub_eq (hu : F.IsGeneric U l c x y i u) (hxy : x < y)
    (hle : ∀ t ∈ Icc x y, lineAt l t ≤ lineAt c t)
    (hlt : lineAt l x < lineAt c x ∨ lineAt l y < lineAt c y)
    (hU : ∀ t ∈ Icc x y, ∀ p ∈ Icc (lineAt l t) (lineAt c t), (p, t) ∈ U)
    {κ : Type*} [Fintype κ] {Y : κ → Type*} [∀ k, MeasurableSpace (Y k)]
    {μ : ∀ k, Measure (Y k)} {τ G : ∀ k, Y k → ℝ} (hτ : ∀ k, Measurable (τ k))
    (hG : ∀ k, Integrable (G k) (μ k))
    (hsep : ∀ k b, ∀ᵐ z ∂μ k, τ k z = b → G k z = 0) {H : ℝ → ℝ}
    (hH : ∀ z w, x ≤ z → z ≤ w → w ≤ y →
      F.param i z u ∈ Icc (lineAt l z) (lineAt c z) →
      F.param i w u ∈ Icc (lineAt l w) (lineAt c w) →
        H w - H z = ∑ k, ∫ q, (τ k ⁻¹' Ioc z w).indicator (G k) q ∂μ k) :
    F.inside l c i u y * F.density i y u * H y - F.inside l c i u x * F.density i x u * H x =
      (if F.crossTime l i u ∈ Ioc x y ∧ lineAt l (F.crossTime l i u) < lineAt c (F.crossTime l i u)
        then -F.crossWeight l i u * H (F.crossTime l i u) else 0) +
      (if F.crossTime c i u ∈ Ioc x y ∧ lineAt l (F.crossTime c i u) < lineAt c (F.crossTime c i u)
        then F.crossWeight c i u * H (F.crossTime c i u) else 0) +
      (∑ j, if F.time i u j ∈ Ioc x y then
        F.size i u j * F.inside l c i u (F.time i u j) * H (F.time i u j) else 0) +
      ∑ k, ∫ q, (τ k ⁻¹' Ioc x y).indicator
        (fun q => F.inside l c i u (τ k q) * F.density i (τ k q) u * G k q) q ∂μ k := by
  set π : ℝ × ℝ := F.line i u with hπ
  set g : ℝ → ℝ := fun t => F.density i t u with hg
  set χ : ℝ → ℝ := F.inside l c i u with hχ
  have hparam : ∀ t, F.param i t u = lineAt π t := fun _ => rfl
  set a : ℝ → ℝ := fun t => if 0 < lineAt (π - l) t then 1 else 0 with ha
  set b : ℝ → ℝ := fun t => if 0 < lineAt (c - π) t then 1 else 0 with hb
  have hab : ∀ t, a t * b t = χ t := fun t => by
    simp only [ha, hb, hχ, inside, lineAt_sub, sub_pos, mem_Ioo, hparam, ← ite_and, mul_ite,
      mul_one, mul_zero]
    split_ifs <;> grind
  set tl : ℝ := F.crossTime l i u with htl
  set tc : ℝ := F.crossTime c i u with htc
  have etl : -(π - l).1 / (π - l).2 = tl := by
    simp [htl, crossTime, hπ]
  have etc : -(c - π).1 / (c - π).2 = tc := by
    simp only [htc, crossTime, ← hπ, Prod.fst_sub, Prod.snd_sub]
    rw [← neg_div_neg_eq]
    simp
  have htl_eq : π.2 ≠ l.2 → lineAt π tl = lineAt l tl := F.lineAt_crossTime l i u
  have htc_eq : π.2 ≠ c.2 → lineAt π tc = lineAt c tc := F.lineAt_crossTime c i u
  -- the indicator of lying between
  set Ta : Set ℝ := {t | t ∈ Icc x y ∧ ((π - l).2 = 0 ∨ tl ≠ t)} with hTa
  set Tb : Set ℝ := {t | t ∈ Icc x y ∧ ((c - π).2 = 0 ∨ tc ≠ t)} with hTb
  have sa : StepOn Ta a ((Finset.univ : Finset Unit).filter fun _ => tl ∈ Ioo x y) (fun _ => tl)
      (fun _ => Real.sign (π - l).2) := by
    have := (stepOn_affine_pos (π - l).1 (π - l).2).restrict (T := Ta) (x := x) (y := y)
      (fun t ht => by rw [etl]; exact ht.2) (fun t ht => ht.1) fun t ht _ _ hd => by
        rw [etl]
        exact ht.2.resolve_left fun e => hd (by rw [e, Real.sign_zero])
    rw [← etl]
    exact this
  have sb : StepOn Tb b ((Finset.univ : Finset Unit).filter fun _ => tc ∈ Ioo x y) (fun _ => tc)
      (fun _ => Real.sign (c - π).2) := by
    have := (stepOn_affine_pos (c - π).1 (c - π).2).restrict (T := Tb) (x := x) (y := y)
      (fun t ht => by rw [etc]; exact ht.2) (fun t ht => ht.1) fun t ht _ _ hd => by
        rw [etc]
        exact ht.2.resolve_left fun e => hd (by rw [e, Real.sign_zero])
    rw [← etc]
    exact this
  have hinner : ∀ t ∈ Ioo x y, lineAt l t < lineAt c t := fun t => lineAt_lt_of_le hle hlt
  have hcoin : ∀ t ∈ Ioo x y, π.2 ≠ l.2 → π.2 ≠ c.2 → ¬(tl = t ∧ tc = t) := by
    rintro t ht h1 h2 ⟨e1, e2⟩
    have := htl_eq h1
    have := htc_eq h2
    rw [e1] at *
    rw [e2] at *
    exact absurd (hinner t ht) (by linarith)
  have hl0 : (π - l).2 ≠ 0 ↔ π.2 ≠ l.2 := by simp [sub_eq_zero]
  have hc0 : (c - π).2 ≠ 0 ↔ π.2 ≠ c.2 := by rw [Prod.snd_sub, sub_ne_zero, ne_comm]
  have hsign : ∀ r : ℝ, Real.sign r ≠ 0 → r ≠ 0 := fun r hr e => hr (by rw [e, Real.sign_zero])
  have sχ : StepOn (Ta ∩ Tb) χ
      (((Finset.univ : Finset Unit).filter fun _ => tl ∈ Ioo x y).disjSum
        ((Finset.univ : Finset Unit).filter fun _ => tc ∈ Ioo x y))
      (Sum.elim (fun _ => tl) fun _ => tc)
      (Sum.elim (fun _ => Real.sign (π - l).2 * b tl)
        fun _ => a tc * Real.sign (c - π).2) := by
    have := sa.mul sb (T := Ta ∩ Tb) (fun i hi j hj hd hw e => hcoin tl (Finset.mem_filter.1 hi).2
        (hl0.1 (hsign _ hd)) (hc0.1 (hsign _ hw)) ⟨rfl, e.symm⟩)
      (fun t ht => Or.inl ⟨ht.1, ht.2⟩)
      (fun i hi hd => ⟨Ioo_subset_Icc_self (Finset.mem_filter.1 hi).2, by
        by_cases h0 : (c - π).2 = 0
        · exact Or.inl h0
        · exact Or.inr fun e => hcoin tl (Finset.mem_filter.1 hi).2 (hl0.1 (hsign _ hd))
            (hc0.1 h0) ⟨rfl, e⟩⟩)
      fun j hj hw => ⟨Ioo_subset_Icc_self (Finset.mem_filter.1 hj).2, by
        by_cases h0 : (π - l).2 = 0
        · exact Or.inl h0
        · exact Or.inr fun e => hcoin tc (Finset.mem_filter.1 hj).2 (hl0.1 h0)
            (hc0.1 (hsign _ hw)) ⟨e, rfl⟩⟩
    rw [show χ = fun t => a t * b t from funext fun t => (hab t).symm]
    exact this
  -- the density
  set S : Set ℝ := {t | t ∈ Icc x y ∧ F.point i t u ∈ U ∧
    ∀ j, F.size i u j ≠ 0 → F.time i u j ≠ t} with hS
  have sg : StepOn S g (Finset.univ.filter fun j => F.time i u j ∈ Ioo x y) (F.time i u)
      (F.size i u) :=
    hu.step.restrict (fun t ht => ht.2) (fun t ht => ht.1) fun t ht j _ hd => ht.2.2 j hd
  have hregion : ∀ t ∈ Icc x y, lineAt π t ∈ Icc (lineAt l t) (lineAt c t) →
      F.point i t u ∈ U := fun t ht hp => hU t ht _ hp
  have hjump : ∀ t ∈ Icc x y, lineAt π t ∈ Icc (lineAt l t) (lineAt c t) →
      (t = x ∨ t = y ∨ lineAt π t = lineAt l t ∨ lineAt π t = lineAt c t) → t ∈ S := by
    intro t ht hp hcase
    refine ⟨ht, hregion t ht hp, fun j hj e => ?_⟩
    obtain ⟨n1, n2, n3, n4⟩ := hu.jump j hj (by rw [e]; exact hregion t ht hp)
    rw [e] at n1 n2 n3 n4
    rcases hcase with h | h | h | h
    exacts [n1 h, n2 h, n3 h, n4 h]
  have hend : ∀ t, t = x ∨ t = y → t ∈ Ta ∩ Tb ∧ t ∈ S ∨
      t ∈ Ta ∩ Tb ∧ χ t = 0 ∨ t ∈ S ∧ g t = 0 := by
    intro t ht
    have htI : t ∈ Icc x y := by rcases ht with rfl | rfl <;> simp [hxy.le]
    have hcross : lineAt π t = lineAt l t ∨ lineAt π t = lineAt c t → t ∈ S ∧ g t = 0 := by
      intro e
      refine ⟨hjump t htI ?_ (Or.inr (Or.inr e)), hu.endpoint t ht e⟩
      rcases e with e | e <;> rw [e]
      exacts [left_mem_Icc.2 (hle t htI), right_mem_Icc.2 (hle t htI)]
    by_cases hA : t ∈ Ta ∩ Tb
    · by_cases h0 : χ t = 0
      · exact Or.inr (Or.inl ⟨hA, h0⟩)
      · exact Or.inl ⟨hA, hjump t htI (Ioo_subset_Icc_self (param_mem_of_inside_ne_zero h0))
          (by tauto)⟩
    · refine Or.inr (Or.inr (hcross ?_))
      simp only [hTa, hTb, mem_inter_iff, mem_ofPred_eq, htI, true_and, not_and_or, not_or] at hA
      rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [not_ne_iff] at h2
        exact Or.inl (h2 ▸ htl_eq (hl0.1 h1))
      · rw [not_ne_iff] at h2
        exact Or.inr (h2 ▸ htc_eq (hc0.1 h1))
  set T : Set ℝ := {t | t ∈ Ta ∩ Tb ∧ t ∈ S ∨ t ∈ Ta ∩ Tb ∧ χ t = 0 ∨ t ∈ S ∧ g t = 0} with hT
  have hmemTb : ∀ t ∈ Ioo x y, lineAt π t = lineAt l t → t ∈ Tb := fun t ht e =>
    ⟨Ioo_subset_Icc_self ht, by
      by_cases h0 : (c - π).2 = 0
      · exact Or.inl h0
      · exact Or.inr fun e' => absurd (hinner t ht) (by rw [← e, ← e', htc_eq (hc0.1 h0)]; simp)⟩
  -- events of the indicator with a live size
  have hev : ∀ (o : Unit ⊕ Unit) (t : ℝ),
      o ∈ (((Finset.univ : Finset Unit).filter fun _ => tl ∈ Ioo x y).disjSum
        ((Finset.univ : Finset Unit).filter fun _ => tc ∈ Ioo x y)) →
      Sum.elim (fun _ => Real.sign (π - l).2 * b tl) (fun _ => a tc * Real.sign (c - π).2) o ≠ 0 →
      Sum.elim (fun _ => tl) (fun _ => tc) o = t →
      t ∈ Ioo x y ∧ (lineAt π t = lineAt l t ∨ lineAt π t = lineAt c t) := by
    rintro (o | o) t ho hd rfl
    · rw [Finset.inl_mem_disjSum, Finset.mem_filter] at ho
      exact ⟨ho.2, Or.inl (htl_eq (hl0.1 (hsign _ (left_ne_zero_of_mul hd))))⟩
    · rw [Finset.inr_mem_disjSum, Finset.mem_filter] at ho
      exact ⟨ho.2, Or.inr (htc_eq (hc0.1 (hsign _ (right_ne_zero_of_mul hd))))⟩
  have hlineU : ∀ t ∈ Icc x y, lineAt π t = lineAt l t ∨ lineAt π t = lineAt c t →
      lineAt π t ∈ Icc (lineAt l t) (lineAt c t) := by
    rintro t ht (e | e) <;> rw [e]
    exacts [left_mem_Icc.2 (hle t ht), right_mem_Icc.2 (hle t ht)]
  have sP : StepOn T (fun t => χ t * g t)
      ((((Finset.univ : Finset Unit).filter fun _ => tl ∈ Ioo x y).disjSum
          ((Finset.univ : Finset Unit).filter fun _ => tc ∈ Ioo x y)).disjSum
        (Finset.univ.filter fun j => F.time i u j ∈ Ioo x y))
      (Sum.elim (Sum.elim (fun _ => tl) fun _ => tc) (F.time i u))
      (Sum.elim (fun o => Sum.elim (fun _ => Real.sign (π - l).2 * b tl)
          (fun _ => a tc * Real.sign (c - π).2) o * g (Sum.elim (fun _ => tl) (fun _ => tc) o))
        fun j => χ (F.time i u j) * F.size i u j) := by
    refine sχ.mul sg (T := T) (fun o ho j hj hd hw e => ?_) (fun t ht => ht) (fun o ho hd => ?_)
      fun j hj hw => ?_
    · obtain ⟨h1, h2⟩ := hev o _ ho hd rfl
      have hI := Ioo_subset_Icc_self h1
      rw [e] at h1 h2 hI
      obtain ⟨-, -, n3, n4⟩ := hu.jump j hw (hregion _ hI (hlineU _ hI h2))
      exact h2.elim n3 n4
    · obtain ⟨h1, h2⟩ := hev o _ ho hd rfl
      exact hjump _ (Ioo_subset_Icc_self h1) (hlineU _ (Ioo_subset_Icc_self h1) h2)
        (Or.inr (Or.inr h2))
    · have h1 := (Finset.mem_filter.1 hj).2
      have hI := Ioo_subset_Icc_self h1
      have key : ¬(lineAt π (F.time i u j) = lineAt l (F.time i u j) ∨
          lineAt π (F.time i u j) = lineAt c (F.time i u j)) := fun h2 => by
        obtain ⟨-, -, n3, n4⟩ := hu.jump j hw (hregion _ hI (hlineU _ hI h2))
        exact h2.elim n3 n4
      refine ⟨⟨hI, ?_⟩, hI, ?_⟩
      · by_cases h0 : (π - l).2 = 0
        · exact Or.inl h0
        · exact Or.inr fun e => key (Or.inl (e ▸ htl_eq (hl0.1 h0)))
      · by_cases h0 : (c - π).2 = 0
        · exact Or.inl h0
        · exact Or.inr fun e => key (Or.inr (e ▸ htc_eq (hc0.1 h0)))
  have hxT : x ∈ T := hend x (Or.inl rfl)
  have hyT : y ∈ T := hend y (Or.inr rfl)
  -- an extension of `H` with rates on the whole interval
  set Sh : Set ℝ := {t | t ∈ Icc x y ∧ lineAt π t ∈ Icc (lineAt l t) (lineAt c t)} with hSh
  obtain ⟨z, hzI, hz⟩ : ∃ z ∈ Icc x y, Sh.Nonempty → z ∈ Sh := by
    by_cases hne : Sh.Nonempty
    · exact ⟨hne.some, hne.some_mem.1, fun _ => hne.some_mem⟩
    · exact ⟨x, left_mem_Icc.2 hxy.le, fun h => absurd h hne⟩
  have hShm : MeasurableSet Sh := by
    have hm : ∀ p q : ℝ × ℝ, MeasurableSet {t | lineAt p t ≤ lineAt q t} := fun p q => by
      unfold lineAt
      exact measurableSet_le (by fun_prop) (by fun_prop)
    exact measurableSet_Icc.inter ((hm l π).inter (hm π c))
  set G' : ∀ k, Y k → ℝ := fun k => (τ k ⁻¹' Sh).indicator (G k) with hG'
  have hG'i : ∀ k, Integrable (G' k) (μ k) := fun k => (hG k).indicator (hτ k hShm)
  set p : ∀ k, ℝ → ℝ := fun k => primitive (μ k) (τ k) (G' k) z with hp
  have hconv : ∀ s ∈ Sh, ∀ w ∈ Sh, ∀ t ∈ Icc s w, t ∈ Sh := fun s hs w hw t ht =>
    ⟨⟨hs.1.1.trans ht.1, ht.2.trans hw.1.2⟩, lineAt_le_of_le hs.2.1 hw.2.1 ht,
      lineAt_le_of_le hs.2.2 hw.2.2 ht⟩
  have hext : ∀ t ∈ Sh, H t = H z + ∑ k, p k t := by
    intro t ht
    have hz' := hz ⟨t, ht⟩
    have hcl : ∀ k s w, s ∈ Sh → w ∈ Sh →
        (∫ q, (τ k ⁻¹' Ioc s w).indicator (G' k) q ∂μ k) =
          ∫ q, (τ k ⁻¹' Ioc s w).indicator (G k) q ∂μ k := fun k s w hs hw => by
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      by_cases hq : τ k q ∈ Ioc s w
      · simp [hG', indicator, hq.1, hq.2, hconv s hs w hw _ (Ioc_subset_Icc_self hq)]
      · simp only [indicator, mem_preimage, hq, if_false]
    have hzero : ∀ k s w, w ≤ s → (∫ q, (τ k ⁻¹' Ioc s w).indicator (G' k) q ∂μ k) = 0 :=
      fun k s w hsw => by simp [Ioc_eq_empty (not_lt.2 hsw)]
    rcases le_total z t with e | e
    · have := hH z t hz'.1.1 e ht.1.2 hz'.2 ht.2
      simp only [hp, primitive, hzero _ _ _ e, sub_zero, hcl _ _ _ hz' ht]
      linarith
    · have := hH t z ht.1.1 e hz'.1.2 ht.2 hz'.2
      simp only [hp, primitive, hzero _ _ _ e, zero_sub, Finset.sum_neg_distrib, hcl _ _ _ ht hz']
      linarith
  have hinSh : ∀ t ∈ Icc x y, χ t ≠ 0 → t ∈ Sh := fun t ht h0 =>
    ⟨ht, Ioo_subset_Icc_self (param_mem_of_inside_ne_zero h0)⟩
  have hP : ∀ t ∈ Icc x y, χ t * g t * H t = χ t * g t * (H z + ∑ k, p k t) := fun t ht => by
    by_cases h0 : χ t = 0
    · simp [h0]
    · rw [hext t (hinSh t ht h0)]
  set s := ((((Finset.univ : Finset Unit).filter fun _ => tl ∈ Ioo x y).disjSum
        ((Finset.univ : Finset Unit).filter fun _ => tc ∈ Ioo x y)).disjSum
      (Finset.univ.filter fun j => F.time i u j ∈ Ioo x y)) with hs
  set e : (Unit ⊕ Unit) ⊕ Fin (F.jumps i) → ℝ :=
    Sum.elim (Sum.elim (fun _ => tl) fun _ => tc) (F.time i u) with he
  set d : (Unit ⊕ Unit) ⊕ Fin (F.jumps i) → ℝ := Sum.elim
    (fun o => Sum.elim (fun _ => Real.sign (π - l).2 * b tl)
      (fun _ => a tc * Real.sign (c - π).2) o * g (Sum.elim (fun _ => tl) (fun _ => tc) o))
    (fun j => χ (F.time i u j) * F.size i u j) with hd
  have sP' : StepOn T (fun t => χ t * g t) s e d := sP
  -- each rate
  have hrate : ∀ k, χ y * g y * p k y - χ x * g x * p k x =
      (∑ o ∈ s, if e o ∈ Ioc x y then d o * p k (e o) else 0) +
        ∫ q, (τ k ⁻¹' Ioc x y).indicator
          (fun q => χ (τ k q) * g (τ k q) * G k q) q ∂μ k := by
    intro k
    have hne : ∀ᵐ q ∂μ k, τ k q ∈ Ioc x y → G' k q = 0 ∨
        τ k q ∈ T ∧ ∀ o ∈ s, d o ≠ 0 → e o ≠ τ k q := by
      have hbad : ∀ᵐ q ∂μ k, ∀ o, τ k q = e o → G k q = 0 := ae_all_iff.2 fun o => hsep k (e o)
      filter_upwards [hbad, hsep k y] with q hq hqy hqI
      by_cases h0 : G k q = 0
      · exact Or.inl (by simp [hG', h0])
      by_cases hmem : τ k q ∈ Sh
      · refine Or.inr ⟨Or.inl ⟨⟨⟨hmem.1, ?_⟩, hmem.1, ?_⟩, hmem.1, hregion _ hmem.1 hmem.2, ?_⟩,
          fun o _ _ eo => h0 (hq o eo.symm)⟩
        · exact Or.inr fun e' => h0 (hq (Sum.inl (Sum.inl ())) e'.symm)
        · exact Or.inr fun e' => h0 (hq (Sum.inl (Sum.inr ())) e'.symm)
        · exact fun j _ e' => h0 (hq (Sum.inr j) e'.symm)
      · exact Or.inl (by simp [hG', hmem])
    have := (sP'.mul_rate (hasRate_primitive (hτ k) (hG'i k) z x y) le_rfl hxy.le le_rfl hxT hyT
      hne).2
    rw [this]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    by_cases hq : τ k q ∈ Ioc x y
    · simp only [indicator, mem_preimage, hq, if_true]
      by_cases h0 : χ (τ k q) = 0
      · simp [h0]
      · simp [hG', hinSh _ (Ioc_subset_Icc_self hq) h0]
    · simp only [indicator, mem_preimage, hq, if_false]
  have hstep := sP'.sub_eq hxT hyT hxy.le
  have hmain : χ y * g y * H y - χ x * g x * H x =
      (∑ o ∈ s, if e o ∈ Ioc x y then d o * H (e o) else 0) +
        ∑ k, ∫ q, (τ k ⁻¹' Ioc x y).indicator
          (fun q => χ (τ k q) * g (τ k q) * G k q) q ∂μ k := by
    have hH' : ∀ o ∈ s, e o ∈ Ioc x y → d o * H (e o) = d o * (H z + ∑ k, p k (e o)) := by
      intro o ho hoI
      by_cases hd0 : d o = 0
      · simp [hd0]
      rw [hext]
      rcases o with o | j
      · have hd1 := left_ne_zero_of_mul hd0
        rw [hs, Finset.inl_mem_disjSum] at ho
        obtain ⟨h1, h2⟩ := hev o _ ho hd1 rfl
        exact ⟨Ioo_subset_Icc_self h1, hlineU _ (Ioo_subset_Icc_self h1) h2⟩
      · exact hinSh _ (Ioc_subset_Icc_self hoI) (left_ne_zero_of_mul hd0)
    rw [hP y (right_mem_Icc.2 hxy.le), hP x (left_mem_Icc.2 hxy.le)]
    have : ∀ o ∈ s, (if e o ∈ Ioc x y then d o * H (e o) else 0) =
        (if e o ∈ Ioc x y then d o else 0) * H z +
          ∑ k, if e o ∈ Ioc x y then d o * p k (e o) else 0 := fun o ho => by
      split_ifs with h
      · rw [hH' o ho h, mul_add, Finset.mul_sum]
      · simp
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_mul, ← hstep,
      Finset.sum_comm, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_congr rfl fun k _ => hrate k,
      Finset.sum_sub_distrib, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    ring
  rw [hmain]
  congr 1
  rw [hs, Finset.sum_disjSum, Finset.sum_disjSum]
  simp only [he, hd, Sum.elim_inl, Sum.elim_inr, Finset.sum_filter, Finset.univ_unique,
    Finset.sum_singleton]
  have hval : ∀ t, (π.2 ≠ l.2 → lineAt π t = lineAt l t → b t = if lineAt l t < lineAt c t
      then 1 else 0) ∧ (π.2 ≠ c.2 → lineAt π t = lineAt c t → a t = if lineAt l t < lineAt c t
      then 1 else 0) := fun t => ⟨fun _ e => by simp [hb, lineAt_sub, e],
    fun _ e => by simp [ha, lineAt_sub, e]⟩
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (Finset.sum_congr rfl fun j _ => ?_)
  · by_cases hI : tl ∈ Ioo x y
    · rw [if_pos hI, if_pos (Ioo_subset_Ioc_self hI), crossWeight, ← htl]
      by_cases h0 : π.2 = l.2
      · simp [← hπ, h0]
      · rw [(hval tl).1 h0 (htl_eq h0), if_pos (hinner tl hI),
          if_pos ⟨Ioo_subset_Ioc_self hI, hinner tl hI⟩, ← hπ]
        rw [show (π - l).2 = -(l.2 - π.2) by simp, Real.sign_neg]
        ring
    · rw [if_neg hI]
      split_ifs with hI'
      · have ey : tl = y := le_antisymm hI'.1.2 (not_lt.1 fun h => hI ⟨hI'.1.1, h⟩)
        rw [crossWeight, ← htl, ← hπ]
        by_cases h0 : π.2 = l.2
        · simp [h0]
        · rw [hu.endpoint tl (Or.inr ey) (Or.inl (htl_eq h0))]
          simp
      · rfl
  · by_cases hI : tc ∈ Ioo x y
    · rw [if_pos hI, if_pos (Ioo_subset_Ioc_self hI), crossWeight, ← htc]
      by_cases h0 : π.2 = c.2
      · simp [← hπ, h0]
      · rw [(hval tc).2 h0 (htc_eq h0), if_pos (hinner tc hI),
          if_pos ⟨Ioo_subset_Ioc_self hI, hinner tc hI⟩, ← hπ]
        simp [hg]
    · rw [if_neg hI]
      split_ifs with hI'
      · have ey : tc = y := le_antisymm hI'.1.2 (not_lt.1 fun h => hI ⟨hI'.1.1, h⟩)
        rw [crossWeight, ← htc, ← hπ]
        by_cases h0 : π.2 = c.2
        · simp [h0]
        · rw [hu.endpoint tc (Or.inr ey) (Or.inr (htc_eq h0))]
          simp
      · rfl
  · by_cases hI : F.time i u j ∈ Ioo x y
    · rw [if_pos hI, if_pos (Ioo_subset_Ioc_self hI), mul_comm (χ _),
        if_pos (Ioo_subset_Ioc_self hI)]
    · rw [if_neg hI]
      split_ifs with hI'
      · have ey : F.time i u j = y := le_antisymm hI'.2 (not_lt.1 fun h => hI ⟨hI'.1, h⟩)
        by_cases h0 : F.size i u j = 0
        · simp [h0]
        by_cases h1 : χ (F.time i u j) = 0
        · simp [h1]
        exact absurd ey (hu.jump j h0 (hregion _ (Ioc_subset_Icc_self hI')
          (Ioo_subset_Icc_self (param_mem_of_inside_ne_zero h1)))).2.1
      · rfl

end Field

end Jacobi.Strands.Sweep

end
