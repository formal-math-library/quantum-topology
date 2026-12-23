/-
The Gaussian splitting of the surgery sum of a Seifert homology sphere, with its residue terms.
-/
import Canon.Lemmas.FurtherTheory.SeifertLineSplitting
import Canon.Lemmas.FurtherTheory.SeifertWalls
import Canon.Lemmas.FurtherTheory.SeifertWeightFunction

/-!
# The residue terms of the splitting

For `H = ± 1` the signed sum of the functions `f(β, x)` is quasi-periodic of period `l P`, so its
integral over one coordinate on the line through `-1/2` is the sum of the residues of its quotient
by `1 - exp (-2πi β_j)` up to the line moved by `H l P`: its value at a weight off the walls, and
the residue terms at the points of the walls.

## Main results

* `FurtherTheory.SeifertSplitting.integral_fibreSum_line`
* `FurtherTheory.SeifertSplitting.sum_seifertSurgerySum_eq_integral_sub_residueTerms`
-/

noncomputable section

open Complex Finset MeasureTheory TopologicalRecursion
open scoped Real

namespace FurtherTheory.SeifertSplitting

open ChernSimons ChernSimons.SurgerySplitting

variable {n N K : ℕ}

/-- The residue of a translated function. -/
theorem residue_add (f : ℂ → ℂ) (a δ : ℂ) :
    residue f (a + δ) = residue (fun z => f (z + δ)) a := by
  have h : ∀ r : ℝ, circleIntegral f (a + δ) r = circleIntegral (fun z => f (z + δ)) a r :=
    fun r => by
      simp only [circleIntegral, deriv_circleMap, circleMap, add_right_comm a δ]
  simp only [residue, h]

/-- The residue terms in one variable. -/
theorem seifertResidueTerms_fin_one (f : ℂ → ℂ) (M : Finset (Fin 1 → ℂ)) :
    (seifertResidueTerms (fun z : Fin 1 → ℂ => f (z 0)) M) =
      ∑ a ∈ M, 2 * π * I * residue (fun z => f z / (1 - exp (-(2 * π * I) * z))) (a 0) := by
  simp [seifertResidueTerms, iteratedResidue, mul_sum]

/-- The integers between `0` and `H l P`, `0` and not `H l P` for positive `H`. -/
def window (L : ℕ) (s : ℤ) : Finset ℤ :=
  Ico (min 0 (s * (L : ℤ))) (max 0 (s * (L : ℤ)))

/-- The points of the walls between the line through `-1/2` and the same line moved by `H l P`. -/
def wallPoints (l P : ℕ) (s : ℤ) (j : Fin N) (r : Fin j → ℤ) (β : Fin N → ℂ) :
    Finset (Fin 1 → ℂ) :=
  ((window (l * P) s).filter fun z => ∃ i, (l : ℤ) ∣ z - r i).image (fun (z : ℤ) _ => (z : ℂ)) ∪
    (Ioi j ×ˢ Ioo 0 P).image fun y _ => β y.1 + (s : ℂ) * (l : ℂ) * (y.2 : ℂ)

/-- The residue terms at the points of the walls, as a sum over the points. -/
theorem sum_wallPoints (l P : ℕ) (s : ℤ) (j : Fin N) (r : Fin j → ℤ) (β : Fin N → ℂ) (G : ℂ → ℂ) :
    ∑ a ∈ wallPoints l P s j r β, G (a 0) =
      ∑ a ∈ (wallPoints l P s j r β).image fun a => a 0, G a := by
  rw [sum_image fun a _ b _ h => funext fun i => by rw [Subsingleton.elim i 0]; exact h]

/-- An integer is in the window if and only if it is between the line and the line moved. -/
theorem mem_window {L : ℕ} {s : ℤ} (hs : s = 1 ∨ s = -1) (z : ℤ) :
    z ∈ window L s ↔ (if s = 1 then (-1 / 2 : ℝ) else -1 / 2 - L) < z ∧
      (z : ℝ) < (if s = 1 then (-1 / 2 : ℝ) else -1 / 2 - L) + L := by
  have key : ∀ a : ℤ, ((-1 / 2 + a : ℝ) < z ↔ a ≤ z) ∧ ((z : ℝ) < -1 / 2 + a ↔ z < a) := fun a => by
    constructor
    · constructor
      · intro h
        have : ((2 * a - 1 : ℤ) : ℝ) < ((2 * z : ℤ) : ℝ) := by push_cast; linarith
        have := Int.cast_lt.1 this
        omega
      · intro h
        have : (a : ℝ) ≤ z := Int.cast_le.2 h
        linarith
    · constructor
      · intro h
        have : ((2 * z : ℤ) : ℝ) < ((2 * a - 1 : ℤ) : ℝ) := by push_cast; linarith
        have := Int.cast_lt.1 this
        omega
      · intro h
        have : (z : ℝ) + 1 ≤ a := by exact_mod_cast h
        linarith
  rcases hs with rfl | rfl
  · have h0 := (key 0).1
    have h1 := (key L).2
    push_cast at h0 h1
    simp only [window, if_pos, mem_Ico]
    rw [add_zero] at h0
    rw [h0, h1]
    omega
  · have h0 := (key (-L)).1
    have h1 := (key 0).2
    push_cast at h0 h1
    simp only [window, show ((-1 : ℤ) = 1) = False by simp, if_false, mem_Ico, sub_add_cancel]
    rw [← sub_eq_add_neg] at h0
    rw [add_zero] at h1
    rw [h0, h1]
    omega

/-- After the coordinate left out the tuple is on the line through `-1/2`. -/
theorem lineCoord_puncturedPoint {s : ℤ} (hs : s = 1 ∨ s = -1) {i j : Fin N} (h : j < i)
    (r : Fin j → ℤ) (v : Fin (N - (j + 1)) → ℝ) :
    lineCoord s (puncturedPoint j r (fun a => dualLine s * (v a : ℂ)) i) = -1 / 2 := by
  rw [puncturedPoint, dif_neg h.not_gt, dif_pos h, lineCoord_sub,
    show dualLine s * (v _ : ℂ) = 0 + dualLine s * (v _ : ℂ) from (zero_add _).symm,
    lineCoord_add_mul hs, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    lineCoord_ofReal]
  norm_num [lineCoord]

/-- The signed sum of the functions `f(β, x)` is a constant times the summand at the translated
weights. -/
theorem exists_fibreSum_eq (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (hp : ∀ m, p m ≠ 0) (δ : ℂ) :
    ∃ c : ℂ, ∀ β : Fin N → ℂ,
      fibreSum k p q δ β = c * seifertSurgerySummand k p q fun i => β i + δ := by
  refine ⟨(exp (-(π * I * (seifertH p q : ℂ) * (N : ℂ) * δ ^ 2) /
    (((k + N) * ∏ m, p m : ℕ) : ℂ)))⁻¹ *
      (I / 2) ^ (((n : ℤ) - 2) * ((N * (N - 1) / 2 : ℕ) : ℤ)), fun β => ?_⟩
  rw [mul_assoc, seifertSurgerySummand_add_eq_fibreSum k p q hp δ β,
    inv_mul_cancel_left₀ (exp_ne_zero _)]

/-- **One step of the splitting.**  The integral of the signed sum over one coordinate on the line
through `-1/2` is its sum over the integers of the window off the walls plus the residue terms at
the points of the walls. -/
theorem integral_fibreSum_line (hn : n = K + 2) (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hl : k + N ≠ 0) (hp : ∀ m, p m ≠ 0) (hs : seifertH p q = 1 ∨ seifertH p q = -1) {d : ℤ}
    (hd : Even ((((k + N) * ∏ m, p m : ℕ) : ℤ) + d +
      ((N - 1 : ℕ) : ℤ) * (((∑ m, (∏ m', p m') / p m) + n * ∏ m, p m : ℕ) : ℤ)))
    (j : Fin N) (r : Fin j → ℤ) (v : Fin (N - (j + 1)) → ℝ) :
    let ω := dualLine (seifertH p q)
    let x := puncturedPoint j r fun i => ω * (v i : ℂ)
    ω * ∫ t : ℝ, fibreSum k p q ((d : ℂ) / 2) (Function.update x j (ω * t - 1 / 2)) =
      (∑ z ∈ (window ((k + N) * ∏ m, p m) (seifertH p q)).filter
          fun z => ¬ ∃ i, ((k + N : ℕ) : ℤ) ∣ z - r i,
        fibreSum k p q ((d : ℂ) / 2) (Function.update x j (z : ℂ))) +
        seifertResidueTerms
          (fun z : Fin 1 → ℂ => fibreSum k p q ((d : ℂ) / 2) (Function.update x j (z 0)))
          (wallPoints (k + N) (∏ m, p m) (seifertH p q) j r x) := by
  intro ω x
  set s := seifertH p q with hsdef
  set l := k + N with hldef
  set P := ∏ m, p m with hP
  set δ : ℂ := (d : ℂ) / 2 with hδ
  obtain ⟨c, hc⟩ := exists_fibreSum_eq (N := N) k p q hp δ
  set X : Fin N → ℂ := fun i => x i + δ with hX
  have hupd : ∀ z, (fun i => Function.update x j z i + δ) = Function.update X j (z + δ) := by
    intro z
    funext i
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [Function.update_of_ne h, hX]
  have hF : ∀ z, fibreSum k p q δ (Function.update x j z) =
      c * seifertSurgerySummand k p q (Function.update X j (z + δ)) := fun z => by rw [hc, hupd]
  have hPpos : 0 < P := prod_pos fun m _ => Nat.pos_of_ne_zero (hp m)
  have hlpos : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero hl)
  have hright : ∀ i, j < i → lineCoord s (x i) = -1 / 2 := fun i hi =>
    lineCoord_puncturedPoint hs hi r v
  have hcases : ∀ i, i ≠ j → (∃ i', x i = (r i' : ℂ)) ∨ j < i := fun i hi =>
    (lt_or_gt_of_ne hi).imp_left fun h => ⟨⟨i, h⟩, dif_pos h⟩
  have hdc : lineCoord s δ = (d : ℝ) / 2 := by
    rw [hδ, show (d : ℂ) / 2 = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl, lineCoord_ofReal]
  -- the left edge of the strip
  set a : ℝ := if s = 1 then -1 / 2 else -1 / 2 - (l * P : ℕ) with ha
  have ha' : ∃ e : ℤ, a = -1 / 2 - (l : ℝ) * (P : ℝ) * e := by
    rw [ha]
    split_ifs
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  have hhalf : ∀ m : ℤ, a ≠ m := fun m h => by
    obtain ⟨e, he⟩ := ha'
    have : ((-1 - 2 * ((l : ℤ) * P * e) : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by
      push_cast; linarith
    have := Int.cast_inj.1 this
    omega
  have hedge : (if s = 1 then ((a + d / 2 : ℝ) : ℂ)
      else ((a + d / 2 : ℝ) : ℂ) + ((l * P : ℕ) : ℂ)) =
      δ - 1 / 2 := by
    rw [ha, hδ]
    split_ifs <;> push_cast <;> ring
  -- the points of the strip
  set S' : Finset ℂ := (((window (l * P) s).filter fun z => ¬ ∃ i, (l : ℤ) ∣ z - r i).image
    fun z : ℤ => (z : ℂ)) ∪ (wallPoints l P s j r x).image fun y => y 0 with hS'
  have hmem : ∀ z, z ∈ S' ↔ (∃ m ∈ window (l * P) s, z = m) ∨
      ∃ i, j < i ∧ ∃ t : ℕ, 0 < t ∧ t < P ∧ z = x i + (s : ℂ) * (l : ℂ) * t := fun z => by
    rw [hS', mem_union, mem_image, mem_image]
    constructor
    · rintro (⟨m, hm, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact Or.inl ⟨m, (mem_filter.1 hm).1, rfl⟩
      rw [wallPoints, mem_union, mem_image, mem_image] at hy
      rcases hy with ⟨m, hm, rfl⟩ | ⟨⟨i, t⟩, hit, rfl⟩
      · exact Or.inl ⟨m, (mem_filter.1 hm).1, rfl⟩
      · rw [mem_product, mem_Ioi, mem_Ioo] at hit
        exact Or.inr ⟨i, hit.1, t, hit.2.1, hit.2.2, rfl⟩
    · rintro (⟨m, hm, rfl⟩ | ⟨i, hi, t, h0, h1, rfl⟩)
      · by_cases h : ∃ i, (l : ℤ) ∣ m - r i
        · exact Or.inr ⟨fun _ => m, by
            rw [wallPoints, mem_union]
            exact Or.inl (mem_image_of_mem _ (mem_filter.2 ⟨hm, h⟩)), rfl⟩
        · exact Or.inl ⟨m, mem_filter.2 ⟨hm, h⟩, rfl⟩
      · exact Or.inr ⟨fun _ => x i + (s : ℂ) * (l : ℂ) * t, by
          rw [wallPoints, mem_union]
          exact Or.inr (mem_image.2
            ⟨(i, t), mem_product.2 ⟨mem_Ioi.2 hi, mem_Ioo.2 ⟨h0, h1⟩⟩, rfl⟩),
          rfl⟩
  have hint : ∀ m : ℤ, lineCoord s (m : ℂ) = m := fun m => by
    rw [show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl, lineCoord_ofReal]
  have hlt : ∀ t : ℤ, lineCoord s ((l : ℂ) * t) = (l : ℝ) * t := fun t => by
    rw [show (l : ℂ) * t = (((l : ℝ) * t : ℝ) : ℂ) by push_cast; rfl, lineCoord_ofReal]
  -- a point of the strip on a wall or in the lattice is one of them
  have hlat : ∀ m : ℤ, a < m → (m : ℝ) < a + (l * P : ℕ) → (m : ℂ) ∈ S' := fun m h0 h1 =>
    (hmem _).2 (Or.inl ⟨m, (mem_window hs m).2 ⟨h0, h1⟩, rfl⟩)
  have hwall : ∀ i, j < i → ∀ t : ℤ, a < -1 / 2 + (l : ℝ) * t →
      -1 / 2 + (l : ℝ) * t < a + (l * P : ℕ) → x i + (l : ℂ) * t ∈ S' := by
    intro i hi t h0 h1
    have hst : 0 < s * t ∧ s * t < P := by
      have hcancel : ∀ u w : ℤ, (l : ℝ) * u < (l : ℝ) * w → u < w := fun u w h =>
        Int.cast_lt.1 (lt_of_mul_lt_mul_left h hlpos.le)
      rw [ha] at h0 h1
      rcases hs with h | h <;> simp only [h, if_true, show ((-1 : ℤ) = 1) = False by simp, if_false]
        at h0 h1 ⊢
      · exact ⟨by rw [one_mul]; exact hcancel 0 t (by push_cast; linarith),
          by rw [one_mul]; exact hcancel t P (by push_cast at h1 ⊢; linarith)⟩
      · have := hcancel (-P) t (by push_cast at h0 ⊢; linarith)
        have := hcancel t 0 (by push_cast at h1 ⊢; linarith)
        omega
    obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le hst.1.le
    refine (hmem _).2 (Or.inr ⟨i, hi, u, by omega, by omega, ?_⟩)
    have hss : (s : ℂ) * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
    have huc : (s : ℂ) * t = u := by exact_mod_cast congrArg (Int.cast (R := ℂ)) hu
    rw [← huc]
    linear_combination -(l : ℂ) * t * hss
  have hcoordX : ∀ z, lineCoord s (z + δ) = lineCoord s z + d / 2 := fun z => by
    rw [lineCoord_add, hdc]
  have hstep := integral_summand_line_eq_sum_residues hn k p q hl hp hs hd X j
    (α := a + d / 2) (S'.image fun z => z + δ) ?_ ?_ ?_ ?_
  · have hker : ∀ z, c * residue (stepKernel k p q d X j) (z + δ) = residue (fun w =>
        fibreSum k p q δ (Function.update x j w) / (1 - exp (-(2 * π * I) * w))) z := fun z => by
      rw [← residue_const_mul (meromorphicAt_stepKernel hn k p q d X j _), residue_add]
      congr 1
      funext w
      rw [hF, stepKernel, mul_div_assoc, hδ, add_sub_cancel_right, neg_mul]
    have hline : ∀ t : ℝ, fibreSum k p q δ (Function.update x j (ω * t - 1 / 2)) =
        c * seifertSurgerySummand k p q (Function.update X j (δ - 1 / 2 + ω * t)) := fun t => by
      rw [hF]
      congr 3
      ring
    have h := hstep.2
    simp only [← hsdef, ← hldef, ← hP, hedge] at h
    simp only [hline]
    rw [integral_const_mul, mul_left_comm, h, sum_image fun _ _ _ _ => add_right_cancel, mul_sum,
      mul_sum]
    rw [seifertResidueTerms_fin_one (fun z => fibreSum k p q δ (Function.update x j z)),
      sum_wallPoints (G := fun a => 2 * π * I * residue (fun z =>
        fibreSum k p q δ (Function.update x j z) / (1 - exp (-(2 * π * I) * z))) a)]
    -- an integer is not on a wall through a point of the line
    have hoff : ∀ m : ℤ, ∀ i, j < i → ∀ t : ℤ, (m : ℂ) ≠ x i + (l : ℂ) * t := fun m i hi t h => by
      have h := congrArg (lineCoord s) h
      rw [hint, lineCoord_add, hright i hi, hlt] at h
      have : ((2 * m : ℤ) : ℝ) = ((-1 + 2 * ((l : ℤ) * t) : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_inj.1 this
      omega
    rw [hS', sum_union, sum_image fun _ _ _ _ h => Int.cast_injective h]
    · refine congrArg₂ _ (sum_congr rfl fun m hm => ?_) (sum_congr rfl fun z _ => ?_)
      · have hz := residue_stepKernel_lattice hn k p q hl hp d X j m fun i hi t ht => by
          rw [← hδ, hX, add_sub_add_right_eq_sub] at ht
          rcases hcases i hi with ⟨i', h⟩ | h
          · rw [h] at ht
            exact absurd ⟨i', t, by exact_mod_cast ht⟩ (mem_filter.1 hm).2
          · exact absurd (by linear_combination ht) (hoff m i h t)
        rw [← hδ] at hz
        rw [hF, ← hz]
      · rw [← hker]
        ring
    · rw [Finset.disjoint_left]
      intro z hz hw
      obtain ⟨m, hm, rfl⟩ := mem_image.1 hz
      obtain ⟨y, hy, hym⟩ := mem_image.1 hw
      rw [wallPoints, mem_union, mem_image, mem_image] at hy
      rcases hy with ⟨m', hm', rfl⟩ | ⟨⟨i, t⟩, hit, rfl⟩
      · rw [Int.cast_injective hym] at hm'
        exact (mem_filter.1 hm).2 (mem_filter.1 hm').2
      · exact hoff m i (mem_Ioi.1 (mem_product.1 hit).1) (s * t) (by rw [← hym]; push_cast; ring)
  · -- no pole on the edges
    intro i hi
    rcases hcases i hi with ⟨i', h⟩ | h
    · intro t ht
      rw [hcoordX, h, hint] at ht
      exact absurd (show a = ((r i' + (l : ℤ) * t : ℤ) : ℝ) by push_cast; linarith) (hhalf _)
    · intro t ht
      rw [hcoordX, hright i h] at ht
      obtain ⟨e, he⟩ := ha'
      have : (l : ℝ) * (-(P : ℝ) * e) = (l : ℝ) * t := by linarith
      have := mul_left_cancel₀ hlpos.ne' this
      exact ⟨-e, by exact_mod_cast (show (t : ℝ) = (P : ℝ) * (-e : ℤ) by push_cast; linarith)⟩
  · intro m hm
    exact hhalf m (by linarith)
  · intro c hc'
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hc'
    rw [hcoordX]
    suffices h : a < lineCoord s z ∧ lineCoord s z < a + (l * P : ℕ) from
      ⟨by linarith [h.1], by linarith [h.2]⟩
    rcases (hmem z).1 hz with ⟨m, hm, rfl⟩ | ⟨i, hi, t, h0, h1, rfl⟩
    · rw [hint]
      exact (mem_window hs m).1 hm
    · have e : lineCoord s (x i + (s : ℂ) * (l : ℂ) * t) =
          -1 / 2 + (l : ℝ) * ((s * t : ℤ) : ℝ) := by
        rw [lineCoord_add, hright i hi, ← hlt]
        congr 2
        push_cast; ring
      have h0' : 0 < (l : ℝ) * t := mul_pos hlpos (Nat.cast_pos.2 h0)
      have h1' : (l : ℝ) * t < (l : ℝ) * P := mul_lt_mul_of_pos_left (Nat.cast_lt.2 h1) hlpos
      rw [e, ha]
      rcases hs with h | h <;> rw [h] <;>
        simp only [if_true, show ((-1 : ℤ) = 1) = False by simp, if_false] <;>
        push_cast <;> constructor <;> linarith
  · intro z h0 h1 hz
    have hz' : z - δ ∉ S' := fun h => hz (mem_image.2 ⟨_, h, sub_add_cancel _ _⟩)
    have hcz : lineCoord s (z - δ) = lineCoord s z - d / 2 := by rw [lineCoord_sub, hdc]
    have h0' : a < lineCoord s (z - δ) := by linarith
    have h1' : lineCoord s (z - δ) < a + (l * P : ℕ) := by linarith
    have hnot : ∀ m : ℤ, z - δ ≠ m := fun m h => hz' <| by
      rw [h, hint] at h0' h1'
      rw [h]
      exact hlat m h0' h1'
    refine ⟨fun i hi t ht => ?_, fun m h => hnot m (by rw [h]; simp [hδ])⟩
    have hzx : z - δ = x i + (l : ℂ) * t := by linear_combination ht
    rcases hcases i hi with ⟨i', h⟩ | h
    · exact absurd (by rw [hzx, h]; push_cast; rfl) (hnot (r i' + (l : ℤ) * t))
    · rw [hzx] at hz'
      rw [hzx, lineCoord_add, hright i h, hlt] at h0' h1'
      exact absurd (hwall i h t h0' h1') hz'

/-- Moving the coordinates in `T` by the period multiplies the summand by one exponential for each
of them. -/
theorem summand_add_period (hn : n = K + 2) (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hl : k + N ≠ 0) (hp : ∀ m, p m ≠ 0) (hs : seifertH p q = 1 ∨ seifertH p q = -1) {d : ℤ}
    (hd : Even ((((k + N) * ∏ m, p m : ℕ) : ℤ) + d +
      ((N - 1 : ℕ) : ℤ) * (((∑ m, (∏ m', p m') / p m) + n * ∏ m, p m : ℕ) : ℤ)))
    (T : Finset (Fin N)) (x : Fin N → ℂ) :
    seifertSurgerySummand k p q
        (fun i => x i + if i ∈ T then (((k + N) * ∏ m, p m : ℕ) : ℂ) else 0) =
      (∏ i ∈ T, exp (-(2 * π * I * (seifertH p q : ℂ) * (x i - (d : ℂ) / 2)))) *
        seifertSurgerySummand k p q x := by
  induction T using Finset.induction with
  | empty => simp
  | insert a T ha ih =>
    set y : Fin N → ℂ := fun i => x i + if i ∈ T then (((k + N) * ∏ m, p m : ℕ) : ℂ) else 0
      with hy
    have hya : y a = x a := by simp [hy, ha]
    have e : (fun i => x i + if i ∈ insert a T then (((k + N) * ∏ m, p m : ℕ) : ℂ) else 0) =
        Function.update y a (y a + (((k + N) * ∏ m, p m : ℕ) : ℂ)) := by
      funext i
      rcases eq_or_ne i a with rfl | h
      · rw [Function.update_self, hya, if_pos (mem_insert_self i T)]
      · rw [Function.update_of_ne h, hy]
        simp [h]
    rw [e, summand_update_add_period hn k p q hl hp hs hd y a (y a), Function.update_eq_self,
      prod_insert ha, ih, hya]
    ring

/-- With the first coordinates at integers the signed sum is absolutely integrable on the lines
through `-1/2` in the others. -/
theorem integrable_fibreSum_mixedPoint (hn : n = K + 2) (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hl : k + N ≠ 0) (hp : ∀ m, p m ≠ 0) (hs : seifertH p q = 1 ∨ seifertH p q = -1) (δ : ℂ)
    {j M : ℕ} (h : j + M = N) (r : Fin j → ℤ) :
    Integrable fun u : Fin M → ℝ =>
      fibreSum k p q δ (mixedPoint h r fun i => dualLine (seifertH p q) * (u i : ℂ)) := by
  obtain ⟨c, hc⟩ := exists_fibreSum_eq (N := N) k p q hp δ
  simp only [hc]
  refine Integrable.const_mul ?_ c
  set s := seifertH p q with hsdef
  have he : Function.Injective fun b : Fin M => (⟨j + b, by omega⟩ : Fin N) := fun b b' e => by
    simpa [Fin.ext_iff] using e
  refine (integrable_summand_line hn k p q hl hp hs (fun i => mixedPoint h r (fun _ => 0) i + δ) he
    fun b i hi t ht => ?_).congr (Filter.Eventually.of_forall fun u => ?_)
  · have hhalf : lineCoord s ((0 : ℂ) - 1 / 2) = -1 / 2 := by norm_num [lineCoord]
    rw [add_sub_add_right_eq_sub, lineCoord_sub, mixedPoint, dif_neg (by simp), hhalf, mixedPoint]
      at ht
    by_cases hij : (i : ℕ) < j
    · rw [dif_pos hij, show (r ⟨i, hij⟩ : ℂ) = ((r ⟨i, hij⟩ : ℝ) : ℂ) by push_cast; rfl,
        lineCoord_ofReal] at ht
      have h2 : ((-1 - 2 * r ⟨i, hij⟩ : ℤ) : ℝ) = ((2 * (((k + N : ℕ) : ℤ) * t) : ℤ) : ℝ) := by
        push_cast at ht ⊢; linarith
      have := Int.cast_inj.1 h2
      omega
    · rw [dif_neg hij, hhalf, sub_self] at ht
      have : t = 0 := by
        exact_mod_cast (mul_eq_zero.1 ht.symm).resolve_left (Nat.cast_ne_zero.2 hl)
      exact this ▸ dvd_zero _
  · dsimp only
    congr 1
    funext i
    by_cases hij : (i : ℕ) < j
    · rw [Function.extend_apply' _ _ _ fun ⟨b, hb⟩ => by
        have := congrArg Fin.val hb; simp at this; omega]
      simp [mixedPoint, hij]
    · have e : i = (fun b : Fin M => (⟨j + b, by omega⟩ : Fin N)) ⟨(i : ℕ) - j, by omega⟩ :=
        Fin.ext (by simp; omega)
      conv_lhs => rw [e, he.extend_apply]
      simp [mixedPoint, hij, hsdef]
      ring

variable (hn : n = K + 2) (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (hl : k + N ≠ 0)
  (hp : ∀ m, p m ≠ 0) (hs : seifertH p q = 1 ∨ seifertH p q = -1) {d : ℤ}
  (hd : Even ((((k + N) * ∏ m, p m : ℕ) : ℤ) + d +
    ((N - 1 : ℕ) : ℤ) * (((∑ m, (∏ m', p m') / p m) + n * ∏ m, p m : ℕ) : ℤ)))
include hn hl hp hs hd

/-- At the weights the signed sum of the functions `f(β, x)` does not change when all coordinates
are moved by the period. -/
theorem fibreSum_add_period (m : Fin N → ℤ) :
    fibreSum k p q ((d : ℂ) / 2) (fun i => (m i : ℂ) + (((k + N) * ∏ m, p m : ℕ) : ℂ)) =
      fibreSum k p q ((d : ℂ) / 2) fun i => (m i : ℂ) := by
  obtain ⟨c, hc⟩ := exists_fibreSum_eq (N := N) k p q hp ((d : ℂ) / 2)
  have h := summand_add_period hn k p q hl hp hs hd univ fun i => (m i : ℂ) + (d : ℂ) / 2
  simp only [mem_univ, if_true, add_right_comm _ ((d : ℂ) / 2)] at h
  rw [hc, hc, h, prod_eq_one fun i _ => exp_eq_one_iff.2 ⟨-(seifertH p q * m i), ?_⟩, one_mul]
  push_cast; ring

open Classical in
/-- The sum over the regular tuples of the window is that over the weights of a period off the
walls. -/
theorem sum_regularTuples_window :
    ∑ r ∈ regularTuples (k + N) (window ((k + N) * ∏ m, p m) (seifertH p q)) N,
        fibreSum k p q ((d : ℂ) / 2) (fun i => (r i : ℂ)) =
      ∑ m ∈ univ.filter fun m : Fin N → Fin ((k + N) * ∏ j, p j) =>
          (fun i => ((m i : ℕ) : ℝ)) ∉ seifertWalls N (k + N),
        fibreSum k p q ((d : ℂ) / 2) fun i => ((m i : ℕ) : ℂ) := by
  have hper := fibreSum_add_period hn k p q hl hp hs hd
  set s := seifertH p q
  set L := (k + N) * ∏ m, p m
  set e : ℤ := if s = 1 then 0 else L with he
  have hwin : ∀ z, z ∈ window L s ↔ 0 ≤ z + e ∧ z + e < L := fun z => by
    rw [window, mem_Ico, he]
    rcases hs with h | h
    · simp [h]
    · simp only [h, neg_one_mul, show ((-1 : ℤ) = 1) = False by simp, if_false]
      omega
  have hval : ∀ m : Fin N → ℤ, fibreSum k p q ((d : ℂ) / 2) (fun i => ((m i + e : ℤ) : ℂ)) =
      fibreSum k p q ((d : ℂ) / 2) fun i => (m i : ℂ) := fun m => by
    rw [he]
    split_ifs
    · simp
    · simpa using hper m
  symm
  refine sum_bij (fun m _ i => ((m i : ℕ) : ℤ) - e) ?_ ?_ ?_ ?_
  · intro m hm
    rw [mem_filter, show (fun i => ((m i : ℕ) : ℝ)) = fun i => (((m i : ℕ) : ℤ) : ℝ) + 0 by simp,
      translate_mem_seifertWalls_iff (Nat.pos_of_ne_zero hl)] at hm
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => (hwin _).2 ?_, fun i i' hi h => ?_⟩
    · have := (m i).isLt
      omega
    · exact hm.2 ⟨i, i', hi, by simpa using h⟩
  · intro m _ m' _ h
    funext i
    have : ((m i : ℕ) : ℤ) - e = ((m' i : ℕ) : ℤ) - e := congrFun h i
    exact Fin.ext (by omega)
  · intro r hr
    obtain ⟨hW, hreg⟩ := mem_filter.1 hr
    have hb := fun i => (hwin _).1 (Fintype.mem_piFinset.1 hW i)
    refine ⟨fun i => ⟨(r i + e).toNat, by have := hb i; omega⟩, ?_, funext fun i => ?_⟩
    · rw [mem_filter, show (fun i => (((⟨(r i + e).toNat, _⟩ : Fin L) : ℕ) : ℝ)) =
        fun i => ((((r i + e).toNat : ℕ) : ℤ) : ℝ) + 0 from
          funext fun i => by rw [add_zero, Int.cast_natCast],
        translate_mem_seifertWalls_iff (Nat.pos_of_ne_zero hl)]
      refine ⟨mem_univ _, fun ⟨i, i', hi, h⟩ => hreg i i' hi ?_⟩
      rw [Int.toNat_of_nonneg (hb i).1, Int.toNat_of_nonneg (hb i').1] at h
      simpa using h
    · have := hb i
      simp only
      omega
  · intro m _
    rw [← hval]
    simp

/-- **The splitting.**  The sum over the regular tuples of the window is the integral over the lines
through `-1/2` less the residue terms of the coordinates. -/
theorem sum_fibreSum_eq_integral_sub_residueTerms :
    ∑ r ∈ regularTuples (k + N) (window ((k + N) * ∏ m, p m) (seifertH p q)) N,
        fibreSum k p q ((d : ℂ) / 2) (fun i => (r i : ℂ)) =
      (rotatedContourIntegral (dualLine (seifertH p q)) fun y : Fin N → ℂ =>
          fibreSum k p q ((d : ℂ) / 2) fun i => y i - 1 / 2) -
        ∑ j : Fin N, ∑ r ∈ regularTuples (k + N) (window ((k + N) * ∏ m, p m) (seifertH p q)) j,
          rotatedContourIntegral (dualLine (seifertH p q)) fun y : Fin (N - (j + 1)) → ℂ =>
            seifertResidueTerms
              (fun z : Fin 1 → ℂ => fibreSum k p q ((d : ℂ) / 2)
                (Function.update (puncturedPoint j r y) j (z 0)))
              (wallPoints (k + N) (∏ m, p m) (seifertH p q) j r (puncturedPoint j r y)) := by
  rw [eq_sub_iff_add_eq]
  exact (rotatedContourIntegral_eq_sum_add
    (R := fun j r x => seifertResidueTerms
      (fun z : Fin 1 → ℂ => fibreSum k p q ((d : ℂ) / 2) (Function.update x j (z 0)))
      (wallPoints (k + N) (∏ m, p m) (seifertH p q) j r x))
    (fun h r => integrable_fibreSum_mixedPoint hn k p q hl hp hs _ h r)
    fun j r _ v => integral_fibreSum_line hn k p q hl hp hs hd j r v).symm

/-- **The splitting of the surgery sums.**  Their signed sum is the integral over the lines through
`-1/2` less the residue terms of the coordinates. -/
theorem sum_seifertSurgerySum_eq_integral_sub_residueTerms :
    ∑ w : Fin n → Equiv.Perm (Fin N), (∏ m, ((Equiv.Perm.sign (w m) : ℤ) : ℂ)) *
        seifertSurgerySum k p q (fibrePoint p q ((d : ℂ) / 2) w) =
      (rotatedContourIntegral (dualLine (seifertH p q)) fun y : Fin N → ℂ =>
          fibreSum k p q ((d : ℂ) / 2) fun i => y i - 1 / 2) -
        ∑ j : Fin N, ∑ r ∈ regularTuples (k + N) (window ((k + N) * ∏ m, p m) (seifertH p q)) j,
          rotatedContourIntegral (dualLine (seifertH p q)) fun y : Fin (N - (j + 1)) → ℂ =>
            seifertResidueTerms
              (fun z : Fin 1 → ℂ => fibreSum k p q ((d : ℂ) / 2)
                (Function.update (puncturedPoint j r y) j (z 0)))
              (wallPoints (k + N) (∏ m, p m) (seifertH p q) j r (puncturedPoint j r y)) := by
  rw [← sum_fibreSum_eq_integral_sub_residueTerms hn k p q hl hp hs hd,
    sum_regularTuples_window hn k p q hl hp hs hd]
  simp only [seifertSurgerySum, fibreSum, mul_sum]
  exact sum_comm

end FurtherTheory.SeifertSplitting

end
