/-
Words of chords in the region of the caps, or of the cups, of a family of link pictures.
-/
import Canon.Lemmas.Kontsevich.Link.ZigzagMixed

/-!
# Words of chords at staggered caps and cups

Consider link pictures that differ only in the positions of their edges, and a region of heights
in which every pair of edges has a form that lives in one slab of heights.  In the slab of a
pair of edges that meet at a critical point of the region, a cap or a cup, the form is bounded
by a simple pole at the critical level; in the slab of any other pair it is bounded by a small
number `η` times an inverse square root.  This is the region above the braid of a plat whose
caps are staggered and narrow compared with the distances between them: while a cap is curved
the other edges are vertical, the form of the two edges of the cap does not depend on its width,
and the form of an edge of the cap and another edge is of the order of the width of the cap over
their distance.

In a word of chords whose diagram has no isolated chord every chord that joins the two edges
at a critical point has a guard, and a guard is never such a chord.  Hence the integrand of the
word has a majorant that does not depend on the positions, and the integral over the region of
a nonempty piece of the word is at most a constant times `η`.

## Main results

* `Kontsevich.Plat.exists_integrableOn_prod_norm_form_le_of_slabs`: the majorant.
* `Kontsevich.Plat.exists_norm_clipBelow_wordIntegral_le_of_caps`: the integral above a level of
  a nonempty beginning of a word without isolated chord is at most `K η`.
* `Kontsevich.Plat.exists_norm_clipAbove_wordIntegral_le_of_cups`: the integral below a level of
  a nonempty end of a word without isolated chord is at most `K η`.
-/

open MeasureTheory Set Filter ChordDiagram PowerSingularity

noncomputable section

namespace Kontsevich

namespace Plat

open Invariance LinkInvariance

variable {k : ℕ} {M : LinkPicture k}

/-- **A majorant for the words of a region of caps or cups.**  Let every pair `q` of edges of a
link picture have a slab `J q` of common heights, in a bounded interval, and let `good` be a
property of critical points that no two critical points at the two ends of an edge share, such
that the heights of the two edges at a critical point with the property lie on one side of its
level.  If every letter of a word that consists of the two edges at a critical point with the
property has a guard in the word, then there is a nonnegative function `G` of the sequence of
heights, integrable over the strictly decreasing sequences, with the following property.  For
all positions of the edges such that the form of the two edges at a critical point with the
property is at most `C` over the distance to its level, and the form of any other pair `q` is at
most `η C` times the inverse square root of the distance to a level `lev q`, on their slabs,
with `0 ≤ η ≤ 1`, the product of the norms of the forms of the letters at heights in their slabs
is at most `η G`, as soon as the word has a letter of the second kind. -/
theorem exists_integrableOn_prod_norm_form_le_of_slabs
    (hmem : ∀ e i, e ∈ M.order i ↔ M.comp e = i) (hnd : ∀ i, (M.order i).Nodup)
    (good : Fin M.c → Prop) (hgood : ∀ e, good e → ¬ good (M.succ e))
    (htip : ∀ e, good e → ∀ g, (g = e ∨ g = M.succ e) → ∀ t, M.Alive g t →
      if M.up e then t < M.tipLevel e else M.tipLevel e < t)
    {A B C : ℝ} (hC : 0 ≤ C) (lev : Fin M.c × Fin M.c → ℝ) (J : Fin M.c × Fin M.c → Set ℝ)
    (hJm : ∀ q, MeasurableSet (J q)) (hJAB : ∀ q, J q ⊆ Ioo A B)
    (hJal : ∀ q, ∀ t ∈ J q, M.Alive q.1 t ∧ M.Alive q.2 t) {m : ℕ}
    (w : Fin m → Fin M.c × Fin M.c)
    (hg : ∀ (e : Fin M.c) (j : Fin m), good e →
      (w j = (e, M.succ e) ∨ w j = (M.succ e, e)) →
      ∃ i, (if M.up e then i < j else j < i) ∧
        ((w i).1 = e ∨ (w i).2 = e ∨ (w i).1 = M.succ e ∨ (w i).2 = M.succ e) ∧
        ¬ (w i = (e, M.succ e) ∨ w i = (M.succ e, e))) :
    ∃ G : (Fin m → ℝ) → ℝ, IntegrableOn G {τ : Fin m → ℝ | StrictAnti τ} volume ∧
      (∀ τ, 0 ≤ G τ) ∧
      ∀ (pos : Fin M.c → ℝ → ℂ) (η : ℝ), 0 ≤ η → η ≤ 1 →
        (∀ e, good e → ∀ q, (q = (e, M.succ e) ∨ q = (M.succ e, e)) → ∀ t ∈ J q,
          ‖Picture.form ⟨M.c, M.up, M.lo, M.hi, pos⟩ q t‖ ≤ C / |t - M.tipLevel e|) →
        (∀ q, (¬ ∃ e, good e ∧ (q = (e, M.succ e) ∨ q = (M.succ e, e))) → ∀ t ∈ J q,
          ‖Picture.form ⟨M.c, M.up, M.lo, M.hi, pos⟩ q t‖ ≤
            η * (C * |t - lev q| ^ (-(1 / 2) : ℝ))) →
        ∀ j₀ : Fin m, (¬ ∃ e, good e ∧ (w j₀ = (e, M.succ e) ∨ w j₀ = (M.succ e, e))) →
          ∀ τ : Fin m → ℝ, (∀ j, τ j ∈ J (w j)) →
            ∏ j, ‖Picture.form ⟨M.c, M.up, M.lo, M.hi, pos⟩ (w j) (τ j)‖ ≤ η * G τ := by
  classical
  -- the poles: a letter that consists of the two edges at a critical point with the property
  set Q : Fin m × Fin M.c → Prop := fun p =>
    good p.2 ∧ (w p.1 = (p.2, M.succ p.2) ∨ w p.1 = (M.succ p.2, p.2)) with hQ
  have hex : ∀ p : {p : Fin m × Fin M.c // Q p}, ∃ i : Fin m,
      (if M.up p.1.2 then i < p.1.1 else p.1.1 < i) ∧
      ((w i).1 = p.1.2 ∨ (w i).2 = p.1.2 ∨ (w i).1 = M.succ p.1.2 ∨
        (w i).2 = M.succ p.1.2) ∧
      ¬ (w i = (p.1.2, M.succ p.1.2) ∨ w i = (M.succ p.1.2, p.1.2)) :=
    fun p => hg p.1.2 p.1.1 p.2.1 p.2.2
  choose guard hguard using hex
  set levP : {p : Fin m × Fin M.c // Q p} → ℝ := fun p => M.tipLevel p.1.2 with hlevP
  set letter : {p : Fin m × Fin M.c // Q p} → Fin m := fun p => p.1.1 with hletter
  set pts : Fin m → Unit → ℝ := fun j _ => lev (w j) with hpts
  refine ⟨fun τ => ∏ j, poleBound C (J (w j)) (pts j) levP letter j (τ j), ?_, ?_, ?_⟩
  · refine integrableOn_prod_poleBound (fun j => hJm _) (fun j => hJAB _) pts letter guard levP
      hC (measurableSet_strictAnti m) ?_ ?_
    · -- the guard is nearer to the level
      intro p τ hτ hal
      obtain ⟨hij, hfoot, -⟩ := hguard p
      obtain ⟨g, hg1, hgal⟩ : ∃ g, (g = p.1.2 ∨ g = M.succ p.1.2) ∧
          M.Alive g (τ (guard p)) := by
        have h := hJal _ _ (hal (guard p))
        rcases hfoot with h1 | h1 | h1 | h1
        · exact ⟨_, Or.inl h1, h.1⟩
        · exact ⟨_, Or.inl h1, h.2⟩
        · exact ⟨_, Or.inr h1, h.1⟩
        · exact ⟨_, Or.inr h1, h.2⟩
      obtain ⟨g', hg1', hgal'⟩ : ∃ g', (g' = p.1.2 ∨ g' = M.succ p.1.2) ∧
          M.Alive g' (τ p.1.1) := by
        have h := hJal _ _ (hal p.1.1)
        rcases p.2.2 with h1 | h1
        · exact ⟨_, Or.inl (congrArg Prod.fst h1), h.1⟩
        · exact ⟨_, Or.inr (congrArg Prod.fst h1), h.1⟩
      have h1 := htip p.1.2 p.2.1 g hg1 _ hgal
      have h2 := htip p.1.2 p.2.1 g' hg1' _ hgal'
      simp only [hlevP, hletter]
      cases hu : M.up p.1.2
      · rw [hu] at hij h1 h2
        simp only [Bool.false_eq_true, if_false] at hij h1 h2
        have h3 : τ (guard p) < τ p.1.1 := hτ hij
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
        constructor <;> linarith
      · rw [hu] at hij h1 h2
        simp only [if_true] at hij h1 h2
        have h3 : τ p.1.1 < τ (guard p) := hτ hij
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
        constructor <;> linarith
    · -- a guard is not a pole
      intro p q hq
      exfalso
      obtain ⟨-, hfoot, hnot⟩ := hguard p
      have hq' := q.2.2
      rw [show q.1.1 = guard p from hq] at hq'
      have hne : q.1.2 ≠ p.1.2 := by
        intro h
        rw [h] at hq'
        exact hnot hq'
      have hinj : M.succ q.1.2 ≠ M.succ p.1.2 := fun h =>
        hne (LinkPicture.succ_injective hmem hnd h)
      have h1 : M.succ q.1.2 = p.1.2 ∨ q.1.2 = M.succ p.1.2 := by
        rcases hq' with h | h
        · rw [h] at hfoot
          rcases hfoot with h' | h' | h' | h'
          · exact absurd h' hne
          · exact Or.inl h'
          · exact Or.inr h'
          · exact absurd h' hinj
        · rw [h] at hfoot
          rcases hfoot with h' | h' | h' | h'
          · exact Or.inl h'
          · exact absurd h' hne
          · exact absurd h' hinj
          · exact Or.inr h'
      rcases h1 with h1 | h1
      · exact hgood q.1.2 q.2.1 (h1 ▸ p.2.1)
      · exact hgood p.1.2 p.2.1 (h1 ▸ q.2.1)
  · exact fun τ => Finset.prod_nonneg fun j _ => poleBound_nonneg hC _ _ _ _ _ _
  · intro pos η hη hη1 h1 h2 j₀ hj₀ τ hτ
    -- one factor `η` for the letter `j₀`
    have hprod : (∏ j : Fin m,
        if ∃ e, good e ∧ (w j = (e, M.succ e) ∨ w j = (M.succ e, e)) then (1 : ℝ) else η) ≤ η := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), if_neg hj₀]
      refine mul_le_of_le_one_right hη (Finset.prod_le_one (fun j _ => ?_) fun j _ => ?_)
      · split_ifs
        · exact zero_le_one
        · exact hη
      · split_ifs
        · exact le_rfl
        · exact hη1
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hprod
      (Finset.prod_nonneg fun j _ => poleBound_nonneg hC _ _ _ _ _ _))
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => ?_
    have hpb : poleBound C (J (w j)) (pts j) levP letter j (τ j) =
        C * |τ j - lev (w j)| ^ (-(1 / 2) : ℝ) + ∑ p with letter p = j, C / |τ j - levP p| := by
      unfold poleBound
      rw [indicator_of_mem (hτ j)]
      simp [hpts]
    have hsum : 0 ≤ ∑ p with letter p = j, C / |τ j - levP p| :=
      Finset.sum_nonneg fun p _ => div_nonneg hC (abs_nonneg _)
    have hsq : 0 ≤ C * |τ j - lev (w j)| ^ (-(1 / 2) : ℝ) :=
      mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _)
    rw [hpb]
    by_cases hp : ∃ e, good e ∧ (w j = (e, M.succ e) ∨ w j = (M.succ e, e))
    · rw [if_pos hp, one_mul]
      obtain ⟨e, he, hwj⟩ := hp
      have hmemP : (⟨(j, e), he, hwj⟩ : {p : Fin m × Fin M.c // Q p}) ∈
          Finset.univ.filter fun p : {p : Fin m × Fin M.c // Q p} => letter p = j :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
      have h3 : C / |τ j - M.tipLevel e| ≤ ∑ p with letter p = j, C / |τ j - levP p| :=
        Finset.single_le_sum (f := fun p : {p : Fin m × Fin M.c // Q p} => C / |τ j - levP p|)
          (fun p _ => div_nonneg hC (abs_nonneg _)) hmemP
      linarith [h1 e he (w j) hwj (τ j) (hτ j)]
    · rw [if_neg hp]
      refine (h2 (w j) hp (τ j) (hτ j)).trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith) hη

/-- **Words above the braid.**  Let the pairs `q` of edges of a link picture have slabs `J q` of
common heights above a level `b`, and let `u` be a nonempty beginning of a word of chords whose
diagram has no isolated chord.  Then there is a constant `K` such that, for all positions of the
edges for which above `b` the form of every pair vanishes outside its slab, the form of the two
edges at a maximum is at most `C` over the distance to the level of the maximum, and the form of
any other pair `q` is at most `η C` times the inverse square root of the distance to a level
`lev q`, with `0 ≤ η ≤ 1`, the integral of `u` over the heights above `b` is at most `K η`. -/
theorem exists_norm_clipBelow_wordIntegral_le_of_caps
    (hmem : ∀ e i, e ∈ M.order i ↔ M.comp e = i) (hnd : ∀ i, (M.order i).Nodup)
    (hup : ∀ e, M.up (M.succ e) = !M.up e)
    (hhi : ∀ e, M.up e = true → M.hi (M.succ e) = M.hi e)
    {b B C : ℝ} (hC : 0 ≤ C) (lev : Fin M.c × Fin M.c → ℝ) (J : Fin M.c × Fin M.c → Set ℝ)
    (hJm : ∀ q, MeasurableSet (J q)) (hJ : ∀ q, J q ⊆ Ioo b B)
    (hJal : ∀ q, ∀ t ∈ J q, M.Alive q.1 t ∧ M.Alive q.2 t)
    (u r : List (Fin M.c × Fin M.c)) (hl : ∀ q ∈ u ++ r, q.1 ≠ q.2)
    (hD : ¬ (wordDiagram M.up M.comp M.rank (u ++ r).get).HasIsolatedChord) (hu : u ≠ []) :
    ∃ K : ℝ, ∀ (pos : Fin M.c → ℝ → ℂ) (η : ℝ), 0 ≤ η → η ≤ 1 →
      (∀ q t, b < t → M.Alive q.1 t → M.Alive q.2 t → t ∉ J q →
        Picture.form ⟨M.c, M.up, M.lo, M.hi, pos⟩ q t = 0) →
      (∀ e, M.up e = true → ∀ q, (q = (e, M.succ e) ∨ q = (M.succ e, e)) → ∀ t ∈ J q,
        ‖Picture.form ⟨M.c, M.up, M.lo, M.hi, pos⟩ q t‖ ≤ C / |t - M.hi e|) →
      (∀ q, (¬ ∃ e, M.up e = true ∧ (q = (e, M.succ e) ∨ q = (M.succ e, e))) → ∀ t ∈ J q,
        ‖Picture.form ⟨M.c, M.up, M.lo, M.hi, pos⟩ q t‖ ≤
          η * (C * |t - lev q| ^ (-(1 / 2) : ℝ))) →
      ‖(Picture.clipBelow ⟨M.c, M.up, M.lo, M.hi, pos⟩ b).wordIntegral u.get‖ ≤ K * η := by
  classical
  have htl : ∀ e, M.up e = true → M.tipLevel e = M.hi e := fun e he => by
    unfold LinkPicture.tipLevel
    rw [if_pos he]
  -- the guards of the letters at the maxima lie in `u`
  have hg : ∀ (e : Fin M.c) (j : Fin u.length), M.up e = true →
      (u.get j = (e, M.succ e) ∨ u.get j = (M.succ e, e)) →
      ∃ i, (if M.up e then i < j else j < i) ∧
        ((u.get i).1 = e ∨ (u.get i).2 = e ∨ (u.get i).1 = M.succ e ∨
          (u.get i).2 = M.succ e) ∧
        ¬ (u.get i = (e, M.succ e) ∨ u.get i = (M.succ e, e)) := by
    intro e j he hj
    obtain ⟨J', hJ'v, hJ'⟩ := exists_get_append_left u r j
    obtain ⟨I, hI1, hI2, hI3⟩ := LinkInvariance.exists_guard_of_not_hasIsolatedChord hmem hnd
      (u ++ r).get (fun i => hl _ (List.get_mem _ i)) hD e J' (hup e) (by rw [hJ']; exact hj)
    rw [if_pos he] at hI1
    rcases get_append_cases u r I with ⟨i, hiv, hi⟩ | ⟨i, hiv, hi⟩
    · refine ⟨i, ?_, by rw [← hi]; exact hI2, by rw [← hi]; exact hI3⟩
      rw [if_pos he]
      exact Fin.lt_def.2 (by have := Fin.lt_def.1 hI1; omega)
    · exfalso
      have := Fin.lt_def.1 hI1
      have := j.2
      omega
  obtain ⟨G, hGint, hG0, hGle⟩ := exists_integrableOn_prod_norm_form_le_of_slabs hmem hnd
    (fun e => M.up e = true)
    (fun e he h => by rw [hup e, he] at h; exact absurd h (by decide))
    (fun e he g hg t ht => by
      rw [if_pos he, htl e he]
      rcases hg with rfl | rfl
      · exact ht.2
      · exact ht.2.trans_eq (hhi e he))
    hC lev J hJm hJ hJal u.get hg
  refine ⟨∫ τ in {τ : Fin u.length → ℝ | StrictAnti τ}, G τ, fun pos η hη hη1 h0 h1 h2 => ?_⟩
  -- the first letter is not a letter at a maximum
  have hfirst : ¬ ∃ e, M.up e = true ∧
      (u.get ⟨0, List.length_pos_iff.2 hu⟩ = (e, M.succ e) ∨
        u.get ⟨0, List.length_pos_iff.2 hu⟩ = (M.succ e, e)) := by
    rintro ⟨e, he, hj⟩
    obtain ⟨i, hi, -, -⟩ := hg e _ he hj
    rw [if_pos he] at hi
    exact absurd (Fin.lt_def.1 hi) (Nat.not_lt_zero _)
  unfold Picture.wordIntegral
  refine (norm_integral_le_of_norm_le (hGint.const_mul η)
    (Eventually.of_forall fun τ => ?_)).trans_eq (by rw [integral_const_mul, mul_comm])
  refine (Picture.norm_wordIntegrand (Picture.clipBelow ⟨M.c, M.up, M.lo, M.hi, pos⟩ b) u.get
    τ).trans_le ?_
  by_cases hτ : ∀ j, τ j ∈ J (u.get j)
  · calc _ ≤ ∏ j, ‖Picture.form ⟨M.c, M.up, M.lo, M.hi, pos⟩ (u.get j) (τ j)‖ :=
          Finset.prod_le_prod (fun j _ => indicator_nonneg (fun _ _ => norm_nonneg _) _)
            fun j _ => indicator_le_self' (fun _ _ => norm_nonneg _) _
      _ ≤ η * G τ := hGle pos η hη hη1
          (fun e he q hq t ht => by rw [htl e he]; exact h1 e he q hq t ht) h2 _ hfirst τ hτ
  · obtain ⟨j, hj⟩ := not_forall.1 hτ
    refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).trans_le (mul_nonneg hη (hG0 τ))
    rw [indicator_apply]
    split_ifs with hal
    · have hb : b < τ j := lt_of_le_of_lt (le_max_right _ _) hal.1.1
      have ha1 : M.Alive (u.get j).1 (τ j) := ⟨lt_of_le_of_lt (le_max_left _ _) hal.1.1, hal.1.2⟩
      have ha2 : M.Alive (u.get j).2 (τ j) := ⟨lt_of_le_of_lt (le_max_left _ _) hal.2.1, hal.2.2⟩
      exact norm_eq_zero.2 (h0 (u.get j) (τ j) hb ha1 ha2 hj)
    · rfl

/-- **Words below the braid.**  Let the pairs `q` of edges of a link picture have slabs `J q` of
common heights below a level `a`, and let `x` be a nonempty end of a word of chords whose
diagram has no isolated chord.  Then there is a constant `K` such that, for all positions of the
edges for which below `a` the form of every pair vanishes outside its slab, the form of the two
edges at a minimum is at most `C` over the distance to the level of the minimum, and the form of
any other pair `q` is at most `η C` times the inverse square root of the distance to a level
`lev q`, with `0 ≤ η ≤ 1`, the integral of `x` over the heights below `a` is at most `K η`. -/
theorem exists_norm_clipAbove_wordIntegral_le_of_cups
    (hmem : ∀ e i, e ∈ M.order i ↔ M.comp e = i) (hnd : ∀ i, (M.order i).Nodup)
    (hup : ∀ e, M.up (M.succ e) = !M.up e)
    (hlo : ∀ e, M.up e = false → M.lo (M.succ e) = M.lo e)
    {a A C : ℝ} (hC : 0 ≤ C) (lev : Fin M.c × Fin M.c → ℝ) (J : Fin M.c × Fin M.c → Set ℝ)
    (hJm : ∀ q, MeasurableSet (J q)) (hJ : ∀ q, J q ⊆ Ioo A a)
    (hJal : ∀ q, ∀ t ∈ J q, M.Alive q.1 t ∧ M.Alive q.2 t)
    (p x : List (Fin M.c × Fin M.c)) (hl : ∀ q ∈ p ++ x, q.1 ≠ q.2)
    (hD : ¬ (wordDiagram M.up M.comp M.rank (p ++ x).get).HasIsolatedChord) (hx : x ≠ []) :
    ∃ K : ℝ, ∀ (pos : Fin M.c → ℝ → ℂ) (η : ℝ), 0 ≤ η → η ≤ 1 →
      (∀ q t, t < a → M.Alive q.1 t → M.Alive q.2 t → t ∉ J q →
        Picture.form ⟨M.c, M.up, M.lo, M.hi, pos⟩ q t = 0) →
      (∀ e, M.up e = false → ∀ q, (q = (e, M.succ e) ∨ q = (M.succ e, e)) → ∀ t ∈ J q,
        ‖Picture.form ⟨M.c, M.up, M.lo, M.hi, pos⟩ q t‖ ≤ C / |t - M.lo e|) →
      (∀ q, (¬ ∃ e, M.up e = false ∧ (q = (e, M.succ e) ∨ q = (M.succ e, e))) → ∀ t ∈ J q,
        ‖Picture.form ⟨M.c, M.up, M.lo, M.hi, pos⟩ q t‖ ≤
          η * (C * |t - lev q| ^ (-(1 / 2) : ℝ))) →
      ‖(Picture.clipAbove ⟨M.c, M.up, M.lo, M.hi, pos⟩ a).wordIntegral x.get‖ ≤ K * η := by
  classical
  have htl : ∀ e, M.up e = false → M.tipLevel e = M.lo e := fun e he => by
    unfold LinkPicture.tipLevel
    rw [if_neg (by simp [he])]
  -- the guards of the letters at the minima lie in `x`
  have hg : ∀ (e : Fin M.c) (j : Fin x.length), M.up e = false →
      (x.get j = (e, M.succ e) ∨ x.get j = (M.succ e, e)) →
      ∃ i, (if M.up e then i < j else j < i) ∧
        ((x.get i).1 = e ∨ (x.get i).2 = e ∨ (x.get i).1 = M.succ e ∨
          (x.get i).2 = M.succ e) ∧
        ¬ (x.get i = (e, M.succ e) ∨ x.get i = (M.succ e, e)) := by
    intro e j he hj
    obtain ⟨J', hJ'v, hJ'⟩ := exists_get_append_right p x j
    obtain ⟨I, hI1, hI2, hI3⟩ := LinkInvariance.exists_guard_of_not_hasIsolatedChord hmem hnd
      (p ++ x).get (fun i => hl _ (List.get_mem _ i)) hD e J' (hup e) (by rw [hJ']; exact hj)
    rw [if_neg (by simp [he])] at hI1
    rcases get_append_cases p x I with ⟨i, hiv, hi⟩ | ⟨i, hiv, hi⟩
    · exfalso
      have := Fin.lt_def.1 hI1
      have := i.2
      omega
    · refine ⟨i, ?_, by rw [← hi]; exact hI2, by rw [← hi]; exact hI3⟩
      rw [if_neg (by simp [he])]
      exact Fin.lt_def.2 (by have := Fin.lt_def.1 hI1; omega)
  obtain ⟨G, hGint, hG0, hGle⟩ := exists_integrableOn_prod_norm_form_le_of_slabs hmem hnd
    (fun e => M.up e = false)
    (fun e he h => by rw [hup e, he] at h; exact absurd h (by decide))
    (fun e he g hg t ht => by
      rw [if_neg (by simp [he]), htl e he]
      rcases hg with rfl | rfl
      · exact ht.1
      · exact (hlo e he).symm.trans_lt ht.1)
    hC lev J hJm hJ hJal x.get hg
  refine ⟨∫ τ in {τ : Fin x.length → ℝ | StrictAnti τ}, G τ, fun pos η hη hη1 h0 h1 h2 => ?_⟩
  -- the last letter is not a letter at a minimum
  have hpos : x.length - 1 < x.length := Nat.sub_lt (List.length_pos_iff.2 hx) one_pos
  have hlast : ¬ ∃ e, M.up e = false ∧
      (x.get ⟨x.length - 1, hpos⟩ = (e, M.succ e) ∨
        x.get ⟨x.length - 1, hpos⟩ = (M.succ e, e)) := by
    rintro ⟨e, he, hj⟩
    obtain ⟨i, hi, -, -⟩ := hg e _ he hj
    rw [if_neg (by simp [he])] at hi
    have h3 : x.length - 1 < (i : ℕ) := Fin.lt_def.1 hi
    have := i.2
    omega
  unfold Picture.wordIntegral
  refine (norm_integral_le_of_norm_le (hGint.const_mul η)
    (Eventually.of_forall fun τ => ?_)).trans_eq (by rw [integral_const_mul, mul_comm])
  refine (Picture.norm_wordIntegrand (Picture.clipAbove ⟨M.c, M.up, M.lo, M.hi, pos⟩ a) x.get
    τ).trans_le ?_
  by_cases hτ : ∀ j, τ j ∈ J (x.get j)
  · calc _ ≤ ∏ j, ‖Picture.form ⟨M.c, M.up, M.lo, M.hi, pos⟩ (x.get j) (τ j)‖ :=
          Finset.prod_le_prod (fun j _ => indicator_nonneg (fun _ _ => norm_nonneg _) _)
            fun j _ => indicator_le_self' (fun _ _ => norm_nonneg _) _
      _ ≤ η * G τ := hGle pos η hη hη1
          (fun e he q hq t ht => by rw [htl e he]; exact h1 e he q hq t ht) h2 _ hlast τ hτ
  · obtain ⟨j, hj⟩ := not_forall.1 hτ
    refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).trans_le (mul_nonneg hη (hG0 τ))
    rw [indicator_apply]
    split_ifs with hal
    · have ha : τ j < a := lt_of_lt_of_le hal.1.2 (min_le_right _ _)
      have ha1 : M.Alive (x.get j).1 (τ j) := ⟨hal.1.1, lt_of_lt_of_le hal.1.2 (min_le_left _ _)⟩
      have ha2 : M.Alive (x.get j).2 (τ j) := ⟨hal.2.1, lt_of_lt_of_le hal.2.2 (min_le_left _ _)⟩
      exact norm_eq_zero.2 (h0 (x.get j) (τ j) ha ha1 ha2 hj)
    · rfl

end Plat

end Kontsevich

end
