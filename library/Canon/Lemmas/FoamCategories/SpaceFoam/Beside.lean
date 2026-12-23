/-
Foams beside each other.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Rows
import Canon.Lemmas.FoamCategories.SpaceFoam.Sides
import Canon.Lemmas.FoamCategories.SpaceFoam.Transport

/-!
# Foams beside each other

Two foams are put into the left and the right half of the square.  Their gaps are multiplied: each
factor has no zeros in the other half, and the signs are chosen such that the product has there the
signs of the other factor.

## Main definitions

* `FoamCat.SpaceFoam.move`: a foam in other coordinates of the plane.
* `FoamCat.SpaceFoam.join`: the foam with the seams and dots of two foams.
* `FoamCat.SpaceFoam.IsApart`: foams which lie on the left and on the right.

## Main results

* `FoamCat.SpaceFoam.IsTube.beside`: two tubes beside each other.
* `FoamCat.SpaceFoam.AreIsotopic.beside`: isotopic pictures beside vertical seams.
-/

open Set
open scoped ContDiff

namespace FoamCat.SpaceFoam

variable {ι ι' : Type} {κ : ι → ℕ × ℕ × ℕ} {κ' : ι' → ℕ × ℕ × ℕ} {N : ℕ} {F A : SpaceFoam ι}
  {B : SpaceFoam ι'} {m b n c : ℝ} {z : ℂ}

/-! ### Changes of the coordinates -/

theorem one_le_abs_mul_add {a : ℝ} (hm : |b| + 1 ≤ m) (ha : 1 ≤ |a|) : 1 ≤ |m * a + b| := by
  have h₁ := abs_sub_abs_le_abs_sub (m * a) (-b)
  rw [sub_neg_eq_add, abs_neg, abs_mul] at h₁
  have h₂ := le_abs_self m
  have := abs_nonneg b
  nlinarith

theorem abs_sub_div_lt_one {a : ℝ} (hm : |b| + 1 ≤ m) (ha : |a| < 1) : |(a - b) / m| < 1 := by
  have h₁ := abs_sub a b
  have := abs_nonneg b
  have hm' : 0 < m := by linarith
  rw [abs_div, abs_of_pos hm', div_lt_one hm']
  linarith

/-- The change of the coordinates of the plane with the scales `m` and `n`. -/
def place (m b n c : ℝ) (z : ℂ) : ℂ := ⟨m * z.re + b, n * z.im + c⟩

theorem contDiff_place : ContDiff ℝ ∞ (place m b n c) :=
  contDiff_mk ((contDiff_const.mul Complex.reCLM.contDiff).add contDiff_const)
    ((contDiff_const.mul Complex.imCLM.contDiff).add contDiff_const)

theorem dx_comp_place {f : ℂ → ℝ} (hf : Differentiable ℝ f) (z : ℂ) :
    dx (fun w => f (place m b n c w)) z = m * dx f (place m b n c z) := by
  have h₁ := hasDerivAt_dx
    (((hf _).comp z (contDiff_place.differentiable (by simp) z) :
      DifferentiableAt ℝ (fun w => f (place m b n c w)) z))
  have h₂ : HasDerivAt (fun x => m * x + b) m z.re := by
    simpa using ((hasDerivAt_id z.re).const_mul m).add_const b
  have h₃ := (hasDerivAt_dx (hf (place m b n c z))).comp z.re h₂
  rw [mul_comm]
  exact h₁.unique h₃

theorem dt_comp_place {f : ℂ → ℝ} (hf : Differentiable ℝ f) (z : ℂ) :
    dt (fun w => f (place m b n c w)) z = n * dt f (place m b n c z) := by
  have h₁ := hasDerivAt_dt
    (((hf _).comp z (contDiff_place.differentiable (by simp) z) :
      DifferentiableAt ℝ (fun w => f (place m b n c w)) z))
  have h₂ : HasDerivAt (fun x => n * x + c) n z.im := by
    simpa using ((hasDerivAt_id z.im).const_mul n).add_const c
  have h₃ := (hasDerivAt_dt (hf (place m b n c z))).comp z.im h₂
  rw [mul_comm]
  exact h₁.unique h₃

/-- The foam in other coordinates of the plane. -/
noncomputable def move (m b n c : ℝ) (F : SpaceFoam ι) : SpaceFoam ι where
  gap k z := F.gap k (place m b n c z)
  dot i := ⟨((F.dot i).re - b) / m, ((F.dot i).im - c) / n⟩

theorem place_dot_move (hm : m ≠ 0) (hn : n ≠ 0) (i : ι) :
    place m b n c ((F.move m b n c).dot i) = F.dot i := by
  apply Complex.ext
  · simp [place, move, mul_div_cancel₀ _ hm]
  · simp [place, move, mul_div_cancel₀ _ hn]

theorem isTransport_move {b' c' r : ℝ} (hF : F.IsLeftDirected κ N) (hm : |b'| + 1 ≤ m)
    (hn : |c'| + 1 ≤ n) (hr : 1 ≤ r) :
    IsTransport κ κ F (F.move m b' n c') m b' (-r) r (fun t => n * t + c') univ id := by
  have hm' : 0 < m := by linarith [abs_nonneg b']
  have hn' : 0 < n := by linarith [abs_nonneg c']
  exact {
    smooth := hF.smooth
    smooth' := fun k => (hF.smooth k).comp contDiff_place
    pos := hm'
    continuousOn := by fun_prop
    strictMonoOn := fun t _ t' _ h => by
      dsimp only
      gcongr
    hasDerivAt := fun t _ => ⟨n, hn', by simpa using ((hasDerivAt_id t).const_mul n).add_const c'⟩
    isOpen := isOpen_univ
    gap := fun _ _ _ _ => rfl
    gap_ne := fun _ _ _ h => absurd (mem_univ _) h
    dot := fun i => ⟨abs_le.1 ((abs_sub_div_lt_one hn (hF.dot i _ _ _ rfl).2.2.2.1).le.trans hr),
      (place_dot_move hm'.ne' hn'.ne' i).symm, rfl⟩
    exists_dot := fun i _ => ⟨i, rfl⟩ }

/-! ### Regular points -/

/-- The conditions on the seams of a left-directed foam, for the gaps `g` at the point `z`. -/
structure IsRegularAt (g : ℕ → ℂ → ℝ) (z : ℂ) : Prop where
  /-- The seams are smooth curves. -/
  seam : ∀ k, g k z = 0 → fderiv ℝ (g k) z ≠ 0
  /-- Two seams which touch cross each other transversally. -/
  vertex : ∀ k l, k < l → g k z = 0 → g l z = 0 → (∃ m, k < m ∧ m < l ∧ 0 < g m z) ∨
    dx (g k) z * dt (g l) z ≠ dt (g k) z * dx (g l) z
  /-- No three seams touch. -/
  corner : ∀ k l m, k < l → l < m → g k z = 0 → g l z = 0 → g m z = 0 →
    ∃ i, k < i ∧ i < m ∧ 0 < g i z

theorem IsLeftDirected.isRegularAt (h : F.IsLeftDirected κ N) (z : ℂ) : IsRegularAt F.gap z :=
  ⟨fun k => h.seam k z, fun k l => h.vertex k l z, fun k l m => h.corner k l m z⟩

/-- Gaps which look alike at `z` and at `z'`, up to positive factors, are regular alike. -/
theorem IsRegularAt.of_eq {g g' : ℕ → ℂ → ℝ} {z' : ℂ} (h : IsRegularAt g z) {r : ℕ → ℝ} {p q : ℝ}
    (hr : ∀ k, 0 < r k) (hp : 0 < p) (hq : 0 < q) (hg : ∀ k, g' k z' = r k * g k z)
    (hx : ∀ k, g k z = 0 → dx (g' k) z' = r k * (p * dx (g k) z))
    (ht : ∀ k, g k z = 0 → dt (g' k) z' = r k * (q * dt (g k) z)) : IsRegularAt g' z' := by
  have h₀ : ∀ k, g' k z' = 0 ↔ g k z = 0 := fun k => by rw [hg, mul_eq_zero_iff_left (hr k).ne']
  have h₁ : ∀ k, 0 < g' k z' ↔ 0 < g k z := fun k => by rw [hg, mul_pos_iff_of_pos_left (hr k)]
  refine ⟨fun k hk h' => ?_, fun k l hkl hk hl => ?_, fun k l m hkl hlm hk hl hm => ?_⟩
  · rw [h₀] at hk
    refine h.seam k hk ?_
    rw [fderiv_eq_zero_iff, hx k hk, ht k hk] at h'
    rw [fderiv_eq_zero_iff]
    simpa [(hr k).ne', hp.ne', hq.ne'] using h'
  · rw [h₀] at hk hl
    simp only [h₁]
    refine (h.vertex k l hkl hk hl).imp_right fun h' he => h' ?_
    rw [hx k hk, hx l hl, ht k hk, ht l hl] at he
    have : r k * r l * p * q ≠ 0 := by
      have := hr k
      have := hr l
      positivity
    exact mul_left_cancel₀ this (by linear_combination he)
  · rw [h₀] at hk hl hm
    simp only [h₁]
    exact h.corner k l m hkl hlm hk hl hm

/-- The left-directed foams stay left-directed when they are made smaller. -/
theorem IsLeftDirected.move {b' c' : ℝ} (h : F.IsLeftDirected κ N) (hm : |b'| + 1 ≤ m)
    (hn : |c'| + 1 ≤ n) : (F.move m b' n c').IsLeftDirected κ N := by
  have hm' : 0 < m := by linarith [abs_nonneg b']
  have hn' : 0 < n := by linarith [abs_nonneg c']
  have hd := fun k => (h.smooth k).differentiable (by simp)
  have hr : ∀ z, IsRegularAt (F.move m b' n c').gap z := fun z =>
    (h.isRegularAt (place m b' n c' z)).of_eq (r := 1) (fun _ => one_pos) hm' hn'
      (fun k => (one_mul _).symm)
      (fun k _ => by rw [Pi.one_apply, one_mul]; exact dx_comp_place (hd k) z)
      (fun k _ => by rw [Pi.one_apply, one_mul]; exact dt_comp_place (hd k) z)
  refine ⟨fun k => (h.smooth k).comp contDiff_place, fun k hk z => h.outer k hk _,
    fun k z hz => h.side k _ (one_le_abs_mul_add hm hz), fun t ht => ?_, fun k z => (hr z).seam k,
    fun k l z => (hr z).vertex k l, fun k l m z => (hr z).corner k l m, fun i b a j hi => ?_⟩
  · obtain ⟨w, hw⟩ := h.ends _ (one_le_abs_mul_add hn ht)
    exact ⟨w, (isTransport_move h hm hn ht).isSlice (abs_le.1 le_rfl) hw⟩
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.dot i b a j hi
    have hv : ∀ k, (F.move m b' n c').gap k ((F.move m b' n c').dot i) = F.gap k (F.dot i) :=
      fun k => congrArg (F.gap k) (place_dot_move hm'.ne' hn'.ne' i)
    exact ⟨h₁, h₂, abs_sub_div_lt_one hm h₃, abs_sub_div_lt_one hn h₄, by simpa only [hv] using h₅⟩

/-! ### Foams beside each other -/

theorem IsRegularAt.mul {a g : ℕ → ℂ → ℝ} (h : IsRegularAt g z)
    (ha : ∀ k, Differentiable ℝ (a k)) (hg : ∀ k, Differentiable ℝ (g k)) (hz : ∀ k, 0 < a k z) :
    IsRegularAt (fun k w => a k w * g k w) z :=
  h.of_eq (p := 1) (q := 1) hz one_pos one_pos (fun _ => rfl)
    (fun k hk => by rw [dx_mul (ha k z) (hg k z), hk, zero_mul, add_zero, one_mul])
    fun k hk => by rw [dt_mul (ha k z) (hg k z), hk, zero_mul, add_zero, one_mul]

/-- The foam with the seams and the dots of `A` and of `B`. -/
def join (e : ℕ → ℝ) (A : SpaceFoam ι) (B : SpaceFoam ι') : SpaceFoam (ι ⊕ ι') where
  gap k z := e k * (A.gap k z * B.gap k z)
  dot := Sum.elim A.dot B.dot

/-- The seams and dots of the foam `A` lie on the left, those of the foam `B` on the right of the
line `re = 0`, where the gaps of both foams have the signs `e`. -/
structure IsApart (e : ℕ → ℝ) (A : SpaceFoam ι) (B : SpaceFoam ι') : Prop where
  /-- The gaps of the first foam are smooth. -/
  contDiff_left : ∀ k, ContDiff ℝ ∞ (A.gap k)
  /-- The gaps of the second foam are smooth. -/
  contDiff_right : ∀ k, ContDiff ℝ ∞ (B.gap k)
  /-- The gaps of the first foam on the right. -/
  left : ∀ k z, 0 ≤ z.re → 0 < e k * A.gap k z
  /-- The gaps of the second foam on the left. -/
  right : ∀ k z, z.re ≤ 0 → 0 < e k * B.gap k z
  /-- The dots of the first foam lie on the left. -/
  dot_left : ∀ i, (A.dot i).re < 0
  /-- The dots of the second foam lie on the right. -/
  dot_right : ∀ i, 0 < (B.dot i).re

/-- A node is seen in every foam which has the same gaps and the same dots there. -/
theorem IsNodeAt.congr {G : SpaceFoam ι'} {g : Node} (h : F.IsNodeAt κ z g) (hg : G.gap = F.gap)
    (e : ι → ι') (he : ∀ i, κ' (e i) = κ i)
    (hd : ∀ i', G.dot i' = z ↔ ∃ i, e i = i' ∧ F.dot i = z) : G.IsNodeAt κ' z g := by
  have hd' : (∀ i, F.dot i ≠ z) → ∀ i, G.dot i ≠ z := fun h' i' hi' => by
    obtain ⟨i, -, hi⟩ := (hd i').1 hi'
    exact h' i hi
  obtain ⟨gap, d⟩ := F
  obtain ⟨gap', d'⟩ := G
  obtain rfl : gap' = gap := hg
  cases g with
  | cup k => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hd' h.2.2.2.2⟩
  | cap k => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hd' h.2.2.2.2⟩
  | cross k l =>
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, hd' h.2.2.2.2.2.2⟩
  | dot b a j =>
    obtain ⟨h₀, i, h₁, h₂, h₃⟩ := h
    refine ⟨h₀, e i, (hd _).2 ⟨i, rfl, h₁⟩, (he i).trans h₂, fun i' hi' => ?_⟩
    obtain ⟨i₂, rfl, hi₂⟩ := (hd _).1 hi'
    rw [h₃ i₂ hi₂]

theorem isSlice_empty (t : ℝ) : F.IsSlice ∅ t [] :=
  ⟨⟨[], by simp⟩, by simp, by simp⟩

theorem gap_join_left (e : ℕ → ℝ) (k : ℕ) :
    (join e A B).gap k = fun z => e k * B.gap k z * A.gap k z :=
  funext fun z => by
    change e k * (A.gap k z * B.gap k z) = _
    ring

theorem gap_join_right (e : ℕ → ℝ) (k : ℕ) :
    (join e A B).gap k = fun z => e k * A.gap k z * B.gap k z :=
  funext fun _ => (mul_assoc _ _ _).symm

namespace IsApart

variable {e : ℕ → ℝ} (h : IsApart e A B)
include h

theorem re_neg {k : ℕ} (hk : A.gap k z = 0) : z.re < 0 :=
  not_le.1 fun h' => by simpa [hk] using h.left k z h'

theorem re_pos {k : ℕ} (hk : B.gap k z = 0) : 0 < z.re :=
  not_le.1 fun h' => by simpa [hk] using h.right k z h'

theorem gap_eq_zero {k : ℕ} : (join e A B).gap k z = 0 ↔ A.gap k z = 0 ∨ B.gap k z = 0 := by
  have : e k ≠ 0 := fun h' => by simpa [h'] using h.left k 0 le_rfl
  change e k * (A.gap k z * B.gap k z) = 0 ↔ _
  rw [mul_eq_zero_iff_left this, mul_eq_zero]

theorem dx_left {k : ℕ} (hk : A.gap k z = 0) :
    dx ((join e A B).gap k) z = e k * B.gap k z * dx (A.gap k) z := by
  have hA := (h.contDiff_left k).differentiable (by simp) z
  have hB := (h.contDiff_right k).differentiable (by simp) z
  rw [gap_join_left, dx_mul (hB.const_mul _) hA, hk, zero_mul, add_zero]

theorem dx_right {k : ℕ} (hk : B.gap k z = 0) :
    dx ((join e A B).gap k) z = e k * A.gap k z * dx (B.gap k) z := by
  have hA := (h.contDiff_left k).differentiable (by simp) z
  have hB := (h.contDiff_right k).differentiable (by simp) z
  rw [gap_join_right, dx_mul (hA.const_mul _) hB, hk, zero_mul, add_zero]

/-- The slices of foams beside each other. -/
theorem isSlice {I J K : Set ℝ} {t : ℝ} {v w : List ℕ} (hv : A.IsSlice I t v)
    (hw : B.IsSlice J t w) (hI : ∀ a < 0, a ∈ K ↔ a ∈ I) (hJ : ∀ a > 0, a ∈ K ↔ a ∈ J) :
    (join e A B).IsSlice K t (v ++ w) := by
  rw [isSlice_iff] at hv hw ⊢
  obtain ⟨⟨L, rfl, h₁, h₂⟩, h₃, h₄⟩ := hv
  obtain ⟨⟨M, rfl, h₁', h₂'⟩, h₃', h₄'⟩ := hw
  refine ⟨⟨L ++ M, by simp, ?_, fun a k => ?_⟩, fun a ha k hk => ?_, ?_⟩
  · rw [List.map_append, List.pairwise_append]
    refine ⟨h₁, h₁', fun a ha b hb => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
    exact (h.re_neg ((h₂ _ _).2 hp).2).trans (h.re_pos ((h₂' _ _).2 hq).2)
  · rw [h.gap_eq_zero, List.mem_append, ← h₂, ← h₂', and_or_left]
    exact or_congr (and_congr_left fun hk => hI a (h.re_neg hk))
      (and_congr_left fun hk => hJ a (h.re_pos hk))
  · rcases h.gap_eq_zero.1 hk with hk | hk
    · rw [h.dx_left hk]
      have := h.re_neg hk
      exact mul_ne_zero (h.right k _ this.le).ne' (h₃ a ((hI a this).1 ha) k hk)
    · rw [h.dx_right hk]
      have := h.re_pos hk
      exact mul_ne_zero (h.left k _ this.le).ne' (h₃' a ((hJ a this).1 ha) k hk)
  · rintro (i | i) hi
    · exact mt (hI _ (h.dot_left i)).1 (h₄ i hi)
    · exact mt (hJ _ (h.dot_right i)).1 (h₄' i hi)

theorem isNodeAt_left {g : Node} (hz : z.re < 0) (hg : A.IsNodeAt κ z g) :
    (join e A B).IsNodeAt (Sum.elim κ κ') z g := by
  refine (hg.scale (a := fun k z => e k * B.gap k z) (fun k => contDiff_const.mul
    (h.contDiff_right k)) h.contDiff_left fun k => (h.right k z hz.le).ne').congr
    (funext (gap_join_left e)) Sum.inl (fun _ => rfl) ?_
  rintro (i | i)
  · simp [join, SpaceFoam.scale]
  · simp only [reduceCtorEq, false_and, exists_false, iff_false]
    exact fun h' => (h.dot_right i).not_gt (h' ▸ hz)

theorem isNodeAt_right {g : Node} (hz : 0 < z.re) (hg : B.IsNodeAt κ' z g) :
    (join e A B).IsNodeAt (Sum.elim κ κ') z g := by
  refine (hg.scale (a := fun k z => e k * A.gap k z) (fun k => contDiff_const.mul
    (h.contDiff_left k)) h.contDiff_right fun k => (h.left k z hz.le).ne').congr
    (funext (gap_join_right e)) Sum.inr (fun _ => rfl) ?_
  rintro (i | i)
  · simp only [reduceCtorEq, false_and, exists_false, iff_false]
    exact fun h' => (h.dot_left i).not_gt (h' ▸ hz)
  · simp [join, SpaceFoam.scale]

theorem re_neg_of_isNodeAt {g : Node} (hg : A.IsNodeAt κ z g) : z.re < 0 := by
  cases g with
  | cup k => exact h.re_neg hg.1
  | cap k => exact h.re_neg hg.1
  | cross k l => exact h.re_neg hg.1
  | dot b a j =>
    obtain ⟨-, i, rfl, -⟩ := hg
    exact h.dot_left i

theorem re_pos_of_isNodeAt {g : Node} (hg : B.IsNodeAt κ' z g) : 0 < z.re := by
  cases g with
  | cup k => exact h.re_pos hg.1
  | cap k => exact h.re_pos hg.1
  | cross k l => exact h.re_pos hg.1
  | dot b a j =>
    obtain ⟨-, i, rfl, -⟩ := hg
    exact h.dot_right i

/-- A picture beside vertical seams on its right. -/
theorem reads_left {t₀ t₁ : ℝ} {x y w : List ℕ} {D : List Layer} (hx : A.Reads κ t₀ x D t₁ y)
    (hw : ∀ t ∈ Icc t₀ t₁, B.IsSlice univ t w) :
    (join e A B).Reads (Sum.elim κ κ') t₀ (x ++ w) (beside [] D w) t₁ (y ++ w) := by
  have hs : ∀ {t v}, A.IsSlice univ t v → B.IsSlice univ t w →
      (join e A B).IsSlice univ t (v ++ w) := fun h₁ h₂ =>
    h.isSlice h₁ h₂ (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  induction hx with
  | nil h' slice => exact .nil h' fun t ht => hs (slice t ht) (hw t ht)
  | @cons t₀ t t' t₁ u v y g D h₀ h₁ below node above rest ih =>
    have hle := rest.le
    obtain ⟨p, hp, hl, hr⟩ := node
    have hp' : p < 0 := h.re_neg_of_isNodeAt hp
    have := Reads.cons (κ := Sum.elim κ κ') (F := join e A B) (u := u) (v := v ++ w) (g := g) h₀ h₁
      (fun s hs' => by
        simpa using hs (below s hs') (hw s ⟨hs'.1, (hs'.2.trans h₁).le.trans hle⟩))
      ⟨p, h.isNodeAt_left hp' hp, by
        simpa using h.isSlice (K := Iio p) hl (isSlice_empty t) (fun _ _ => Iff.rfl)
          fun a ha => iff_of_false (hp'.trans ha).not_gt (notMem_empty a),
        h.isSlice (K := Ioi p) hr (hw t ⟨h₀.le, h₁.le.trans hle⟩) (fun _ _ => Iff.rfl)
          fun a ha => iff_of_true (hp'.trans ha) (mem_univ a)⟩
      (fun s hs' => by
        simpa using hs (above s hs') (hw s ⟨(h₀.trans hs'.1).le, hs'.2.trans hle⟩))
      (by simpa using ih fun s hs' => hw s ⟨(h₀.trans h₁).le.trans hs'.1, hs'.2⟩)
    simpa using this

/-- A picture beside vertical seams on its left. -/
theorem reads_right {t₀ t₁ : ℝ} {x y w : List ℕ} {D : List Layer}
    (hw : ∀ t ∈ Icc t₀ t₁, A.IsSlice univ t w) (hx : B.Reads κ' t₀ x D t₁ y) :
    (join e A B).Reads (Sum.elim κ κ') t₀ (w ++ x) (beside w D []) t₁ (w ++ y) := by
  have hs : ∀ {t v}, A.IsSlice univ t w → B.IsSlice univ t v →
      (join e A B).IsSlice univ t (w ++ v) := fun h₁ h₂ =>
    h.isSlice h₁ h₂ (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  induction hx with
  | nil h' slice => exact .nil h' fun t ht => hs (hw t ht) (slice t ht)
  | @cons t₀ t t' t₁ u v y g D h₀ h₁ below node above rest ih =>
    have hle := rest.le
    obtain ⟨p, hp, hl, hr⟩ := node
    have hp' : 0 < p := h.re_pos_of_isNodeAt hp
    have := Reads.cons (κ := Sum.elim κ κ') (F := join e A B) (u := w ++ u) (v := v) (g := g) h₀ h₁
      (fun s hs' => by
        simpa using hs (hw s ⟨hs'.1, (hs'.2.trans h₁).le.trans hle⟩) (below s hs'))
      ⟨p, h.isNodeAt_right hp' hp, h.isSlice (K := Iio p) (hw t ⟨h₀.le, h₁.le.trans hle⟩) hl
          (fun a ha => iff_of_true (ha.trans hp') (mem_univ a)) fun _ _ => Iff.rfl, by
        simpa using h.isSlice (K := Ioi p) (isSlice_empty t) hr
          (fun a ha => iff_of_false (ha.trans hp').not_gt (notMem_empty a)) fun _ _ => Iff.rfl⟩
      (fun s hs' => by
        simpa using hs (hw s ⟨(h₀.trans hs'.1).le, hs'.2.trans hle⟩) (above s hs'))
      (by simpa using ih fun s hs' => hw s ⟨(h₀.trans h₁).le.trans hs'.1, hs'.2⟩)
    simpa using this

theorem isLeftDirected (hA : A.IsLeftDirected κ N) (hB : B.IsLeftDirected κ' N)
    (he : ∀ k, k = 0 ∨ N ≤ k → e k = 1) : (join e A B).IsLeftDirected (Sum.elim κ κ') N := by
  have hA' := fun k => (h.contDiff_left k).differentiable (by simp)
  have hB' := fun k => (h.contDiff_right k).differentiable (by simp)
  have hr : ∀ z, IsRegularAt (join e A B).gap z := fun z => by
    rcases le_total z.re 0 with hz | hz
    · rw [funext (gap_join_left e)]
      exact (hA.isRegularAt z).mul (fun k => (hB' k).const_mul _) hA' fun k => h.right k z hz
    · rw [funext (gap_join_right e)]
      exact (hB.isRegularAt z).mul (fun k => (hA' k).const_mul _) hB' fun k => h.left k z hz
  refine ⟨fun k => contDiff_const.mul ((h.contDiff_left k).mul (h.contDiff_right k)),
    fun k hk z => ?_, fun k z hz => ?_, fun t ht => ?_, fun k z => (hr z).seam k,
    fun k l z => (hr z).vertex k l, fun k l m z => (hr z).corner k l m, ?_⟩
  · change e k * (A.gap k z * B.gap k z) = 1
    rw [he k hk, hA.outer k hk, hB.outer k hk, one_mul, one_mul]
  · rw [Ne, h.gap_eq_zero, not_or]
    exact ⟨hA.side k z hz, hB.side k z hz⟩
  · obtain ⟨v, hv⟩ := hA.ends t ht
    obtain ⟨w, hw⟩ := hB.ends t ht
    exact ⟨v ++ w, h.isSlice hv hw (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl⟩
  · rintro (i | i) b a j hi
    · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hA.dot i b a j hi
      have hp := fun k => h.right k (A.dot i) (h.dot_left i).le
      refine ⟨h₁, h₂, h₃, h₄, ?_⟩
      rw [funext (gap_join_left e)]
      exact ⟨mul_pos (hp _) h₅, mul_pos (hp _) h₆, fun k hk hk' =>
        mul_neg_of_pos_of_neg (hp k) (h₇ k hk hk')⟩
    · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hB.dot i b a j hi
      have hp := fun k => h.left k (B.dot i) (h.dot_right i).le
      refine ⟨h₁, h₂, h₃, h₄, ?_⟩
      rw [funext (gap_join_right e)]
      exact ⟨mul_pos (hp _) h₅, mul_pos (hp _) h₆, fun k hk hk' =>
        mul_neg_of_pos_of_neg (hp k) (h₇ k hk hk')⟩

end IsApart

section Tubes

variable {A : ℝ → SpaceFoam ι} {B : ℝ → SpaceFoam ι'} {e : ℕ → ℝ} {h h' g g' : ℕ → ℝ → ℝ}

theorem IsTube.join (hA : IsTube κ N A h h') (hB : IsTube κ' N B g g')
    (hAB : ∀ s, IsApart e (A s) (B s)) (he : ∀ k, k = 0 ∨ N ≤ k → e k = 1) :
    IsTube (Sum.elim κ κ') N (fun s => SpaceFoam.join e (A s) (B s))
      (fun k a => e k * (h k a * g k a)) (fun k a => e k * (h' k a * g' k a)) where
  isLeftDirected s := (hAB s).isLeftDirected (hA.isLeftDirected s) (hB.isLeftDirected s) he
  gap k := contDiff_const.mul ((hA.gap k).mul (hB.gap k))
  dot i := by
    rcases i with i | i
    · exact hA.dot i
    · exact hB.dot i
  fixed s k z hz := congrArg (e k * ·) (congrArg₂ _ (hA.fixed s k z hz) (hB.fixed s k z hz))
  below s k z hz := congrArg (e k * ·) (congrArg₂ _ (hA.below s k z hz) (hB.below s k z hz))
  above s k z hz := congrArg (e k * ·) (congrArg₂ _ (hA.above s k z hz) (hB.above s k z hz))

theorem IsTube.move {m b : ℝ} (hA : IsTube κ N A h h') (hm : |b| + 1 ≤ m) :
    IsTube κ N (fun s => (A s).move m b 1 0) (fun k a => h k (m * a + b))
      (fun k a => h' k (m * a + b)) where
  isLeftDirected s := (hA.isLeftDirected s).move hm (by simp)
  gap k := (hA.gap k).comp (contDiff_fst.prodMk (contDiff_place.comp contDiff_snd))
  dot i := contDiff_mk (((Complex.reCLM.contDiff.comp (hA.dot i)).sub contDiff_const).div_const _)
    (((Complex.imCLM.contDiff.comp (hA.dot i)).sub contDiff_const).div_const _)
  fixed s k z hz := hA.fixed s k _ (hz.imp (one_le_abs_mul_add hm) (one_le_abs_mul_add (by simp)))
  below s k z hz := hA.below s k _ (by simpa [place] using hz)
  above s k z hz := hA.above s k _ (by simpa [place] using hz)

end Tubes

/-! ### The signs of the gaps at the sides -/

section Signs

variable {O : Finset ℕ} {x y : List ℕ} {h g : ℕ → ℝ → ℝ}

/-- The signs of the gaps between `N` sheets where the cuts of `O` are open. -/
noncomputable def gapSign (N : ℕ) (O : Finset ℕ) (k : ℕ) : ℝ :=
  if 0 < k ∧ k < N ∧ k ∉ O then -1 else 1

theorem gapSign_of_outer {k : ℕ} (hk : k = 0 ∨ N ≤ k) : gapSign N O k = 1 :=
  if_neg fun h => by omega

theorem gapSign_of_inner {k : ℕ} (hk : 0 < k) (hk' : k < N) :
    gapSign N O k = if k ∈ O then 1 else -1 := by
  simp [gapSign, hk, hk']

/-- On the left the open cuts are those which the letters leave open. -/
theorem rowProd_left {xs : List ℝ} {k : ℕ} {a : ℝ} (hxs : xs.length = x.length)
    (ha : ∀ p ∈ xs, a < p) :
    0 < (if k ∈ openAt O x then 1 else -1) * ((if k ∈ O then 1 else -1) * rowProd xs x k a) := by
  induction x generalizing xs with
  | nil =>
    obtain rfl : xs = [] := List.length_eq_zero_iff.1 hxs
    by_cases hk : k ∈ O <;> simp [hk, rowProd]
  | cons l x ih =>
    obtain ⟨p, xs, rfl⟩ := List.exists_of_length_succ xs hxs
    have h₁ := ih (xs := xs) (by simpa using hxs) fun q hq => ha q (List.mem_cons_of_mem _ hq)
    have h₂ : a - p < 0 := sub_neg.2 (ha p List.mem_cons_self)
    simp only [rowProd_cons, openAt_cons, Finset.mem_symmDiff, Finset.mem_singleton]
    by_cases hl : l = k
    · subst hl
      have h₃ : (if l ∈ openAt O x ∧ ¬l = l ∨ l = l ∧ l ∉ openAt O x then (1 : ℝ) else -1) =
          -if l ∈ openAt O x then 1 else -1 := by
        by_cases hk : l ∈ openAt O x <;> simp [hk]
      rw [h₃, if_pos rfl]
      nlinarith
    · simpa [hl, Ne.symm hl] using h₁

theorem IsRow.pos_right (hh : IsRow N O x h) {a : ℝ} (ha : 1 ≤ a) (k : ℕ) :
    0 < gapSign N O k * h k a := by
  by_cases hk : k = 0 ∨ N ≤ k
  · rw [gapSign_of_outer hk, hh.outer k hk, one_mul]
    exact one_pos
  obtain ⟨xs, -, -, h₂, h₃⟩ := hh.exists_rowProd
  obtain ⟨e, -, he, h₄⟩ := h₃ k (by omega) (by omega)
  have : 0 < rowProd xs x k a := List.prod_pos fun b hb => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
    split_ifs
    · exact sub_pos.2 (((abs_lt.1 (h₂ _ (List.of_mem_zip hp).1)).2).trans_le ha)
    · exact one_pos
  rw [gapSign_of_inner (by omega) (by omega), h₄]
  split_ifs
  · exact mul_pos one_pos (mul_pos (he a) this)
  · have := mul_pos (he a) this
    linarith

theorem IsRow.pos_left (hh : IsRow N O x h) {a : ℝ} (ha : a ≤ -1) (k : ℕ) :
    0 < gapSign N (openAt O x) k * h k a := by
  by_cases hk : k = 0 ∨ N ≤ k
  · rw [gapSign_of_outer hk, hh.outer k hk, one_mul]
    exact one_pos
  obtain ⟨xs, h₀, -, h₂, h₃⟩ := hh.exists_rowProd
  obtain ⟨e, -, he, h₄⟩ := h₃ k (by omega) (by omega)
  have := rowProd_left (O := O) (k := k) h₀ fun p hp => ha.trans_lt (abs_lt.1 (h₂ p hp)).1
  rw [gapSign_of_inner (by omega) (by omega), h₄]
  refine (mul_pos (he a) this).trans_eq ?_
  split_ifs <;> ring

/-- A function without zeros keeps its sign. -/
theorem pos_of_ne_zero {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ t, f t ≠ 0) {t₀ : ℝ} (h₀ : 0 < f t₀)
    (t : ℝ) : 0 < f t := by
  by_contra ht
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨t, not_lt.1 ht⟩ ⟨t₀, h₀.le⟩
  exact h s hs

theorem gapSign_ne_zero (N : ℕ) (O : Finset ℕ) (k : ℕ) : gapSign N O k ≠ 0 := by
  unfold gapSign
  split_ifs <;> norm_num

variable {A : ℝ → SpaceFoam ι} {B : ℝ → SpaceFoam ι'} {h' g' : ℕ → ℝ → ℝ}

theorem IsTube.pos (hA : IsTube κ N A h h') (s : ℝ) (k : ℕ) (hz : 1 ≤ |z.re|) {P : Finset ℕ}
    (hP : 0 < gapSign N P k * h k z.re) : 0 < gapSign N P k * (A s).gap k z := by
  rw [hA.fixed s k z (.inl hz)]
  have hc : Continuous fun t : ℝ => (⟨z.re, t⟩ : ℂ) :=
    (contDiff_mk contDiff_const contDiff_id).continuous
  refine pos_of_ne_zero (f := fun t => gapSign N P k * (A 0).gap k ⟨z.re, t⟩)
    (continuous_const.mul (((hA.isLeftDirected 0).smooth k).continuous.comp hc))
    (fun t => mul_ne_zero (gapSign_ne_zero N P k) ((hA.isLeftDirected 0).side k _ hz))
    (t₀ := -1) ?_ z.im
  rwa [hA.below 0 k ⟨z.re, -1⟩ le_rfl]

/-- Two tubes, each in its half. -/
theorem IsTube.isApart (hA : IsTube κ N A h h') (hB : IsTube κ' N B g g')
    (hh : IsRow N (openAt O y) x h) (hg : IsRow N O y g) (s : ℝ) :
    IsApart (gapSign N (openAt O y)) ((A s).move 2 1 1 0) ((B s).move 2 (-1) 1 0) where
  contDiff_left k := ((hA.isLeftDirected s).smooth k).comp contDiff_place
  contDiff_right k := ((hB.isLeftDirected s).smooth k).comp contDiff_place
  left k z hz := by
    have : 1 ≤ 2 * z.re + 1 := by linarith
    exact hA.pos s k (this.trans (le_abs_self _)) (hh.pos_right this k)
  right k z hz := by
    have : 2 * z.re + -1 ≤ -1 := by linarith
    exact hB.pos s k (le_abs.2 (.inr (le_neg.1 this))) (hg.pos_left this k)
  dot_left i := by
    have := (abs_lt.1 ((hA.isLeftDirected s).dot i _ _ _ rfl).2.2.1).2
    change (((A s).dot i).re - 1) / 2 < 0
    linarith
  dot_right i := by
    have := (abs_lt.1 ((hB.isLeftDirected s).dot i _ _ _ rfl).2.2.1).1
    change 0 < (((B s).dot i).re - -1) / 2
    linarith

theorem rowProd_append {xs ys : List ℝ} (hxs : xs.length = x.length) (k : ℕ) (a : ℝ) :
    rowProd (xs ++ ys) (x ++ y) k a = rowProd xs x k a * rowProd ys y k a := by
  simp [rowProd, List.zip_append hxs]

/-- The rows of words beside each other. -/
theorem IsRow.beside (hh : IsRow N (openAt O y) x h) (hg : IsRow N O y g) : IsRow N O (x ++ y)
    fun k a => gapSign N (openAt O y) k * (h k (2 * a + 1) * g k (2 * a + -1)) where
  colour k hk := (List.mem_append.1 hk).elim (hh.colour k) (hg.colour k)
  outer k hk a := by rw [gapSign_of_outer hk, hh.outer k hk, hg.outer k hk, one_mul, one_mul]
  exists_rowProd := by
    obtain ⟨xs, h₀, h₁, h₂, h₃⟩ := hh.exists_rowProd
    obtain ⟨ys, h₀', h₁', h₂', h₃'⟩ := hg.exists_rowProd
    refine ⟨(xs.map fun p => (p - 1) / 2) ++ ys.map fun p => (p - -1) / 2, by simp [h₀, h₀'], ?_,
      fun a ha => ?_, fun k hk hk' => ?_⟩
    · rw [List.pairwise_append, List.pairwise_map, List.pairwise_map]
      refine ⟨h₁.imp fun h => by linarith, h₁'.imp fun h => by linarith, fun a ha b hb => ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
      linarith [(abs_lt.1 (h₂ p hp)).2, (abs_lt.1 (h₂' q hq)).1]
    · rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
        exact abs_sub_div_lt_one (by norm_num) (h₂ p hp)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
        exact abs_sub_div_lt_one (by norm_num) (h₂' p hp)
    · obtain ⟨e, he, he', h₄⟩ := h₃ k hk hk'
      obtain ⟨e₁, he₁, he₁', h₄'⟩ := h₃' k hk hk'
      obtain ⟨c, hc, h₅⟩ := exists_rowProd_affine two_pos 1 xs x k
      obtain ⟨c', hc', h₅'⟩ := exists_rowProd_affine two_pos (-1) ys y k
      refine ⟨fun a => e (2 * a + 1) * e₁ (2 * a + -1) * (c * c'),
        ((he.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
          (he₁.comp ((contDiff_const.mul contDiff_id).add contDiff_const))).mul contDiff_const,
        fun a => mul_pos (mul_pos (he' _) (he₁' _)) (mul_pos hc hc'), fun a => ?_⟩
      rw [rowProd_append (by simpa using h₀), gapSign_of_inner hk hk', h₄, h₄', h₅, h₅']
      split_ifs <;> ring

/-- The tube of two tubes beside each other. -/
theorem IsTube.beside (hA : IsTube κ N A h h') (hB : IsTube κ' N B g g')
    (hh : IsRow N (openAt O y) x h) (hg : IsRow N O y g) :
    IsTube (Sum.elim κ κ') N (fun s => SpaceFoam.join (gapSign N (openAt O y))
        ((A s).move 2 1 1 0) ((B s).move 2 (-1) 1 0))
      (fun k a => gapSign N (openAt O y) k * (h k (2 * a + 1) * g k (2 * a + -1)))
      (fun k a => gapSign N (openAt O y) k * (h' k (2 * a + 1) * g' k (2 * a + -1))) :=
  (hA.move (by norm_num)).join (hB.move (by norm_num)) (hA.isApart hB hh hg)
    fun _ => gapSign_of_outer

end Signs

/-! ### Isotopic pictures beside vertical seams -/

section Isotopic

variable {O : Finset ℕ} {x y u v : List ℕ} {A B : List Layer}

theorem Reads.isPath {t₀ t₁ : ℝ} (h : F.Reads κ t₀ x A t₁ y) : IsPath x A y := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => exact ⟨rfl, ih⟩

theorem Reads.move {m b t₀ t₁ : ℝ} (h : F.Reads κ t₀ x A t₁ y) (hF : F.IsLeftDirected κ N)
    (hm : |b| + 1 ≤ m) (h₀ : -1 ≤ t₀) (h₁ : t₁ ≤ 1) : (F.move m b 1 0).Reads κ t₀ x A t₁ y :=
  (isTransport_move hF hm (by simp) le_rfl).reads ⟨h₀, h.le.trans h₁⟩ ⟨h₀.trans h.le, h₁⟩
    (by simpa using h)

theorem IsSlice.move {m b t : ℝ} (h : F.IsSlice univ t x) (hF : F.IsLeftDirected κ N)
    (hm : |b| + 1 ≤ m) (ht : t ∈ Icc (-1) 1) : (F.move m b 1 0).IsSlice univ t x := by
  simpa using (isTransport_move hF hm (by simp) le_rfl).isSlice ht (I := univ) (w := x)
    (by simpa using h)

/-- Isotopic pictures beside vertical seams on their right. -/
theorem AreIsotopic.beside_right (hv : ∀ k ∈ v, 0 < k ∧ k < N)
    (h : AreIsotopic N (openAt O v) x y A B) :
    AreIsotopic N O (x ++ v) (y ++ v) (SpaceFoam.beside [] A v) (SpaceFoam.beside [] B v) := by
  obtain ⟨ι, _, κ, F, h, h', hF, hh, hh', h₀, h₁⟩ := h
  obtain ⟨g, hg⟩ := exists_isRow O hv
  obtain ⟨V, hV, hVv⟩ := hg.exists_isTube hg fun _ => (0, 0, 0)
  have hs : ∀ t ∈ Icc (-1 : ℝ) 1, (V.move 2 (-1) 1 0).IsSlice univ t v := fun t ht =>
    (hVv t).move (hV.isLeftDirected 0) (by norm_num) ht
  exact ⟨ι ⊕ Empty, inferInstance, _, _, _, _, hF.beside hV hh hg, hh.beside hg, hh'.beside hg,
    (hF.isApart hV hh hg 0).reads_left
      (h₀.move (hF.isLeftDirected 0) (by norm_num) le_rfl le_rfl) hs,
    (hF.isApart hV hh hg 1).reads_left
      (h₁.move (hF.isLeftDirected 1) (by norm_num) le_rfl le_rfl) hs⟩

/-- Isotopic pictures beside vertical seams on their left. -/
theorem AreIsotopic.beside_left (hu : ∀ k ∈ u, 0 < k ∧ k < N) (h : AreIsotopic N O x y A B) :
    AreIsotopic N O (u ++ x) (u ++ y) (SpaceFoam.beside u A []) (SpaceFoam.beside u B []) := by
  obtain ⟨ι, _, κ, F, h, h', hF, hh, hh', h₀, h₁⟩ := h
  obtain ⟨g, hg⟩ := exists_isRow (openAt O x) hu
  obtain ⟨V, hV, hVu⟩ := hg.exists_isTube hg fun _ => (0, 0, 0)
  have hs : ∀ t ∈ Icc (-1 : ℝ) 1, (V.move 2 1 1 0).IsSlice univ t u := fun t ht =>
    (hVu t).move (hV.isLeftDirected 0) (by norm_num) ht
  have hxy := h₀.isPath.openAt_eq (O := O)
  refine ⟨Empty ⊕ ι, inferInstance, _, _, _, _, hV.beside hF hg hh, hg.beside hh, ?_,
    (hV.isApart hF hg hh 0).reads_right hs
      (h₀.move (hF.isLeftDirected 0) (by norm_num) le_rfl le_rfl),
    (hV.isApart hF hg hh 1).reads_right hs
      (h₁.move (hF.isLeftDirected 1) (by norm_num) le_rfl le_rfl)⟩
  rw [hxy]
  exact (hxy ▸ hg).beside hh'

/-- **Isotopic pictures beside vertical seams are isotopic.** -/
theorem AreIsotopic.beside (hu : ∀ k ∈ u, 0 < k ∧ k < N) (hv : ∀ k ∈ v, 0 < k ∧ k < N)
    (h : AreIsotopic N (openAt O v) x y A B) :
    AreIsotopic N O (u ++ x ++ v) (u ++ y ++ v) (SpaceFoam.beside u A v)
      (SpaceFoam.beside u B v) := by
  simpa [beside_beside] using (h.beside_right hv).beside_left hu

end Isotopic

end FoamCat.SpaceFoam
