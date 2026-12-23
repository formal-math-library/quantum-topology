import Canon.Lemmas.GarsideBaxter.Artin.Affine.Basic
import Canon.Lemmas.GarsideBaxter.Artin.Root
import Canon.Lemmas.GarsideBaxter.Artin.Supported

/-!
# The skew form of a word

For a word `l` of indices the skew form is the antisymmetrised Euler form of the letters of `l`,
defined on the whole space by recursion on the word.

* `GarsideBaxter.rowForm`, `GarsideBaxter.skewForm`: the forms.
* `GarsideBaxter.skewForm_rotate`: moving the first letter to the end transforms the form by that
  generator.
-/

namespace GarsideBaxter

open CoxeterMatrix

variable {B : Type*}

variable (M : CoxeterMatrix B)

/-- The part of the row of `s` that lies in the word `r`. -/
noncomputable def rowForm (r : List B) (s : B) : (B → ℝ) →ₗ[ℝ] ℝ :=
  (r.map fun j => M.geometricCartanMatrix s j • LinearMap.proj j).sum

/-- The row of the empty word. -/
@[simp] theorem rowForm_nil (s : B) (x : B → ℝ) : rowForm M [] s x = 0 := by simp [rowForm]

/-- The row of a word with one more letter. -/
@[simp] theorem rowForm_cons (j : B) (r : List B) (s : B) (x : B → ℝ) :
    rowForm M (j :: r) s x = M.geometricCartanMatrix s j * x j + rowForm M r s x := by
  simp [rowForm]

/-- The row of a word with one more letter at the end. -/
@[simp] theorem rowForm_append_singleton (r : List B) (j s : B) (x : B → ℝ) :
    rowForm M (r ++ [j]) s x = rowForm M r s x + M.geometricCartanMatrix s j * x j := by
  induction r with
  | nil => simp
  | cons a r ih => simp [ih, add_assoc]

/-- The row only sees the coordinates in the word. -/
theorem rowForm_congr {r : List B} (s : B) {x x' : B → ℝ} (h : ∀ b ∈ r, x b = x' b) :
    rowForm M r s x = rowForm M r s x' := by
  induction r with
  | nil => simp
  | cons a r ih => simp [h a, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- A vanishing entry is an entry `2`. -/
theorem eq_two_of_geometricCartanMatrix_eq_zero {s j : B}
    (h : M.geometricCartanMatrix s j = 0) : M s j = 2 := by
  by_cases h0 : M s j = 0
  · simp [geometricCartanMatrix, h0] at h
  by_contra h2
  have hne : s ≠ j := by rintro rfl; simp [M.geometricCartanMatrix_self] at h
  have h3 : (3 : ℝ) ≤ M s j := by
    have := M.off_diagonal s j hne
    exact_mod_cast (by omega : 3 ≤ M s j)
  simp only [geometricCartanMatrix, Matrix.of_apply, h0, if_false, mul_eq_zero] at h
  refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' (h.resolve_left (by norm_num))
  · have : (0 : ℝ) ≤ Real.pi / M s j := by positivity
    linarith [Real.pi_pos]
  · calc Real.pi / M s j ≤ Real.pi / 3 := by gcongr
      _ < Real.pi / 2 := by linarith [Real.pi_pos]

/-- The skew form of a word. -/
noncomputable def skewForm : List B → LinearMap.BilinForm ℝ (B → ℝ)
  | [] => 0
  | s :: r => skewForm r - (LinearMap.proj s : (B → ℝ) →ₗ[ℝ] ℝ).smulRight (rowForm M r s) +
      (rowForm M r s).smulRight (LinearMap.proj s : (B → ℝ) →ₗ[ℝ] ℝ)

/-- The form of the empty word. -/
@[simp] theorem skewForm_nil (x y : B → ℝ) : skewForm M [] x y = 0 := by simp [skewForm]

/-- The form of a word with one more letter in front. -/
theorem skewForm_cons (s : B) (r : List B) (x y : B → ℝ) :
    skewForm M (s :: r) x y =
      skewForm M r x y - (x s * rowForm M r s y - y s * rowForm M r s x) := by
  simp [skewForm]
  ring

/-- The form of a word with one more letter at the end. -/
theorem skewForm_append_singleton (r : List B) (s : B) (x y : B → ℝ) :
    skewForm M (r ++ [s]) x y =
      skewForm M r x y + (x s * rowForm M r s y - y s * rowForm M r s x) := by
  induction r with
  | nil => simp [skewForm_cons]
  | cons a r ih =>
    rw [List.cons_append, skewForm_cons, ih, skewForm_cons, rowForm_append_singleton,
      rowForm_append_singleton, rowForm_cons, rowForm_cons, M.geometricCartanMatrix_comm a s]
    ring

/-- The form is antisymmetric. -/
theorem skewForm_flip (l : List B) (x y : B → ℝ) : skewForm M l y x = -skewForm M l x y := by
  induction l with
  | nil => simp
  | cons s r ih => rw [skewForm_cons, skewForm_cons, ih]; ring

/-- The form only sees the coordinates in the word. -/
theorem skewForm_congr {l : List B} {x x' y y' : B → ℝ} (hx : ∀ b ∈ l, x b = x' b)
    (hy : ∀ b ∈ l, y b = y' b) : skewForm M l x y = skewForm M l x' y' := by
  induction l with
  | nil => simp
  | cons s r ih =>
    rw [skewForm_cons, skewForm_cons, ih (fun b hb => hx b (List.mem_cons_of_mem _ hb))
      (fun b hb => hy b (List.mem_cons_of_mem _ hb)), hx s List.mem_cons_self,
      hy s List.mem_cons_self, rowForm_congr M s fun b hb => hx b (List.mem_cons_of_mem _ hb),
      rowForm_congr M s fun b hb => hy b (List.mem_cons_of_mem _ hb)]

variable [Fintype B] [DecidableEq B]

/-- A generator changes the coordinate of its letter only. -/
theorem titsRepresentation_simple_apply_of_ne {s r : B} (h : r ≠ s) (x : B → ℝ) :
    M.titsRepresentation (M.simple s) x r = x r := by
  rw [M.titsRepresentation_simple_apply', if_neg h, sub_zero]

/-- A generator on a vector supported in its word. -/
theorem titsRepresentation_simple_apply_self {s : B} {r : List B} (hl : (s :: r).Nodup)
    {x : B → ℝ} (hx : IsSupported (s :: r) x) :
    M.titsRepresentation (M.simple s) x s = -x s - rowForm M r s x := by
  have key : ∀ l : List B, l.Nodup →
      ∑ q ∈ l.toFinset, x q * M.geometricCartanMatrix q s = rowForm M l s x := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
      rw [List.toFinset_cons, Finset.sum_insert (by simpa using ha), ih hl, rowForm_cons,
        M.geometricCartanMatrix_comm s a]
      ring
  rw [M.titsRepresentation_simple_apply', if_pos rfl, ← Finset.sum_subset
      (Finset.subset_univ (s :: r).toFinset) (fun q _ hq => by
        rw [hx q (by simpa using hq), zero_mul]),
    key _ hl, rowForm_cons, M.geometricCartanMatrix_self]
  ring

/-- A generator of a word keeps the vectors supported in it. -/
theorem IsSupported.simple_apply {l : List B} {s : B} (hs : s ∈ l) {x : B → ℝ}
    (h : IsSupported l x) : IsSupported l (M.titsRepresentation (M.simple s) x) := fun b hb => by
  rw [titsRepresentation_simple_apply_of_ne M (r := b) (fun e => hb (by rwa [e])), h b hb]

/-- Moving the first letter to the end changes the skew form by that generator. -/
theorem skewForm_rotate {s : B} {r : List B} (hl : (s :: r).Nodup) {x y : B → ℝ}
    (hx : IsSupported (s :: r) x) (hy : IsSupported (s :: r) y) :
    skewForm M (r ++ [s]) (M.titsRepresentation (M.simple s) x)
      (M.titsRepresentation (M.simple s) y) = skewForm M (s :: r) x y := by
  have hr : ∀ (z : B → ℝ), ∀ b ∈ r, M.titsRepresentation (M.simple s) z b = z b := fun z b hb =>
    titsRepresentation_simple_apply_of_ne M (r := b)
      (fun e => (List.nodup_cons.1 hl).1 (by rwa [← e])) z
  rw [skewForm_append_singleton, skewForm_cons, skewForm_congr M (hr x) (hr y),
    rowForm_congr M s (hr x), rowForm_congr M s (hr y),
    titsRepresentation_simple_apply_self M hl hx, titsRepresentation_simple_apply_self M hl hy]
  ring

end GarsideBaxter
