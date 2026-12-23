/-
Functions of connections over the families of metrics of a cube, which split where the metrics
break.
-/
import Canon.InstantonFloer.CubeFamily
import Canon.Lemmas.FurtherProofs.SingularCube.LastTimes
import Mathlib.Data.Pi.Interval

/-!
# Perturbations over the families of a cube

Between two vertices of a cube the pieces in the balls move.  If they form two groups, one long
before the other, then there is a long cylinder over a vertex in between.  The perturbation of this
vertex is switched on there.  Each pair of vertices has further perturbations, which act before the
first and after the last of its pieces, unless these are far from each other.  They are also used
between all larger pairs of vertices, as long as the pair begins and ends at long cylinders.  So the
sum of all these perturbations splits where the metric breaks.

## Main definitions

* `FurtherProofs.SingularCube.cylinderWeight T v s u τ`: the weight of the cylinder over `s`.
* `FurtherProofs.SingularCube.IsCollarTerm R s r p`: perturbations of the pair `s`, `r`.
* `FurtherProofs.SingularCube.familyFunction`: the functions.

## Main results

* `FurtherProofs.SingularCube.familyFunction_eq_left`,
  `FurtherProofs.SingularCube.familyFunction_eq_right`: they split.
-/

open SingularInstanton Finset
open scoped ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

variable {N : ℕ} {v m s r u : Fin N → Fin 2} {τ τ' : Fin N → ℝ} {t T R : ℝ} {i : Fin N}

/-! ### The slices -/

theorem mem_differing : i ∈ differing v u ↔ v i ≠ u i := by simp [differing]

theorem mem_differing_iff (h₁ : m ≤ v) (h₂ : u ≤ m) :
    i ∈ differing v u ↔ i ∈ differing v m ∨ i ∈ differing m u := by
  have key : ∀ a b c : Fin 2, b ≤ a → c ≤ b → (a ≠ c ↔ a ≠ b ∨ b ≠ c) := by decide
  simpa only [mem_differing] using key (v i) (m i) (u i) (h₁ i) (h₂ i)

theorem differing_eq_union (h₁ : m ≤ v) (h₂ : u ≤ m) :
    differing v u = differing v m ∪ differing m u := by
  ext i
  rw [mem_differing_iff h₁ h₂, mem_union]

private theorem disjoint_differing (h₁ : m ≤ v) (h₂ : u ≤ m) :
    Disjoint (differing v m) (differing m u) := by
  have key : ∀ a b c : Fin 2, b ≤ a → c ≤ b → a ≠ b → b ≠ c → False := by decide
  exact disjoint_left.2 fun i hi hi' =>
    key (v i) (m i) (u i) (h₁ i) (h₂ i) (mem_differing.1 hi) (mem_differing.1 hi')

theorem mem_differing_of_mem_Icc (hs : s ∈ Finset.Icc u v) (hr : r ∈ Finset.Icc u v)
    (hi : i ∈ differing s r) : i ∈ differing v u := by
  have key : ∀ a b c d : Fin 2, c ≤ a → b ≤ c → d ≤ a → b ≤ d → c ≠ d → a ≠ b := by decide
  obtain ⟨hs, hs'⟩ := mem_Icc.1 hs
  obtain ⟨hr, hr'⟩ := mem_Icc.1 hr
  exact mem_differing.2 (key _ _ _ _ (hs' i) (hs i) (hr' i) (hr i) (mem_differing.1 hi))

/-- Before the later pieces the slices are those of the first part. -/
theorem sliceVertex_eq_left (h : ∀ j ∈ differing m u, t ≤ τ j) :
    sliceVertex v u τ t = sliceVertex v m τ t := funext fun i => by
  by_cases hi : i ∈ differing m u
  · rw [sliceVertex, sliceVertex, if_pos (h i hi), if_pos (h i hi)]
  · rw [sliceVertex, sliceVertex, not_not.1 (mt mem_differing.2 hi)]

/-- After the earlier pieces the slices are those of the second part. -/
theorem sliceVertex_eq_right (h : ∀ i ∈ differing v m, τ i < t) :
    sliceVertex v u τ t = sliceVertex m u τ t := funext fun i => by
  by_cases hi : i ∈ differing v m
  · rw [sliceVertex, sliceVertex, if_neg (h i hi).not_ge, if_neg (h i hi).not_ge]
  · rw [sliceVertex, sliceVertex, not_not.1 (mt mem_differing.2 hi)]

/-- Before all pieces the slice is that of the first vertex. -/
theorem sliceVertex_of_le (h : ∀ i ∈ differing v u, t ≤ τ i) : sliceVertex v u τ t = v :=
  funext fun i => by
    by_cases hi : i ∈ differing v u
    · rw [sliceVertex, if_pos (h i hi)]
    · rw [sliceVertex, not_not.1 (mt mem_differing.2 hi), ite_self]

/-- After all pieces the slice is that of the second vertex. -/
theorem sliceVertex_of_lt (h : ∀ i ∈ differing v u, τ i < t) : sliceVertex v u τ t = u :=
  funext fun i => by
    by_cases hi : i ∈ differing v u
    · rw [sliceVertex, if_neg (h i hi).not_ge]
    · rw [sliceVertex, not_not.1 (mt mem_differing.2 hi), ite_self]

/-- The slices move with the pieces. -/
theorem sliceVertex_congr {c : ℝ} (h : ∀ i ∈ differing v u, τ' i = τ i + c) :
    sliceVertex v u τ' (t + c) = sliceVertex v u τ t := funext fun i => by
  by_cases hi : i ∈ differing v u
  · simp only [sliceVertex, h i hi, add_le_add_iff_right]
  · rw [sliceVertex, sliceVertex, not_not.1 (mt mem_differing.2 hi), ite_self, ite_self]

/-- The slices lie between the two vertices. -/
theorem sliceVertex_mem_Icc (h : u ≤ v) : sliceVertex v u τ t ∈ Finset.Icc u v := by
  refine mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩ <;> rw [sliceVertex] <;> split_ifs
  exacts [h i, le_rfl, le_rfl, h i]

/-! ### The weights of the cylinders -/

/-- **The weight of the cylinder over the vertex `s`** between `v` and `u`: it is `1` if the pieces
before `s` come long before those after `s`. -/
def cylinderWeight (T : ℝ) (v s u : Fin N → Fin 2) (τ : Fin N → ℝ) : ℝ :=
  ∏ i ∈ differing v s, ∏ j ∈ differing s u, Real.smoothTransition (τ j - τ i - T)

theorem contDiff_cylinderWeight : ContDiff ℝ ∞ (cylinderWeight T v s u) :=
  contDiff_prod fun i _ => contDiff_prod fun j _ => Real.smoothTransition.contDiff.comp
    (((contDiff_apply ℝ ℝ j).sub (contDiff_apply ℝ ℝ i)).sub contDiff_const)

theorem cylinderWeight_eq_one (h : ∀ i ∈ differing v s, ∀ j ∈ differing s u, τ i + T + 1 ≤ τ j) :
    cylinderWeight T v s u τ = 1 :=
  prod_eq_one fun i hi => prod_eq_one fun j hj =>
    Real.smoothTransition.one_of_one_le (by linarith [h i hi j hj])

/-- The first vertex always counts. -/
theorem cylinderWeight_self_left : cylinderWeight T v v u τ = 1 :=
  cylinderWeight_eq_one fun _ hi => (mem_differing.1 hi rfl).elim

/-- The last vertex always counts. -/
theorem cylinderWeight_self_right : cylinderWeight T v u u τ = 1 :=
  cylinderWeight_eq_one fun _ _ _ hj => (mem_differing.1 hj rfl).elim

theorem lt_of_cylinderWeight_ne_zero (h : cylinderWeight T v s u τ ≠ 0) (i) (hi : i ∈ differing v s)
    (j) (hj : j ∈ differing s u) : τ i + T < τ j := by
  by_contra h'
  exact h (prod_eq_zero hi (prod_eq_zero hj (Real.smoothTransition.zero_of_nonpos (by linarith))))

/-- Much later pieces do not count. -/
theorem cylinderWeight_eq_left (hs : s ≤ v) (hm : m ≤ s) (hu : u ≤ m)
    (h : ∀ i ∈ differing v m, ∀ j ∈ differing m u, τ i + T + 1 ≤ τ j) :
    cylinderWeight T v s u τ = cylinderWeight T v s m τ := by
  refine prod_congr rfl fun i hi => ?_
  rw [differing_eq_union hm hu, prod_union (disjoint_differing hm hu),
    prod_eq_one (s := differing m u), mul_one]
  exact fun j hj => Real.smoothTransition.one_of_one_le
    (by linarith [h i ((mem_differing_iff hs hm).2 (.inl hi)) j hj])

/-- Much earlier pieces do not count. -/
theorem cylinderWeight_eq_right (hm : m ≤ v) (hs : s ≤ m) (hu : u ≤ s)
    (h : ∀ i ∈ differing v m, ∀ j ∈ differing m u, τ i + T + 1 ≤ τ j) :
    cylinderWeight T v s u τ = cylinderWeight T m s u τ := by
  rw [cylinderWeight, differing_eq_union hm hs, prod_union (disjoint_differing hm hs),
    prod_eq_one (s := differing v m), one_mul, cylinderWeight]
  exact fun i hi => prod_eq_one fun j hj => Real.smoothTransition.one_of_one_le
    (by linarith [h i hi j ((mem_differing_iff hs hu).2 (.inr hj))])

/-- The weight only depends on the times of the pieces, up to a common translation. -/
theorem cylinderWeight_congr {c : ℝ} (hs : s ≤ v) (hu : u ≤ s)
    (h : ∀ i ∈ differing v u, τ' i = τ i + c) :
    cylinderWeight T v s u τ' = cylinderWeight T v s u τ :=
  prod_congr rfl fun i hi => prod_congr rfl fun j hj => by
    rw [h i ((mem_differing_iff hs hu).2 (.inl hi)), h j ((mem_differing_iff hs hu).2 (.inr hj)),
      add_sub_add_right_eq_sub]

/-! ### Perturbations of pairs -/

/-- The time from `t` to the piece that runs from `a` to `a + 1`, before it or after it. -/
def pieceDistance (a t : ℝ) : ℝ := max (a - t) (t - a - 1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Perturbations of a pair of vertices.**  For the times `τ` of the pieces between `s` and `r`,
the element `p (τ, t)` of a space of perturbations acts at the vertex `s` at the time `t`.  It moves
with the pieces, and it is zero unless the slice at this time is that of `s`, near one of the
pieces, and the pieces have no larger distances than `R`. -/
structure IsCollarTerm (R : ℝ) (s r : Fin N → Fin 2) (p : (Fin N → ℝ) × ℝ → E) : Prop where
  contDiff : ContDiff ℝ ∞ p
  congr {τ τ' : Fin N → ℝ} {c t : ℝ} : (∀ i ∈ differing s r, τ' i = τ i + c) →
    p (τ', t + c) = p (τ, t)
  le_or_le {τ : Fin N → ℝ} {t : ℝ} : p (τ, t) ≠ 0 → ∀ i ∈ differing s r,
    s i = 1 ∧ t ≤ τ i ∨ s i = 0 ∧ τ i + 1 ≤ t
  exists_lt {τ : Fin N → ℝ} {t : ℝ} : p (τ, t) ≠ 0 → ∃ i ∈ differing s r, pieceDistance (τ i) t < 1
  le_add {τ : Fin N → ℝ} {t : ℝ} : p (τ, t) ≠ 0 → ∀ i ∈ differing s r, ∀ j ∈ differing s r,
    τ j ≤ τ i + R

/-- **The perturbations of all pairs** which act at the vertex `s` between `v` and `u`. -/
def collarSum (T : ℝ) (p : (Fin N → Fin 2) → (Fin N → ℝ) × ℝ → E) (v s u : Fin N → Fin 2)
    (z : (Fin N → ℝ) × ℝ) : E :=
  ∑ r ∈ Finset.Icc u v, (cylinderWeight T v s u z.1 * cylinderWeight T v r u z.1) • p r z

section CollarSum

variable {p : (Fin N → Fin 2) → (Fin N → ℝ) × ℝ → E} (hp : ∀ r, IsCollarTerm R s r (p r))
include hp

theorem contDiff_collarSum : ContDiff ℝ ∞ (collarSum T p v s u) :=
  ContDiff.sum fun r _ => ((contDiff_cylinderWeight.comp contDiff_fst).mul
    (contDiff_cylinderWeight.comp contDiff_fst)).smul (hp r).contDiff

theorem collarSum_congr {c : ℝ} (hs : s ≤ v) (hu : u ≤ s)
    (h : ∀ i ∈ differing v u, τ' i = τ i + c) :
    collarSum T p v s u (τ', t + c) = collarSum T p v s u (τ, t) := by
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨hr, hr'⟩ := mem_Icc.1 hr
  rw [cylinderWeight_congr hs hu h, cylinderWeight_congr hr' hr h, (hp r).congr fun i hi => h i
    (mem_differing_of_mem_Icc (mem_Icc.2 ⟨hu, hs⟩) (mem_Icc.2 ⟨hr, hr'⟩) hi)]

/-- **The sum splits**: before much later pieces it is that of the earlier ones. -/
theorem collarSum_eq_left (hR : T ≤ R) (hs : s ≤ v) (hm : m ≤ s) (hu : u ≤ m)
    (h : ∀ i ∈ differing v m, ∀ j ∈ differing m u, τ i + R + 1 ≤ τ j)
    (ht : ∀ j ∈ differing m u, t + 1 ≤ τ j) :
    collarSum T p v s u (τ, t) = collarSum T p v s m (τ, t) := by
  refine (sum_subset (Icc_subset_Icc_left hu) fun r hr hr' => ?_).symm.trans
    (sum_congr rfl fun r hr => ?_)
  · obtain ⟨hr, hrv⟩ := mem_Icc.1 hr
    obtain ⟨j, hj⟩ := not_forall.1 fun h => hr' (mem_Icc.2 ⟨h, hrv⟩)
    have key : ∀ a b c d : Fin 2, ¬b ≤ d → c ≤ d → b ≤ a → b ≠ c ∧ a ≠ d := by decide
    obtain ⟨h1, h2⟩ := key (s j) (m j) (u j) (r j) hj (hr j) (hm j)
    by_contra h0
    have h3 : p r (τ, t) ≠ 0 := fun h3 => h0 (by rw [h3, smul_zero])
    obtain ⟨i, hi, hi'⟩ := (hp r).exists_lt h3
    have h4 := (hp r).le_add h3 i hi j (mem_differing.2 h2)
    rcases (mem_differing_iff (hm.trans hs) hu).1 (mem_differing_of_mem_Icc
      (mem_Icc.2 ⟨hu.trans hm, hs⟩) (mem_Icc.2 ⟨hr, hrv⟩) hi) with h5 | h5
    · linarith [h i h5 j (mem_differing.2 h1)]
    · linarith [ht i h5, (le_max_left (τ i - t) (t - τ i - 1)).trans_lt hi']
  · obtain ⟨hr, hrv⟩ := mem_Icc.1 hr
    have h' (i) (hi : i ∈ differing v m) (j) (hj : j ∈ differing m u) : τ i + T + 1 ≤ τ j := by
      linarith [h i hi j hj]
    rw [cylinderWeight_eq_left hs hm hu h', cylinderWeight_eq_left hrv hr hu h']

/-- **The sum splits**: after much earlier pieces it is that of the later ones. -/
theorem collarSum_eq_right (hR : T ≤ R) (hm : m ≤ v) (hs : s ≤ m) (hu : u ≤ s)
    (h : ∀ i ∈ differing v m, ∀ j ∈ differing m u, τ i + R + 1 ≤ τ j)
    (ht : ∀ i ∈ differing v m, τ i + 2 ≤ t) :
    collarSum T p v s u (τ, t) = collarSum T p m s u (τ, t) := by
  refine (sum_subset (Icc_subset_Icc_right hm) fun r hr hr' => ?_).symm.trans
    (sum_congr rfl fun r hr => ?_)
  · obtain ⟨hr, hrv⟩ := mem_Icc.1 hr
    obtain ⟨j, hj⟩ := not_forall.1 fun h => hr' (mem_Icc.2 ⟨hr, h⟩)
    have key : ∀ a b c d : Fin 2, ¬d ≤ b → d ≤ a → c ≤ b → a ≠ b ∧ c ≠ d := by decide
    obtain ⟨h1, h2⟩ := key (v j) (m j) (s j) (r j) hj (hrv j) (hs j)
    by_contra h0
    have h3 : p r (τ, t) ≠ 0 := fun h3 => h0 (by rw [h3, smul_zero])
    obtain ⟨i, hi, hi'⟩ := (hp r).exists_lt h3
    have h4 := (hp r).le_add h3 j (mem_differing.2 h2) i hi
    rcases (mem_differing_iff hm (hu.trans hs)).1 (mem_differing_of_mem_Icc
      (mem_Icc.2 ⟨hu, hs.trans hm⟩) (mem_Icc.2 ⟨hr, hrv⟩) hi) with h5 | h5
    · linarith [ht i h5, (le_max_right (τ i - t) (t - τ i - 1)).trans_lt hi']
    · linarith [h j (mem_differing.2 h1) i h5]
  · obtain ⟨hr, hrv⟩ := mem_Icc.1 hr
    have h' (i) (hi : i ∈ differing v m) (j) (hj : j ∈ differing m u) : τ i + T + 1 ≤ τ j := by
      linarith [h i hi j hj]
    rw [cylinderWeight_eq_right hm hs hu h', cylinderWeight_eq_right hm hrv hr h']

/-- Between a vertex and itself there is no perturbation of a pair. -/
theorem collarSum_self : collarSum T p s s s (τ, t) = 0 := by
  rw [collarSum, Icc_self, sum_singleton, smul_eq_zero]
  refine .inr (of_not_not fun h => ?_)
  obtain ⟨i, hi, -⟩ := (hp s).exists_lt h
  exact mem_differing.1 hi rfl

/-- The perturbations of pairs act on static slices only. -/
theorem collarSum_eq_zero_of_not_isStatic (hT : 2 ≤ T) (hs : s ≤ v) (hu : u ≤ s)
    (h : ¬IsStatic (differing v u) τ t) : collarSum T p v s u (τ, t) = 0 := by
  simp only [IsStatic, not_forall, not_or, not_le] at h
  obtain ⟨i, hi, h1, h2⟩ := h
  refine sum_eq_zero fun r hr => ?_
  obtain ⟨hr, hrv⟩ := mem_Icc.1 hr
  by_contra h0
  obtain ⟨h3, h4⟩ := smul_ne_zero_iff.1 h0
  obtain ⟨h3, h3'⟩ := mul_ne_zero_iff.1 h3
  have h5 : i ∉ differing s r := fun hi' => by
    rcases (hp r).le_or_le h4 i hi' with h5 | h5 <;> linarith [h5.2]
  have h5 : s i = r i := not_not.1 fun h => h5 (mem_differing.2 h)
  obtain ⟨k, hk, hk'⟩ := (hp r).exists_lt h4
  obtain ⟨h6, h7⟩ := max_lt_iff.1 hk'
  have hk := mem_differing.1 hk
  have h8 := (mem_differing_iff hs hu).1 hi
  have h9 := (mem_differing_iff hrv hr).1 hi
  have key : ∀ a b c : Fin 2, b ≠ c → b ≤ a → c ≤ a → (b = 1 → a ≠ c) ∧ (b = 0 → a ≠ b) := by
    decide
  have key' : ∀ a b c : Fin 2, b ≠ c → a ≤ b → a ≤ c → (b = 1 → b ≠ a) ∧ (b = 0 → c ≠ a) := by
    decide
  have k1 := key _ _ _ hk (hs k) (hrv k)
  have k2 := key' _ _ _ hk (hu k) (hr k)
  simp only [mem_differing, ← h5] at h8 h9
  rcases (hp r).le_or_le h4 k (mem_differing.2 hk) with ⟨h10, h11⟩ | ⟨h10, h11⟩ <;>
    rcases h8 with h8 | h8
  · linarith [lt_of_cylinderWeight_ne_zero h3 i (mem_differing.2 h8) k
      (mem_differing.2 (k2.1 h10))]
  · linarith [lt_of_cylinderWeight_ne_zero h3' k (mem_differing.2 (k1.1 h10)) i
      (mem_differing.2 (h5 ▸ h8))]
  · linarith [lt_of_cylinderWeight_ne_zero h3' i (mem_differing.2 (h5 ▸ h8)) k
      (mem_differing.2 (k2.2 h10))]
  · linarith [lt_of_cylinderWeight_ne_zero h3 k (mem_differing.2 (k1.2 h10)) i
      (mem_differing.2 h8)]

/-- The perturbations of pairs act near the pieces only. -/
theorem collarSum_eq_zero_of_le (hs : s ≤ v) (hu : u ≤ s)
    (h : ∀ i ∈ differing v u, 1 ≤ pieceDistance (τ i) t) : collarSum T p v s u (τ, t) = 0 := by
  refine sum_eq_zero fun r hr => smul_eq_zero.2 (.inr (of_not_not fun h0 => ?_))
  obtain ⟨i, hi, hi'⟩ := (hp r).exists_lt h0
  exact hi'.not_ge (h i (mem_differing_of_mem_Icc (mem_Icc.2 ⟨hu, hs⟩) hr hi))

end CollarSum

/-! ### The perturbation of a vertex -/

/-- **The factor of the perturbation of the vertex `s`**: it is switched on after the pieces before
`s` and off before those after `s`, and it is zero in short cylinders. -/
def vertexFactor (T : ℝ) (v s u : Fin N → Fin 2) (z : (Fin N → ℝ) × ℝ) : ℝ :=
  cylinderWeight T v s u z.1 *
    (switch (differing v s) z.1 z.2 * switch (differing s u) (-z.1) (1 - z.2))

theorem contDiff_vertexFactor : ContDiff ℝ ∞ (vertexFactor T v s u) := by
  have h1 : ContDiff ℝ ∞ fun z : (Fin N → ℝ) × ℝ => (-z.1, 1 - z.2) :=
    contDiff_fst.neg.prodMk (contDiff_const.sub contDiff_snd)
  have h2 := (contDiff_switch (A := differing s u)).comp h1
  have h3 : ContDiff ℝ ∞ fun z : (Fin N → ℝ) × ℝ => cylinderWeight T v s u z.1 :=
    contDiff_cylinderWeight.comp contDiff_fst
  exact h3.mul ((contDiff_switch (A := differing v s)).mul h2)

theorem vertexFactor_eq_zero_of_not_isStatic (hs : s ≤ v) (hu : u ≤ s)
    (h : ¬IsStatic (differing v u) τ t) : vertexFactor T v s u (τ, t) = 0 := by
  simp only [IsStatic, not_forall, not_or, not_le] at h
  obtain ⟨i, hi, h1, h2⟩ := h
  refine mul_eq_zero_of_right _ ?_
  rcases (mem_differing_iff hs hu).1 hi with hi | hi
  · exact mul_eq_zero_of_left (switch_eq_zero hi h2.le) _
  · exact mul_eq_zero_of_right _ (switch_eq_zero hi (by rw [Pi.neg_apply]; linarith))

theorem vertexFactor_eq_cylinderWeight (h : ∀ i ∈ differing v s, τ i + 2 ≤ t)
    (h' : ∀ i ∈ differing s u, t + 1 ≤ τ i) :
    vertexFactor T v s u (τ, t) = cylinderWeight T v s u τ := by
  rw [vertexFactor, switch_eq_one h, switch_eq_one fun i hi => by
    rw [Pi.neg_apply]; linarith [h' i hi], mul_one, mul_one]

theorem vertexFactor_congr {c : ℝ} (hs : s ≤ v) (hu : u ≤ s)
    (h : ∀ i ∈ differing v u, τ' i = τ i + c) :
    vertexFactor T v s u (τ', t + c) = vertexFactor T v s u (τ, t) := by
  have h1 : 1 - (t + c) = 1 - t + -c := by ring
  refine congrArg₂ (· * ·) (cylinderWeight_congr hs hu h) (congrArg₂ (· * ·)
    (switch_congr fun i hi => h i ((mem_differing_iff hs hu).2 (.inl hi))) ?_)
  refine (congrArg _ h1).trans (switch_congr fun i hi => ?_)
  exact (congrArg Neg.neg (h i ((mem_differing_iff hs hu).2 (.inr hi)))).trans (neg_add _ _)

theorem vertexFactor_eq_left (hT : 1 ≤ T) (hR : T ≤ R) (hs : s ≤ v) (hm : m ≤ s) (hu : u ≤ m)
    (h : ∀ i ∈ differing v m, ∀ j ∈ differing m u, τ i + R + 1 ≤ τ j)
    (ht : ∀ j ∈ differing m u, t + 1 ≤ τ j) :
    vertexFactor T v s u (τ, t) = vertexFactor T v s m (τ, t) := by
  refine congrArg₂ (· * ·) (cylinderWeight_eq_left hs hm hu fun i hi j hj => by
    linarith [h i hi j hj]) (congrArg _ ?_)
  rw [differing_eq_union hm hu]
  rcases (differing s m).eq_empty_or_nonempty with h1 | h1
  · rw [h1, empty_union, switch_empty, switch_eq_one fun j hj => ?_]
    rw [Pi.neg_apply]
    linarith [ht j hj]
  · refine switch_union h1 fun j hj i hi => ?_
    rw [Pi.neg_apply, Pi.neg_apply]
    linarith [h i ((mem_differing_iff hs hm).2 (.inr hi)) j hj]

theorem vertexFactor_eq_right (hT : 1 ≤ T) (hR : T ≤ R) (hm : m ≤ v) (hs : s ≤ m) (hu : u ≤ s)
    (h : ∀ i ∈ differing v m, ∀ j ∈ differing m u, τ i + R + 1 ≤ τ j)
    (ht : ∀ i ∈ differing v m, τ i + 2 ≤ t) :
    vertexFactor T v s u (τ, t) = vertexFactor T m s u (τ, t) := by
  refine congrArg₂ (· * ·) (cylinderWeight_eq_right hm hs hu fun i hi j hj => by
    linarith [h i hi j hj]) (congrArg (· * _) ?_)
  rw [differing_eq_union hm hs, union_comm]
  rcases (differing m s).eq_empty_or_nonempty with h1 | h1
  · rw [h1, empty_union, switch_empty, switch_eq_one ht]
  · exact switch_union h1 fun i hi j hj => by
      linarith [h i hi j ((mem_differing_iff hs hu).2 (.inl hj))]

/-! ### The functions -/

section Functions

variable (T : ℝ) (f₀ : (Fin N → Fin 2) → Form → ℝ) (F : (Fin N → Fin 2) → ℕ → Form → ℝ)
  (C : (Fin N → Fin 2) → ℕ → ℝ)
  (p : (Fin N → Fin 2) → (Fin N → Fin 2) → (Fin N → ℝ) × ℝ → lp (fun _ : ℕ => ℝ) 1)

/-- **The functions over the families of a cube** are the sums of the perturbations `f₀` of the
vertices and those of the pairs, which are elements of the spaces of perturbations with the
functions `F` and the weights `C`. -/
def familyFunction : PairFunctions N := fun v u τ t B =>
  let s := sliceVertex v u τ t
  vertexFactor T v s u (τ, t) * f₀ s B +
    ∑' k, collarSum T (p s) v s u (τ, t) k / C s k * F s k B

variable {T f₀ F C p} (hp : ∀ s r, IsCollarTerm R s r (p s r))

section Split

variable (hT : 1 ≤ T) (hR : T ≤ R)
include hp hT hR

/-- **The functions split**: before much later pieces they are those of the earlier ones. -/
theorem familyFunction_eq_left (hm : m ≤ v) (hu : u ≤ m)
    (h : ∀ i ∈ differing v m, ∀ j ∈ differing m u, τ i + R + 1 ≤ τ j)
    (ht : ∀ j ∈ differing m u, t + 1 ≤ τ j) :
    familyFunction T f₀ F C p v u τ t = familyFunction T f₀ F C p v m τ t := funext fun B => by
  obtain ⟨h1, h2⟩ := mem_Icc.1 (sliceVertex_mem_Icc hm (τ := τ) (t := t))
  rw [familyFunction, familyFunction, sliceVertex_eq_left fun j hj => by linarith [ht j hj],
    vertexFactor_eq_left hT hR h2 h1 hu h ht, collarSum_eq_left (hp _) hR h2 h1 hu h ht]


/-- **The functions split**: after much earlier pieces they are those of the later ones. -/
theorem familyFunction_eq_right (hm : m ≤ v) (hu : u ≤ m)
    (h : ∀ i ∈ differing v m, ∀ j ∈ differing m u, τ i + R + 1 ≤ τ j)
    (ht : ∀ i ∈ differing v m, τ i + 2 ≤ t) :
    familyFunction T f₀ F C p v u τ t = familyFunction T f₀ F C p m u τ t := funext fun B => by
  obtain ⟨h1, h2⟩ := mem_Icc.1 (sliceVertex_mem_Icc hu (τ := τ) (t := t))
  rw [familyFunction, familyFunction, sliceVertex_eq_right fun i hi => by linarith [ht i hi],
    vertexFactor_eq_right hT hR hm h2 h1 h ht, collarSum_eq_right (hp _) hR hm h2 h1 h ht]

end Split

include hp

/-- In a cylinder the function is that of the vertex. -/
theorem familyFunction_self : familyFunction T f₀ F C p s s τ t = f₀ s := funext fun B => by
  have h1 : sliceVertex s s τ t = s := funext fun i => ite_self _
  have h2 : differing s s = ∅ := by simp [differing]
  have h3 : collarSum T (p s) s s s (τ, t) = 0 := collarSum_self (hp s)
  rw [familyFunction, h1, h3, vertexFactor, cylinderWeight, h2, switch_empty, switch_empty]
  simp

/-- The functions depend on the times of the pieces only, and they move with them. -/
theorem familyFunction_congr {c : ℝ} (h : u ≤ v) (hτ : ∀ i ∈ differing v u, τ' i = τ i + c) :
    familyFunction T f₀ F C p v u τ' (t + c) = familyFunction T f₀ F C p v u τ t :=
  funext fun B => by
  obtain ⟨h1, h2⟩ := mem_Icc.1 (sliceVertex_mem_Icc h (τ := τ) (t := t))
  rw [familyFunction, familyFunction, sliceVertex_congr hτ, vertexFactor_congr h2 h1 hτ,
    collarSum_congr (hp _) h2 h1 hτ]

end Functions

end FurtherProofs.SingularCube
