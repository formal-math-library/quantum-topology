/-
Times of three successive changes in one ball.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.ChangeFaces

/-!
# Three changes in one ball

Three changes happen one after the other in one ball.  Their times up to translation are a plane,
with the distance `p` of the second from the first one and the distance `q` of the third from the
second one as coordinates.  This plane has five faces at infinity, which follow each other like the
edges of a pentagon.  At two of them a link lies between the changes.  At two others, two of the
changes are in the wrong order, and at the last one all of them are.

## Main definitions

* `FurtherProofs.SingularCube.linkFace a p q`: the distance to the face where the first change is
  much earlier than the others.
* `FurtherProofs.SingularCube.pairFace p q`: the distance to the face where the first two changes
  are in the wrong order.
* `FurtherProofs.SingularCube.constantFace p q`: the distance to the face where all of them are.

## Main results

* `FurtherProofs.SingularCube.cocompact_le_comap_faces`: **far out one of the distances is
  large**.
* `FurtherProofs.SingularCube.exists_symm_eq_sub`: the coordinates.
-/

open scoped ContDiff
open Filter Finset

noncomputable section

namespace FurtherProofs.SingularCube

/-- A smooth function which is zero for negative numbers and the identity for large ones. -/
def ramp (t : ℝ) : ℝ := t * Real.smoothTransition t

theorem contDiff_ramp : ContDiff ℝ ∞ ramp := contDiff_id.mul Real.smoothTransition.contDiff

theorem ramp_of_nonpos {t : ℝ} (h : t ≤ 0) : ramp t = 0 := by
  rw [ramp, Real.smoothTransition.zero_of_nonpos h, mul_zero]

theorem ramp_of_one_le {t : ℝ} (h : 1 ≤ t) : ramp t = t := by
  rw [ramp, Real.smoothTransition.one_of_one_le h, mul_one]

private theorem ramp_nonneg (t : ℝ) : 0 ≤ ramp t := by
  rcases le_total t 0 with h | h
  · rw [ramp_of_nonpos h]
  · exact mul_nonneg h (Real.smoothTransition.nonneg t)

private theorem ramp_le {t : ℝ} (h : 0 ≤ t) : ramp t ≤ t :=
  mul_le_of_le_one_right h (Real.smoothTransition.le_one t)

private theorem le_ramp_add_one (t : ℝ) : t ≤ ramp t + 1 := by
  rcases le_total t 1 with h | h
  · linarith [ramp_nonneg t]
  · rw [ramp_of_one_le h]
    linarith

/-- The distance to the face where the first of three changes is much earlier than the others.  For
three changes in the right order it is the distance `p` less `a`. -/
def linkFace (a p q : ℝ) : ℝ := p + q / 2 - (ramp q / 2 + a)

/-- The distance to the face where the first two changes are in the wrong order. -/
def pairFace (p q : ℝ) : ℝ := -p - 2 / 3 * ramp (-(q + p / 2))

/-- The distance to the face where all three changes are in the wrong order. -/
def constantFace (p q : ℝ) : ℝ :=
  -(p + q) - (ramp (2 / 3 * (q - p)) + ramp (-(2 / 3 * (q - p))))

variable {a b p q r : ℝ}

theorem constantFace_comm (p q : ℝ) : constantFace p q = constantFace q p := by
  rw [constantFace, constantFace, ← neg_sub q p, mul_neg, neg_neg, add_comm p q,
    add_comm (ramp (-(2 / 3 * (q - p))))]

/-- **Far out one of the five distances is large.** -/
theorem exists_le_face (ha : |a| ≤ r) (hb : |b| ≤ r) (h : 4 * r ≤ |p| ∨ 4 * r ≤ |q|) :
    r ≤ linkFace a p q ∨ r ≤ linkFace b q p ∨ r ≤ pairFace p q ∨ r ≤ pairFace q p ∨
      r ≤ constantFace p q := by
  by_contra! h1
  obtain ⟨h1, h2, h3, h4, h5⟩ := h1
  have h0 := (abs_nonneg a).trans ha
  obtain ⟨ha, ha'⟩ := abs_le.1 ha
  obtain ⟨hb, hb'⟩ := abs_le.1 hb
  rw [linkFace] at h1 h2
  rw [pairFace] at h3 h4
  rw [constantFace] at h5
  have h6 {t : ℝ} (ht : t ≤ 0) : ramp (-t) ≤ -t := ramp_le (neg_nonneg.2 ht)
  have key : |p| < 4 * r ∧ |q| < 4 * r := by
    rw [abs_lt, abs_lt]
    by_cases h : q + p / 2 ≤ 0 ∧ p + q / 2 ≤ 0
    · have h7 := h6 h.1
      have h8 := h6 h.2
      rcases le_total p q with hpq | hpq
      · rw [ramp_of_nonpos (t := -(2 / 3 * (q - p))) (by linarith)] at h5
        have h9 := ramp_le (t := 2 / 3 * (q - p)) (by linarith)
        constructor <;> constructor <;> linarith
      · rw [ramp_of_nonpos (t := 2 / 3 * (q - p)) (by linarith)] at h5
        have h9 := h6 (t := 2 / 3 * (q - p)) (by linarith)
        constructor <;> constructor <;> linarith
    · rcases le_total 0 p with hp | hp <;> rcases le_total 0 q with hq | hq
      · have h7 := ramp_le hp
        have h8 := ramp_le hq
        constructor <;> constructor <;> linarith
      · have h7 : 0 ≤ p + q / 2 := by
          by_contra! h7
          exact h ⟨by linarith, h7.le⟩
        rw [ramp_of_nonpos hq] at h1
        rw [ramp_of_nonpos (neg_nonpos.2 h7)] at h4
        constructor <;> constructor <;> linarith
      · have h7 : 0 ≤ q + p / 2 := by
          by_contra! h7
          exact h ⟨h7.le, by linarith⟩
        rw [ramp_of_nonpos hp] at h2
        rw [ramp_of_nonpos (neg_nonpos.2 h7)] at h3
        constructor <;> constructor <;> linarith
      · exact (h ⟨by linarith, by linarith⟩).elim
  exact h.elim key.1.not_ge key.2.not_ge

/-- Where the face at the second link is near, the last changes are in the right order. -/
theorem linkFace_eq_sub (hb : |b| + 2 ≤ r) (h : r ≤ linkFace b q p) : linkFace a p q = p - a := by
  have h1 := neg_le_abs b
  have h2 := le_ramp_add_one p
  rw [linkFace] at h
  rw [linkFace, ramp_of_one_le (by linarith)]
  ring

/-- The face at the first link and that of the last two changes. -/
theorem linkFace_of_pairFace (ha : |a| + 2 ≤ r) (h : r ≤ linkFace a p q) (h' : r ≤ pairFace q p) :
    linkFace a p q = p + q / 2 - a ∧ pairFace q p = -q := by
  have h1 := neg_le_abs a
  have h2 := ramp_nonneg (-(p + q / 2))
  have hq : q ≤ 0 := by
    rw [pairFace] at h'
    linarith [abs_nonneg a]
  rw [linkFace, ramp_of_nonpos hq] at h ⊢
  refine ⟨by ring, ?_⟩
  rw [pairFace, ramp_of_nonpos (by linarith), mul_zero, sub_zero]

/-- The face of the first two changes and that of all three. -/
theorem pairFace_of_constantFace (hr : 4 ≤ r) (h : r ≤ constantFace p q) :
    pairFace p q = 2 / 3 * (q - p) ∧ q + p / 2 ≤ -(3 / 4 * (r - 2)) := by
  have h1 := le_ramp_add_one (2 / 3 * (q - p))
  have h2 := ramp_nonneg (-(2 / 3 * (q - p)))
  have h3 := le_ramp_add_one (-(2 / 3 * (q - p)))
  have h4 := ramp_nonneg (2 / 3 * (q - p))
  rw [constantFace] at h
  have h5 : q + p / 2 ≤ -(3 / 4 * (r - 2)) := by linarith
  refine ⟨?_, h5⟩
  rw [pairFace, ramp_of_one_le (by linarith)]
  ring

theorem not_le_pairFace (ha : |a| + 2 ≤ r) (h : r ≤ linkFace a p q) : ¬r ≤ pairFace p q :=
  fun h' => by
  have h1 := neg_le_abs a
  have h2 := le_ramp_add_one q
  have h3 := ramp_nonneg (-(q + p / 2))
  rw [linkFace] at h
  rw [pairFace] at h'
  linarith [abs_nonneg a]

theorem not_le_pairFace_swap (hr : 1 ≤ r) (h : r ≤ pairFace p q) : ¬r ≤ pairFace q p := fun h' => by
  have h1 := le_ramp_add_one (-(q + p / 2))
  have h2 := le_ramp_add_one (-(p + q / 2))
  rw [pairFace] at h h'
  linarith

theorem not_le_constantFace (ha : |a| + 2 ≤ r) (h : r ≤ linkFace a p q) : ¬r ≤ constantFace p q :=
  fun h' => by
  have h0 := neg_le_abs a
  have h1 := le_ramp_add_one (2 / 3 * (q - p))
  have h2 := ramp_nonneg (-(2 / 3 * (q - p)))
  have h3 := le_ramp_add_one (-(2 / 3 * (q - p)))
  have h4 := ramp_nonneg (2 / 3 * (q - p))
  have h5 := ramp_nonneg q
  rw [linkFace] at h
  rw [constantFace] at h'
  linarith [abs_nonneg a]

/-! ### Coordinates near the faces -/

section Faces

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- **The face where the first two changes are in the wrong order.**  The other coordinate is the
distance of the last change from the mean value of their times. -/
theorem exists_faceTime_eq_pairFace (e : (ℝ × ℝ) ≃L[ℝ] Λ) :
    ∃ (e' : ((Unit × ℝ) × ℝ) ≃L[ℝ] Λ) (g : Unit × ℝ → ℝ), ContDiff ℝ ∞ g ∧
      ∀ l, (e'.symm l).1.2 = (e.symm l).2 + (e.symm l).1 / 2 ∧
        faceTime e' g l = pairFace (e.symm l).1 (e.symm l).2 := by
  let k : ((Unit × ℝ) × ℝ) ≃ₗ[ℝ] ℝ × ℝ :=
    { toFun p := (-p.2, p.1.2 + p.2 / 2)
      invFun p := (((), p.2 + p.1 / 2), -p.1)
      map_add' p q := Prod.ext (by simp; ring) (by simp; ring)
      map_smul' r p := Prod.ext (by simp) (by simp; ring)
      left_inv p := Prod.ext (Prod.ext rfl (by simp; ring)) (by simp)
      right_inv p := Prod.ext (by simp) (by simp; ring) }
  exact ⟨k.toContinuousLinearEquiv.trans e, fun l => 2 / 3 * ramp (-l.2),
    contDiff_const.mul (contDiff_ramp.comp contDiff_snd.neg), fun _ => ⟨rfl, rfl⟩⟩

/-- **The face where all three changes are in the wrong order.**  The other coordinate is positive
if the first two of them are closer than the last two. -/
theorem exists_faceTime_eq_constantFace (e : (ℝ × ℝ) ≃L[ℝ] Λ) :
    ∃ (e' : (ℝ × ℝ) ≃L[ℝ] Λ) (g : ℝ → ℝ), ContDiff ℝ ∞ g ∧ e' (0, 1) = e (-1 / 2, -1 / 2) ∧
      ∀ l, (e'.symm l).1 = 2 / 3 * ((e.symm l).2 - (e.symm l).1) ∧
        faceTime e' g l = constantFace (e.symm l).1 (e.symm l).2 := by
  let k : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ :=
    { toFun p := (-(p.2 / 2) - 3 / 4 * p.1, 3 / 4 * p.1 - p.2 / 2)
      invFun p := (2 / 3 * (p.2 - p.1), -(p.1 + p.2))
      map_add' p q := Prod.ext (by simp; ring) (by simp; ring)
      map_smul' r p := Prod.ext (by simp; ring) (by simp; ring)
      left_inv p := Prod.ext (by simp; ring) (by simp)
      right_inv p := Prod.ext (by simp; ring) (by simp; ring) }
  refine ⟨k.toContinuousLinearEquiv.trans e, fun t => ramp t + ramp (-t),
    contDiff_ramp.add (contDiff_ramp.comp contDiff_neg), congrArg e (Prod.ext ?_ ?_),
    fun _ => ⟨rfl, rfl⟩⟩
  · show -(1 / 2 : ℝ) - 3 / 4 * 0 = _
    norm_num
  · show 3 / 4 * (0 : ℝ) - 1 / 2 = _
    norm_num

/-- **Far out one of the five distances is large.** -/
theorem cocompact_le_comap_faces [FiniteDimensional ℝ Λ] (e : (ℝ × ℝ) ≃L[ℝ] Λ) (a b : ℝ) :
    cocompact Λ ≤ comap (fun l => linkFace a (e.symm l).1 (e.symm l).2) atTop ⊔
      (comap (fun l => linkFace b (e.symm l).2 (e.symm l).1) atTop ⊔
        (comap (fun l => pairFace (e.symm l).1 (e.symm l).2) atTop ⊔
          (comap (fun l => pairFace (e.symm l).2 (e.symm l).1) atTop ⊔
            comap (fun l => constantFace (e.symm l).1 (e.symm l).2) atTop))) := by
  rintro s ⟨h1, h2, h3, h4, h5⟩
  have key {f : Λ → ℝ} (h : s ∈ comap f atTop) : ∀ᶠ r in atTop, ∀ l, r ≤ f l → l ∈ s := by
    obtain ⟨t, ht, hts⟩ := h
    obtain ⟨r, hr⟩ := mem_atTop_sets.1 ht
    filter_upwards [eventually_ge_atTop r] with r' hr' l hl using hts (hr _ (hr'.trans hl))
  obtain ⟨r, h1, h2, h3, h4, h5, ha, hb⟩ := ((key h1).and ((key h2).and ((key h3).and ((key h4).and
    ((key h5).and ((eventually_ge_atTop |a|).and (eventually_ge_atTop |b|))))))).exists
  refine mem_cocompact.2 ⟨e '' Metric.closedBall 0 (4 * r),
    (isCompact_closedBall _ _).image e.continuous, fun l hl => ?_⟩
  have h6 : 4 * r ≤ |(e.symm l).1| ∨ 4 * r ≤ |(e.symm l).2| := by
    by_contra! h6
    refine hl ⟨e.symm l, mem_closedBall_zero_iff.2 ?_, e.apply_symm_apply l⟩
    exact max_le h6.1.le h6.2.le
  rcases exists_le_face ha hb h6 with h | h | h | h | h
  exacts [h1 l h, h2 l h, h3 l h, h4 l h, h5 l h]

end Faces

/-! ### The times of three changes -/

section Times

variable {E : Type} [Fintype E] [DecidableEq E] {A B C : Finset E} {x y z : E}

/-- **The two distances** are coordinates for the times of three changes. -/
theorem exists_symm_eq_sub (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hC : C = {x, y, z}) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] Times C, ∀ τ, e.symm τ = (τ.1 y - τ.1 x, τ.1 z - τ.1 y) := by
  subst hC
  let f : Times {x, y, z} →ₗ[ℝ] ℝ × ℝ :=
    { toFun τ := (τ.1 y - τ.1 x, τ.1 z - τ.1 y)
      map_add' τ τ' := Prod.ext (by simp; ring) (by simp; ring)
      map_smul' r τ := Prod.ext (by simp; ring) (by simp; ring) }
  have hsum (τ : E → ℝ) (h : ∀ i ∉ ({x, y, z} : Finset E), τ i = 0) :
      ∑ i, τ i = τ x + (τ y + τ z) := by
    rw [← Finset.sum_subset (Finset.subset_univ {x, y, z}) fun i _ hi => h i hi,
      Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun τ hτ => Subtype.ext (funext fun i => ?_),
      fun p => ?_⟩
    · have h1 : τ.1 y - τ.1 x = 0 := congrArg Prod.fst hτ
      have h2 : τ.1 z - τ.1 y = 0 := congrArg Prod.snd hτ
      have h3 := (hsum τ.1 τ.2.1).symm.trans τ.2.2
      by_cases hi : i ∈ ({x, y, z} : Finset E)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        show τ.1 i = 0
        rcases hi with rfl | rfl | rfl <;> linarith
      · exact τ.2.1 i hi
    · let g : E → ℝ := fun i => if i = x then -(2 * p.1 + p.2) / 3 else if i = y then
        (p.1 - p.2) / 3 else if i = z then (p.1 + 2 * p.2) / 3 else 0
      have hx : g x = -(2 * p.1 + p.2) / 3 := if_pos rfl
      have hy : g y = (p.1 - p.2) / 3 := (if_neg hxy.symm).trans (if_pos rfl)
      have hz : g z = (p.1 + 2 * p.2) / 3 :=
        (if_neg hxz.symm).trans ((if_neg hyz.symm).trans (if_pos rfl))
      have h0 (i) (hi : i ∉ ({x, y, z} : Finset E)) : g i = 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [g, hi.1, hi.2.1, hi.2.2]
      refine ⟨⟨g, h0, ?_⟩, Prod.ext ?_ ?_⟩
      · rw [hsum g h0, hx, hy, hz]
        ring
      · show g y - g x = p.1
        rw [hx, hy]
        ring
      · show g z - g y = p.2
        rw [hy, hz]
        ring
  exact ⟨(LinearEquiv.ofBijective f hf).toContinuousLinearEquiv.symm, fun _ => rfl⟩

omit [Fintype E] [DecidableEq E] in
private theorem mean_singleton (τ : E → ℝ) : mean {x} τ = τ x := by
  simp [mean_apply]

omit [Fintype E] in
private theorem mean_pair (hxy : x ≠ y) (τ : E → ℝ) : mean {x, y} τ = (τ x + τ y) / 2 := by
  rw [mean_apply, Finset.sum_pair hxy, Finset.card_pair hxy, div_eq_inv_mul, Nat.cast_ofNat]

/-- The face at the link after the first change. -/
theorem IsCut.exists_faceTime_eq_left (h : IsCut A B C) (hyz : y ≠ z) (hA : A = {x})
    (hB : B = {y, z}) (a : ℝ) : ∃ g : Times A × Times B → ℝ, ContDiff ℝ ∞ g ∧
      ∀ τ : Times C, faceTime h.equiv g τ = linkFace a (τ.1 y - τ.1 x) (τ.1 z - τ.1 y) := by
  subst hA hB
  refine ⟨fun l => ramp (l.2.1 z - l.2.1 y) / 2 + a, ?_, fun τ => ?_⟩
  · have h1 (i : E) : ContDiff ℝ ∞ fun l : Times {x} × Times {y, z} => l.2.1 i :=
      (contDiff_apply ℝ ℝ i).comp ((Times {y, z}).subtypeL.contDiff.comp contDiff_snd)
    exact ((contDiff_ramp.comp ((h1 z).sub (h1 y))).div_const 2).add contDiff_const
  · rw [faceTime, h.equiv_symm_apply, linkFace]
    dsimp only
    rw [part_apply_of_mem _ (by simp), part_apply_of_mem _ (by simp), sub_sub_sub_cancel_right,
      mean_singleton, mean_pair hyz]
    ring

/-- The face at the link before the last change. -/
theorem IsCut.exists_faceTime_eq_right (h : IsCut A B C) (hxy : x ≠ y) (hA : A = {x, y})
    (hB : B = {z}) (b : ℝ) : ∃ g : Times A × Times B → ℝ, ContDiff ℝ ∞ g ∧
      ∀ τ : Times C, faceTime h.equiv g τ = linkFace b (τ.1 z - τ.1 y) (τ.1 y - τ.1 x) := by
  subst hA hB
  refine ⟨fun l => ramp (l.1.1 y - l.1.1 x) / 2 + b, ?_, fun τ => ?_⟩
  · have h1 (i : E) : ContDiff ℝ ∞ fun l : Times {x, y} × Times {z} => l.1.1 i :=
      (contDiff_apply ℝ ℝ i).comp ((Times {x, y}).subtypeL.contDiff.comp contDiff_fst)
    exact ((contDiff_ramp.comp ((h1 y).sub (h1 x))).div_const 2).add contDiff_const
  · rw [faceTime, h.equiv_symm_apply, linkFace]
    dsimp only
    rw [part_apply_of_mem _ (by simp), part_apply_of_mem _ (by simp), sub_sub_sub_cancel_right,
      mean_singleton, mean_pair hxy]
    ring

/-- One event has no times up to translation. -/
theorem subsingleton_times (hA : A = {x}) : Subsingleton (Times A) := by
  subst hA
  refine subsingleton_of_forall_eq 0 fun τ => Subtype.ext (funext fun i => ?_)
  by_cases hi : i = x
  · have h := τ.2.2
    rw [← sum_subset (subset_univ {x}) fun i _ hi => τ.2.1 i hi, sum_singleton] at h
    rw [hi]
    exact h
  · exact τ.2.1 i (by simpa using hi)

/-- Two events which happen together have no times up to translation. -/
theorem subsingleton_equalTimes (hxy : x ≠ y) (hA : A = {x, y}) :
    Subsingleton (EqualTimes x y A) := by
  subst hA
  refine subsingleton_of_forall_eq 0 fun τ => Subtype.ext (funext fun i => ?_)
  have h1 := τ.2.1.2
  have h2 : τ.1 x = τ.1 y := τ.2.2
  rw [← sum_subset (subset_univ {x, y}) fun i _ hi => τ.2.1.1 i hi, sum_pair hxy] at h1
  show τ.1 i = 0
  by_cases hi : i ∈ ({x, y} : Finset E)
  · rcases mem_insert.1 hi with rfl | hi
    · linarith
    · rw [mem_singleton.1 hi]
      linarith
  · exact τ.2.1.1 i hi

/-- The face between two events. -/
theorem IsCut.faceTime_const (h : IsCut A B C) (hA : A = {x}) (hB : B = {y}) (b : ℝ) (τ : Times C) :
    faceTime h.equiv (fun _ => b) τ = τ.1 y - τ.1 x - b := by
  subst hA hB
  rw [faceTime, h.equiv_symm_apply, mean_singleton, mean_singleton]

end Times

/-! ### The links between three changes -/

section Links

variable {n m : ℕ} {z z' : Fin n × Fin m} {v w w' u w₀ : Fin n → Fin (m + 2)}

/-- Three successive changes in one ball, and no others, happen between the links `v` and `u`, and
the links `w` and `w'` lie in between.  The first two changes are `z` and the last two are `z'`. -/
structure IsTriple (z z' : Fin n × Fin m) (v w w' u : Fin n → Fin (m + 2)) : Prop where
  lt_first : w < v
  lt_second : w' < w
  lt_third : u < w'
  isDouble_first : IsDouble z v w'
  isDouble_last : IsDouble z' w u
  firstChange_eq : firstChange z' = secondChange z
  changes_first : changes v w = {firstChange z}
  changes_second : changes w w' = {secondChange z}
  changes_third : changes w' u = {secondChange z'}
  eq_or_eq ⦃x : Fin n → Fin (m + 2)⦄ : u < x → x < v → x = w ∨ x = w'

/-- **The links between three changes** in one ball. -/
theorem exists_isTriple {k : Fin n} (hv : v ∈ tower (m + 1) k) (hu : u ∈ tower (m + 1) k)
    (hk : (v k : ℕ) = u k + 3) (h : ∀ i ≠ k, v i = u i) : ∃ z z' w w', IsTriple z z' v w w' u := by
  have hk' := (v k).2
  let w (a : Fin (m + 2)) : Fin n → Fin (m + 2) := Function.update u k a
  have hwk (a) : w a k = a := Function.update_self ..
  have hwi (a) {i} (hi : i ≠ k) : w a i = u i := Function.update_of_ne hi ..
  have hlt {a b : Fin (m + 2)} (hab : (a : ℕ) < b) : w a < w b := update_lt_update_iff.2 hab
  have hu' : w (u k) = u := Function.update_eq_self ..
  have hv' : w (v k) = v := funext fun i => by
    by_cases hi : i = k
    · rw [hi, hwk]
    · rw [hwi _ hi, h i hi]
  have hc (a b : Fin (m + 2)) (j : Fin (m + 1)) (hj : (j : ℕ) = b) (hab : (a : ℕ) = b + 1) :
      changes (w a) (w b) = {(k, j)} := by
    ext ⟨i, l⟩
    rw [mem_changes, mem_singleton, Prod.mk.injEq]
    by_cases hi : i = k
    · subst hi
      rw [hwk, hwk, Fin.ext_iff]
      dsimp only
      omega
    · rw [hwi _ hi, hwi _ hi]
      exact iff_of_false (by omega) fun h => hi h.1
  let a : Fin (m + 2) := ⟨u k + 2, by omega⟩
  let b : Fin (m + 2) := ⟨u k + 1, by omega⟩
  have h1 : w a < v := hv' ▸ hlt (show (u k : ℕ) + 2 < v k by omega)
  have h2 : w b < w a := hlt (Nat.lt_succ_self _)
  have h3 : u < w b := (hu'.symm.trans_lt (hlt (Nat.lt_succ_self _)))
  have ha := mem_tower_of_le hv hu (h3.trans h2).le h1.le
  have hb := mem_tower_of_le hv hu h3.le (h2.trans h1).le
  refine ⟨(k, ⟨u k + 1, by omega⟩), (k, ⟨u k, by omega⟩), w a, w b, h1, h2, h3,
    ⟨⟨hv, hb, (h2.trans h1).le, hk.ge, ?_⟩, ?_⟩, ⟨⟨ha, hu, (h3.trans h2).le, ?_, le_rfl⟩, ?_⟩, rfl,
    ?_, hc _ _ _ rfl rfl, ?_, fun x hux hxv => ?_⟩
  · exact (congrArg Fin.val (hwk b)).le
  · rw [hwk]
    exact hk.le
  · exact (congrArg Fin.val (hwk a)).ge
  · exact (congrArg Fin.val (hwk a)).le
  · conv_lhs => rw [← hv']
    exact hc _ _ _ rfl hk
  · conv_lhs => rw [← hu']
    exact hc _ _ _ rfl rfl
  · have h4 : x = w (x k) := funext fun i => by
      by_cases hi : i = k
      · rw [hi, hwk]
      · rw [hwi _ hi]
        exact le_antisymm ((hxv.le i).trans_eq (h i hi)) (hux.le i)
    have h5 : u k < x k := lt_of_le_of_ne (hux.le k) fun h => hux.ne
      (hu'.symm.trans ((congrArg w h).trans h4.symm))
    have h6 : x k < v k := lt_of_le_of_ne (hxv.le k) fun h => hxv.ne
      (h4.trans ((congrArg w h).trans hv'))
    have h7 : x k = a ∨ x k = b := by
      rw [Fin.ext_iff, Fin.ext_iff]
      show (x k : ℕ) = u k + 2 ∨ (x k : ℕ) = u k + 1
      have h8 : (u k : ℕ) < x k := h5
      have h9 : (x k : ℕ) < v k := h6
      omega
    exact h7.imp (fun h => h4.trans (congrArg w h)) fun h => h4.trans (congrArg w h)

namespace IsTriple

variable (h : IsTriple z z' v w w' u)
include h

theorem lt : u < v := h.lt_third.trans (h.lt_second.trans h.lt_first)

theorem fst_eq : z'.1 = z.1 :=
  show (firstChange z').1 = (secondChange z).1 from congrArg Prod.fst h.firstChange_eq

/-- The first two changes happen between the links `v` and `u`. -/
theorem happenBetween_first : HappenBetween z v u where
  left_mem := h.isDouble_first.happenBetween.left_mem
  right_mem := h.fst_eq ▸ h.isDouble_last.happenBetween.right_mem
  le := h.lt.le
  add_two_le := h.isDouble_first.happenBetween.add_two_le
  le_snd := (Fin.le_def.1 (h.lt_third.le z.1)).trans h.isDouble_first.happenBetween.le_snd

/-- The last two changes happen between the links `v` and `u`. -/
theorem happenBetween_last : HappenBetween z' v u where
  left_mem := h.fst_eq.symm ▸ h.isDouble_first.happenBetween.left_mem
  right_mem := h.isDouble_last.happenBetween.right_mem
  le := h.lt.le
  add_two_le := h.isDouble_last.happenBetween.add_two_le.trans (h.lt_first.le z'.1)
  le_snd := h.isDouble_last.happenBetween.le_snd

theorem changes_left : changes v w' = {firstChange z, secondChange z} := by
  rw [← (isCut_changes h.lt_second h.lt_first).union_eq, h.changes_first, h.changes_second]
  rfl

theorem changes_right : changes w u = {secondChange z, secondChange z'} := by
  rw [← (isCut_changes h.lt_third h.lt_second).union_eq, h.changes_second, h.changes_third]
  rfl

theorem changes_eq : changes v u = {firstChange z, secondChange z, secondChange z'} := by
  rw [← (isCut_changes (h.lt_third.trans h.lt_second) h.lt_first).union_eq, h.changes_first,
    h.changes_right]
  rfl

theorem secondChange_ne : secondChange z ≠ secondChange z' :=
  h.firstChange_eq ▸ firstChange_ne_secondChange z'

theorem firstChange_ne : firstChange z ≠ secondChange z' := fun h' =>
  disjoint_left.1 (isCut_changes h.lt_third (h.lt_second.trans h.lt_first)).disjoint
    (h.isDouble_first.firstChange_mem) (by rw [h', h.changes_third]; exact mem_singleton_self _)

/-- **The two distances** between the three changes are coordinates. -/
theorem exists_equiv : ∃ e : (ℝ × ℝ) ≃L[ℝ] Times (changes v u), ∀ τ, e.symm τ =
    (τ.1 (secondChange z) - τ.1 (firstChange z), τ.1 (secondChange z') - τ.1 (secondChange z)) :=
  exists_symm_eq_sub (firstChange_ne_secondChange z) h.firstChange_ne h.secondChange_ne h.changes_eq

/-- The faces at the links are in other directions than the one where all three changes are in the
wrong order. -/
theorem not_sameRay {e : (ℝ × ℝ) ≃L[ℝ] Times (changes v u)} (he : ∀ τ, e.symm τ =
    (τ.1 (secondChange z) - τ.1 (firstChange z), τ.1 (secondChange z') - τ.1 (secondChange z)))
    (h₁ : u < w₀) (h₂ : w₀ < v) :
    ¬SameRay ℝ ((isCut_changes h₁ h₂).equiv (0, 1)) (e (-1 / 2, -1 / 2)) := fun hs => by
  let π (i : Fin n × Fin (m + 1)) : (Fin n × Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ := .proj i
  let f : Times (changes v u) →ₗ[ℝ] ℝ :=
    (π (secondChange z') - π (firstChange z)) ∘ₗ Submodule.subtype _
  have h1 : firstChange z ∈ changes v w₀ ∧ secondChange z' ∈ changes w₀ u := by
    rcases h.eq_or_eq h₁ h₂ with rfl | rfl
    · simp [h.changes_first, h.changes_right]
    · simp [h.changes_left, h.changes_third]
  obtain ⟨a, h2, h3⟩ := (isCut_changes h₁ h₂).exists_equiv_eq
  have h4 := he (e (-1 / 2, -1 / 2))
  rw [e.symm_apply_apply, Prod.mk.injEq] at h4
  have h5 : f ((isCut_changes h₁ h₂).equiv (0, 1)) = 1 :=
    (congrArg₂ (· - ·) (h3 _ h1.2) (h2 _ h1.1)).trans (add_sub_cancel_left a 1)
  have h6 : f (e (-1 / 2, -1 / 2)) = -1 := by
    show (e (-1 / 2, -1 / 2)).1 (secondChange z') - (e (-1 / 2, -1 / 2)).1 (firstChange z) = -1
    linarith
  have h7 := hs.map f
  rw [h5, h6] at h7
  exact one_ne_zero (eq_zero_of_sameRay_self_neg h7)

/-! Corners: the coordinates near two faces. -/

section Corners

variable {e : (ℝ × ℝ) ≃L[ℝ] Times (changes v u)} (he : ∀ τ, e.symm τ =
    (τ.1 (secondChange z) - τ.1 (firstChange z), τ.1 (secondChange z') - τ.1 (secondChange z)))
  {a b r : ℝ} {g : Times (changes v w) × Times (changes w u) → ℝ}
  (hg : ∀ τ, faceTime (isCut_changes (h.lt_third.trans h.lt_second) h.lt_first).equiv g τ =
    linkFace a (e.symm τ).1 (e.symm τ).2)
  {g' : Times (changes v w') × Times (changes w' u) → ℝ}
  (hg' : ∀ τ, faceTime (isCut_changes h.lt_third (h.lt_second.trans h.lt_first)).equiv g' τ =
    linkFace b (e.symm τ).2 (e.symm τ).1)
  {τ : Times (changes v u)}
include he

include hg hg' in
/-- The corner between the faces at the two links. -/
theorem exists_corner_links (ha : |a| + 2 ≤ r) (hb : |b| + 2 ≤ r)
    (hτ : r ≤ faceTime (isCut_changes (h.lt_third.trans h.lt_second) h.lt_first).equiv g τ)
    (hτ' : r ≤ faceTime (isCut_changes h.lt_third (h.lt_second.trans h.lt_first)).equiv g' τ) :
    ∃ τ₂, ((isCut_changes (h.lt_third.trans h.lt_second) h.lt_first).equiv.symm τ).1.2 =
        faceMap (isCut_changes h.lt_third h.lt_second).equiv (fun _ => b)
          (faceTime (isCut_changes h.lt_third (h.lt_second.trans h.lt_first)).equiv g' τ)
          (τ₂, ((isCut_changes h.lt_third (h.lt_second.trans h.lt_first)).equiv.symm τ).1.2) ∧
      ((isCut_changes h.lt_third (h.lt_second.trans h.lt_first)).equiv.symm τ).1.1 =
        faceMap (isCut_changes h.lt_second h.lt_first).equiv (fun _ => a)
          (faceTime (isCut_changes (h.lt_third.trans h.lt_second) h.lt_first).equiv g τ)
          (((isCut_changes (h.lt_third.trans h.lt_second) h.lt_first).equiv.symm τ).1.1, τ₂) := by
  have := subsingleton_times h.changes_first
  have := subsingleton_times h.changes_second
  have := subsingleton_times h.changes_third
  rw [hg] at hτ ⊢
  rw [hg'] at hτ' ⊢
  refine ⟨0, eq_faceMap (Subsingleton.elim _ _) ?_, eq_faceMap (Subsingleton.elim _ _) ?_⟩
  · rw [linkFace_eq_sub ha hτ, he,
      (isCut_changes h.lt_third h.lt_second).faceTime_const h.changes_second h.changes_third,
      IsCut.equiv_symm_apply]
    dsimp only
    rw [part_apply_of_mem _ (by simp [h.changes_right]), part_apply_of_mem _
      (by simp [h.changes_right]), sub_sub_sub_cancel_right]
  · rw [linkFace_eq_sub hb hτ', he,
      (isCut_changes h.lt_second h.lt_first).faceTime_const h.changes_first h.changes_second,
      IsCut.equiv_symm_apply]
    dsimp only
    rw [part_apply_of_mem _ (by simp [h.changes_left]), part_apply_of_mem _
      (by simp [h.changes_left]), sub_sub_sub_cancel_right]

include hg' in
/-- The corner between the face where the first two changes are in the wrong order and that at the
link before the last one. -/
theorem exists_corner_first [Unique (EqualTimes (firstChange z) (secondChange z) (changes v w') ×
      Times (changes w' u))] {e₁ : ((Unit × ℝ) × ℝ) ≃L[ℝ] Times (changes v u)} {g₁ : Unit × ℝ → ℝ}
    (h₁ : ∀ τ, (e₁.symm τ).1.2 = (e.symm τ).2 + (e.symm τ).1 / 2 ∧
      faceTime e₁ g₁ τ = pairFace (e.symm τ).1 (e.symm τ).2) (hb : |b| + 2 ≤ r)
    (hτ : r ≤ faceTime e₁ g₁ τ)
    (hτ' : r ≤ faceTime (isCut_changes h.lt_third (h.lt_second.trans h.lt_first)).equiv g' τ) :
    ∃ τ₂, (e₁.symm τ).1.2 = faceMap (.uniqueProd ℝ ℝ (EqualTimes (firstChange z) (secondChange z)
          (changes v w') × Times (changes w' u))) (fun _ => b)
          (faceTime (isCut_changes h.lt_third (h.lt_second.trans h.lt_first)).equiv g' τ)
          (τ₂, ((isCut_changes h.lt_third (h.lt_second.trans h.lt_first)).equiv.symm τ).1.2) ∧
      ((isCut_changes h.lt_third (h.lt_second.trans h.lt_first)).equiv.symm τ).1.1 =
        faceMap h.isDouble_first.isPair.equiv (fun _ => 0) (faceTime e₁ g₁ τ)
          ((e₁.symm τ).1.1, τ₂) := by
  have := subsingleton_equalTimes (firstChange_ne_secondChange z) h.changes_left
  rw [(h₁ τ).2] at hτ ⊢
  rw [hg'] at hτ' ⊢
  obtain ⟨h1, h2⟩ := linkFace_of_pairFace hb hτ' hτ
  refine ⟨0, ?_, eq_faceMap (Subsingleton.elim _ _) ?_⟩
  · rw [(h₁ τ).1, h1]
    exact (sub_add_cancel _ _).symm
  · rw [h2, he, h.isDouble_first.isPair.faceTime_equiv, IsCut.equiv_symm_apply]
    dsimp only
    rw [part_apply_of_mem _ (by simp [h.changes_left]), part_apply_of_mem _
      (by simp [h.changes_left]), sub_sub_sub_cancel_right, neg_sub]

include hg in
/-- The corner between the face where the last two changes are in the wrong order and that at the
link after the first one. -/
theorem exists_corner_last [Unique (Times (changes v w) × EqualTimes (firstChange z')
      (secondChange z') (changes w u))] {e₂ : ((Unit × ℝ) × ℝ) ≃L[ℝ] Times (changes v u)}
    {g₂ : Unit × ℝ → ℝ} (h₂ : ∀ τ, (e₂.symm τ).1.2 = (e.symm τ).1 + (e.symm τ).2 / 2 ∧
      faceTime e₂ g₂ τ = pairFace (e.symm τ).2 (e.symm τ).1) (ha : |a| + 2 ≤ r)
    (hτ : r ≤ faceTime e₂ g₂ τ)
    (hτ' : r ≤ faceTime (isCut_changes (h.lt_third.trans h.lt_second) h.lt_first).equiv g τ) :
    ∃ τ₂, (e₂.symm τ).1.2 = faceMap (.uniqueProd ℝ ℝ (Times (changes v w) × EqualTimes
          (firstChange z') (secondChange z') (changes w u))) (fun _ => a)
          (faceTime (isCut_changes (h.lt_third.trans h.lt_second) h.lt_first).equiv g τ)
          (((isCut_changes (h.lt_third.trans h.lt_second) h.lt_first).equiv.symm τ).1.1, τ₂) ∧
      ((isCut_changes (h.lt_third.trans h.lt_second) h.lt_first).equiv.symm τ).1.2 =
        faceMap h.isDouble_last.isPair.equiv (fun _ => 0) (faceTime e₂ g₂ τ)
          ((e₂.symm τ).1.1, τ₂) := by
  have := subsingleton_equalTimes (firstChange_ne_secondChange z')
    (h.changes_right.trans (by rw [h.firstChange_eq]))
  rw [(h₂ τ).2] at hτ ⊢
  rw [hg] at hτ' ⊢
  obtain ⟨h1, h2⟩ := linkFace_of_pairFace ha hτ' hτ
  refine ⟨0, ?_, eq_faceMap (Subsingleton.elim _ _) ?_⟩
  · rw [(h₂ τ).1, h1]
    exact (sub_add_cancel _ _).symm
  · rw [h2, he, h.isDouble_last.isPair.faceTime_equiv, IsCut.equiv_symm_apply, h.firstChange_eq]
    dsimp only
    rw [part_apply_of_mem _ (by simp [h.changes_right]), part_apply_of_mem _
      (by simp [h.changes_right]), sub_sub_sub_cancel_right, neg_sub]

end Corners

end IsTriple

end Links

end FurtherProofs.SingularCube
