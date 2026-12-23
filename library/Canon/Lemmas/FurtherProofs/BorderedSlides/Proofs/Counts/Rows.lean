/-
Rows of squares between two beta curves.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Drop

/-!
# Rows of squares

A row of squares between two beta curves is a domain of index one between two generators that differ
at its four corners.  It is the only one between them that contains the row.

## Main definitions

* `FurtherProofs.BorderedSlides.Differ`: two generators that differ at some points.
* `FurtherProofs.BorderedSlides.row`: the squares of a row.

## Main results

* `FurtherProofs.BorderedSlides.IsNiceMap.row_mem_rigid`: a row is a domain.
* `FurtherProofs.BorderedSlides.IsDomain.eq_row`: uniqueness.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {X Y : Set M.Dart} {p q : List M.Dart}

/-! ### Differences of generators -/

/-- The number of the crossings of a list at which a dart lies. -/
def pts (p : List M.Dart) (d : M.Dart) : ℤ := (p.map fun x => (crossing x).indicator 1 d).sum

/-- Two sets differ at the points `p` of the first and `q` of the second. -/
def Differ (X Y : Set M.Dart) (p q : List M.Dart) : Prop :=
  ∀ d, (X.indicator 1 d + pts q d : ℤ) = Y.indicator 1 d + pts p d

/-- The points of a list, counted one after the other. -/
@[simp]
theorem pts_cons (x : M.Dart) (p : List M.Dart) (d : M.Dart) :
    pts (x :: p) d = (crossing x).indicator 1 d + pts p d := by
  simp [pts]

/-- An empty list has no points. -/
@[simp]
theorem pts_nil (d : M.Dart) : pts [] d = 0 := rfl

/-- The number of points is not negative. -/
theorem pts_nonneg (p : List M.Dart) (d : M.Dart) : 0 ≤ pts p d := by
  classical
  induction p with
  | nil => exact le_rfl
  | cons x p ih =>
    rw [pts_cons]
    exact add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) ih

/-- A dart at none of the points. -/
theorem pts_eq_zero {d : M.Dart} (h : ∀ x ∈ p, d ∉ crossing x) : pts p d = 0 := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    rw [List.forall_mem_cons] at h
    rw [pts_cons, Set.indicator_of_notMem h.1, ih h.2, zero_add]

/-- A dart at one of the points. -/
theorem one_le_pts {x d : M.Dart} (hx : x ∈ p) (hd : d ∈ crossing x) : 1 ≤ pts p d := by
  classical
  induction p with
  | nil => simp at hx
  | cons y p ih =>
    rw [pts_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [Set.indicator_of_mem hd, Pi.one_apply]
      exact le_add_of_nonneg_right (pts_nonneg _ _)
    · exact (ih hx).trans (le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => zero_le_one) _))

/-- Different points are counted once. -/
theorem pts_eq_one (hp : p.Pairwise fun x y => y ∉ crossing x) {x d : M.Dart} (hx : x ∈ p)
    (hd : d ∈ crossing x) : pts p d = 1 := by
  induction p with
  | nil => simp at hx
  | cons y p ih =>
    rw [List.pairwise_cons] at hp
    rw [pts_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [Set.indicator_of_mem hd, Pi.one_apply, pts_eq_zero, add_zero]
      intro z hz h
      exact hp.1 z hz (crossing_eq hd ▸ mem_crossing_comm.1 h)
    · rw [ih hp.2 hx, Set.indicator_of_notMem, zero_add]
      intro h
      exact hp.1 x hx (crossing_eq h ▸ mem_crossing_comm.1 hd)

/-- The sum of two functions over a set. -/
theorem dartSum_add (X : Set M.Dart) (v w : M.Dart → ℤ) :
    dartSum X (v + w) = dartSum X v + dartSum X w :=
  finsum_mem_add_distrib X.toFinite

namespace Differ

/-- The difference read from the other side. -/
theorem symm (h : Differ X Y p q) : Differ Y X q p := fun d => (h d).symm

/-- The points of the difference belong to only one set. -/
theorem mem (h : Differ X Y p q) {x : M.Dart} (hx : x ∈ p) (hq : ∀ y ∈ q, x ∉ crossing y) :
    x ∈ X \ Y := by
  classical
  have h' := h x
  have h1 := one_le_pts hx (self_mem_crossing x)
  rw [pts_eq_zero hq] at h'
  by_cases hX : x ∈ X <;> by_cases hY : x ∈ Y <;> simp [hX, hY] at h' ⊢ <;> omega

end Differ

variable {ι κ : Type} {C : Curves M ι κ} {v : M.Dart → ℤ}

/-- Two generators differ at some points if the other ones are common. -/
theorem IsTuple.differ (hX : IsTuple C X) (hY : IsTuple C Y) (hp : ∀ x ∈ p, x ∈ X \ Y)
    (hq : ∀ y ∈ q, y ∈ Y \ X) (hp' : p.Pairwise fun x y => y ∉ crossing x)
    (hq' : q.Pairwise fun x y => y ∉ crossing x)
    (h1 : ∀ x ∈ X, (∀ z ∈ p, x ∉ crossing z) → x ∈ Y)
    (h2 : ∀ y ∈ Y, (∀ z ∈ q, y ∉ crossing z) → y ∈ X) : Differ X Y p q := by
  classical
  have hpY : ∀ x ∈ p, ∀ d ∈ crossing x, d ∈ X ∧ d ∉ Y := fun x hx d hd =>
    ⟨hX.crossing_subset (hp x hx).1 hd, fun h => (hp x hx).2 (hY.crossing_subset h
      (mem_crossing_comm.1 hd))⟩
  have hqX : ∀ y ∈ q, ∀ d ∈ crossing y, d ∈ Y ∧ d ∉ X := fun y hy d hd =>
    ⟨hY.crossing_subset (hq y hy).1 hd, fun h => (hq y hy).2 (hX.crossing_subset h
      (mem_crossing_comm.1 hd))⟩
  intro d
  by_cases hdp : ∃ x ∈ p, d ∈ crossing x
  · obtain ⟨x, hx, hd⟩ := hdp
    obtain ⟨h3, h4⟩ := hpY x hx d hd
    rw [Set.indicator_of_mem h3, Set.indicator_of_notMem h4, pts_eq_one hp' hx hd,
      pts_eq_zero fun y hy h => h4 (hqX y hy d h).1]
    simp
  by_cases hdq : ∃ y ∈ q, d ∈ crossing y
  · obtain ⟨y, hy, hd⟩ := hdq
    obtain ⟨h3, h4⟩ := hqX y hy d hd
    rw [Set.indicator_of_mem h3, Set.indicator_of_notMem h4, pts_eq_one hq' hy hd,
      pts_eq_zero fun x hx h => h4 (hpY x hx d h).1]
    simp
  push Not at hdp hdq
  rw [pts_eq_zero hdp, pts_eq_zero hdq]
  by_cases h3 : d ∈ X
  · rw [Set.indicator_of_mem h3, Set.indicator_of_mem (h1 d h3 hdp)]
  · rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem fun h4 => h3 (h2 d h4 hdq)]

/-- The generators of a domain differ at the points at which it has all its weight. -/
theorem IsDomain.differ (hv : IsDomain C.free X Y v) (hX : IsTuple C X) (hY : IsTuple C Y)
    (hw : weight X Y v ≤ 4) (hp : ∀ x ∈ p, x ∈ X \ Y) (hq : ∀ y ∈ q, y ∈ Y \ X)
    (hp' : p.Pairwise fun x y => y ∉ crossing x) (hq' : q.Pairwise fun x y => y ∉ crossing x)
    (hb : 4 ≤ dartSum (bigonDarts M) v + p.length + q.length) : Differ X Y p q := by
  obtain ⟨-, -, -, h1, h2⟩ := hv.points_of_weight hX hY hw hp hq hp' hq' hb
  exact hX.differ hY hp hq hp' hq' (fun x hx h => (h1 x hx h).1) fun y hy h => (h2 y hy h).1

/-! ### Rows -/

variable {a : M.Dart} {n : ℕ}

/-- The `n` squares after `a` between two beta curves. -/
def row (a : M.Dart) (n : ℕ) : M.Dart → ℤ := band a n + band (M.sA a) n

/-- A row is constant along beta edges. -/
theorem row_sB (d : M.Dart) : row a n (M.sB d) = row a n d := by
  rw [row, Pi.add_apply, Pi.add_apply, band_sB, band_sB]

/-- A row is not negative. -/
theorem row_nonneg (d : M.Dart) : 0 ≤ row a n d :=
  add_nonneg (band_nonneg _ _ _) (band_nonneg _ _ _)

/-- **The corners of a row.** -/
theorem cornerSum_row (hs : dartSign a = 1) (d : M.Dart) : cornerSum (row a n) d =
    dartSign d * (pts [(turn M ^ n) a, M.sA a] d - pts [a, (turn M ^ n) (M.sA a)] d) := by
  have h₁ := cornerSum_band a n d
  have h₂ := cornerSum_band (M.sA a) n d
  rw [dartSign_sA, hs] at h₂
  rw [hs] at h₁
  have h₃ : cornerSum (row a n) d = cornerSum (band a n) d + cornerSum (band (M.sA a) n) d := by
    simp only [cornerSum, row, Pi.add_apply]
    ring
  rw [h₃, h₁, h₂]
  simp only [pts_cons, pts_nil, add_zero]
  ring

section

variable (hC : IsNiceMap C) (h₁ : IsBand C a n) (h₂ : IsBand C (M.sA a) n)
include hC h₁ h₂

/-- A row is constant along alpha edges. -/
theorem row_sA (d : M.Dart) : row a n (M.sA d) = row a n d := by
  rw [row, Pi.add_apply, Pi.add_apply, hC.band_sA h₁, hC.band_sA h₂, M.sA_sA, add_comm]

variable (hb : C.beta (M.sA a) ≠ C.beta a)
include hb

/-- A row between two curves contains no bigon. -/
theorem dartSum_bigonDarts_row : dartSum (bigonDarts M) (row a n) = 0 := by
  refine finsum_mem_eq_zero_of_forall_eq_zero fun d hd => ?_
  have hd' : C.beta (M.sA d) = C.beta d := by
    rw [show M.sA d = M.sB d from hd, C.beta_sB]
  by_cases h : C.beta d = C.beta a
  · rw [row, Pi.add_apply, band_eq_zero_of_beta (C := C) (h.trans_ne hb.symm), add_zero,
      ← M.sA_sA d, hC.band_sA h₁, band_eq_zero_of_beta (C := C)]
    exact (hd'.trans h).trans_ne hb.symm
  · rw [row, Pi.add_apply, band_eq_zero_of_beta (C := C) h, zero_add, ← M.sA_sA d, hC.band_sA h₂,
      M.sA_sA, band_eq_zero_of_beta (C := C)]
    rwa [hd']

/-- A row lies below every domain that contains it. -/
theorem row_le (hA : ∀ d, v (M.sA d) = v d) (hB : ∀ d, v (M.sB d) = v d) (h0 : ∀ d, 0 ≤ v d)
    (h1 : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ v ((turn M ^ i) a)) (d : M.Dart) : row a n d ≤ v d := by
  rw [row, Pi.add_apply]
  by_cases h : C.beta d = C.beta a
  · rw [band_eq_zero_of_beta (C := C) (h.trans_ne hb.symm), add_zero]
    exact h₁.band_le hB h0 h1 d
  · rw [band_eq_zero_of_beta (C := C) h, zero_add]
    refine h₂.band_le hB h0 (fun i hi hi' => ?_) d
    rw [← hC.sA_turn_pow h₁.unmarked hi', hA]
    exact h1 i hi hi'

variable (hs : dartSign a = 1)
  (hXY : Differ X Y [(turn M ^ n) a, M.sA a] [a, (turn M ^ n) (M.sA a)])
include hs hXY

/-- **A row of squares is a domain of index one.** -/
theorem row_mem_rigid (hX : IsTuple C X) (hY : IsTuple C Y) {σ : Type} {z : σ → M.Dart}
    (hz : ∀ j, z j ∉ C.free) (hn : 1 ≤ n) : row a n ∈ rigid C.free z 0 4 X Y := by
  have hmem : ((turn M ^ n) a ∈ X ∧ M.sA a ∈ X) ∧ a ∈ Y ∧ (turn M ^ n) (M.sA a) ∈ Y := by
    refine ⟨⟨(hXY.mem (x := (turn M ^ n) a) (by simp) ?_).1,
      (hXY.mem (x := M.sA a) (by simp) ?_).1⟩, (hXY.symm.mem (x := a) (by simp) ?_).1,
      (hXY.symm.mem (x := (turn M ^ n) (M.sA a)) (by simp) ?_).1⟩
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    · exact ⟨h₁.notMem_crossing hn, notMem_crossing_of_beta (C := C)
        (by simpa only [beta_turn_pow] using hb.symm)⟩
    · exact ⟨notMem_crossing_of_beta hb, fun h => h₂.notMem_crossing hn (mem_crossing_comm.1 h)⟩
    · exact ⟨fun h => h₁.notMem_crossing hn (mem_crossing_comm.1 h),
        notMem_crossing_of_beta hb.symm⟩
    · exact ⟨notMem_crossing_of_beta (C := C) (by simpa only [beta_turn_pow] using hb),
        h₂.notMem_crossing hn⟩
  have h0 : ∀ d, (M.marked d ∨ d ∉ C.free) → row a n d = 0 := fun d hd => by
    rw [row, Pi.add_apply, h₁.eq_zero hd, h₂.eq_zero hd, add_zero]
  refine ⟨⟨row_sA hC h₁ h₂, row_sB, fun d hd => h0 d (.inl hd), row_nonneg, fun d _ => ?_⟩,
    fun j => h0 _ (.inr (hz j)), ?_⟩
  · rw [cornerSum_row hs]
    linear_combination (dartSign d) * (hXY d).symm
  · rw [weight, dartSum_bigonDarts_row hC h₁ h₂ hb, row, dartSum_add, dartSum_add,
      h₁.dartSum_end hX hn hmem.1.1, h₂.dartSum_start hX hn hmem.1.2,
      h₁.dartSum_start hY hn hmem.2.1, h₂.dartSum_end hY hn hmem.2.2]
    norm_num

/-- **Uniqueness of a row of squares** as a domain that contains it. -/
theorem IsDomain.eq_row (hv : IsDomain C.free X Y v)
    (h1 : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ v ((turn M ^ i) a)) : v = row a n := by
  refine hv.eq_of_le hC.eq_zero (row_sA hC h₁ h₂) row_sB (fun d hd => ?_) row_nonneg
    (row_le hC h₁ h₂ hb hv.sA hv.sB hv.nonneg h1)
  rw [cornerSum_row hs, hv.corner d hd]
  linear_combination (dartSign d) * (hXY d).symm

end

end FurtherProofs.BorderedSlides
