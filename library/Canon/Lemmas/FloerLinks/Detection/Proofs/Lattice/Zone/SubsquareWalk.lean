/-
Lemmas only: subsquares by their coordinates, and monotone walks among them.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.FaceRules
import Canon.Lemmas.FloerLinks.Detection.Lattice.MiddleReach
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Coordinates

/-!
# Walks among subsquares

A subsquare of a square is given by the two coordinates of its base in the plane of the square, and
every pair in range occurs.  Two subsquares are joined by a walk through neighbours that keeps
every coordinate, of the bases and of the centres of the cubes on one side, between the two ends
and moves it towards the second.

## Main results

* `FloerLinks.Lattice.walk_subsquares`
* `FloerLinks.Lattice.exists_subsquare_near`
* `FloerLinks.Lattice.inBox_of_mem_uIcc`: boxes hold their walks.
-/

open Set Grid.Cubical
open FloerLinks.Sampling (point)

namespace FloerLinks.Lattice

variable {M : ℕ} {s f g : Square}

/-- The subsquares by coordinates. -/
theorem isSubsquare_iff_coords :
    IsSubsquare M s f ↔ f.plane = s.plane ∧
      normalCoord s.plane f.base = M * normalCoord s.plane s.base ∧
        ∀ q, q ≠ s.plane → normalCoord q f.base / M = normalCoord q s.base := by
  obtain ⟨b, p⟩ := s
  refine and_congr_right fun _ => ?_
  cases p <;> constructor
  all_goals first
    | (rintro ⟨h₁, h₂, h₃⟩; exact ⟨h₃, fun q hq => by cases q <;> simp_all [normalCoord]⟩)
    | (rintro ⟨h₀, h⟩
       refine ⟨?_, ?_, h₀⟩
       all_goals first
        | exact h .yz (by simp)
        | exact h .xz (by simp)
        | exact h .xy (by simp))

/-- A coordinate of a subsquare is in its row of the square. -/
theorem IsSubsquare.coord_mem (hM : 0 < M) (hf : IsSubsquare M s f) {q : Plane}
    (hq : q ≠ s.plane) :
    (M : ℤ) * normalCoord q s.base ≤ normalCoord q f.base ∧
      normalCoord q f.base < M * normalCoord q s.base + M := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  rw [← (isSubsquare_iff_coords.1 hf).2.2 q hq]
  exact ⟨Int.mul_ediv_self_le hM'.ne', Int.lt_mul_ediv_self_add hM'⟩

/-- Every pair of coordinates in range is that of a subsquare. -/
theorem exists_subsquare_of_coords (hM : 0 < M) (n : Plane → ℤ)
    (hn : ∀ q, q ≠ s.plane → (M : ℤ) * normalCoord q s.base ≤ n q ∧
      n q < M * normalCoord q s.base + M) :
    ∃ e, IsSubsquare M s e ∧ ∀ q, q ≠ s.plane → normalCoord q e.base = n q := by
  let m : Plane → ℤ := fun q => if q = s.plane then M * normalCoord q s.base else n q
  have hc : ∀ q, normalCoord q (⟨m .yz, m .xz, m .xy⟩ : Vertex) = m q := fun q => by
    cases q <;> rfl
  refine ⟨⟨⟨m .yz, m .xz, m .xy⟩, s.plane⟩, isSubsquare_iff_coords.2
    ⟨rfl, by simp only [hc, m, if_true], fun q hq => ?_⟩, fun q hq => by simp [hc, m, hq]⟩
  simp only [hc, m, if_neg hq]
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  obtain ⟨h₁, h₂⟩ := hn q hq
  exact ((Int.ediv_emod_unique hM' (r := n q - M * normalCoord q s.base)).2
    ⟨by ring, by omega, by omega⟩).1

/-- Subsquares one step apart along an axis of the plane are neighbours. -/
theorem isNextSubsquare_of_coords (hM : 0 < M) (hf : IsSubsquare M s f) (hg : IsSubsquare M s g)
    {r : Plane} (hr : r ≠ s.plane)
    (hstep : normalCoord r g.base = normalCoord r f.base + 1 ∨
      normalCoord r g.base = normalCoord r f.base - 1)
    (hsame : ∀ q, q ≠ r → q ≠ s.plane → normalCoord q g.base = normalCoord q f.base) :
    IsNextSubsquare M s f g := by
  obtain ⟨i, j, hi, hj, rfl⟩ := (isSubsquare_iff_exists_subsquareAt hM).1 hf
  obtain ⟨i', j', hi', hj', rfl⟩ := (isSubsquare_iff_exists_subsquareAt hM).1 hg
  refine ⟨i, j, i', j', hi, hj, hi', hj', rfl, rfl, ?_⟩
  obtain ⟨b, p⟩ := s
  have h₁ := hsame .xy
  have h₂ := hsame .xz
  have h₃ := hsame .yz
  cases p <;> cases r <;> simp [subsquareAt, normalCoord] at hr hstep h₁ h₂ h₃ <;> omega

/-- A subsquare has the coordinates of another when those in the plane agree. -/
theorem IsSubsquare.ext_coords (hf : IsSubsquare M s f) (hg : IsSubsquare M s g)
    (h : ∀ q, q ≠ s.plane → normalCoord q f.base = normalCoord q g.base) : f = g := by
  obtain ⟨hp, hn, -⟩ := isSubsquare_iff_coords.1 hf
  obtain ⟨hp', hn', -⟩ := isSubsquare_iff_coords.1 hg
  refine Square.ext (ext_normalCoord fun q => ?_) (hp.trans hp'.symm)
  by_cases hq : q = s.plane
  exacts [hq ▸ hn.trans hn'.symm, h q hq]

/-- **Walks among subsquares.**  A property passes from one subsquare to another if it passes
along the steps that stay between the two and move no coordinate back. -/
theorem walk_subsquares (hM : 0 < M) {Q : Square → Prop} (hf : IsSubsquare M s f)
    (hg : IsSubsquare M s g)
    (hstep : ∀ a b, IsNextSubsquare M s a b →
      (∀ q, q ≠ s.plane →
        normalCoord q a.base ∈ uIcc (normalCoord q f.base) (normalCoord q g.base)) →
      (∀ q, q ≠ s.plane →
        normalCoord q b.base ∈ uIcc (normalCoord q f.base) (normalCoord q g.base)) →
      (∀ q, q ≠ s.plane → 0 ≤ (normalCoord q g.base - normalCoord q f.base) *
        (normalCoord q b.base - normalCoord q a.base)) → Q a → Q b)
    (h : Q f) : Q g := by
  let d : Square → ℕ := fun e => ∑ q ∈ planes,
    if q = s.plane then 0 else (normalCoord q g.base - normalCoord q e.base).natAbs
  suffices H : ∀ n e, d e = n → IsSubsquare M s e → (∀ q, q ≠ s.plane →
      normalCoord q e.base ∈ uIcc (normalCoord q f.base) (normalCoord q g.base)) → Q e → Q g from
    H _ f rfl hf (fun q _ => left_mem_uIcc) h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro e hd he hbet hQ
    by_cases hall : ∀ q, q ≠ s.plane → normalCoord q e.base = normalCoord q g.base
    · exact he.ext_coords hg hall ▸ hQ
    push Not at hall
    obtain ⟨r, hr, hne⟩ := hall
    set δ : ℤ := if normalCoord r e.base < normalCoord r g.base then 1 else -1 with hδ
    obtain ⟨e', he', hcoord⟩ := exists_subsquare_of_coords (s := s) hM
      (fun q => if q = r then normalCoord r e.base + δ else normalCoord q e.base) fun q hq => by
        have h₁ := he.coord_mem hM hq
        have h₂ := hg.coord_mem hM hq
        split_ifs with hqr
        · subst hqr
          rw [hδ]; split_ifs <;> omega
        · exact h₁
    have hr' : normalCoord r e'.base = normalCoord r e.base + δ := by simp [hcoord r hr]
    have hq' : ∀ q, q ≠ r → q ≠ s.plane → normalCoord q e'.base = normalCoord q e.base :=
      fun q h₁ h₂ => by simp [hcoord q h₂, h₁]
    have hbet' : ∀ q, q ≠ s.plane →
        normalCoord q e'.base ∈ uIcc (normalCoord q f.base) (normalCoord q g.base) := fun q hq => by
      rcases eq_or_ne q r with rfl | hqr
      · have := hbet q hq
        rw [mem_uIcc] at this ⊢
        rw [hr', hδ]; split_ifs <;> omega
      · rw [hq' q hqr hq]; exact hbet q hq
    refine ih (d e') ?_ e' rfl he' hbet' (hstep e e'
      (isNextSubsquare_of_coords hM he he' hr (by rw [hr', hδ]; split_ifs <;> omega) hq')
      hbet hbet' (fun q hq => ?_) hQ)
    · rw [← hd]
      refine Finset.sum_lt_sum (fun q _ => ?_) ⟨r, mem_planes r, ?_⟩
      · rcases eq_or_ne q s.plane with rfl | hqs
        · simp
        rw [if_neg hqs, if_neg hqs]
        rcases eq_or_ne q r with rfl | hqr
        · rw [hr', hδ]; split_ifs <;> omega
        · rw [hq' q hqr hqs]
      · rw [if_neg hr, if_neg hr, hr', hδ]; split_ifs <;> omega
    · rcases eq_or_ne q r with rfl | hqr
      · have := hbet q hq
        rw [mem_uIcc] at this
        rw [hr', hδ, add_sub_cancel_left]
        split_ifs <;> omega
      · rw [hq' q hqr hq]; simp

/-- The coordinates of the centre of the cube of a subsquare on a side. -/
theorem pointCoord_centre_subsquare (hf : IsSubsquare M s f) (up : Bool) (q : Plane) :
    pointCoord q (point (M : ℝ)⁻¹ (f.cubeOn up)) = if q = s.plane
      then ((((M : ℤ) * normalCoord q s.base - if up then 0 else 1 : ℤ) : ℝ) + 1 / 2) / M
      else ((normalCoord q f.base : ℝ) + 1 / 2) / M := by
  obtain ⟨hp, hn, -⟩ := isSubsquare_iff_coords.1 hf
  rw [pointCoord_point]
  obtain ⟨fb, fp⟩ := f
  obtain ⟨b, p⟩ := s
  simp only at hp
  subst hp
  cases fp <;> cases q <;> cases up <;> simp [normalCoord, Square.cubeOn, Plane.normal] at hn ⊢ <;>
    simp [hn]

/-- Between two subsquares in coordinates, so are the centres of their cubes on a side. -/
theorem centre_mem_uIcc {a : Square} (ha : IsSubsquare M s a) (hf : IsSubsquare M s f)
    (hg : IsSubsquare M s g) (up : Bool) {q : Plane}
    (h : q ≠ s.plane → normalCoord q a.base ∈ uIcc (normalCoord q f.base) (normalCoord q g.base)) :
    pointCoord q (point (M : ℝ)⁻¹ (a.cubeOn up)) ∈
      uIcc (pointCoord q (point (M : ℝ)⁻¹ (f.cubeOn up)))
        (pointCoord q (point (M : ℝ)⁻¹ (g.cubeOn up))) := by
  rw [pointCoord_centre_subsquare ha, pointCoord_centre_subsquare hf,
    pointCoord_centre_subsquare hg]
  by_cases hq : q = s.plane
  · simp only [if_pos hq]; exact left_mem_uIcc
  · simp only [if_neg hq]
    have hmono : Monotone fun n : ℤ => ((n : ℝ) + 1 / 2) / M := fun m n hmn =>
      div_le_div_of_nonneg_right (by gcongr) (Nat.cast_nonneg _)
    have hmem := h hq
    rw [mem_uIcc] at hmem ⊢
    exact hmem.imp (fun h => ⟨hmono h.1, hmono h.2⟩) fun h => ⟨hmono h.1, hmono h.2⟩

/-- The points of a closed square by coordinates. -/
theorem pointCoord_mem_of_mem_carrier {z : ℝ × ℝ × ℝ} (hz : z ∈ s.carrier) (q : Plane) :
    if q = s.plane then pointCoord q z = normalCoord q s.base
    else (normalCoord q s.base : ℝ) ≤ pointCoord q z ∧
      pointCoord q z ≤ normalCoord q s.base + 1 := by
  have h₁ := (mem_carrier_iff.1 hz).1 q
  have h₂ := (mem_carrier_iff.1 hz).2 q
  obtain ⟨b, p⟩ := s
  cases p <;> cases q <;> simp [Square.cubeOn, normalCoord, Plane.normal] at h₁ h₂ ⊢ <;>
    first | exact h₁ | linarith [h₁.1, h₂.2]

/-- **Near every point of a square** is the centre of a cube of a subsquare on either side. -/
theorem exists_subsquare_near (hM : 0 < M) {z : ℝ × ℝ × ℝ} (hz : z ∈ s.carrier) (up : Bool) :
    ∃ e, IsSubsquare M s e ∧
      ∀ q, |pointCoord q (point (M : ℝ)⁻¹ (e.cubeOn up)) - pointCoord q z| ≤ (M : ℝ)⁻¹ := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨e, he, hcoord⟩ := exists_subsquare_of_coords (s := s) hM
    (fun q => min ((M : ℤ) * normalCoord q s.base + M - 1) ⌊pointCoord q z * M⌋) fun q hq => by
      have h := pointCoord_mem_of_mem_carrier hz q
      rw [if_neg hq] at h
      have hfl : (M : ℤ) * normalCoord q s.base ≤ ⌊pointCoord q z * M⌋ :=
        Int.le_floor.2 (by push_cast; nlinarith [h.1])
      omega
  refine ⟨e, he, fun q => ?_⟩
  have h := pointCoord_mem_of_mem_carrier hz q
  rw [pointCoord_centre_subsquare he, abs_le]
  have hi : (M : ℝ)⁻¹ * M = 1 := inv_mul_cancel₀ hM'.ne'
  by_cases hq : q = s.plane
  · rw [if_pos hq] at h ⊢
    rw [h]
    constructor
    · rw [le_sub_iff_add_le', le_div_iff₀ hM']
      cases up <;> simp <;> nlinarith
    · rw [sub_le_iff_le_add', div_le_iff₀ hM']
      cases up <;> simp <;> nlinarith
  · rw [if_neg hq] at h ⊢
    rw [hcoord q hq]
    have h₁ := Int.floor_le (pointCoord q z * M)
    have h₂ := Int.lt_floor_add_one (pointCoord q z * M)
    push_cast
    constructor
    · rw [le_sub_iff_add_le', le_div_iff₀ hM']
      rcases min_cases ((M : ℝ) * normalCoord q s.base + M - 1) (⌊pointCoord q z * M⌋ : ℝ) with
        ⟨e₁, -⟩ | ⟨e₁, -⟩ <;> rw [e₁] <;> nlinarith [h.2]
    · rw [sub_le_iff_le_add', div_le_iff₀ hM']
      have := min_le_right ((M : ℝ) * normalCoord q s.base + M - 1) (⌊pointCoord q z * M⌋ : ℝ)
      nlinarith [h.1]


/-- The points whose coordinates are within given widths of those of a point. -/
def InBox (y : ℝ × ℝ × ℝ) (w : Plane → ℝ) (x : ℝ × ℝ × ℝ) : Prop :=
  ∀ q, |pointCoord q x - pointCoord q y| ≤ w q

/-- The distance is that of the farthest coordinates. -/
theorem norm_sub_le_iff_inBox {x y : ℝ × ℝ × ℝ} {η : ℝ} :
    ‖x - y‖ ≤ η ↔ InBox y (fun _ => η) x := by
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, InBox]
  exact ⟨fun ⟨a, b, c⟩ q => by cases q <;> assumption, fun h => ⟨h .yz, h .xz, h .xy⟩⟩

/-- A box holds the points between two of its points. -/
theorem inBox_of_mem_uIcc {x x₁ x₂ y : ℝ × ℝ × ℝ} {w : Plane → ℝ}
    (h : ∀ q, pointCoord q x ∈ uIcc (pointCoord q x₁) (pointCoord q x₂)) (h₁ : InBox y w x₁)
    (h₂ : InBox y w x₂) : InBox y w x := fun q => by
  obtain ⟨a, a'⟩ := abs_le.1 (h₁ q)
  obtain ⟨b, b'⟩ := abs_le.1 (h₂ q)
  rw [abs_le]
  rcases mem_uIcc.1 (h q) with ⟨c, c'⟩ | ⟨c, c'⟩ <;> constructor <;> linarith

/-- The coordinates of neighbours differ by one at most. -/
theorem IsNextSubsquare.abs_coord_sub_le (h : IsNextSubsquare M s f g) (q : Plane) :
    |normalCoord q g.base - normalCoord q f.base| ≤ 1 := by
  obtain ⟨i, j, i', j', -, -, -, -, rfl, rfl, hij⟩ := h
  obtain ⟨b, p⟩ := s
  rw [abs_le]
  cases p <;> cases q <;> simp [subsquareAt, normalCoord] <;> omega

/-- The centres of neighbours are one mesh apart at most. -/
theorem IsNextSubsquare.norm_centre_sub_le (h : IsNextSubsquare M s f g) (up : Bool) :
    ‖point (M : ℝ)⁻¹ (g.cubeOn up) - point (M : ℝ)⁻¹ (f.cubeOn up)‖ ≤ (M : ℝ)⁻¹ := by
  refine norm_sub_le_iff_inBox.2 fun q => ?_
  rw [pointCoord_centre_subsquare h.isSubsquare.1, pointCoord_centre_subsquare h.isSubsquare.2]
  by_cases hq : q = s.plane
  · simp [hq]
  · rw [if_neg hq, if_neg hq, ← sub_div, abs_div, Nat.abs_cast, div_eq_mul_inv,
      add_sub_add_right_eq_sub, ← Int.cast_sub, ← Int.cast_abs]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast h.abs_coord_sub_le q)

end FloerLinks.Lattice
